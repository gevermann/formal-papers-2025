module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.LinearityTestCore

import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: Soundness of the `ℓ`-space vs `b`-space Linearity Test (Theorem B.1)

This module proves Theorem B.1 of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`),
both for partial tables (`subspaceLinearityTest_soundness_partial`) and total tables
(`subspaceLinearityTest_soundness`), yielding global agreement at least `ε ^ 3 / 300`.

## Main results

* `Papers.«toc-v021a010».subspaceLinearityTest_soundness_partial` and
  `Papers.«toc-v021a010».subspaceLinearityTest_soundness` (Theorem B.1).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

private noncomputable def ltFCoord {n b : ℕ}
    (ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b))
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (i : Fin b) (v : Fin b → F2Vec n) : ℝ :=
  let _ := Classical.propDecidable
  if h : LinearIndependent (ZMod 2) v then
    let B : GrassmannVertex (ZMod 2) (F2Vec n) b :=
      ⟨Submodule.span (ZMod 2) (Set.range v), by rw [finrank_span_eq_card h, Fintype.card_fin]⟩
    if B ∈ ℬstar then f2Sign (A B ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩) else 0
  else 0

private noncomputable def ltFProd {n b : ℕ}
    (ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b))
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (T : Finset (Fin b)) (v : Fin b → F2Vec n) : ℝ :=
  ∏ i ∈ T, ltFCoord ℬstar A i v

private noncomputable def ltGowersSum {n b : ℕ}
    (ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b))
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (x y z : Fin b → F2Vec n) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ b) *
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
      ltFProd ℬstar A T x * ltFProd ℬstar A T y *
        ltFProd ℬstar A T z * ltFProd ℬstar A T (x + y + z)

private theorem card_gv_pos {n k : ℕ} (hk : k ≤ n)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) k)] :
    (0 : ℝ) < (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) k) : ℝ) := by
  have h := card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec n) (ℓ := k)
    (by rw [Module.finrank_fin_fun]; exact hk)
  rw [Fintype.card_eq_nat_card] at h ⊢
  exact_mod_cast h

private theorem linearityTest_exists_large_fourier {n b ℓ : ℕ}
    (_hb : 1 ≤ b) (h4b : 4 * b ≤ ℓ) (hℓn : ℓ ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (h2negb_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ ε ^ 4 / 256)
    (h2b_ℓ : (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)))
    (h23b_ℓ : (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)))
    (hε4_le_ε : ε ^ 4 ≤ ε)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b))
    (hfProd_abs : ∀ T v, |ltFProd ℬstar A T v| ≤ 1)
    (hgowersSum_abs : ∀ x y z, |ltGowersSum ℬstar A x y z| ≤ 1)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Fintype L.1]
    (hlocal_gowers :
      (ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) ^ 4 ≤
        (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
            ltGowersSum ℬstar A (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
              (fun i => (z i : F2Vec n))) / ((2 : ℝ) ^ (3 * (ℓ * b)))) /
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ)) :
    ∃ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
      ∃ s : Fin b → F2Vec n, ε ^ 2 / 5 ≤ |tupleFourierCoeff (ltFProd ℬstar A T) s| := by
  classical
  set NL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ)
  have hNL_pos : 0 < NL := card_gv_pos hℓn
  let fProd := ltFProd ℬstar A
  let gowersSum := ltGowersSum ℬstar A
  let pack3 {V : Type} : ((Fin b → V) × (Fin b → V) × (Fin b → V)) ≃ (Fin (3 * b) → V) :=
    { toFun := fun p k =>
        if h1 : k.1 < b then p.1 ⟨k.1, h1⟩
        else if h2 : k.1 < 2 * b then p.2.1 ⟨k.1 - b, by omega⟩
        else p.2.2 ⟨k.1 - 2 * b, by omega⟩
      invFun := fun u =>
        (fun i => u ⟨i.1, by omega⟩,
         fun i => u ⟨i.1 + b, by omega⟩,
         fun i => u ⟨i.1 + 2 * b, by omega⟩)
      left_inv := fun ⟨x, y, z⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · simp [i.2]
        · have h1 : ¬(i.1 + b < b) := by omega
          have h2 : i.1 + b < 2 * b := by omega
          simp [h1, h2]
        · have h1 : ¬(i.1 + 2 * b < b) := by omega
          have h2 : ¬(i.1 + 2 * b < 2 * b) := by omega
          simp [h1, h2]
      right_inv := fun u => by
        funext k
        by_cases h1 : k.1 < b
        · simp [h1]
        · by_cases h2 : k.1 < 2 * b
          · simp only [dite_eq_right h1, dite_eq_left h2]
            congr 1; apply Fin.ext; dsimp; omega
          · simp only [dite_eq_right h1, dite_eq_right h2]
            congr 1; apply Fin.ext; dsimp; omega }
  let Xglob (u : Fin (3 * b) → F2Vec n) : ℝ :=
    let p := (pack3 (V := F2Vec n)).symm u
    gowersSum p.1 p.2.1 p.2.2
  have hXglob_abs (u : Fin (3 * b) → F2Vec n) : |Xglob u| ≤ 1 := hgowersSum_abs _ _ _
  set LI_glob := Finset.univ.filter fun u : Fin (3 * b) → F2Vec n => LinearIndependent (ZMod 2) u
  have hLI_glob_ne : LI_glob.Nonempty := by
    have hc := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec n) (3 * b)
    rw [ZMod.card, Module.finrank_fin_fun] at hc
    refine Finset.card_pos.1 ?_
    rw [hc]
    exact Finset.prod_pos fun i hi =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num)
        (by have := Finset.mem_range.1 hi; omega))
  have hglob_cond :
      |(∑ u : Fin (3 * b) → F2Vec n, Xglob u) / ((2 : ℝ) ^ (3 * (n * b))) -
        (∑ u ∈ LI_glob, Xglob u) / (LI_glob.card : ℝ)| ≤ 2 * (2 : ℝ) ^ ((3 * b : ℤ) - (n : ℤ)) := by
    have hc2 := abs_expect_sub_condExpect_le Xglob hXglob_abs hLI_glob_ne
    have hcard_tot : (Fintype.card (Fin (3 * b) → F2Vec n) : ℝ) = (2 : ℝ) ^ (3 * (n * b)) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_mul]
      congr 1; ring
    rw [hcard_tot] at hc2
    refine hc2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hc4 := prob_linearIndependent_ge n (3 * b)
    change 1 - (2 : ℝ) ^ ((3 * b : ℤ) - (n : ℤ)) ≤ (LI_glob.card : ℝ) / (2 : ℝ) ^ (n * (3 * b))
      at hc4
    have hcompl : (LI_globᶜ.card : ℝ) = (2 : ℝ) ^ (n * (3 * b)) - (LI_glob.card : ℝ) := by
      have h1 := Finset.card_add_card_compl LI_glob
      have h2 : Fintype.card (Fin (3 * b) → F2Vec n) = 2 ^ (n * (3 * b)) := by
        simp [← pow_mul]
      rw [h2] at h1
      have h3 : (LI_glob.card : ℝ) + (LI_globᶜ.card : ℝ) = (2 : ℝ) ^ (n * (3 * b)) := by
        exact_mod_cast h1
      linarith
    have hpow : (2 : ℝ) ^ (3 * (n * b)) = (2 : ℝ) ^ (n * (3 * b)) := by congr 1; ring
    rw [hpow, hcompl, sub_div, div_self (by positivity)]
    linarith
  have hlocal_to_cond (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
      let LI_L := Finset.univ.filter fun u : Fin (3 * b) → L.1 => LinearIndependent (ZMod 2) u
      |(∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
          gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
            (fun i => (z i : F2Vec n))) / ((2 : ℝ) ^ (3 * (ℓ * b))) -
        (∑ u ∈ LI_L, Xglob (fun k => (u k : F2Vec n))) / (LI_L.card : ℝ)| ≤
        2 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) := by
    set LI_L := Finset.univ.filter fun u : Fin (3 * b) → L.1 => LinearIndependent (ZMod 2) u
    have hLI_L_card : LI_L.card = ∏ i ∈ Finset.range (3 * b), (2 ^ ℓ - 2 ^ i) := by
      have hc := card_linearIndependent_tuple (F := ZMod 2) (V := L.1) (3 * b)
      rw [ZMod.card, L.2] at hc; exact hc
    have hLI_L_ne : LI_L.Nonempty := Finset.card_pos.1 (by
      rw [hLI_L_card]
      exact Finset.prod_pos fun i hi =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num)
          (by have := Finset.mem_range.1 hi; omega)))
    have hsum_eq :
        ∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
          gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
            (fun i => (z i : F2Vec n)) =
        ∑ u : Fin (3 * b) → L.1, Xglob (fun k => (u k : F2Vec n)) := by
      have hp : ∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
          gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
            (fun i => (z i : F2Vec n)) =
          ∑ p : (Fin b → L.1) × (Fin b → L.1) × (Fin b → L.1),
            gowersSum (fun i => (p.1 i : F2Vec n)) (fun i => (p.2.1 i : F2Vec n))
              (fun i => (p.2.2 i : F2Vec n)) := by
        symm
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type
          (fun q : (Fin b → L.1) × (Fin b → L.1) =>
            gowersSum (fun i => (x i : F2Vec n)) (fun i => (q.1 i : F2Vec n))
              (fun i => (q.2 i : F2Vec n)))
      rw [hp]
      exact (Equiv.sum_comp (pack3 (V := L.1)).symm (fun p =>
        gowersSum (fun i => (p.1 i : F2Vec n)) (fun i => (p.2.1 i : F2Vec n))
          (fun i => (p.2.2 i : F2Vec n)))).symm
    rw [hsum_eq]
    have hc2 := abs_expect_sub_condExpect_le (fun u : Fin (3 * b) →
      L.1 => Xglob (fun k => (u k : F2Vec n)))
      (fun u => hXglob_abs _) hLI_L_ne
    have hcard_tot : (Fintype.card (Fin (3 * b) → L.1) : ℝ) = (2 : ℝ) ^ (3 * (ℓ * b)) := by
      have hcardL : Fintype.card L.1 = 2 ^ ℓ := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, L.2]
      simp only [Fintype.card_fun, Fintype.card_fin, hcardL, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_mul]
      congr 1; ring
    rw [hcard_tot] at hc2
    refine hc2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hc4 := prob_linearIndependent_ge ℓ (3 * b)
    have hLI_eq : (LI_L.card : ℝ) =
        ((Finset.univ.filter fun u : Fin (3 * b) →
          F2Vec ℓ => LinearIndependent (ZMod 2) u).card : ℝ) := by
      have h1 := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec ℓ) (3 * b)
      rw [ZMod.card, Module.finrank_fin_fun] at h1
      rw [hLI_L_card, h1]
    have hcompl : (LI_Lᶜ.card : ℝ) = (2 : ℝ) ^ (ℓ * (3 * b)) - (LI_L.card : ℝ) := by
      have h1 := Finset.card_add_card_compl LI_L
      have h2 : Fintype.card (Fin (3 * b) → L.1) = 2 ^ (ℓ * (3 * b)) := by
        have hcardL : Fintype.card L.1 = 2 ^ ℓ := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, L.2]
        simp [hcardL, ← pow_mul]
      rw [h2] at h1
      have h3 : (LI_L.card : ℝ) + (LI_Lᶜ.card : ℝ) = (2 : ℝ) ^ (ℓ * (3 * b)) := by exact_mod_cast h1
      linarith
    have hprob_L : 1 - (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) ≤
        (LI_L.card : ℝ) / (2 : ℝ) ^ (ℓ * (3 * b)) := by
      convert hc4 using 2
      push_cast; rfl
    have hpow : (2 : ℝ) ^ (3 * (ℓ * b)) = (2 : ℝ) ^ (ℓ * (3 * b)) := by congr 1; ring
    rw [hpow, hcompl, sub_div, div_self (by positivity)]
    linarith [hprob_L]
  have hcond_eq :
      (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
        (∑ u ∈ Finset.univ.filter (fun u : Fin (3 * b) → L.1 => LinearIndependent (ZMod 2) u),
          Xglob (fun k => (u k : F2Vec n))) /
        ((Finset.univ.filter (fun u : Fin (3 * b) →
          L.1 => LinearIndependent (ZMod 2) u)).card : ℝ)) / NL =
      (∑ u ∈ LI_glob, Xglob u) / (LI_glob.card : ℝ) := by
    set C_L : ℝ := ((∏ i ∈ Finset.range (3 * b), (2 ^ ℓ - 2 ^ i) : ℕ) : ℝ)
    have hCL_pos : 0 < C_L := by
      dsimp only [C_L]
      exact_mod_cast Finset.prod_pos fun i hi =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num)
          (by have := Finset.mem_range.1 hi; omega))
    have hcardL_const (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
        ((Finset.univ.filter fun u : Fin (3 * b) →
          L.1 => LinearIndependent (ZMod 2) u).card : ℝ) = C_L := by
      dsimp only [C_L]
      have hc := card_linearIndependent_tuple (F := ZMod 2) (V := L.1) (3 * b)
      rw [ZMod.card, L.2] at hc; exact_mod_cast hc
    simp_rw [hcardL_const, ← Finset.sum_div, div_div]
    have hinner (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
        ∑ u ∈ Finset.univ.filter (fun u : Fin (3 * b) → L.1 => LinearIndependent (ZMod 2) u),
          Xglob (fun k => (u k : F2Vec n)) =
        ∑ u ∈ LI_glob, if Submodule.span (ZMod 2) (Set.range u) ≤ L.1 then Xglob u else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => fun k => (u k : F2Vec n))
        (fun u hu => Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 hu).2.map' L.1.subtype (Submodule.ker_subtype L.1)⟩,
           Submodule.span_le.2 fun _ ⟨k, hk⟩ => hk ▸ (u k).2⟩)
        (fun u₁ _ u₂ _ h => funext fun k => Subtype.ext (congrFun h k))
        (fun u hu => by
          have hle : Submodule.span (ZMod 2) (Set.range u) ≤ L.1 := (Finset.mem_filter.1 hu).2
          have hli : LinearIndependent (ZMod 2) u :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
          refine ⟨fun k => ⟨u k, hle (Submodule.subset_span ⟨k, rfl⟩)⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, LinearIndependent.of_comp L.1.subtype hli⟩,
            rfl⟩)
        (fun _ _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    set M : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - 3 * b)) (ℓ - 3 * b)) : ℝ)
    have hM_pos : 0 < M := by
      dsimp only [M]
      exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec (n - 3 * b))
        (by rw [Module.finrank_fin_fun]; omega)
    have hcount_u (u : Fin (3 * b) → F2Vec n) (hu : u ∈ LI_glob) :
        ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          (if Submodule.span (ZMod 2) (Set.range u) ≤ L.1 then Xglob u else 0) =
        M * Xglob u := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      dsimp only [M]
      have hli : LinearIndependent (ZMod 2) u := (Finset.mem_filter.1 hu).2
      let U : GrassmannVertex (ZMod 2) (F2Vec n) (3 * b) :=
        ⟨Submodule.span (ZMod 2) (Set.range u), by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
      exact_mod_cast card_superspaces_of_B_const (n := n) (b := 3 * b) (ℓ := ℓ) (by omega) hℓn U
    rw [Finset.sum_congr rfl hcount_u, ← Finset.mul_sum]
    have hdouble : (LI_glob.card : ℝ) * M = C_L * NL := by
      have h1 : ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          ((Finset.univ.filter fun u : Fin (3 * b) →
            L.1 => LinearIndependent (ZMod 2) u).card : ℝ) =
        ∑ u ∈ LI_glob,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Submodule.span (ZMod 2) (Set.range u) ≤ L.1).card : ℝ) := by
        have hpt (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
            ((Finset.univ.filter fun u : Fin (3 * b) →
              L.1 => LinearIndependent (ZMod 2) u).card : ℝ) =
            ∑ u ∈ LI_glob, if Submodule.span (ZMod 2) (Set.range u) ≤ L.1 then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hnat :
              (Finset.univ.filter fun u : Fin (3 * b) → L.1 => LinearIndependent (ZMod 2) u).card =
              (LI_glob.filter fun u => Submodule.span (ZMod 2) (Set.range u) ≤ L.1).card :=
            Finset.card_bij (fun u _ => fun k => (u k : F2Vec n))
              (fun u hu => Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  (Finset.mem_filter.1 hu).2.map' L.1.subtype (Submodule.ker_subtype L.1)⟩,
                 Submodule.span_le.2 fun _ ⟨k, hk⟩ => hk ▸ (u k).2⟩)
              (fun u₁ _ u₂ _ h => funext fun k => Subtype.ext (congrFun h k))
              (fun u hu => by
                have hle : Submodule.span (ZMod 2) (Set.range u) ≤ L.1 := (Finset.mem_filter.1 hu).2
                have hli : LinearIndependent (ZMod 2) u :=
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
                refine ⟨fun k => ⟨u k, hle (Submodule.subset_span ⟨k, rfl⟩)⟩,
                  Finset.mem_filter.2
                    ⟨Finset.mem_univ _, LinearIndependent.of_comp L.1.subtype hli⟩,
                  rfl⟩)
          exact_mod_cast hnat
        simp_rw [hpt]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
      simp_rw [hcardL_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have hrhs : ∑ u ∈ LI_glob,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Submodule.span (ZMod 2) (Set.range u) ≤ L.1).card : ℝ) = (LI_glob.card : ℝ) * M := by
        have hpt (u : Fin (3 * b) → F2Vec n) (hu : u ∈ LI_glob) :
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
              Submodule.span (ZMod 2) (Set.range u) ≤ L.1).card : ℝ) = M := by
          dsimp only [M]
          have hli : LinearIndependent (ZMod 2) u := (Finset.mem_filter.1 hu).2
          let U : GrassmannVertex (ZMod 2) (F2Vec n) (3 * b) :=
            ⟨Submodule.span (ZMod 2) (Set.range u), by rw [finrank_span_eq_card hli,
              Fintype.card_fin]⟩
          exact_mod_cast card_superspaces_of_B_const (n := n) (b := 3 * b) (ℓ := ℓ) (by omega) hℓn U
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      rw [hrhs] at h1
      linarith
    have hLI_pos : (0 : ℝ) < LI_glob.card := by exact_mod_cast Finset.card_pos.2 hLI_glob_ne
    rw [div_eq_div_iff (mul_ne_zero hCL_pos.ne' hNL_pos.ne') hLI_pos.ne']
    calc M * (∑ u ∈ LI_glob, Xglob u) * (LI_glob.card : ℝ)
        = (LI_glob.card : ℝ) * M * (∑ u ∈ LI_glob, Xglob u) := by ring
      _ = C_L * NL * (∑ u ∈ LI_glob, Xglob u) := by rw [hdouble]
      _ = (∑ u ∈ LI_glob, Xglob u) * (C_L * NL) := by ring
  have hglobal_gowers :
      (ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) ^ 4 - 4 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) ≤
        (∑ u : Fin (3 * b) → F2Vec n, Xglob u) / ((2 : ℝ) ^ (3 * (n * b))) := by
    have hdiff_local :
        |(∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
            (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
              gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
                (fun i => (z i : F2Vec n))) / ((2 : ℝ) ^ (3 * (ℓ * b)))) / NL -
          (∑ u ∈ LI_glob, Xglob u) / (LI_glob.card : ℝ)| ≤
        2 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) := by
      rw [← hcond_eq, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNL_pos,
        div_le_iff₀ hNL_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, 2 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) :=
              Finset.sum_le_sum fun L _ => hlocal_to_cond L
        _ = 2 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) * NL := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have h1 := (abs_le.1 hdiff_local).2
    have h2 := (abs_le.1 hglob_cond).1
    have h3 : (2 : ℝ) ^ ((3 * b : ℤ) - (n : ℤ)) ≤ (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hlocal_gowers]
  let dualEquiv : (Fin b → F2Vec n) ≃ (Fin b → (F2Vec n →ₗ[ZMod 2] ZMod 2)) :=
    Equiv.piCongrRight fun _ =>
      Equiv.ofBijective f2InnerProd
        ⟨fun u v huv => funext fun i => by
           simpa [f2InnerProd_apply, Pi.single_apply] using
             congrArg (fun φ => φ (Pi.single i 1)) huv,
         fun g => let ⟨w, hw, _⟩ := exists_unique_f2InnerProd g; ⟨w, hw.symm⟩⟩
  have : Finite (F2Vec n →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (F2Vec n →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hN_card : (Fintype.card (Fin b → F2Vec n) : ℝ) = (2 : ℝ) ^ (n * b) := by
    simp [← pow_mul]
  have hglobal_fourier :
      (∑ u : Fin (3 * b) → F2Vec n, Xglob u) / ((2 : ℝ) ^ (3 * (n * b))) =
        ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
            ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 4 := by
    have hsum_unpack :
        ∑ u : Fin (3 * b) → F2Vec n, Xglob u =
          ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n, gowersSum x y z := by
      have hp : ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
          gowersSum x y z =
          ∑ p : (Fin b → F2Vec n) × (Fin b → F2Vec n) × (Fin b → F2Vec n),
            gowersSum p.1 p.2.1 p.2.2 := by
        symm
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type
          (fun q : (Fin b → F2Vec n) × (Fin b → F2Vec n) => gowersSum x q.1 q.2)
      rw [hp]
      exact Equiv.sum_comp (pack3 (V := F2Vec n)).symm (fun p => gowersSum p.1 p.2.1 p.2.2)
    rw [hsum_unpack]
    have hsw :
        ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n, gowersSum x y z =
          ((1 : ℝ) / (2 : ℝ) ^ b) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
              ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
                fProd T x * fProd T y * fProd T z * fProd T (x + y + z) := by
      simp only [gowersSum, ltGowersSum, ← Finset.mul_sum]
      congr 1
      conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hsw, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    have hfour := fourth_moment_vecTuple (V := F2Vec n) (b := b) (fProd T)
    rw [hN_card, ← pow_mul, mul_comm (n * b) 3] at hfour
    rw [hfour]
    refine (Equiv.sum_comp dualEquiv (fun s => vecTupleFourierCoeff (fProd T) s ^ 4)).symm.trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1; rw [tupleFourierCoeff_eq, vecTupleFourierCoeff_eq, hN_card]; rfl
  have hnum_ge : ε ^ 4 / 25 ≤
      ((1 : ℝ) / (2 : ℝ) ^ b) *
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
          ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 4 := by
    rw [← hglobal_fourier]
    have h1 : (127 / 256 : ℝ) * ε ≤ ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) := by
      have : (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤ ε / 256 := by linarith
      linarith
    have h2 : ((127 / 256 : ℝ) * ε) ^ 4 ≤ (ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h3 : 4 * (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) ≤ ε ^ 4 / 64 := by linarith
    have h4 : (1 / 25 : ℝ) + 1 / 64 ≤ (127 / 256 : ℝ) ^ 4 := by norm_num
    have h5 : (ε ^ 4 / 25) + ε ^ 4 / 64 ≤ ((127 / 256 : ℝ) * ε) ^ 4 := by
      have hε4nn : 0 ≤ ε ^ 4 := by positivity
      calc (ε ^ 4 / 25) + ε ^ 4 / 64 = (1 / 25 + 1 / 64) * ε ^ 4 := by ring
        _ ≤ (127 / 256 : ℝ) ^ 4 * ε ^ 4 := mul_le_mul_of_nonneg_right h4 hε4nn
        _ = ((127 / 256 : ℝ) * ε) ^ 4 := by ring
    linarith [hglobal_gowers, h2, h3, h5]
  have hexists_large :
      ∃ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
        ∃ s : Fin b → F2Vec n, ε ^ 2 / 5 ≤ |tupleFourierCoeff (fProd T) s| := by
    by_contra hall
    push Not at hall
    have hparseval (T : Finset (Fin b)) :
        ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 2 ≤ 1 := by
      have hp := parseval_vecTuple (V := F2Vec n) (b := b) (fProd T)
      have heq : ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 2 =
          ∑ s : Fin b → (F2Vec n →ₗ[ZMod 2] ZMod 2), vecTupleFourierCoeff (fProd T) s ^ 2 := by
        refine (Finset.sum_congr rfl fun s _ => ?_).trans
          (Equiv.sum_comp dualEquiv (fun s => vecTupleFourierCoeff (fProd T) s ^ 2))
        congr 1; rw [tupleFourierCoeff_eq, vecTupleFourierCoeff_eq, hN_card]; rfl
      rw [heq, hp, hN_card, div_le_one (by positivity)]
      calc ∑ v : Fin b → F2Vec n, fProd T v ^ 2
          ≤ ∑ _v : Fin b → F2Vec n, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
              calc fProd T v ^ 2 = |fProd T v| ^ 2 := (sq_abs _).symm
                _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hfProd_abs T v) 2
                _ = 1 := one_pow 2
        _ = (2 : ℝ) ^ (n * b) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hN_card]
    have hlt_tot :
        ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
            ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 4 < ε ^ 4 / 25 := by
      have hT_lt (T : Finset (Fin b)) (hT : T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅) :
          ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 4 ≤ (ε ^ 2 / 5) ^ 2 := by
        calc ∑ s, tupleFourierCoeff (fProd T) s ^ 4
            = ∑ s, tupleFourierCoeff (fProd T) s ^ 2 * tupleFourierCoeff (fProd T) s ^ 2 :=
                Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ s, (ε ^ 2 / 5) ^ 2 * tupleFourierCoeff (fProd T) s ^ 2 :=
                Finset.sum_le_sum fun s _ => by
                  have hlt := hall T hT s
                  have hsq : tupleFourierCoeff (fProd T) s ^ 2 ≤ (ε ^ 2 / 5) ^ 2 := by
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
                  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = (ε ^ 2 / 5) ^ 2 * ∑ s, tupleFourierCoeff (fProd T) s ^ 2 := (Finset.mul_sum ..).symm
          _ ≤ (ε ^ 2 / 5) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hparseval T) (sq_nonneg _)
          _ = (ε ^ 2 / 5) ^ 2 := mul_one _
      have hcard_er :
          (((Finset.univ : Finset (Finset (Fin b))).erase ∅).card : ℝ) < (2 : ℝ) ^ b := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have hc : Fintype.card (Finset (Fin b)) = 2 ^ b := by simp [Fintype.card_finset]
        rw [hc, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        norm_num
      calc ((1 : ℝ) / (2 : ℝ) ^ b) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
              ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fProd T) s ^ 4
          ≤ ((1 : ℝ) / (2 : ℝ) ^ b) *
              ∑ _T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, (ε ^ 2 / 5) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hT_lt) (by positivity)
        _ = ((((Finset.univ : Finset (Finset (Fin b))).erase ∅).card : ℝ) / (2 : ℝ) ^ b) *
              (ε ^ 2 / 5) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < 1 * (ε ^ 2 / 5) ^ 2 :=
              mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 hcard_er) (by positivity)
        _ = ε ^ 4 / 25 := by ring
    linarith
  exact hexists_large

private theorem linearityTest_from_large_fourier {n b ℓ : ℕ}
    (hb : 1 ≤ b) (h4b : 4 * b ≤ ℓ) (hℓn : ℓ ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (h2negb_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ ε ^ 4 / 256)
    (hε4_le_ε3 : ε ^ 4 ≤ ε ^ 3) (hε4_le_ε2 : ε ^ 4 ≤ ε ^ 2)
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, L.1 →ₗ[ZMod 2] ZMod 2)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b))
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b))]
    [∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
      DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
          F L ⟨x, hxL⟩ = A B ⟨x, hxB⟩]
    (hℬstar : ∀ B ∈ ℬstar,
      ε / 2 ≤ ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
          F L ⟨x, hxL⟩ = A B ⟨x, hxB⟩).card : ℝ) /
        (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) : ℝ))
    {T : Finset (Fin b)} (hT_ne : T ≠ ∅) (s : Fin b → F2Vec n)
    (hs_large : ε ^ 2 / 5 ≤ |tupleFourierCoeff (ltFProd ℬstar A T) s|) :
    ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
      ε ^ 3 / 300 ≤
        setDensity {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
          L ∈ S ∧ g.domRestrict L.1 = F L} := by
  classical
  set NL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ)
  set NB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) b) : ℝ)
  set NBinL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) : ℝ)
  set NLinB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) : ℝ)
  have hNL_pos : 0 < NL := card_gv_pos hℓn
  have hNB_pos : 0 < NB := card_gv_pos (by omega)
  have hNBinL_pos : 0 < NBinL := card_gv_pos (by omega)
  have hNLinB_pos : 0 < NLinB := card_gv_pos (by omega)
  have hInc_L : ((subspaceIncidencePairs n b ℓ).card : ℝ) = NL * NBinL := by
    dsimp only [NL, NBinL]; exact_mod_cast card_subspaceIncidencePairs_eq_L (by omega)
  have hInc_B : ((subspaceIncidencePairs n b ℓ).card : ℝ) = NB * NLinB := by
    dsimp only [NB, NLinB]; exact_mod_cast card_subspaceIncidencePairs_eq_B (by omega) hℓn
  let agrees (B : GrassmannVertex (ZMod 2) (F2Vec n) b)
      (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : Prop :=
    B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
      F L ⟨x, hxL⟩ = A B ⟨x, hxB⟩
  let fCoord := ltFCoord ℬstar A
  let fProd := ltFProd ℬstar A
  let ℬ' := ℬstar.filter fun B =>
    (∀ i ∈ T, (f2InnerProd (s i)).domRestrict B.1 = A B) ∧
    (∀ i ∉ T, (f2InnerProd (s i)).domRestrict B.1 = 0)
  have hℬ'_dens : ε ^ 2 / 6 ≤ (ℬ'.card : ℝ) / NB := by
    let LI_b := Finset.univ.filter fun v : Fin b → F2Vec n => LinearIndependent (ZMod 2) v
    set K_b : ℝ := ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ)
    have hKb_pos : 0 < K_b := by
      dsimp only [K_b]
      exact_mod_cast Finset.prod_pos fun i hi =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi))
    have hNB_Kb : NB * K_b ≤ (2 : ℝ) ^ (n * b) := by
      have h1 := card_grassmannVertex (F := ZMod 2) (V := F2Vec n) (ℓ := b)
        (by rw [Module.finrank_fin_fun]; omega)
      rw [ZMod.card, Module.finrank_fin_fun, qBinom_eq_prod, Finset.prod_div_distrib] at h1
      push_cast at h1
      have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range b, ((2 : ℝ) ^ b - (2 : ℝ) ^ i) := by
        refine Finset.prod_pos fun i hi => ?_
        have : (2 : ℝ) ^ i < (2 : ℝ) ^ b :=
          pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
        linarith
      have hcast_num : ((∏ i ∈ Finset.range b, (2 ^ n - 2 ^ i) : ℕ) : ℝ) =
          ∏ i ∈ Finset.range b, ((2 : ℝ) ^ n - (2 : ℝ) ^ i) := by
        rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]; simp
      have hcast_den : K_b = ∏ i ∈ Finset.range b, ((2 : ℝ) ^ b - (2 : ℝ) ^ i) := by
        dsimp only [K_b]; rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (le_of_lt (Finset.mem_range.1 hi)))]
        simp
      rw [eq_div_iff hden_pos.ne', ← hcast_num, ← hcast_den] at h1
      have hli := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec n) b
      rw [ZMod.card, Module.finrank_fin_fun] at hli
      have hle : LI_b.card ≤ Fintype.card (Fin b → F2Vec n) := Finset.card_le_univ _
      have hcard_tot : Fintype.card (Fin b → F2Vec n) = 2 ^ (n * b) := by
        simp [← pow_mul]
      rw [hli, hcard_tot] at hle
      have hle_r : ((∏ i ∈ Finset.range b, (2 ^ n - 2 ^ i) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n * b) := by
        exact_mod_cast hle
      dsimp only [NB]
      linarith
    let fibB (B : GrassmannVertex (ZMod 2) (F2Vec n) b) : Finset (Fin b → F2Vec n) :=
      Finset.univ.filter fun v => LinearIndependent (ZMod 2) v ∧
        Submodule.span (ZMod 2) (Set.range v) = B.1
    have hcoeff_split :
        tupleFourierCoeff (fProd T) s =
          (∑ B ∈ ℬstar, ∑ v ∈ fibB B,
            fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) / ((2 : ℝ) ^ (n * b)) := by
      rw [tupleFourierCoeff_eq]
      congr 1
      have hzero_out : ∀ v : Fin b → F2Vec n,
          (¬ ∃ B ∈ ℬstar, v ∈ fibB B) →
            fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) = 0 := by
        intro v hno
        obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hT_ne
        have hfi : fCoord i₀ v = 0 := by
          dsimp only [fCoord, ltFCoord]
          split_ifs with hli hB
          · exfalso
            refine hno ⟨⟨Submodule.span (ZMod 2) (Set.range v),
                by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, hB, ?_⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, rfl⟩
          · rfl
          · rfl
        have hfT : fProd T v = 0 := Finset.prod_eq_zero hi₀ hfi
        rw [hfT, zero_mul]
      have hdisj : (ℬstar : Set (GrassmannVertex (ZMod 2) (F2Vec n) b)).PairwiseDisjoint fibB := by
        intro B₁ _ B₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne (Subtype.ext
          ((Finset.mem_filter.1 hv1).2.2.symm.trans (Finset.mem_filter.1 hv2).2.2))
      rw [← Finset.sum_biUnion hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero_out v ?_).symm
      rintro ⟨B, hB, hvB⟩
      exact hv (Finset.mem_biUnion.2 ⟨B, hB, hvB⟩)
    have hfib_bound (B : GrassmannVertex (ZMod 2) (F2Vec n) b) (hB : B ∈ ℬstar) :
        |∑ v ∈ fibB B, fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))| ≤
          (if B ∈ ℬ' then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b := by
      let φ (i : Fin b) : B.1 →ₗ[ZMod 2] ZMod 2 :=
        (if i ∈ T then A B else 0) + (f2InnerProd (s i)).domRestrict B.1
      have hli_span (u : Fin b → B.1) (hu : LinearIndependent (ZMod 2) u) :
          LinearIndependent (ZMod 2) (fun i => (u i).1) ∧
            Submodule.span (ZMod 2) (Set.range fun i => (u i).1) = B.1 :=
        have hli : LinearIndependent (ZMod 2) (fun i => (u i).1) :=
          hu.map' B.1.subtype (Submodule.ker_subtype B.1)
        ⟨hli, Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ (u i).2)
          (by rw [finrank_span_eq_card hli, Fintype.card_fin, B.2])⟩
      have hfib_eq :
          ∑ v ∈ fibB B, fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) =
            ∑ u ∈ Finset.univ.filter (fun u : Fin b → B.1 => LinearIndependent (ZMod 2) u),
              ∏ i : Fin b, f2Sign (φ i (u i)) := by
        refine (Finset.sum_bij (fun u _ => fun i => (u i).1)
          (fun u hu => Finset.mem_filter.2
            ⟨Finset.mem_univ _, hli_span u (Finset.mem_filter.1 hu).2⟩)
          (fun u₁ _ u₂ _ h => funext fun i => Subtype.ext (congrFun h i))
          (fun v hv => by
            refine ⟨fun i => ⟨v i, by
              rw [← (Finset.mem_filter.1 hv).2.2]
              exact Submodule.subset_span ⟨i, rfl⟩⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                LinearIndependent.of_comp B.1.subtype (Finset.mem_filter.1 hv).2.1⟩, rfl⟩)
          (fun u hu => by
            obtain ⟨hli, hspan⟩ := hli_span u (Finset.mem_filter.1 hu).2
            have hfProd_eq :
                fProd T (fun i => (u i).1) =
                  ∏ i : Fin b, f2Sign ((if i ∈ T then A B else 0) (u i)) := by
              have hpt : ∀ i : Fin b,
                  f2Sign ((if i ∈ T then A B else 0) (u i)) =
                    if i ∈ T then fCoord i (fun j => (u j).1) else 1 := fun i => by
                by_cases hi : i ∈ T
                · rw [ite_eq_left hi, ite_eq_left hi]
                  dsimp only [fCoord, ltFCoord]
                  rw [dite_eq_left hli]
                  let B' : GrassmannVertex (ZMod 2) (F2Vec n) b :=
                    ⟨Submodule.span (ZMod 2) (Set.range fun j => (u j).1),
                      by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
                  have hBeq : B' = B := Subtype.ext hspan
                  have hB'mem : B' ∈ ℬstar := hBeq.symm ▸ hB
                  rw [ite_eq_left hB'mem]
                  have hval : ∀ (X : GrassmannVertex (ZMod 2) (F2Vec n) b) (hX : X = B)
                      (hx : (u i).1 ∈ X.1), A B (u i) = A X ⟨(u i).1, hx⟩ := by
                    rintro _ rfl hx; rfl
                  exact congrArg f2Sign (hval B' hBeq _)
                · rw [ite_eq_right hi, ite_eq_right hi]; simp [f2Sign_zero]
              simp_rw [hpt, Finset.prod_ite_mem, Finset.univ_inter]
              rfl
            rw [hfProd_eq, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← f2Sign_add]; rfl)).symm
      rw [hfib_eq]
      by_cases hB' : B ∈ ℬ'
      · rw [ite_eq_left hB', one_mul]
        calc |∑ u ∈ Finset.univ.filter (fun u : Fin b → B.1 => LinearIndependent (ZMod 2) u),
                ∏ i : Fin b, f2Sign (φ i (u i))|
            ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin b → B.1 => LinearIndependent (ZMod 2) u),
                |∏ i : Fin b, f2Sign (φ i (u i))| := Finset.abs_sum_le_sum_abs _ _
          _ = ((Finset.univ.filter (fun u : Fin b → B.1 =>
                LinearIndependent (ZMod 2) u)).card : ℝ) := by
                have h1 : ∀ u : Fin b → B.1, |∏ i : Fin b, f2Sign (φ i (u i))| = 1 := fun u => by
                  rw [Finset.abs_prod]
                  exact Finset.prod_eq_one fun i _ => abs_f2Sign _
                simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = K_b := by
                dsimp only [K_b]
                have hc := card_linearIndependent_tuple (F := ZMod 2) (V := B.1) b
                rw [ZMod.card, B.2] at hc; exact_mod_cast hc
      · rw [ite_eq_right hB']
        have hnz : ∃ i : Fin b, φ i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hB'
          refine Finset.mem_filter.2 ⟨hB, fun i hi => ?_, fun i hi => ?_⟩
          · have h0 := hall i
            dsimp only [φ] at h0
            rw [ite_eq_left hi] at h0
            apply LinearMap.ext; intro x
            have hx : A B x + (f2InnerProd (s i)).domRestrict B.1 x = 0 :=
              congrArg (fun f : B.1 →ₗ[ZMod 2] ZMod 2 => f x) h0
            exact (CharTwo.add_eq_zero.1 hx).symm
          · have h0 := hall i
            dsimp only [φ] at h0
            rw [ite_eq_right hi, zero_add] at h0
            exact h0
        let eB : B.1 ≃ₗ[ZMod 2] F2Vec b :=
          LinearEquiv.ofFinrankEq B.1 (F2Vec b) (by rw [B.2, Module.finrank_fin_fun])
        let t (i : Fin b) : F2Vec b :=
          (exists_unique_f2InnerProd ((φ i).comp eB.symm.toLinearMap)).choose
        have ht_eq (i : Fin b) (x : B.1) : f2InnerProd (t i) (eB x) = φ i x := by
          have h := (exists_unique_f2InnerProd ((φ i).comp eB.symm.toLinearMap)).choose_spec.1
          simpa using congrArg (fun ψ => ψ (eB x)) h.symm
        have ht_nz : ∃ i : Fin b, t i ≠ 0 := by
          obtain ⟨i, hi⟩ := hnz
          refine ⟨i, fun h0 => hi (LinearMap.ext fun x => ?_)⟩
          rw [← ht_eq, h0]; simp [f2InnerProd_apply]
        have hsum_eB :
            ∑ u ∈ Finset.univ.filter (fun u : Fin b → B.1 => LinearIndependent (ZMod 2) u),
              ∏ i : Fin b, f2Sign (φ i (u i)) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin b → F2Vec b => LinearIndependent (ZMod 2) v),
              ∏ i : Fin b, f2Sign (f2InnerProd (t i) (v i)) :=
          Finset.sum_bij (fun u _ i => eB (u i))
            (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hu).2.map' eB.toLinearMap (LinearEquiv.ker eB)⟩)
            (fun _ _ _ _ h => funext fun i => eB.injective (congrFun h i))
            (fun v hv => ⟨fun i => eB.symm (v i),
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (Finset.mem_filter.1 hv).2.map' eB.symm.toLinearMap (LinearEquiv.ker eB.symm)⟩,
              funext fun i => eB.apply_symm_apply (v i)⟩)
            (fun u _ => Finset.prod_congr rfl fun i _ => congrArg f2Sign (ht_eq i (u i)).symm)
        have hc3 := abs_basis_char_expect_le hb t ht_nz
        have hc_card : ((Finset.univ.filter (fun v : Fin b → F2Vec b =>
            LinearIndependent (ZMod 2) v)).card : ℝ) = K_b := by
          dsimp only [K_b]
          have hc := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec b) b
          rw [ZMod.card, Module.finrank_fin_fun] at hc; exact_mod_cast hc
        rw [hsum_eB]
        dsimp only at hc3
        rw [hc_card, abs_div, abs_of_pos hKb_pos, div_le_iff₀ hKb_pos] at hc3
        exact hc3
    have hcoeff_bound :
        |tupleFourierCoeff (fProd T) s| ≤ (ℬ'.card : ℝ) / NB + (2 : ℝ) ^ (-(b : ℤ) + 2) := by
      rw [hcoeff_split, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (n * b))]
      have hsum_abs :
          |∑ B ∈ ℬstar, ∑ v ∈ fibB B,
              fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))| ≤
          ((ℬ'.card : ℝ) + NB * (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b := by
        calc _ ≤ ∑ B ∈ ℬstar, |∑ v ∈ fibB B,
                  fProd T v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ B ∈ ℬstar, (if B ∈ ℬ' then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b :=
                Finset.sum_le_sum fun B hB => hfib_bound B hB
          _ ≤ ∑ B ∈ ℬstar, ((if B ∈ ℬ' then (1 : ℝ) else 0) + (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b :=
                Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_right
                  (by
                    split_ifs
                    · linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(b : ℤ) + 2)]
                    · linarith) hKb_pos.le
          _ = ((∑ B ∈ ℬstar, if B ∈ ℬ' then (1 : ℝ) else 0) +
                (ℬstar.card : ℝ) * (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b := by
                rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((ℬ'.card : ℝ) + NB * (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b := by
                refine mul_le_mul_of_nonneg_right ?_ hKb_pos.le
                have h1 : ∑ B ∈ ℬstar, (if B ∈ ℬ' then (1 : ℝ) else 0) = (ℬ'.card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  congr 2; ext B; simp [ℬ']
                have h2 : (ℬstar.card : ℝ) ≤ NB := by
                  dsimp only [NB]; exact_mod_cast Finset.card_le_univ _
                rw [h1]
                linarith [mul_le_mul_of_nonneg_right h2
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b : ℤ) + 2))]
      calc |∑ B ∈ ℬstar, ∑ v ∈ fibB B, _| / (2 : ℝ) ^ (n * b)
          ≤ (((ℬ'.card : ℝ) + NB * (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b) / (2 : ℝ) ^ (n * b) :=
              div_le_div_of_nonneg_right hsum_abs (by positivity)
        _ ≤ (((ℬ'.card : ℝ) + NB * (2 : ℝ) ^ (-(b : ℤ) + 2)) * K_b) / (NB * K_b) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hNB_pos hKb_pos) hNB_Kb
        _ = (ℬ'.card : ℝ) / NB + (2 : ℝ) ^ (-(b : ℤ) + 2) := by
              rw [mul_div_mul_right _ _ hKb_pos.ne', add_div, mul_div_cancel_left₀ _ hNB_pos.ne']
    have h4 : (2 : ℝ) ^ (-(b : ℤ) + 2) = 4 * (2 : ℝ) ^ (-(b : ℤ)) := by
      rw [zpow_add₀ (by norm_num)]; norm_num; ring
    have h4le : (2 : ℝ) ^ (-(b : ℤ) + 2) ≤ ε ^ 2 / 64 := by rw [h4]; linarith
    dsimp only [fProd] at hcoeff_bound
    linarith [hs_large, hcoeff_bound, h4le, sq_nonneg ε]
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hT_ne
  refine ⟨f2InnerProd (s i₀), ?_⟩
  set g := f2InnerProd (s i₀)
  have hBL_agree :
      (ε ^ 3 / 12) * (NL * NBinL) ≤
        ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
              g x = F L ⟨x, hxL⟩).card : ℝ) := by
    have hswap :
        ∑ B ∈ ℬ', ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          agrees B L).card : ℝ) ≤
        ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
              g x = F L ⟨x, hxL⟩).card : ℝ) := by
      have h1 : ∑ B ∈ ℬ', ((Finset.univ.filter fun L => agrees B L).card : ℝ) =
          ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
            ((ℬ'.filter fun B => agrees B L).card : ℝ) := by
        have ha (B : GrassmannVertex (ZMod 2) (F2Vec n) b) :
            ((Finset.univ.filter fun L => agrees B L).card : ℝ) =
              ∑ L, if agrees B L then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
        have hb' (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
            ((ℬ'.filter fun B => agrees B L).card : ℝ) =
              ∑ B ∈ ℬ', if agrees B L then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
        simp_rw [ha, hb']
        exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_le_sum fun L _ => ?_
      exact_mod_cast Finset.card_le_card fun B hB => by
        obtain ⟨hB', hag⟩ := Finset.mem_filter.1 hB
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hag.1, hag.2.1, fun x hxB hxL => ?_⟩
        have hgB : g.domRestrict B.1 = A B := (Finset.mem_filter.1 hB').2.1 i₀ hi₀
        have h1 := congrArg (fun φ => φ ⟨x, hxB⟩) hgB
        exact h1.trans (hag.2.2 x hxB hxL).symm
    have hlower : (ε ^ 3 / 12) * (NB * NLinB) ≤
        ∑ B ∈ ℬ', ((Finset.univ.filter fun L => agrees B L).card : ℝ) := by
      calc (ε ^ 3 / 12) * (NB * NLinB)
          = (ε ^ 2 / 6 * NB) * (ε / 2 * NLinB) := by ring
        _ ≤ (ℬ'.card : ℝ) * (ε / 2 * NLinB) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rwa [le_div_iff₀ hNB_pos] at hℬ'_dens
        _ = ∑ _B ∈ ℬ', (ε / 2 * NLinB) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ B ∈ ℬ', ((Finset.univ.filter fun L => agrees B L).card : ℝ) := by
              refine Finset.sum_le_sum fun B hB => ?_
              have hstar : B ∈ ℬstar := (Finset.mem_filter.1 hB).1
              have hge := hℬstar B hstar
              rwa [le_div_iff₀ hNLinB_pos] at hge
    rw [← hInc_L, hInc_B]
    exact hlower.trans hswap
  have hBL_upper :
      ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
        ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
          B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
            g x = F L ⟨x, hxL⟩).card : ℝ) ≤
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        L ∈ S ∧ g.domRestrict L.1 = F L).card : ℝ) * NBinL +
      NL * ((2 : ℝ) ^ (-(b : ℤ)) * NBinL) := by
    have hpt (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
        ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
          B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
            g x = F L ⟨x, hxL⟩).card : ℝ) ≤
        (if L ∈ S ∧ g.domRestrict L.1 = F L then NBinL else 0) + (2 : ℝ) ^ (-(b : ℤ)) * NBinL := by
      by_cases hgood : L ∈ S ∧ g.domRestrict L.1 = F L
      · rw [ite_eq_left hgood]
        have hle : ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
              g x = F L ⟨x, hxL⟩).card : ℝ) ≤ NBinL := by
          dsimp only [NBinL]
          rw [← card_subspaces_in_L_const (by omega) L]
          have hsub : (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
              B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                g x = F L ⟨x, hxL⟩).card ≤
              (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
                B.1 ≤ L.1).card :=
            Finset.card_le_card fun B hB =>
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hB).2.1⟩
          exact_mod_cast hsub
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) * NBinL := by positivity
        linarith
      · rw [ite_eq_right hgood, zero_add]
        by_cases hLS : L ∈ S
        · have hne : g.domRestrict L.1 ≠ F L := fun h => hgood ⟨hLS, h⟩
          have hsub :
              (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
                B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                  g x = F L ⟨x, hxL⟩) ⊆
              (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
                B.1 ≤ L.1 ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                  g.domRestrict L.1 ⟨x, hxL⟩ = F L ⟨x, hxL⟩) := by
            intro B hB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
            exact ⟨hB.1, hB.2.2⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (card_subspaces_agree_two_le (by omega) L hne)
        · have hempty :
              (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
                B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
                  g x = F L ⟨x, hxL⟩) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro B _ h; exact hLS h.2.1
          rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    calc _ ≤ ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
              ((if L ∈ S ∧ g.domRestrict L.1 = F L then NBinL else 0) +
                (2 : ℝ) ^ (-(b : ℤ)) * NBinL) := Finset.sum_le_sum fun L _ => hpt L
      _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfinal := hBL_agree.trans hBL_upper
  have hdiv := div_le_div_of_nonneg_right hfinal (mul_pos hNL_pos hNBinL_pos).le
  rw [mul_div_cancel_right₀ _ (mul_pos hNL_pos hNBinL_pos).ne', add_div] at hdiv
  have hsimp1 :
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        L ∈ S ∧ g.domRestrict L.1 = F L).card : ℝ) * NBinL / (NL * NBinL) =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        L ∈ S ∧ g.domRestrict L.1 = F L).card : ℝ) / NL :=
    mul_div_mul_right _ _ hNBinL_pos.ne'
  have hsimp2 : NL * ((2 : ℝ) ^ (-(b : ℤ)) * NBinL) / (NL * NBinL) = (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [mul_left_comm, mul_div_cancel_right₀ _ (mul_pos hNL_pos hNBinL_pos).ne']
  rw [hsimp1, hsimp2] at hdiv
  have h2le : (2 : ℝ) ^ (-(b : ℤ)) ≤ ε ^ 3 / 256 := by linarith
  have hε3_nn : 0 ≤ ε ^ 3 := by positivity
  rw [setDensity_eq_density_filter, density_eq_card_div]
  linarith

/-- Partial-table version of **Theorem B.1**: if `1 ≤ b ≤ ℓ / 4`, `ℓ ≤ n`,
`ε ≥ 2 ^ (2 - b / 4)`, and tables `F` (supported on `S ⊆ G(𝔽₂ⁿ, ℓ)`) and `A` pass the
`ℓ`-space vs `b`-space linearity test with probability at least `2 ^ (-b) + ε`, then there
exists a global linear functional `g : 𝔽₂ⁿ →ₗ 𝔽₂` agreeing with `F` on at least an
`ε ^ 3 / 300` fraction of `ℓ`-spaces in `S`. -/
theorem subspaceLinearityTest_soundness_partial {n b ℓ : ℕ}
    (hb : 1 ≤ b) (h4b : 4 * b ≤ ℓ) (hℓn : ℓ ≤ n)
    {ε : ℝ} (hε : (2 : ℝ) ^ (2 - (b : ℝ) / 4) ≤ ε)
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, L.1 →ₗ[ZMod 2] ZMod 2)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    (hpass : (2 : ℝ) ^ (-(b : ℤ)) + ε ≤ subspaceLinearityTestProb S F A) :
    ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
      ε ^ 3 / 300 ≤
        setDensity {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
          L ∈ S ∧ g.domRestrict L.1 = F L} := by
  classical
  -- Basic parameter inequalities from `ε ≥ 2^(2 - b/4)` and `4 * b ≤ ℓ ≤ n`.
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε
  have htest_le_one : subspaceLinearityTestProb S F A ≤ 1 := by
    rw [subspaceLinearityTestProb_eq_card_div]
    have hpos : (0 : ℝ) < (subspaceIncidencePairs n b ℓ).card := by
      rw [card_subspaceIncidencePairs_eq_L (by omega), Nat.cast_mul]
      exact mul_pos (card_gv_pos hℓn) (card_gv_pos (by omega))
    rw [div_le_one hpos]; exact_mod_cast Finset.card_filter_le _ _
  have hε_le_one : ε ≤ 1 := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(b : ℤ))]
  have h2negb_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ ε ^ 4 / 256 := by
    have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hε 4
    have h4eq : ((2 : ℝ) ^ (2 - (b : ℝ) / 4)) ^ 4 = 256 * (2 : ℝ) ^ (-(b : ℤ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 - (b : ℝ) / 4) * (4 : ℕ) = (8 : ℝ) + ((-(b : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num,
        Real.rpow_intCast]
    linarith [hpow4, h4eq]
  have h2b_ℓ : (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h23b_ℓ : (2 : ℝ) ^ ((3 * b : ℤ) - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hε2_le_ε : ε ^ 2 ≤ ε := by nlinarith
  have hε3_le_ε2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
  have hε4_le_ε3 : ε ^ 4 ≤ ε ^ 3 := by nlinarith [pow_nonneg hε_pos.le 2]
  have hε4_le_ε2 : ε ^ 4 ≤ ε ^ 2 := hε4_le_ε3.trans hε3_le_ε2
  have hε4_le_ε : ε ^ 4 ≤ ε := hε4_le_ε2.trans hε2_le_ε
  -- Cardinalities of the Grassmann spaces and incidence fibers.
  set NL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ)
  set NB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) b) : ℝ)
  set NBinL : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) : ℝ)
  set NLinB : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) : ℝ)
  have hNL_pos : 0 < NL := card_gv_pos hℓn
  have hNB_pos : 0 < NB := card_gv_pos (by omega)
  have hNBinL_pos : 0 < NBinL := card_gv_pos (by omega)
  have hNLinB_pos : 0 < NLinB := card_gv_pos (by omega)
  have hInc_L : ((subspaceIncidencePairs n b ℓ).card : ℝ) = NL * NBinL := by
    dsimp only [NL, NBinL]; exact_mod_cast card_subspaceIncidencePairs_eq_L (by omega)
  have hInc_B : ((subspaceIncidencePairs n b ℓ).card : ℝ) = NB * NLinB := by
    dsimp only [NB, NLinB]; exact_mod_cast card_subspaceIncidencePairs_eq_B (by omega) hℓn
  -- Step 1: Restrict to heavy `b`-spaces `ℬ* = {B | Pr_{L ≥ B}[L ∈ S ∧ F[L]|_B = A[B]] ≥ ε / 2}`.
  let agrees (B : GrassmannVertex (ZMod 2) (F2Vec n) b)
      (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : Prop :=
    B.1 ≤ L.1 ∧ L ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
      F L ⟨x, hxL⟩ = A B ⟨x, hxB⟩
  let ℬstar : Finset (GrassmannVertex (ZMod 2) (F2Vec n) b) :=
    Finset.univ.filter fun B =>
      ε / 2 ≤ ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        agrees B L).card : ℝ) / NLinB
  -- Passing probability restricted to `B ∈ ℬstar` is at least `2 ^ (-b) + ε / 2`.
  have hpass_star :
      (2 : ℝ) ^ (-(b : ℤ)) + ε / 2 ≤
        (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B ∈ ℬstar ∧ agrees B L).card : ℝ)) / (NL * NBinL) := by
    have htot_eq :
        ((subspaceIncidencePairs n b ℓ |>.filter fun p =>
            p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
              F p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card : ℝ) =
        ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => agrees B L).card : ℝ)
            := by
      have hnat :
          (subspaceIncidencePairs n b ℓ |>.filter fun p =>
            p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
              F p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card =
          ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
            (Finset.univ.filter fun L : GrassmannVertex (ZMod 2)
              (F2Vec n) ℓ => agrees B L).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun B _ => ?_
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            simp only [mem_subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and,
              agrees] at hp ⊢
            obtain ⟨⟨hBL, hS, hag⟩, rfl⟩ := hp
            exact ⟨hBL, hS, hag⟩)
          (fun p₁ hp₁ p₂ hp₂ h =>
            Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) h)
          (fun L hL => ⟨(B, L), by
            simp only [mem_subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and,
              agrees] at hL ⊢
            exact ⟨⟨hL.1, hL.2.1, hL.2.2⟩, trivial⟩, rfl⟩)
      exact_mod_cast hnat
    have hstar_swap :
        ∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B ∈ ℬstar ∧ agrees B L).card : ℝ) =
        ∑ B ∈ ℬstar,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => agrees B L).card : ℝ)
            := by
      have h1 : ∀ L, ((Finset.univ.filter fun B => B ∈ ℬstar ∧ agrees B L).card : ℝ) =
          ∑ B ∈ ℬstar, if agrees B L then (1 : ℝ) else 0 := fun L => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext B; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_boole]
    rw [hstar_swap, ← hInc_L, hInc_B]
    have hpass' : ((2 : ℝ) ^ (-(b : ℤ)) + ε) * (NB * NLinB) ≤
        ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
          ((Finset.univ.filter fun L => agrees B L).card : ℝ) := by
      rw [subspaceLinearityTestProb_eq_card_div] at hpass
      rw [htot_eq, hInc_B, le_div_iff₀ (mul_pos hNB_pos hNLinB_pos)] at hpass
      exact hpass
    have hsplit_B :
        ∑ B : GrassmannVertex (ZMod 2) (F2Vec n) b,
          ((Finset.univ.filter fun L => agrees B L).card : ℝ) =
        (∑ B ∈ ℬstar, ((Finset.univ.filter fun L => agrees B L).card : ℝ)) +
        (∑ B ∈ ℬstarᶜ, ((Finset.univ.filter fun L => agrees B L).card : ℝ)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hcompl_le :
        ∑ B ∈ ℬstarᶜ, ((Finset.univ.filter fun L => agrees B L).card : ℝ) ≤
          (ε / 2) * (NB * NLinB) := by
      calc _ ≤ ∑ _B ∈ ℬstarᶜ, (ε / 2) * NLinB := by
                refine Finset.sum_le_sum fun B hB => ?_
                have hlt : ¬(ε / 2 ≤
                  ((Finset.univ.filter fun L => agrees B L).card : ℝ) / NLinB) := by
                  intro hge
                  exact (Finset.mem_compl.1 hB) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
                push Not at hlt
                exact (div_lt_iff₀ hNLinB_pos).1 hlt |>.le
        _ = (ℬstarᶜ.card : ℝ) * ((ε / 2) * NLinB) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ NB * ((ε / 2) * NLinB) :=
              mul_le_mul_of_nonneg_right
                (by dsimp only [NB]; exact_mod_cast Finset.card_le_univ _) (by positivity)
        _ = (ε / 2) * (NB * NLinB) := by ring
    rw [le_div_iff₀ (mul_pos hNB_pos hNLinB_pos)]
    linarith
  -- Step 2: Define the 0-masked function `f_i : (Fin b → F2Vec n) → ℝ` supported on `LI(v) ∧
  -- span(v) ∈ ℬstar`, and its products `f_T(v) = ∏_{i ∈ T} f_i(v)` for nonempty `T ⊆ Fin b`.
  let fCoord := ltFCoord ℬstar A
  let fProd := ltFProd ℬstar A
  have hfCoord_abs (i : Fin b) (v : Fin b → F2Vec n) : |fCoord i v| ≤ 1 := by
    dsimp only [fCoord, ltFCoord]
    split_ifs
    · rw [abs_f2Sign]
    · norm_num
    · norm_num
  have hfProd_abs (T : Finset (Fin b)) (v : Fin b → F2Vec n) : |fProd T v| ≤ 1 := by
    dsimp only [fProd, ltFProd]
    rw [Finset.abs_prod]
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have h1 := hfCoord_abs i v
      have h2 : 0 ≤ ∏ j ∈ s, |ltFCoord ℬstar A j v| := Finset.prod_nonneg fun _ _ => abs_nonneg _
      nlinarith [abs_nonneg (ltFCoord ℬstar A i v)]
  -- Local restriction `gProd L T w = fProd T (fun i => (w i : F2Vec n))` on `L : GrassmannVertex
  -- ... ℓ`.
  let gCoord (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (i : Fin b) (w : Fin b → L.1) : ℝ :=
    fCoord i (fun j => (w j : F2Vec n))
  let gProd (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (T : Finset (Fin b)) (w : Fin b → L.1) : ℝ :=
    fProd T (fun j => (w j : F2Vec n))
  -- Step 3: Local Fourier bound on each `L ∈ S`:
  -- `(1/2^b) ∑_{T ≠ ∅} ĝ_T(S_T) ≥ Pr_{B ≤ L}[B ∈ ℬstar ∧ agrees B L] - 2^(-b) - 2^(b - ℓ)`.
  let localCoeff (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (T : Finset (Fin b)) : ℝ :=
    vecTupleFourierCoeff (gProd L T) (fun i => if i ∈ T then F L else 0)
  have hlocal_bound (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
      ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
        B ∈ ℬstar ∧ agrees B L).card : ℝ) / NBinL - (2 : ℝ) ^ (-(b : ℤ)) -
        (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤
      if L ∈ S then ((1 : ℝ) / (2 : ℝ) ^ b) *
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T
      else 0 := by
    by_cases hLS : L ∈ S
    · rw [ite_eq_left hLS]
      -- Expand `𝔼_{w : Fin b → L}[∏ i, (1 + f2Sign (F L (w i)) * gCoord L i w) / 2]`!
      set N_w : ℝ := (Fintype.card (Fin b → L.1) : ℝ)
      have hNw_eq : N_w = (2 : ℝ) ^ (ℓ * b) := by
        have hcardL : Fintype.card L.1 = 2 ^ ℓ := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, L.2]
        simp [N_w, hcardL, ← pow_mul]
      have hNw_pos : 0 < N_w := by rw [hNw_eq]; positivity
      have hexp :
          (∑ w : Fin b → L.1, ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2)) / N_w =
            (2 : ℝ) ^ (-(b : ℤ)) +
              ((1 : ℝ) / (2 : ℝ) ^ b) *
                ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T := by
        have hpt (w : Fin b → L.1) :
            ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2) =
              ((1 : ℝ) / (2 : ℝ) ^ b) *
                (1 + ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
                  gProd L T w * ∏ i : Fin b, f2Sign ((if i ∈ T then F L else 0) (w i))) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            div_eq_mul_inv, mul_comm, one_div]
          congr 1
          rw [Finset.prod_one_add, Finset.powerset_univ,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin b))),
            Finset.prod_empty]
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.prod_mul_distrib, mul_comm]
          congr 1
          have hch : ∏ i : Fin b, f2Sign ((if i ∈ T then F L else 0) (w i)) =
              ∏ i ∈ T, f2Sign (F L (w i)) := by
            have h1 : ∀ i : Fin b, f2Sign ((if i ∈ T then F L else 0) (w i)) =
                if i ∈ T then f2Sign (F L (w i)) else 1 := fun i => by
              by_cases hi : i ∈ T <;> simp [hi, f2Sign_zero]
            simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
          exact hch.symm
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        rw [mul_add, add_div, mul_div_assoc, div_self hNw_pos.ne', mul_one, one_div,
          zpow_neg, zpow_natCast]
        congr 1
        rw [Finset.sum_comm, mul_div_assoc, Finset.sum_div]
        simp only [localCoeff, vecTupleFourierCoeff_eq, N_w]
      -- Now evaluate the LHS pointwise: for good `w` (`LI w ∧ span w ∈ ℬstar`), the product is `1`
      -- iff
      -- `(F L)|_{span w} = A[span w]` (and `0` otherwise); for non-good `w`, the product is `2 ^
      -- (-b)`.
      let goodW := Finset.univ.filter fun w : Fin b → L.1 =>
        ∃ (hli : LinearIndependent (ZMod 2) (fun j => (w j : F2Vec n))),
          let B : GrassmannVertex (ZMod 2) (F2Vec n) b :=
            ⟨Submodule.span (ZMod 2) (Set.range fun j => (w j : F2Vec n)),
              by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
          B ∈ ℬstar ∧ agrees B L
      have hLHS_ge : (goodW.card : ℝ) / N_w ≤
          (∑ w : Fin b →
            L.1, ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2)) / N_w := by
        refine div_le_div_of_nonneg_right ?_ hNw_pos.le
        have hnonneg (w : Fin b → L.1) :
            0 ≤ ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2) := by
          refine Finset.prod_nonneg fun i _ => ?_
          have h1 : |f2Sign (F L (w i)) * gCoord L i w| ≤ 1 := by
            rw [abs_mul, abs_f2Sign, one_mul]; exact hfCoord_abs i _
          linarith [(abs_le.1 h1).1]
        have hgood_one (w : Fin b → L.1) (hw : w ∈ goodW) :
            ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2) = 1 := by
          obtain ⟨hli, hBstar, hag⟩ := (Finset.mem_filter.1 hw).2
          refine Finset.prod_eq_one fun i _ => ?_
          have hgi : gCoord L i w = f2Sign (F L (w i)) := by
            simp only [gCoord, fCoord, ltFCoord, dite_eq_left hli, ite_eq_left hBstar]
            congr 1
            exact (hag.2.2 (w i).1 (Submodule.subset_span ⟨i, rfl⟩) (w i).2).symm
          rw [hgi, f2Sign_mul_self]; norm_num
        calc (goodW.card : ℝ) = ∑ _w ∈ goodW, (1 : ℝ) := by simp
          _ = ∑ w ∈ goodW, ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2) :=
                Finset.sum_congr rfl fun w hw => (hgood_one w hw).symm
          _ ≤ ∑ w : Fin b → L.1, ∏ i : Fin b, ((1 + f2Sign (F L (w i)) * gCoord L i w) / 2) :=
                Finset.sum_le_univ_sum_of_nonneg hnonneg
      -- Relate `goodW.card / N_w` to `(card {B ∈ ℬstar | agrees B L} / NBinL) * Pr_{w : Fin b →
      -- L}[LI w]`!
      have hgoodW_card :
          goodW.card = (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
            B ∈ ℬstar ∧ agrees B L).card * ∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) := by
        -- Fiberwise count over `B = span(w)`!
        let spanW (w : {w : Fin b → L.1 // w ∈ goodW}) :
            {B : GrassmannVertex (ZMod 2) (F2Vec n) b // B ∈ ℬstar ∧ agrees B L} :=
          have h := (Finset.mem_filter.1 w.2).2
          let hli := h.choose
          ⟨⟨Submodule.span (ZMod 2) (Set.range fun j => (w.1 j : F2Vec n)),
            by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, h.choose_spec⟩
        have hfib (B : {B : GrassmannVertex (ZMod 2) (F2Vec n) b // B ∈ ℬstar ∧ agrees B L}) :
            (Finset.univ.filter fun w : {w : Fin b → L.1 // w ∈ goodW} => spanW w = B).card =
              ∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) := by
          let e : {u : Fin b → B.1.1 // LinearIndependent (ZMod 2) u} ≃
              {w : {w : Fin b → L.1 // w ∈ goodW} // spanW w = B} :=
            { toFun := fun u =>
                have hli : LinearIndependent (ZMod 2) (fun i => (u.1 i).1) :=
                  u.2.map' B.1.1.subtype (Submodule.ker_subtype B.1.1)
                have hspan : Submodule.span (ZMod 2) (Set.range fun i => (u.1 i).1) = B.1.1 :=
                  Submodule.eq_of_le_of_finrank_eq
                    (Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ (u.1 i).2)
                    (by rw [finrank_span_eq_card hli, Fintype.card_fin, B.1.2])
                let w : Fin b → L.1 := fun i => ⟨(u.1 i).1, B.2.2.1 (u.1 i).2⟩
                have hw : w ∈ goodW := Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, by
                  have hBeq : (⟨Submodule.span (ZMod 2) (Set.range fun j => (w j : F2Vec n)),
                      by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩ :
                      GrassmannVertex (ZMod 2) (F2Vec n) b) = B.1 := Subtype.ext hspan
                  rw [hBeq]; exact B.2⟩
                ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext hspan)⟩
              invFun := fun w =>
                ⟨fun i => ⟨(w.1.1 i).1, by
                  have hsp : Submodule.span (ZMod 2) (Set.range fun j => (w.1.1 j : F2Vec n)) =
                    B.1.1 :=
                    congrArg (fun x => x.1.1) w.2
                  rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩⟩,
                 LinearIndependent.of_comp B.1.1.subtype (Finset.mem_filter.1 w.1.2).2.choose⟩
              left_inv := fun _ => by ext i; rfl
              right_inv := fun _ => by ext i; rfl }
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_subtype]
          have hc := card_linearIndependent_tuple (F := ZMod 2) (V := B.1.1) b
          rw [ZMod.card, B.1.2] at hc
          exact hc
        rw [← Fintype.card_coe, ← Finset.card_univ,
          Finset.card_eq_sum_card_fiberwise (f := spanW) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
        simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
      -- And `NBinL * ∏_{i < b} (2^b - 2^i) = |LI(Fin b → L)| ≥ (1 - 2^(b - ℓ)) * N_w` (Fact C.4)!
      have hLI_L : (1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) * N_w ≤
          NBinL * ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ) := by
        have hc4 := prob_linearIndependent_ge ℓ b
        have hLI := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec ℓ) b
        rw [ZMod.card, Module.finrank_fin_fun] at hLI
        have hG := card_grassmannVertex (F := ZMod 2) (V := F2Vec ℓ) (ℓ := b)
          (by rw [Module.finrank_fin_fun]; omega)
        rw [ZMod.card, Module.finrank_fin_fun, qBinom_eq_prod,
          Finset.prod_div_distrib] at hG
        have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range b, ((2 : ℝ) ^ b - (2 : ℝ) ^ i) := by
          refine Finset.prod_pos fun i hi => ?_
          have : (2 : ℝ) ^ i < (2 : ℝ) ^ b :=
            pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
          linarith
        have hcast_num : ((∏ i ∈ Finset.range b, (2 ^ ℓ - 2 ^ i) : ℕ) : ℝ) =
            ∏ i ∈ Finset.range b, ((2 : ℝ) ^ ℓ - (2 : ℝ) ^ i) := by
          rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
          simp
        have hcast_den : ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ) =
            ∏ i ∈ Finset.range b, ((2 : ℝ) ^ b - (2 : ℝ) ^ i) := by
          rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
          rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (le_of_lt (Finset.mem_range.1 hi)))]
          simp
        push_cast at hG
        rw [eq_div_iff hden_pos.ne', ← hcast_num, ← hcast_den] at hG
        rw [hLI, le_div_iff₀ (by positivity)] at hc4
        rw [hNw_eq]
        change (1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) * (2 : ℝ) ^ (ℓ * b) ≤ _
        rw [show NBinL * ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ) =
          ((∏ i ∈ Finset.range b, (2 ^ ℓ - 2 ^ i) : ℕ) : ℝ) from hG]
        exact hc4
      -- Therefore `goodW.card / N_w ≥ (card / NBinL) * (1 - 2^(b - ℓ)) ≥ card / NBinL - 2^(b - ℓ)`!
      set pL : ℝ := ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
        B ∈ ℬstar ∧ agrees B L).card : ℝ) / NBinL
      have hpL_le_one : pL ≤ 1 := by
        rw [div_le_one hNBinL_pos]
        dsimp only [NBinL]
        rw [← card_subspaces_in_L_const (by omega) L]
        have hcard_le :
            (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
              B ∈ ℬstar ∧ agrees B L).card ≤
            (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
              B.1 ≤ L.1).card :=
          Finset.card_le_card fun B hB =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hB).2.2.1⟩
        exact_mod_cast hcard_le
      have hpL_nn : 0 ≤ pL := by positivity
      have hgood_div : pL - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤ (goodW.card : ℝ) / N_w := by
        have h1 : (goodW.card : ℝ) =
          pL * (NBinL * ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ)) := by
          rw [hgoodW_card, Nat.cast_mul]; dsimp only [pL]
          rw [← mul_assoc, div_mul_cancel₀ _ hNBinL_pos.ne']
        rw [h1, le_div_iff₀ hNw_pos]
        have h2 : pL * ((1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) * N_w) ≤
            pL * (NBinL * ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hLI_L hpL_nn
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) := by positivity
        have h4 : pL * (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤ (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) :=
          mul_le_of_le_one_left hpow_nn hpL_le_one
        have h5 : pL - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤
            pL * (1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) := by linarith
        calc (pL - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) * N_w
            ≤ (pL * (1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)))) * N_w :=
              mul_le_mul_of_nonneg_right h5 hNw_pos.le
          _ = pL * ((1 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) * N_w) := mul_assoc _ _ _
          _ ≤ pL * (NBinL * ((∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) : ℕ) : ℝ)) := h2
      linarith [hexp, hLHS_ge, hgood_div]
    · rw [ite_eq_right hLS]
      have hempty : (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
          B ∈ ℬstar ∧ agrees B L) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B _ ⟨_, hag⟩
        exact hLS hag.2.1
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) := by positivity
      linarith
  -- Step 4: Average over `L` and apply 4th-power Jensen to get the local Gowers-sum lower bound!
  have havg_local :
      ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) ≤
        (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          if L ∈ S then ((1 : ℝ) / (2 : ℝ) ^ b) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T
          else 0) / NL := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun L _ => hlocal_bound L
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hNL_pos.le
    rw [sub_div, sub_div, div_div, mul_comm NBinL NL, mul_div_cancel_left₀ _ hNL_pos.ne',
      mul_div_cancel_left₀ _ hNL_pos.ne'] at hdiv
    linarith [hpass_star, hdiv]
  have havg_nn : 0 ≤ ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ)) := by linarith
  -- Jensen for `x ↦ x ^ 4` on `L` and on `T ⊆ Fin b` (padding `T = ∅` with `0`):
  -- `(𝔼_L[X_L]) ^ 4 ≤ 𝔼_L[X_L ^ 4]` and `(2^-b ∑_{T ≠ ∅} c_T)^4 ≤ 2^-b ∑_{T ≠ ∅} c_T^4`!
  have hjensen_pow4 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) :
      ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ 4 ≤ (∑ i ∈ s, a i ^ 4) / (s.card : ℝ) := by
    have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
    -- Apply Cauchy-Schwarz twice: `(∑ a_i)^2 ≤ |s| ∑ a_i^2` and `(∑ a_i^2)^2 ≤ |s| ∑ a_i^4`!
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => a i ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs1 hcs2
    have h4 : (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
      calc (∑ i ∈ s, a i) ^ 4 = ((∑ i ∈ s, a i) ^ 2) ^ 2 := by ring
        _ ≤ ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, a i ^ 2) ^ 2 := by ring
        _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (a i ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
              have hsq : ∑ i ∈ s, (a i ^ 2) ^ 2 = ∑ i ∈ s, a i ^ 4 :=
                Finset.sum_congr rfl fun _ _ => by ring
              rw [hsq]; ring
    rw [div_pow, div_le_div_iff₀ (pow_pos hcard_pos 4) hcard_pos]
    calc (∑ i ∈ s, a i) ^ 4 * (s.card : ℝ)
        ≤ ((s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4) * (s.card : ℝ) :=
            mul_le_mul_of_nonneg_right h4 hcard_pos.le
      _ = (∑ i ∈ s, a i ^ 4) * (s.card : ℝ) ^ 4 := by ring
  -- Define the normalized Gowers-4 sum `gowersSum (x y z : Fin b → F2Vec n) : ℝ`.
  let gowersSum := ltGowersSum ℬstar A
  have hgowersSum_abs (x y z : Fin b → F2Vec n) : |gowersSum x y z| ≤ 1 := by
    dsimp only [gowersSum, ltGowersSum]
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : |∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
        fProd T x * fProd T y * fProd T z * fProd T (x + y + z)| ≤ (2 : ℝ) ^ b := by
      calc _ ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
                |fProd T x * fProd T y * fProd T z * fProd T (x + y + z)| :=
                  Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, (1 : ℝ) := by
              refine Finset.sum_le_sum fun T _ => ?_
              simp only [abs_mul]
              have h1 := hfProd_abs T x; have h2 := hfProd_abs T y
              have h3 := hfProd_abs T z; have h4 := hfProd_abs T (x + y + z)
              have ha1 := abs_nonneg (fProd T x); have ha2 := abs_nonneg (fProd T y)
              have ha3 := abs_nonneg (fProd T z); have ha4 := abs_nonneg (fProd T (x + y + z))
              have h12 : |fProd T x| * |fProd T y| ≤ 1 :=
                (mul_le_of_le_one_left ha2 h1).trans h2
              have h123 : |fProd T x| * |fProd T y| * |fProd T z| ≤ 1 :=
                (mul_le_of_le_one_left ha3 h12).trans h3
              exact (mul_le_of_le_one_left ha4 h123).trans h4
        _ ≤ (Fintype.card (Finset (Fin b)) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_univ _
        _ = (2 : ℝ) ^ b := by simp [Fintype.card_finset]
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h1
  -- Local 4th-power bound: `(ε/2 - 2^(b-ℓ))^4 ≤ 𝔼_L[𝔼_{x,y,z ∈ L}[gowersSum x y z]]`!
  have hlocal_gowers :
      (ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) ^ 4 ≤
        (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
            gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
              (fun i => (z i : F2Vec n))) / ((2 : ℝ) ^ (3 * (ℓ * b)))) / NL := by
    have hLne : (Finset.univ : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)).Nonempty :=
      Finset.card_pos.1
        (by dsimp only [NL] at hNL_pos; rw [Finset.card_univ]; exact_mod_cast hNL_pos)
    have hJ1 := hjensen_pow4 (Finset.univ : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)) hLne
      (fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        if L ∈ S then ((1 : ℝ) / (2 : ℝ) ^ b) *
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T else 0)
    rw [Finset.card_univ] at hJ1
    have h1 : (ε / 2 - (2 : ℝ) ^ ((b : ℤ) - (ℓ : ℤ))) ^ 4 ≤
        (∑ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ,
          (if L ∈ S then ((1 : ℝ) / (2 : ℝ) ^ b) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
              localCoeff L T else 0) ^ 4) / NL :=
      (pow_le_pow_left₀ havg_nn havg_local 4).trans hJ1
    refine h1.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ => ?_) hNL_pos.le)
    -- For each `L`, `((if L ∈ S then ... else 0) ^ 4) ≤ 2^(-b) ∑_{T ≠ ∅} localCoeff L T ^ 4 ≤
    -- 𝔼_{x,y,z ∈ L}[gowersSum]`!
    have hinner :
        (if L ∈ S then ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T else 0) ^ 4 ≤
        ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T ^ 4 := by
      by_cases hLS : L ∈ S
      · rw [ite_eq_left hLS]
        have hJ2 := hjensen_pow4 (Finset.univ : Finset (Finset (Fin b)))
          ⟨∅, Finset.mem_univ _⟩ (fun T => if T = ∅ then 0 else localCoeff L T)
        have hcardT : ((Finset.univ : Finset (Finset (Fin b))).card : ℝ) = (2 : ℝ) ^ b := by
          simp [Fintype.card_finset]
        rw [hcardT] at hJ2
        have hsum1 : ∑ T : Finset (Fin b), (if T = ∅ then 0 else localCoeff L T) =
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), ite_eq_left rfl, zero_add]
          exact Finset.sum_congr rfl fun T hT => ite_eq_right (Finset.mem_erase.1 hT).1
        have hsum4 : ∑ T : Finset (Fin b), (if T = ∅ then 0 else localCoeff L T) ^ 4 =
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T ^ 4 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), ite_eq_left rfl,
            zero_pow (by norm_num),
            zero_add]
          exact Finset.sum_congr rfl fun T hT => by rw [ite_eq_right (Finset.mem_erase.1 hT).1]
        rw [hsum1, hsum4] at hJ2
        simpa only [one_div, inv_mul_eq_div] using hJ2
      · rw [ite_eq_right hLS, zero_pow (by norm_num)]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    refine hinner.trans ?_
    -- Now use `localCoeff L T ^ 4 ≤ ∑ s, vecTupleFourierCoeff (gProd L T) s ^ 4 = 𝔼_{x,y,z ∈
    -- L}[gProd L T x * ...]`!
    have hNw_eq : (Fintype.card (Fin b → L.1) : ℝ) ^ 3 = (2 : ℝ) ^ (3 * (ℓ * b)) := by
      have hcardL : Fintype.card L.1 = 2 ^ ℓ := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, L.2]
      simp [hcardL, ← pow_mul, mul_comm]
    have : Finite (L.1 →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have _ : Fintype (L.1 →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    have hfour (T : Finset (Fin b)) :
        localCoeff L T ^ 4 ≤
          (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
            gProd L T x * gProd L T y * gProd L T z * gProd L T (x + y + z)) /
            ((2 : ℝ) ^ (3 * (ℓ * b))) := by
      rw [← hNw_eq, fourth_moment_vecTuple]
      exact Finset.single_le_sum (f := fun s => vecTupleFourierCoeff (gProd L T) s ^ 4)
        (fun _ _ => by positivity) (Finset.mem_univ _)
    calc ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅, localCoeff L T ^ 4
        ≤ ((1 : ℝ) / (2 : ℝ) ^ b) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
              (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
                gProd L T x * gProd L T y * gProd L T z * gProd L T (x + y + z)) /
                ((2 : ℝ) ^ (3 * (ℓ * b))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hfour T) (by positivity)
      _ = (∑ x : Fin b → L.1, ∑ y : Fin b → L.1, ∑ z : Fin b → L.1,
            gowersSum (fun i => (x i : F2Vec n)) (fun i => (y i : F2Vec n))
              (fun i => (z i : F2Vec n))) / ((2 : ℝ) ^ (3 * (ℓ * b))) := by
            rw [← Finset.sum_div, ← mul_div_assoc]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => by
              simp only [gowersSum, ltGowersSum, Finset.mul_sum]; rfl
  obtain ⟨T, hT_mem, s, hs_large⟩ := linearityTest_exists_large_fourier hb h4b hℓn hε_pos
    h2negb_le h2b_ℓ h23b_ℓ hε4_le_ε A ℬstar hfProd_abs hgowersSum_abs hlocal_gowers
  exact linearityTest_from_large_fourier hb h4b hℓn hε_pos h2negb_le hε4_le_ε3 hε4_le_ε2
    S F A ℬstar (fun B hB => (Finset.mem_filter.1 hB).2) (Finset.mem_erase.1 hT_mem).1 s hs_large

/-- **Theorem B.1** (total-table statement as in Appendix B): if `1 ≤ b ≤ ℓ / 4`, `ℓ ≤ n`,
`ε ≥ 2 ^ (2 - b / 4)`, and tables `F` on `G(𝔽₂ⁿ, ℓ)` and `A` on `G(𝔽₂ⁿ, b)` pass the `ℓ`-space vs
`b`-space linearity test with probability at least `2 ^ (-b) + ε`, then there exists a global linear
functional `g : 𝔽₂ⁿ →ₗ 𝔽₂` agreeing with `F` on at least an `ε ^ 3 / 300` fraction of `ℓ`-spaces. -/
theorem subspaceLinearityTest_soundness {n b ℓ : ℕ}
    (hb : 1 ≤ b) (h4b : 4 * b ≤ ℓ) (hℓn : ℓ ≤ n)
    {ε : ℝ} (hε : (2 : ℝ) ^ (2 - (b : ℝ) / 4) ≤ ε)
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, L.1 →ₗ[ZMod 2] ZMod 2)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    (hpass : (2 : ℝ) ^ (-(b : ℤ)) + ε ≤ subspaceLinearityTestProb Finset.univ F A) :
    ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
      ε ^ 3 / 300 ≤
        setDensity {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
          g.domRestrict L.1 = F L} := by
  classical
  obtain ⟨g, hg⟩ := subspaceLinearityTest_soundness_partial hb h4b hℓn hε Finset.univ F A hpass
  refine ⟨g, ?_⟩
  simpa using hg


end Papers.toc_v021a010
