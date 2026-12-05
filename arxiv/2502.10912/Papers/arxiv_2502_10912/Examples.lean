/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.GeneratingFunctions
public import Papers.arxiv_2502_10912.ExoticMonoid

/-!
# Worked Example `\label{ex:S2orbits}` and Multi-Hat Non-Vacuity Witness

Section 5.3 Example `\label{ex:S2orbits}` (`Figure 1` of Colarusso--Evens, `arXiv:2502.10912`) and
a joint intended-domain multi-hat witness over $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2502_10912.s2Vertex`, `s2StandardizedEquiv`, `s2OrbitEquiv`,
  `s2_leftExtraRoot_iff_false`: explicit enumeration of all $9$ standardized $2$-Shareshian pairs
  $a_1, \dots, a_9$ for $n = 3$, $i = 1$ (zero-based for $i = 2$), canonical bijection with
  $S_2 \backslash \mathrm{Fl}_3(\mathbb{C}^3)$, and verification that $\mathfrak{S}_2 = \emptyset$.
* `Papers.arxiv_2502_10912.s2_geometric_complexStable_edges`,
  `Papers.arxiv_2502_10912.s2_geometric_noncompactImaginary_edges`,
  `Papers.arxiv_2502_10912.s2_exotic_left_edges`: complete verification on genuine $S_2$-orbits
  over $\mathbb{C}$ of the $6$ right complex stable edges (`solid blue`), $4$ right noncompact
  imaginary edges (`solid red`), and $2$ exotic left edges (`dashed red`, including geometric
  `stabExoticLeftMonoidOp ℂ 0` and `.noncompactImaginary` left root type for $\alpha_1$) of
  Figure 1.
* `Papers.arxiv_2502_10912.s2_green_bruhat_only_edges`: proof that $(a_4, a_6)$ and $(a_4, a_8)$
  (`green` edges in Figure 1) are strictly increasing in the product Bruhat order yet cannot be
  obtained from $a_4$ by any right monoid action or left exotic action (geometric or
  combinatorial).
* `Papers.arxiv_2502_10912.multiHatDecoratedPerm`, `multiHatFlag_isIStandardForm`,
  `multiHat_leftMonoid_nontrivial`: concrete multi-hat complete flag over $\mathbb{C}^4$ with
  $i = 2$, $|\Delta| = 3$ ($\Delta = \{0, 1, 2\}$, two hat vectors $\hat{e}_1$ and $\hat{e}_0$),
  and non-trivial geometric left extra-root monoid action at $k = 0 \in \mathfrak{S}_3$.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 5.3):

* `\label{ex:S2orbits}` (Figure 1): `s2Vertex`, `s2StandardizedEquiv`, `s2OrbitEquiv`,
  `s2_leftExtraRoot_iff_false`, `s2_geometric_complexStable_edges`,
  `s2_geometric_noncompactImaginary_edges`, `s2_exotic_left_edges`, `s2_green_bruhat_only_edges`.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag

/-! ### Section 5.3 Example `\label{ex:S2orbits}`: $n = 3$, $i = 1$ (zero-based for $i = 2$) -/

section ExampleS2Orbits

/-- The two simple reflections $s = s_0 = (0\,1)$ and $t = s_1 = (1\,2)$ of $\mathfrak{S}_3$
(`s = s_1` and `t = s_2` in the one-based notation of `\label{ex:S2orbits}`). -/
@[expose] def s2SwapS : Equiv.Perm (Fin 3) := simpleSwap (0 : Fin 2)

/-- The second simple reflection $t = s_1 = (1\,2)$ of $\mathfrak{S}_3$. -/
@[expose] def s2SwapT : Equiv.Perm (Fin 3) := simpleSwap (1 : Fin 2)

/-- For $n = 3$ and $i = 1$ (one-based $i = 2$), the left extra-root set $\mathfrak{S}_2$ is
empty. -/
theorem s2_leftExtraRoot_iff_false (k : Fin 2) :
    IsLeftExtraRoot (1 : Fin 3) k ↔ False := by
  fin_cases k <;> simp [isLeftExtraRoot_def]

/-- The $9$ standardized $2$-Shareshian pairs $a_1, \dots, a_9$ of Example `\label{ex:S2orbits}`
(indexed $0, \dots, 8$ in `Fin 9`):
$a_1 = (1, s)$, $a_2 = (s, 1)$, $a_3 = (t, st)$, $a_4 = (s, s)$, $a_5 = (st, t)$,
$a_6 = (ts, sts)$, $a_7 = (st, st)$, $a_8 = (sts, ts)$, $a_9 = (sts, sts)$. -/
@[expose] def s2Vertex : Fin 9 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
  | 0 => (1, s2SwapS)
  | 1 => (s2SwapS, 1)
  | 2 => (s2SwapT, s2SwapS * s2SwapT)
  | 3 => (s2SwapS, s2SwapS)
  | 4 => (s2SwapS * s2SwapT, s2SwapT)
  | 5 => (s2SwapT * s2SwapS, s2SwapS * s2SwapT * s2SwapS)
  | 6 => (s2SwapS * s2SwapT, s2SwapS * s2SwapT)
  | 7 => (s2SwapS * s2SwapT * s2SwapS, s2SwapT * s2SwapS)
  | 8 => (s2SwapS * s2SwapT * s2SwapS, s2SwapS * s2SwapT * s2SwapS)

/-- `s2Vertex` is injective on `Fin 9`. -/
theorem s2Vertex_injective : Function.Injective s2Vertex := by decide

private lemma isStandardizedShareshianPair_of_delta {n : ℕ} (i : Fin n)
    (w y : Equiv.Perm (Fin n)) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i)
    (hy : y = (iCycle i)⁻¹ * deltaCycle i Δ hΔ hmax * w)
    (hanti : ∀ a ∈ Δ, ∀ b ∈ Δ, a < b → w⁻¹ b < w⁻¹ a) :
    IsStandardizedShareshianPair i w y :=
  (isStandardizedShareshianPair_iff i w y).2
    ⟨Δ, hΔ, hmax, hy, fun a ha b hb hab ↦ hanti a ha b hb hab⟩

private lemma deltaCycle_pair_zero_one :
    deltaCycle (1 : Fin 3) ({0, 1} : Finset (Fin 3)) (by decide) (by decide) = s2SwapS := by
  have h0_min : (({0, 1} : Finset (Fin 3)).min' (by decide)) = 0 := by decide
  have h0 : deltaCycle (1 : Fin 3) ({0, 1} : Finset (Fin 3)) (by decide) (by decide) 0 = 1 :=
    (congrArg (deltaCycle (1 : Fin 3) ({0, 1} : Finset (Fin 3)) (by decide) (by decide))
      h0_min.symm).trans deltaCycle_apply_min
  have h2 : deltaCycle (1 : Fin 3) ({0, 1} : Finset (Fin 3)) (by decide) (by decide) 2 = 2 :=
    deltaCycle_apply_of_notMem (by decide)
  have h1 : deltaCycle (1 : Fin 3) ({0, 1} : Finset (Fin 3)) (by decide) (by decide) 1 = 0 := by
    rw [deltaCycle_apply_next (by decide) (by decide)]
    decide
  refine Equiv.ext fun x ↦ ?_
  fin_cases x
  · change deltaCycle 1 {0, 1} _ _ 0 = s2SwapS 0; exact h0.trans (by decide)
  · change deltaCycle 1 {0, 1} _ _ 1 = s2SwapS 1; exact h1.trans (by decide)
  · change deltaCycle 1 {0, 1} _ _ 2 = s2SwapS 2; exact h2.trans (by decide)

private lemma iCycle_one_eq_s2SwapS : iCycle (1 : Fin 3) = s2SwapS := by
  refine Equiv.ext fun x ↦ ?_
  fin_cases x
  · change iCycle 1 0 = s2SwapS 0; exact (iCycle_apply_zero (1 : Fin 3)).trans (by decide)
  · change iCycle 1 1 = s2SwapS 1
    exact (iCycle_apply_of_pos_le (i := (1 : Fin 3)) (j := (1 : Fin 3))
      (by decide) (by decide)).trans (by decide)
  · change iCycle 1 2 = s2SwapS 2
    exact (iCycle_apply_of_gt (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)).trans (by decide)

/-- Every `s2Vertex m` ($m \in \mathrm{Fin}\,9$) is a standardized $2$-Shareshian pair. -/
theorem isStandardizedShareshianPair_s2Vertex (m : Fin 9) :
    IsStandardizedShareshianPair (1 : Fin 3) (s2Vertex m).1 (s2Vertex m).2 := by
  have hi : (iCycle (1 : Fin 3))⁻¹ = s2SwapS := by
    rw [iCycle_one_eq_s2SwapS]; decide
  fin_cases m
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {0, 1} (by decide) (by decide)
      (by rw [hi, deltaCycle_pair_zero_one]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {0, 1} (by decide) (by decide)
      (by rw [hi, deltaCycle_pair_zero_one]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {1} (by decide) (by decide)
      (by rw [hi, deltaCycle_singleton]; decide) (by decide)
  · exact isStandardizedShareshianPair_of_delta 1 _ _ {0, 1} (by decide) (by decide)
      (by rw [hi, deltaCycle_pair_zero_one]; decide) (by decide)

/-- Exact cardinality $|S_2 \backslash \mathrm{Fl}_3(K^3)| = 9$ and
`Nat.card (StandardizedShareshianPair 3 1) = 9`. -/
theorem card_standardizedShareshianPair_three_one :
    Nat.card (StandardizedShareshianPair 3 (1 : Fin 3)) = 9 := by
  rw [← Nat.card_congr (standardizedShareshianMapEquiv ℚ (1 : Fin 3)), ← stabOrbitCount_def]
  exact (stabOrbitCount_triangle_rows ℚ).2.2.1.2.1

/-- Bijection `Fin 9 ≃ StandardizedShareshianPair 3 1` enumerating all $9$ standardized
$2$-Shareshian pairs $a_1, \dots, a_9$. -/
noncomputable def s2StandardizedEquiv : Fin 9 ≃ StandardizedShareshianPair 3 (1 : Fin 3) :=
  let hfin : Finite (StandardizedShareshianPair 3 (1 : Fin 3)) :=
    Nat.finite_of_card_ne_zero (by rw [card_standardizedShareshianPair_three_one]; decide)
  let _ : Fintype (StandardizedShareshianPair 3 (1 : Fin 3)) := Fintype.ofFinite _
  let f : Fin 9 → StandardizedShareshianPair 3 (1 : Fin 3) :=
    fun m ↦ ⟨s2Vertex m, isStandardizedShareshianPair_s2Vertex m⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h ↦ s2Vertex_injective (congrArg Subtype.val h), by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_standardizedShareshianPair_three_one]⟩)

/-- Evaluation of `s2StandardizedEquiv` on `m : Fin 9`. -/
@[simp, grind =]
theorem coe_s2StandardizedEquiv_apply (m : Fin 9) :
    (s2StandardizedEquiv m : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = s2Vertex m := by
  simp [s2StandardizedEquiv]

/-- The $9$ genuine $S_2$-orbits in $S_2 \backslash \mathrm{Fl}_3(K^3)$ corresponding to
$a_1, \dots, a_9$ over any field $K$. -/
noncomputable def s2Orbit (K : Type*) [Field K] (m : Fin 9) :
    MulAction.orbitRel.Quotient (borelLineStab K (1 : Fin 3)) (CompleteFlag K 3 (Fin 3 → K)) :=
  (standardizedShareshianMapEquiv K (1 : Fin 3)).symm (s2StandardizedEquiv m)

/-- Bijection `Fin 9 ≃ S_2 \ Fl_3(K^3)` sending `m` to `s2Orbit K m`. -/
noncomputable def s2OrbitEquiv (K : Type*) [Field K] :
    Fin 9 ≃
      MulAction.orbitRel.Quotient (borelLineStab K (1 : Fin 3)) (CompleteFlag K 3 (Fin 3 → K)) :=
  s2StandardizedEquiv.trans (standardizedShareshianMapEquiv K (1 : Fin 3)).symm

/-- Evaluation of `standardizedShareshianMap` on `s2Orbit K m`. -/
@[simp, grind =]
theorem standardizedShareshianMap_s2Orbit (K : Type*) [Field K] (m : Fin 9) :
    standardizedShareshianMap K (1 : Fin 3) (s2Orbit K m) = s2Vertex m := by
  rw [s2Orbit, ← coe_standardizedShareshianMapEquiv_apply, Equiv.apply_symm_apply,
    coe_s2StandardizedEquiv_apply]

/-- Helper expressing the right geometric monoid action on standardized Shareshian coordinates. -/
theorem standardizedShareshianMap_stabRightMonoidOp {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (i : Fin n) (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    standardizedShareshianMap K i (stabRightMonoidOp K i k q) =
      (weylRightMonoid k (standardizedShareshianMap K i q).1,
        weylRightMonoid k (standardizedShareshianMap K i q).2) := by
  rw [standardizedShareshianMap_def, shareshianMap_stabRightMonoidOp,
    shiftedWeylRightMonoid_eq_conj, standardizedShareshianMap_def]
  dsimp only
  congr 1
  group

private lemma weylRightMonoid_eval (k : Fin 2) (w : Equiv.Perm (Fin 3)) :
    weylRightMonoid k w =
      if w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩ then w * simpleSwap k else w := by
  split_ifs with hlt
  · exact weylRightMonoid_of_lt hlt
  · have hklt : (⟨k.val, by omega⟩ : Fin 3) < ⟨k.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k.val)
    exact weylRightMonoid_of_gt ((lt_or_gt_of_ne (w.injective.ne hklt.ne)).resolve_left hlt)

private lemma weylLeftMonoid_eval (k : Fin 2) (w : Equiv.Perm (Fin 3)) :
    weylLeftMonoid k w =
      if w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩ then simpleSwap k * w else w := by
  split_ifs with hlt
  · exact weylLeftMonoid_of_lt hlt
  · have hklt : (⟨k.val, by omega⟩ : Fin 3) < ⟨k.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k.val)
    exact weylLeftMonoid_of_gt ((lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne)).resolve_left hlt)

private lemma s2Orbit_rightMonoid_eq {K : Type*} [Field K] [Infinite K]
    (k : Fin 2) (a b : Fin 9)
    (h : (if (s2Vertex a).1 ⟨k.val, by omega⟩ < (s2Vertex a).1 ⟨k.val + 1, by omega⟩ then
            (s2Vertex a).1 * simpleSwap k else (s2Vertex a).1,
          if (s2Vertex a).2 ⟨k.val, by omega⟩ < (s2Vertex a).2 ⟨k.val + 1, by omega⟩ then
            (s2Vertex a).2 * simpleSwap k else (s2Vertex a).2) = s2Vertex b) :
    stabRightMonoidOp K (1 : Fin 3) k (s2Orbit K a) = s2Orbit K b := by
  apply (standardizedShareshianMapEquiv K (1 : Fin 3)).injective
  apply Subtype.ext
  rw [coe_standardizedShareshianMapEquiv_apply, standardizedShareshianMap_stabRightMonoidOp,
    standardizedShareshianMap_s2Orbit, coe_standardizedShareshianMapEquiv_apply,
    standardizedShareshianMap_s2Orbit, weylRightMonoid_eval, weylRightMonoid_eval]
  exact h

/-- Verification of all $6$ `solid blue` right complex-stable monoid edges of Figure 1 on genuine
$S_2$-orbits in $S_2 \backslash \mathrm{Fl}_3(\mathbb{C}^3)$:
$(a_1, a_3)$, $(a_2, a_5)$, $(a_4, a_7)$ via $\beta$ (`k = 1`), and
$(a_3, a_6)$, $(a_5, a_8)$, $(a_7, a_9)$ via $\alpha$ (`k = 0`), together with proof that each
root has `RootType.complexStable` on every flag in the source orbit. -/
theorem s2_geometric_complexStable_edges :
    (stabRightMonoidOp ℂ (1 : Fin 3) 1 (s2Orbit ℂ 0) = s2Orbit ℂ 2 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 0 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 1 F .complexStable) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 1 (s2Orbit ℂ 1) = s2Orbit ℂ 4 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 1 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 1 F .complexStable) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 0 (s2Orbit ℂ 2) = s2Orbit ℂ 5 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 2 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 0 F .complexStable) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 1 (s2Orbit ℂ 3) = s2Orbit ℂ 6 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 3 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 1 F .complexStable) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 0 (s2Orbit ℂ 4) = s2Orbit ℂ 7 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 4 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 0 F .complexStable) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 0 (s2Orbit ℂ 6) = s2Orbit ℂ 8 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 6 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 0 F .complexStable) := by
  have hrt (k : Fin 2) (a : Fin 9)
      (hineq : (s2Vertex a).1 ⟨k.val, by omega⟩ < (s2Vertex a).1 ⟨k.val + 1, by omega⟩ ∧
        (s2Vertex a).2 ⟨k.val, by omega⟩ < (s2Vertex a).2 ⟨k.val + 1, by omega⟩)
      (F : CompleteFlag ℂ 3 (Fin 3 → ℂ)) (hF : Quotient.mk'' F = s2Orbit ℂ a) :
      HasRootType (borelLineStab ℂ (1 : Fin 3)) k F .complexStable := by
    have hiff := stab_right_hasRootType_complexStable_iff (K := ℂ) (1 : Fin 3) k F
    dsimp only at hiff
    rw [hiff]
    have hs := standardizedShareshianMap_s2Orbit ℂ a
    rw [← hF, standardizedShareshianMap_def, Prod.ext_iff] at hs
    dsimp only at hs
    rw [hs.1, hs.2]; exact hineq
  exact ⟨⟨s2Orbit_rightMonoid_eq 1 0 2 (by decide), hrt 1 0 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 1 1 4 (by decide), hrt 1 1 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 0 2 5 (by decide), hrt 0 2 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 1 3 6 (by decide), hrt 1 3 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 0 4 7 (by decide), hrt 0 4 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 0 6 8 (by decide), hrt 0 6 (by decide)⟩⟩

/-- Verification of all $4$ `solid red` right noncompact-imaginary monoid edges of Figure 1 on
genuine $S_2$-orbits in $S_2 \backslash \mathrm{Fl}_3(\mathbb{C}^3)$:
$(a_1, a_4)$ and $(a_2, a_4)$ via $\alpha$ (`k = 0`), and $(a_6, a_9)$ and $(a_8, a_9)$ via
$\beta$ (`k = 1`), together with `RootType.noncompactImaginary` on every flag in the source orbit.
-/
theorem s2_geometric_noncompactImaginary_edges :
    (stabRightMonoidOp ℂ (1 : Fin 3) 0 (s2Orbit ℂ 0) = s2Orbit ℂ 3 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 0 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 0 F .noncompactImaginary) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 0 (s2Orbit ℂ 1) = s2Orbit ℂ 3 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 1 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 0 F .noncompactImaginary) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 1 (s2Orbit ℂ 5) = s2Orbit ℂ 8 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 5 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 1 F .noncompactImaginary) ∧
    (stabRightMonoidOp ℂ (1 : Fin 3) 1 (s2Orbit ℂ 7) = s2Orbit ℂ 8 ∧
      ∀ F, Quotient.mk'' F = s2Orbit ℂ 7 →
        HasRootType (borelLineStab ℂ (1 : Fin 3)) 1 F .noncompactImaginary) := by
  have hrt (k : Fin 2) (a : Fin 9)
      (hineq : ((s2Vertex a).1 ⟨k.val, by omega⟩ < (s2Vertex a).1 ⟨k.val + 1, by omega⟩ ∧
          (s2Vertex a).2 ⟨k.val + 1, by omega⟩ < (s2Vertex a).2 ⟨k.val, by omega⟩) ∨
        ((s2Vertex a).1 ⟨k.val + 1, by omega⟩ < (s2Vertex a).1 ⟨k.val, by omega⟩ ∧
          (s2Vertex a).2 ⟨k.val, by omega⟩ < (s2Vertex a).2 ⟨k.val + 1, by omega⟩))
      (F : CompleteFlag ℂ 3 (Fin 3 → ℂ)) (hF : Quotient.mk'' F = s2Orbit ℂ a) :
      HasRootType (borelLineStab ℂ (1 : Fin 3)) k F .noncompactImaginary := by
    have hiff := stab_right_hasRootType_noncompactImaginary_iff (K := ℂ) (1 : Fin 3) k F
    dsimp only at hiff
    rw [hiff]
    have hs := standardizedShareshianMap_s2Orbit ℂ a
    rw [← hF, standardizedShareshianMap_def, Prod.ext_iff] at hs
    dsimp only at hs
    rw [hs.1, hs.2]; exact hineq
  exact ⟨⟨s2Orbit_rightMonoid_eq 0 0 3 (by decide), hrt 0 0 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 0 1 3 (by decide), hrt 0 1 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 1 5 8 (by decide), hrt 1 5 (by decide)⟩,
    ⟨s2Orbit_rightMonoid_eq 1 7 8 (by decide), hrt 1 7 (by decide)⟩⟩

/-- Verification of the $2$ `dashed red` exotic left monoid edges of Figure 1:
left action by $\alpha_1$ (`k = 0`) sends $a_3 = (t, st)$ to $a_7 = (st, st)$ both geometrically
via `stabExoticLeftMonoidOp ℂ 0` (with `.noncompactImaginary` left root type on every flag in
$a_3$) and combinatorially via `exoticAlphaPredAction 0`, and left action by $\alpha_1^2$ sends
$a_5 = (st, t)$ to $a_7 = (st, st)$ via `standardizedExoticAlphaIAction`. -/
private lemma standardizedShareshianMap_s2ExoticLeft {K : Type*} [Field K] [Infinite K]
    (a b : Fin 9)
    (h : exoticAlphaPredAction (0 : Fin 2) (s2Vertex a) = s2Vertex b) :
    stabExoticLeftMonoidOp (n := 3) K (0 : Fin 2) (s2Orbit K a) = s2Orbit K b := by
  apply (standardizedShareshianMapEquiv K (1 : Fin 3)).injective
  apply Subtype.ext
  have h1 := standardizedShareshianMap_stabExoticLeftMonoidOp (K := K) (n := 3) (0 : Fin 2)
    (s2Orbit K a)
  rw [coe_standardizedShareshianMapEquiv_apply, coe_standardizedShareshianMapEquiv_apply,
    standardizedShareshianMap_s2Orbit]
  exact h1.trans ((congrArg (exoticAlphaPredAction (0 : Fin 2))
    (standardizedShareshianMap_s2Orbit K a)).trans h)

theorem s2_exotic_left_edges :
    stabExoticLeftMonoidOp (n := 3) ℂ (0 : Fin 2) (s2Orbit ℂ 2) = s2Orbit ℂ 6 ∧
    (∀ F, Quotient.mk'' F = s2Orbit ℂ 2 →
      HasLeftRootType (1 : Fin 3) (0 : Fin 2) F .noncompactImaginary) ∧
    exoticAlphaPredAction (0 : Fin 2) (s2Vertex 2) = s2Vertex 6 ∧
    standardizedExoticAlphaIAction (s2Vertex 4) = s2Vertex 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact standardizedShareshianMap_s2ExoticLeft 2 6
      (by rw [exoticAlphaPredAction_def, weylLeftMonoid_eval]; decide)
  · intro F hF
    have hiff := exoticAlphaPred_hasLeftRootType_noncompactImaginary_iff (K := ℂ) (0 : Fin 2) F
    have hs := standardizedShareshianMap_s2Orbit ℂ 2
    rw [← hF, standardizedShareshianMap_def, Prod.ext_iff] at hs
    dsimp only at hs
    have hlt : (shareshianMap ℂ (1 : Fin 3) (Quotient.mk'' F)).1⁻¹ 0 <
        (shareshianMap ℂ (1 : Fin 3) (Quotient.mk'' F)).1⁻¹ 1 := by
      rw [hs.1]; decide
    exact hiff.2 hlt
  · rw [exoticAlphaPredAction_def, weylLeftMonoid_eval]; decide
  · rw [standardizedExoticAlphaIAction_def, weylLeftMonoid_eval]; decide

/-- Verification of the $2$ `green` Bruhat-only edges $(a_4, a_6)$ and $(a_4, a_8)$ of Figure 1:
both $(a_4, a_6)$ and $(a_4, a_8)$ satisfy the componentwise Bruhat
covering relation `(s < ts, s < sts)` and `(s < sts, s < ts)`, while neither $a_6$ nor $a_8$ is
reachable from $a_4$ by any right simple root $k \in \Pi_{\mathfrak{g}}$ or either exotic left
action (geometric `stabExoticLeftMonoidOp` or combinatorial). -/
theorem s2_green_bruhat_only_edges :
    ((TauCeti.permCoxeterSystem 3).BruhatLE (s2Vertex 3).1 (s2Vertex 5).1 ∧
      (TauCeti.permCoxeterSystem 3).BruhatLE (s2Vertex 3).2 (s2Vertex 5).2) ∧
    ((TauCeti.permCoxeterSystem 3).BruhatLE (s2Vertex 3).1 (s2Vertex 7).1 ∧
      (TauCeti.permCoxeterSystem 3).BruhatLE (s2Vertex 3).2 (s2Vertex 7).2) ∧
    (∀ k : Fin 2, stabRightMonoidOp ℂ (1 : Fin 3) k (s2Orbit ℂ 3) ≠ s2Orbit ℂ 5 ∧
      stabRightMonoidOp ℂ (1 : Fin 3) k (s2Orbit ℂ 3) ≠ s2Orbit ℂ 7) ∧
    stabExoticLeftMonoidOp (n := 3) ℂ (0 : Fin 2) (s2Orbit ℂ 3) ≠ s2Orbit ℂ 5 ∧
    stabExoticLeftMonoidOp (n := 3) ℂ (0 : Fin 2) (s2Orbit ℂ 3) ≠ s2Orbit ℂ 7 ∧
    exoticAlphaPredAction (0 : Fin 2) (s2Vertex 3) ≠ s2Vertex 5 ∧
    exoticAlphaPredAction (0 : Fin 2) (s2Vertex 3) ≠ s2Vertex 7 ∧
    standardizedExoticAlphaIAction (s2Vertex 3) ≠ s2Vertex 5 ∧
    standardizedExoticAlphaIAction (s2Vertex 3) ≠ s2Vertex 7 := by
  have hcov_s_ts : (TauCeti.permCoxeterSystem 3).BruhatLE s2SwapS (s2SwapT * s2SwapS) :=
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_bruhatCover_iff.2
      ⟨0, 2, by decide, by decide, by decide,
      fun k h1 h2 ↦ by fin_cases k <;> revert h1 h2 <;> decide⟩).1
  have hcov_ts_sts :
      (TauCeti.permCoxeterSystem 3).BruhatLE (s2SwapT * s2SwapS)
        (s2SwapS * s2SwapT * s2SwapS) :=
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_bruhatCover_iff.2
      ⟨1, 2, by decide, by decide, by decide,
      fun k h1 h2 ↦ by fin_cases k <;> omega⟩).1
  have hle_s_sts :
      (TauCeti.permCoxeterSystem 3).BruhatLE s2SwapS (s2SwapS * s2SwapT * s2SwapS) :=
    hcov_s_ts.trans hcov_ts_sts
  have hex_s2_eq :
      stabExoticLeftMonoidOp (n := 3) ℂ (0 : Fin 2) (s2Orbit ℂ 3) = s2Orbit ℂ 3 :=
    standardizedShareshianMap_s2ExoticLeft 3 3
      (by rw [exoticAlphaPredAction_def, weylLeftMonoid_eval]; decide)
  refine ⟨⟨hcov_s_ts, hle_s_sts⟩, ⟨hle_s_sts, hcov_s_ts⟩, fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases k
    · change stabRightMonoidOp ℂ 1 0 (s2Orbit ℂ 3) ≠ s2Orbit ℂ 5 ∧
        stabRightMonoidOp ℂ 1 0 (s2Orbit ℂ 3) ≠ s2Orbit ℂ 7
      rw [s2Orbit_rightMonoid_eq 0 3 3 (by decide)]
      exact ⟨fun h ↦ absurd ((s2OrbitEquiv ℂ).injective h) (by decide),
        fun h ↦ absurd ((s2OrbitEquiv ℂ).injective h) (by decide)⟩
    · change stabRightMonoidOp ℂ 1 1 (s2Orbit ℂ 3) ≠ s2Orbit ℂ 5 ∧
        stabRightMonoidOp ℂ 1 1 (s2Orbit ℂ 3) ≠ s2Orbit ℂ 7
      rw [s2Orbit_rightMonoid_eq 1 3 6 (by decide)]
      exact ⟨fun h ↦ absurd ((s2OrbitEquiv ℂ).injective h) (by decide),
        fun h ↦ absurd ((s2OrbitEquiv ℂ).injective h) (by decide)⟩
  · intro h
    have h35 : (3 : Fin 9) = 5 := (s2OrbitEquiv ℂ).injective (hex_s2_eq.symm.trans h)
    exact absurd h35 (by decide)
  · intro h
    have h37 : (3 : Fin 9) = 7 := (s2OrbitEquiv ℂ).injective (hex_s2_eq.symm.trans h)
    exact absurd h37 (by decide)
  · rw [exoticAlphaPredAction_def, weylLeftMonoid_eval]; decide
  · rw [exoticAlphaPredAction_def, weylLeftMonoid_eval]; decide
  · rw [standardizedExoticAlphaIAction_def, weylLeftMonoid_eval]; decide
  · rw [standardizedExoticAlphaIAction_def, weylLeftMonoid_eval]; decide

end ExampleS2Orbits

/-! ### Joint intended-domain multi-hat witness ($n = 4$, $i = 2$, $|\Delta| = 3$, two hats) -/

section MultiHatWitness

/-- Reversal permutation $w(0, 1, 2, 3) = (2, 1, 0, 3)$ on `Fin 4`, whose inverse is strictly
decreasing on the $3$-element subset $\Delta = \{0, 1, 2\}$ with $\max(\Delta) = 2$. -/
@[expose] def multiHatPerm : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) (2 : Fin 4)

private lemma multiHatPerm_strictAntiOn :
    StrictAntiOn (⇑multiHatPerm⁻¹) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  intro a ha b hb hab
  decide +revert

/-- Concrete decorated permutation $(w, \Delta) \in \widehat{\Sigma}_4(2)$ with $|\Delta| = 3$
($\Delta = \{0, 1, 2\}$, producing two hat vectors $\hat{e}_1 = e_1 + e_2$ and
$\hat{e}_0 = e_0 + e_2$ before $e_2$). -/
def multiHatDecoratedPerm : DecoratedPermAt 4 (2 : Fin 4) :=
  ⟨DecoratedPerm.mk multiHatPerm ({0, 1, 2} : Finset (Fin 4)) (by decide)
    multiHatPerm_strictAntiOn, by decide⟩

/-- The concrete complete flag $\mathcal{F}_{(w, \Delta)} \in \mathrm{Fl}_4(\mathbb{C}^4)$ in
$2$-standard form with two hats. -/
noncomputable def multiHatFlag : CompleteFlag ℂ 4 (Fin 4 → ℂ) :=
  stdFlagOfDecoratedPerm ℂ (2 : Fin 4) multiHatDecoratedPerm

/-- Verification that `multiHatFlag` satisfies `IsIStandardForm ℂ 2`, has $|\Delta| = 3$, and has
non-trivial left extra root $k = 0 \in \mathfrak{S}_3$ (`IsLeftExtraRoot (2 : Fin 4) 0`). -/
theorem multiHatFlag_isIStandardForm :
    IsIStandardForm ℂ (2 : Fin 4) multiHatFlag ∧
      multiHatDecoratedPerm.1.subset.card = 3 ∧
      IsLeftExtraRoot (2 : Fin 4) (0 : Fin 3) :=
  ⟨isIStandardForm_stdFlagOfDecoratedPerm ℂ (2 : Fin 4) multiHatDecoratedPerm,
   by decide, by simp [isLeftExtraRoot_def]⟩

/-- For $n = 4$, $i = 2$, $k = 0 \in \mathfrak{S}_3$, the identity flag $\mathcal{E} \in
\mathrm{Fl}_4(\mathbb{C}^4)$ has `HasLeftRootType 2 0 ℰ .complexStable` and its geometric left
extra-root monoid image `stabLeftMonoidOp ℂ 2 0 _ [ℰ]` is strictly distinct from `[ℰ]`. -/
theorem multiHat_leftMonoid_nontrivial :
    let hk : IsLeftExtraRoot (2 : Fin 4) (0 : Fin 3) := by simp [isLeftExtraRoot_def]
    HasLeftRootType (2 : Fin 4) (0 : Fin 3) (stdCompleteFlag ℂ 4) .complexStable ∧
      stabLeftMonoidOp ℂ (2 : Fin 4) (0 : Fin 3) hk (Quotient.mk'' (stdCompleteFlag ℂ 4)) ≠
        Quotient.mk'' (stdCompleteFlag ℂ 4) := by
  intro hk
  let hp : DecoratedPermAt 4 (2 : Fin 4) :=
    ⟨⟨(1, {2}), Finset.singleton_nonempty 2, fun a ha b hb hab ↦ by
      have ha2 : a = 2 := Finset.mem_singleton.1 ha
      have hb2 : b = 2 := Finset.mem_singleton.1 hb
      omega⟩, Finset.max'_singleton 2⟩
  have hline : ((1 : TauCeti.upperTriangularGroup (Fin 4) ℂ) : GL (Fin 4) ℂ) •
      decoratedLine ℂ hp.1.nonempty = stdLine ℂ (2 : Fin 4) := by
    rw [Subgroup.coe_one, one_smul, decoratedLine_def, stdLine_def, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    rw [one_smul]
    ext r
    have hsub : hp.1.subset = {2} := rfl
    rw [sumStdBasis_apply, hsub]
    fin_cases r <;> simp
  have hmag : magyarStabOrbQuot ℂ (2 : Fin 4) hp = Quotient.mk'' (stdCompleteFlag ℂ 4) := by
    have hm := magyarStabOrbQuot_eq_mk_of_smul_decoratedLine ℂ (2 : Fin 4) hp hline
    have hperm : hp.1.perm = 1 := rfl
    rw [hm, Subgroup.coe_one, one_smul, hperm, map_one, one_smul]
  have hsh_id : shareshianMap ℂ (2 : Fin 4) (Quotient.mk'' (stdCompleteFlag ℂ 4)) =
      (1, (iCycle (2 : Fin 4))⁻¹) := by
    rw [← hmag, shareshianMap_magyarStabOrbQuot]
    have hperm : hp.1.perm = 1 := rfl
    have hdc : deltaCycle (2 : Fin 4) hp.1.subset hp.1.nonempty hp.2 = 1 :=
      deltaCycle_singleton (2 : Fin 4)
    rw [hperm, hdc, one_mul, one_mul]
  have hrt : HasLeftRootType (2 : Fin 4) (0 : Fin 3) (stdCompleteFlag ℂ 4) .complexStable := by
    have htri := (stab_left_rootType_trichotomy (K := ℂ) (2 : Fin 4) (0 : Fin 3) hk
      (stdCompleteFlag ℂ 4)).1
    rw [htri, hsh_id]
    dsimp only
    have hy1 : (iCycle (2 : Fin 4))⁻¹ * (iCycle (2 : Fin 4))⁻¹ * iCycle (2 : Fin 4) =
        (iCycle (2 : Fin 4))⁻¹ := by group
    rw [hy1, inv_inv]
    have hidx : (extraRootToShiftedIdx (i := (2 : Fin 4)) (0 : Fin 3) hk).val = 1 := by
      simp [extraRootToShiftedIdx_def]
    have hi1 : iCycle (2 : Fin 4) 1 = 0 :=
      (iCycle_apply_of_pos_le (i := (2 : Fin 4)) (j := (1 : Fin 4)) (by decide) (by decide)).trans
        (by decide)
    have hi2 : iCycle (2 : Fin 4) 2 = 1 :=
      (iCycle_apply_of_pos_le (i := (2 : Fin 4)) (j := (2 : Fin 4)) (by decide) (by decide)).trans
        (by decide)
    refine ⟨by decide, ?_⟩
    simp only [hidx]
    change iCycle (2 : Fin 4) 1 < iCycle (2 : Fin 4) 2
    rw [hi1, hi2]; decide
  refine ⟨hrt, fun heq ↦ ?_⟩
  have hsh_eq := congrArg (Prod.fst ∘ shareshianMap ℂ (2 : Fin 4)) heq
  dsimp only [Function.comp_apply] at hsh_eq
  rw [shareshianMap_stabLeftMonoidOp, hsh_id] at hsh_eq
  dsimp only at hsh_eq
  rw [weylLeftMonoid_of_lt
    (by decide : (1 : Equiv.Perm (Fin 4))⁻¹ 0 < (1 : Equiv.Perm (Fin 4))⁻¹ 1),
    mul_one] at hsh_eq
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) hsh_eq
  revert h0; decide

end MultiHatWitness

end Papers.arxiv_2502_10912
