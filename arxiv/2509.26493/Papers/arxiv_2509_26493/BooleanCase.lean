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

public import PaperLib.Combinatorics.Enumerative.ModularBinomialSum
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2509_26493.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounded-Width Antichains in the Boolean Hypercube and Weighted Sperner Chains
Boolean hypercube case ($d = 1$) and weighted symmetric chain proof of Sperner's theorem from
`arXiv:2509.26493` under standard Lean axioms (`\label{section_d1}`; see
`Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`)
for $k \ge 2$ even-$n$ uniqueness). -/

public section
namespace Papers.arxiv_2509_26493
open scoped Finset

/-! ### Boolean cube order isomorphism, layer cardinalities, and modular extremal sets -/

private theorem bool_eq_zero_or_one (v : Fin 2) : v = 0 ∨ v = 1 :=
  (by have := v.isLt; omega : v.val = 0 ∨ v.val = 1).imp Fin.ext Fin.ext
/-- Order isomorphism between $\{0, 1\}^n$ and `Finset (Fin n)` via $1$-coordinate support. -/
def boolCubeOrderIsoFinset (n : ℕ) : (Fin n → Fin 2) ≃o Finset (Fin n) where
  toFun x := Finset.univ.filter fun i ↦ x i = 1; invFun S i := if i ∈ S then 1 else 0
  left_inv x := funext fun i ↦ by rcases bool_eq_zero_or_one (x i) with h | h <;> simp [h]
  right_inv S := by ext i; simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h i ↦ (bool_eq_zero_or_one (x i)).elim (fun hx0 ↦ hx0 ▸ Fin.zero_le _)
        fun hx1 ↦ by rw [hx1, h hx1],
      fun h i hx1 ↦ by
        have := Fin.le_def.mp (h i); have := (y i).isLt
        rw [hx1, Fin.val_one] at *; exact Fin.ext (by omega)⟩
@[simp] theorem mem_boolCubeOrderIsoFinset {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} :
    i ∈ boolCubeOrderIsoFinset n x ↔ x i = 1 := by simp [boolCubeOrderIsoFinset]
theorem coordSum_bool_eq_card_support {n : ℕ} (x : Fin n → Fin 2) :
    coordSum x = #(boolCubeOrderIsoFinset n x) := by
  rw [coordSum_apply, show #(boolCubeOrderIsoFinset n x) =
    #(Finset.univ.filter fun i : Fin n ↦ x i = 1) from rfl, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases bool_eq_zero_or_one (x i) with h | h <;> simp [h]
theorem coordSum_bool_le {n : ℕ} (x : Fin n → Fin 2) : coordSum x ≤ n :=
  coordSum_bool_eq_card_support x ▸ (Finset.card_le_univ _).trans_eq (by simp)
/-- Cardinality $\binom{n}{m}$ of layer $L_m$ in $\{0, 1\}^n$. -/
@[simp] theorem card_cubeLayer_bool (n m : ℕ) : #(cubeLayer 1 n m) = n.choose m := by
  have himg : (cubeLayer 1 n m).map (boolCubeOrderIsoFinset n).toEquiv.toEmbedding =
      Finset.powersetCard m (Finset.univ : Finset (Fin n)) := by
    ext S; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      mem_cubeLayer, Finset.mem_powersetCard_univ]
    refine ⟨fun ⟨x, hx, hS⟩ ↦ hS ▸ (coordSum_bool_eq_card_support x).symm.trans hx,
      fun hS ↦ ⟨(boolCubeOrderIsoFinset n).symm S, ?_, by simp⟩⟩
    rw [coordSum_bool_eq_card_support, OrderIso.apply_symm_apply, hS]
  simpa using congrArg Finset.card himg
/-- Cardinality of a modular coordinate-sum layer in $\{0, 1\}^n$ as `Nat.modChooseSum`. -/
theorem card_modSumLayer_bool (n k r : ℕ) :
    #(modSumLayer 1 n (k + 1) r) = Nat.modChooseSum (k + 1) n (r : ℤ) := by
  have hpart : modSumLayer 1 n (k + 1) r =
      (Nat.modChooseIndices (k + 1) n (r : ℤ)).biUnion (cubeLayer 1 n) := by
    ext x; simp only [mem_modSumLayer, Finset.mem_biUnion, Nat.mem_modChooseIndices,
      mem_cubeLayer, Int.natCast_modEq_iff, Nat.ModEq]
    exact ⟨fun hm ↦ ⟨coordSum x, ⟨coordSum_bool_le x, hm⟩, rfl⟩,
      fun ⟨_, ⟨_, hm⟩, hxm⟩ ↦ hxm ▸ hm⟩
  have hdisj : (Nat.modChooseIndices (k + 1) n (r : ℤ) : Set ℕ).PairwiseDisjoint
      (cubeLayer 1 n) := fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ hxa hxb ↦
    hab ((mem_cubeLayer.mp hxa).symm.trans (mem_cubeLayer.mp hxb))
  rw [hpart, Finset.card_biUnion hdisj, Nat.modChooseSum_def]
  exact Finset.sum_congr rfl fun m _ ↦ card_cubeLayer_bool n m
@[simp] theorem card_boolOptimalFloor (n k : ℕ) :
    #(boolOptimalFloor n k) = Nat.modChooseSum (k + 1) n (n / 2 : ℕ) :=
  boolOptimalFloor_def n k ▸ card_modSumLayer_bool n k (n / 2)
@[simp] theorem card_boolOptimalCeil (n k : ℕ) :
    #(boolOptimalCeil n k) = Nat.modChooseSum (k + 1) n ((n + 1) / 2 : ℕ) :=
  boolOptimalCeil_def n k ▸ card_modSumLayer_bool n k ((n + 1) / 2)
theorem card_boolOptimalCeil_eq_floor (n k : ℕ) :
    #(boolOptimalCeil n k) = #(boolOptimalFloor n k) := by
  rw [card_boolOptimalCeil, card_boolOptimalFloor, Nat.modChooseSum_half_eq_succ_half]
theorem boolOptimalCeil_eq_floor_of_even {n : ℕ} (hn : Even n) (k : ℕ) :
    boolOptimalCeil n k = boolOptimalFloor n k := by
  rcases hn with ⟨t, rfl⟩; rw [boolOptimalCeil_def, boolOptimalFloor_def]; congr 1; omega
theorem boolOptimalFloor_ne_ceil_of_odd {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k) :
    boolOptimalFloor n k ≠ boolOptimalCeil n k := by
  intro heq; obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (card_cubeLayer_bool n (n / 2) ▸ Nat.choose_pos (Nat.div_le_self n 2))
  have hxf : x ∈ boolOptimalFloor n k := by rw [mem_boolOptimalFloor, mem_cubeLayer.mp hx]
  have hxc : x ∈ boolOptimalCeil n k := heq ▸ hxf
  rw [mem_boolOptimalCeil, mem_cubeLayer.mp hx] at hxc; rcases hn with ⟨t, rfl⟩
  rw [(by omega : (2 * t + 1) / 2 = t), (by omega : (2 * t + 1 + 1) / 2 = t + 1)] at hxc
  have hdvd : (k + 1) ∣ (t + 1 - t) :=
    (Nat.modEq_iff_dvd' (by omega)).mp (hxc : t ≡ t + 1 [MOD _])
  have hle : k + 1 ≤ 1 := Nat.le_of_dvd (by omega) (by simpa using hdvd); omega
/-- For comparable Boolean vectors $x \le y$, the strict-difference count equals $|y| - |x|$. -/
theorem strictDiffCount_bool_of_le {n : ℕ} {x y : Fin n → Fin 2} (hxy : x ≤ y) :
    coordSum x ≤ coordSum y ∧ strictDiffCount x y = coordSum y - coordSum x := by
  have hval : ∀ i : Fin n, (y i).val = (x i).val + if x i < y i then 1 else 0 := fun i ↦ by
    have := Fin.le_def.mp (hxy i); have := (x i).isLt; have := (y i).isLt
    by_cases hlt : x i < y i <;> [have := Fin.lt_def.mp hlt; skip] <;> simp [hlt] <;> omega
  have hsum : coordSum y = coordSum x + strictDiffCount x y := by
    rw [coordSum_apply, Finset.sum_congr rfl fun i _ ↦ hval i, Finset.sum_add_distrib,
      ← coordSum_apply, strictDiffCount_apply, Finset.card_filter]
  exact ⟨by omega, by omega⟩
/-- Every modular layer modulo $k + 1$ in $\{0, 1\}^n$ is a bounded-width antichain. -/
theorem isBoundedWidthAntichain_modSumLayer_bool (n k r : ℕ) :
    IsBoundedWidthAntichain 1 n k (modSumLayer 1 n (k + 1) r) := by
  rw [isBoundedWidthAntichain_iff]; intro x hx y hy hne hxy
  obtain ⟨hle_sum, hcnt⟩ := strictDiffCount_bool_of_le hxy
  have hpos_cnt : 0 < strictDiffCount x y := by
    by_contra h0; refine hne (funext fun i ↦ le_antisymm (hxy i) (not_lt.mp fun hi ↦ ?_))
    have : 0 < strictDiffCount x y := by
      rw [strictDiffCount_apply]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩
    omega
  have hdvd : (k + 1) ∣ strictDiffCount x y := hcnt ▸ (Nat.modEq_iff_dvd' hle_sum).mp
    ((mem_modSumLayer.mp hx).trans (mem_modSumLayer.mp hy).symm)
  have := Nat.le_of_dvd hpos_cnt hdvd; omega
theorem isBoundedWidthAntichain_boolOptimalFloor (n k : ℕ) :
    IsBoundedWidthAntichain 1 n k (boolOptimalFloor n k) :=
  boolOptimalFloor_def n k ▸ isBoundedWidthAntichain_modSumLayer_bool n k (n / 2)
theorem isBoundedWidthAntichain_boolOptimalCeil (n k : ℕ) :
    IsBoundedWidthAntichain 1 n k (boolOptimalCeil n k) :=
  boolOptimalCeil_def n k ▸ isBoundedWidthAntichain_modSumLayer_bool n k ((n + 1) / 2)

/-! ### Boolean cube chains and the candidate chain family $\mathcal{C}$ -/

private theorem cubeStep_bool_props {n : ℕ} {x y : Fin n → Fin 2} (h : CubeStep x y) :
    x ≤ y ∧ x ≠ y ∧ coordSum y = coordSum x + 1 := by
  obtain ⟨j, hs⟩ := cubeStep_iff.mp h; obtain ⟨hoff, hj⟩ := cubeStepAt_iff.mp hs
  have := (y j).isLt; have hxj0 : (x j).val = 0 := by omega
  refine ⟨fun i ↦ (eq_or_ne i j).elim (fun hij ↦ hij ▸ Fin.le_def.mpr (by omega))
      fun hij ↦ (hoff i hij).le, fun heq ↦ by rw [heq] at hxj0; omega, ?_⟩
  have her : ∑ i ∈ Finset.univ.erase j, (y i).val = ∑ i ∈ Finset.univ.erase j, (x i).val :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hoff i (Finset.ne_of_mem_erase hi)]
  rw [coordSum_apply, coordSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), her, hxj0]; omega
private theorem isCubeChain_bool_ne_nil {n : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : IsCubeChain 1 n γ) : γ ≠ [] := (isCubeChain_iff.mp hγ).1
private theorem isCubeChain_bool_coordSum_getElem {n : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : IsCubeChain 1 n γ) (i : ℕ) (hi : i < γ.length) :
    coordSum (γ[i]) =
      coordSum (γ[0]'(List.length_pos_of_ne_nil (isCubeChain_bool_ne_nil hγ))) + i := by
  have hsteps := (isCubeChain_iff.mp hγ).2; induction i with
  | zero => simp
  | succ i ih => rw [(cubeStep_bool_props (hsteps i hi)).2.2, ih (Nat.lt_of_succ_lt hi)]; omega
private theorem isCubeChain_bool_le_getElem {n : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : IsCubeChain 1 n γ) {i j : ℕ} (hij : i ≤ j) (hj : j < γ.length) :
    γ[i]'(Nat.lt_of_le_of_lt hij hj) ≤ γ[j] := by
  have hsteps := (isCubeChain_iff.mp hγ).2; induction j with
  | zero => cases Nat.eq_zero_of_le_zero hij; exact le_rfl
  | succ j ih =>
    exact (Nat.eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl) fun hlt ↦
      (ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hj)).trans
        (cubeStep_bool_props (hsteps j hj)).1
private theorem isCubeChain_bool_length_le {n : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : IsCubeChain 1 n γ) : γ.length ≤ n + 1 := by
  have hpos : 0 < γ.length := List.length_pos_of_ne_nil (isCubeChain_bool_ne_nil hγ)
  have := isCubeChain_bool_coordSum_getElem hγ (γ.length - 1) (by omega)
  have := coordSum_bool_le (γ[γ.length - 1]'(by omega)); omega
/-- Chain in $\{0, 1\}^n$ obtained from $x_0$ by flipping $0$-coordinates in `coords` to $1$. -/
def boolChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 2) : List (Fin n) → List (Fin n → Fin 2)
  | [] => [x₀]
  | j :: js => x₀ :: boolChainOfCoords (Function.update x₀ j 1) js
@[simp] theorem boolChainOfCoords_nil {n : ℕ} (x₀ : Fin n → Fin 2) :
    boolChainOfCoords x₀ [] = [x₀] := by rfl
@[simp] theorem boolChainOfCoords_cons {n : ℕ} (x₀ : Fin n → Fin 2) (j : Fin n)
    (js : List (Fin n)) : boolChainOfCoords x₀ (j :: js) =
      x₀ :: boolChainOfCoords (Function.update x₀ j 1) js := by rfl
@[simp] theorem length_boolChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 2) (coords : List (Fin n)) :
    (boolChainOfCoords x₀ coords).length = coords.length + 1 := by
  induction coords generalizing x₀ <;> simp [*]
theorem boolChainOfCoords_ne_nil {n : ℕ} (x₀ : Fin n → Fin 2) (coords : List (Fin n)) :
    boolChainOfCoords x₀ coords ≠ [] := by cases coords <;> simp
@[simp] theorem head_boolChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 2) (coords : List (Fin n))
    (hne : boolChainOfCoords x₀ coords ≠ [] := boolChainOfCoords_ne_nil x₀ coords) :
    (boolChainOfCoords x₀ coords).head hne = x₀ := by cases coords <;> rfl
theorem isCubeChain_boolChainOfCoords {n : ℕ} {x₀ : Fin n → Fin 2} {coords : List (Fin n)}
    (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0) :
    IsCubeChain 1 n (boolChainOfCoords x₀ coords) := by
  induction coords generalizing x₀ with
  | nil => exact isCubeChain_iff.mpr ⟨by simp, fun i hi ↦ by simp at hi⟩
  | cons j js ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj_not, hjs_nd⟩; have hxj0 : x₀ j = 0 := hz j (by simp)
    have ih' := isCubeChain_iff.mp (ih (x₀ := Function.update x₀ j 1) hjs_nd fun c hc ↦ by
      simpa [Function.update_of_ne fun h : c = j ↦ hj_not (h ▸ hc)] using hz c (by simp [hc]))
    refine isCubeChain_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩; rcases i with _ | i
    · have h0 : (boolChainOfCoords (Function.update x₀ j 1) js)[0]'(by simp) =
          Function.update x₀ j 1 := by
        rw [← List.head_eq_getElem_zero (boolChainOfCoords_ne_nil _ _), head_boolChainOfCoords]
      change CubeStep x₀ ((boolChainOfCoords (Function.update x₀ j 1) js)[0]'(by simp))
      rw [h0, cubeStep_iff]; exact ⟨j, cubeStepAt_iff.mpr
        ⟨fun c hc ↦ by simp [Function.update_of_ne hc], by simp [hxj0]⟩⟩
    · exact ih'.2 i (by simp at hi ⊢; omega)
/-- Finite set of all chains in $\{0, 1\}^n$ belonging to the candidate family $\mathcal{C}$. -/
noncomputable def boolChainFamilyFinset (n k : ℕ) : Finset (List (Fin n → Fin 2)) := by
  classical exact (((Finset.range (n + 2)).biUnion fun l ↦
      (Finset.univ : Finset (Fin l → Fin n → Fin 2)).image List.ofFn).filter
    (IsInBoolChainFamily n k))
@[simp] theorem mem_boolChainFamilyFinset {n k : ℕ} {γ : List (Fin n → Fin 2)} :
    γ ∈ boolChainFamilyFinset n k ↔ IsInBoolChainFamily n k γ := by
  classical rw [boolChainFamilyFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_biUnion.mpr ⟨γ.length,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (isCubeChain_bool_length_le
      (isInBoolChainFamily_iff.mp h).1)), Finset.mem_image.mpr
      ⟨fun i : Fin γ.length ↦ γ[i.val], Finset.mem_univ _, List.ofFn_getElem⟩⟩, h⟩⟩
/-- Singleton $[x]$ in middle layer ($n$ even, $1 \le k$) lies in $\mathcal{C}$. -/
theorem singleton_mem_boolChainFamilyFinset {n k : ℕ} (hn : Even n) (hk : 1 ≤ k)
    {x : Fin n → Fin 2} (hx : x ∈ cubeLayer 1 n (n / 2)) : [x] ∈ boolChainFamilyFinset n k := by
  rw [mem_boolChainFamilyFinset, isInBoolChainFamily_iff]
  refine ⟨isCubeChain_boolChainOfCoords (x₀ := x) (coords := []) List.nodup_nil (by simp),
    Or.inr ⟨isSymmetricCubeChain_iff.mpr ⟨by simp, ?_⟩, by simp; omega⟩⟩
  rcases hn with ⟨t, rfl⟩
  rw [List.head_cons, List.getLast_singleton, mem_cubeLayer.mp hx]; omega
/-- Step pair $[x, y]$ between middle layers ($n$ odd, $1 \le k$) lies in $\mathcal{C}$. -/
theorem pair_mem_boolChainFamilyFinset {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    {x y : Fin n → Fin 2} (hx : x ∈ cubeLayer 1 n (n / 2))
    (hy : y ∈ cubeLayer 1 n ((n + 1) / 2)) (hstep : CubeStep x y) :
    [x, y] ∈ boolChainFamilyFinset n k := by
  rw [mem_boolChainFamilyFinset, isInBoolChainFamily_iff]
  refine ⟨isCubeChain_iff.mpr ⟨by simp, fun i hi ↦ (by simp at hi; omega : i = 0) ▸ hstep⟩, ?_⟩
  exact (eq_or_lt_of_le hk).imp (fun h ↦ by simp [← h]) fun hk2 ↦
    ⟨isSymmetricCubeChain_iff.mpr ⟨by simp, by
      rcases hn with ⟨t, rfl⟩; rw [List.head_cons, List.getLast_cons_cons,
        List.getLast_singleton, mem_cubeLayer.mp hx, mem_cubeLayer.mp hy]; omega⟩, by simp; omega⟩
/-- Every chain $\gamma \in \mathcal{C}$ meets any bounded-width antichain in $\le 1$ point. -/
theorem card_filter_mem_boolChain_le_one {n k : ℕ} {A : Finset (Fin n → Fin 2)}
    (hA : IsBoundedWidthAntichain 1 n k A) {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) : #(A.filter (· ∈ γ)) ≤ 1 := by
  obtain ⟨hchain, hfam⟩ := isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hγ)
  have hlen_le : γ.length ≤ k + 1 := by rcases hfam with h | ⟨_, h⟩ <;> omega
  have hno {i j : ℕ} (hij : i < j) (hj : j < γ.length)
      (hxi : γ[i]'(Nat.lt_trans hij hj) ∈ A) (hxj : γ[j] ∈ A) : False := by
    have hle := isCubeChain_bool_le_getElem hchain (Nat.le_of_lt hij) hj
    have := (strictDiffCount_bool_of_le hle).2
    have h2 := isCubeChain_bool_coordSum_getElem hchain i (Nat.lt_trans hij hj)
    have := isCubeChain_bool_coordSum_getElem hchain j hj
    have := (isBoundedWidthAntichain_iff.mp hA) _ hxi _ hxj (fun heq ↦ by rw [heq] at h2; omega)
      hle; omega
  rw [Finset.card_le_one_iff]; intro x y hx hy; rw [Finset.mem_filter] at hx hy; by_contra hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.2
  exact (Nat.lt_or_gt_of_ne fun heq : i = j ↦ hne (by subst heq; rfl)).elim
    (fun hij ↦ hno hij hj hx.1 hy.1) (fun hji ↦ hno hji hi hy.1 hx.1)
private theorem card_filter_modSumLayer_mid_mem_boolChain {n k r : ℕ}
    (hr : r = n / 2 ∨ r = (n + 1) / 2) {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) : #((modSumLayer 1 n (k + 1) r).filter (· ∈ γ)) = 1 := by
  have hle1 := card_filter_mem_boolChain_le_one (isBoundedWidthAntichain_modSumLayer_bool n k r) hγ
  suffices hex : ∃ x, x ∈ modSumLayer 1 n (k + 1) r ∧ x ∈ γ by
    rcases hex with ⟨x, hx⟩; have : 0 < #((modSumLayer 1 n (k + 1) r).filter (· ∈ γ)) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr hx⟩; omega
  obtain ⟨hchain, hfam⟩ := isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hγ)
  have hne := isCubeChain_bool_ne_nil hchain
  let m₀ := coordSum (γ[0]'(List.length_pos_of_ne_nil hne))
  rcases hfam with hlen | ⟨hsymm, hlt⟩
  · let q := k + 1; let t := (r % q + q - m₀ % q) % q
    have ht : t < γ.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
    refine ⟨γ[t], ?_, List.getElem_mem ht⟩
    rw [mem_modSumLayer, isCubeChain_bool_coordSum_getElem hchain t ht]; dsimp only [q, t]
    have hm₀_lt : m₀ % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    have hr_lt : r % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show m₀ % (k + 1) + (r % (k + 1) + (k + 1) - m₀ % (k + 1)) = r % (k + 1) + (k + 1)
        by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
  · obtain ⟨_, hsum⟩ := isSymmetricCubeChain_iff.mp hsymm
    have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem,
      isCubeChain_bool_coordSum_getElem hchain (γ.length - 1) (by omega)] at hsum
    change m₀ + (m₀ + (γ.length - 1)) = 1 * n at hsum
    have hlo : m₀ ≤ r := by rcases hr with rfl | rfl <;> omega
    have hhi : r - m₀ < γ.length := by rcases hr with rfl | rfl <;> omega
    refine ⟨γ[r - m₀], ?_, List.getElem_mem hhi⟩
    rw [mem_modSumLayer, isCubeChain_bool_coordSum_getElem hchain (r - m₀) hhi,
      show m₀ + (r - m₀) = r by omega]
/-- Every chain $\gamma \in \mathcal{C}$ meets `boolOptimalFloor n k` in a unique element. -/
theorem card_filter_boolOptimalFloor_mem_chain {n k : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) : #((boolOptimalFloor n k).filter (· ∈ γ)) = 1 :=
  boolOptimalFloor_def n k ▸ card_filter_modSumLayer_mid_mem_boolChain (Or.inl rfl) hγ
/-- Every chain $\gamma \in \mathcal{C}$ meets `boolOptimalCeil n k` in a unique element. -/
theorem card_filter_boolOptimalCeil_mem_chain {n k : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) : #((boolOptimalCeil n k).filter (· ∈ γ)) = 1 :=
  boolOptimalCeil_def n k ▸ card_filter_modSumLayer_mid_mem_boolChain (Or.inr rfl) hγ

/-! ### Weighted-chain optimality and uniqueness for $d = 1$ -/

private theorem sum_card_filter_mul_boolWeight {n k : ℕ} {w : List (Fin n → Fin 2) → ℚ}
    (hw_sum : ∀ x : Fin n → Fin 2,
      (∑ γ ∈ (boolChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    (A : Finset (Fin n → Fin 2)) :
    (#A : ℚ) = ∑ γ ∈ boolChainFamilyFinset n k, (#(A.filter (· ∈ γ)) : ℚ) * w γ := by
  have h1 : (#A : ℚ) = ∑ x ∈ A, ∑ γ ∈ boolChainFamilyFinset n k, if x ∈ γ then w γ else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.cast_one, ← hw_sum x, Finset.sum_filter]
  rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
/-- Non-negative chain weights on $\mathcal{C}$ with induced weight $1$ imply $|A| \le |B|$. -/
theorem bool_card_le_of_weights {n k : ℕ} {w : List (Fin n → Fin 2) → ℚ}
    (hw_nonneg : ∀ γ ∈ boolChainFamilyFinset n k, 0 ≤ w γ)
    (hw_sum : ∀ x : Fin n → Fin 2,
      (∑ γ ∈ (boolChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    {A : Finset (Fin n → Fin 2)} (hA : IsBoundedWidthAntichain 1 n k A) :
    #A ≤ #(boolOptimalFloor n k) := by
  have hle : (#A : ℚ) ≤ (#(boolOptimalFloor n k) : ℚ) := by
    rw [sum_card_filter_mul_boolWeight hw_sum A,
      sum_card_filter_mul_boolWeight hw_sum (boolOptimalFloor n k)]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    rw [card_filter_boolOptimalFloor_mem_chain hγ, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_mem_boolChain_le_one hA hγ)
      (hw_nonneg γ hγ)
  exact_mod_cast hle
private def complBool {n : ℕ} (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ ⟨1 - (x i).val, by omega⟩
@[simp] private theorem val_complBool {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) :
    (complBool x i).val = 1 - (x i).val := rfl
private theorem complBool_involutive {n : ℕ} : Function.Involutive (complBool (n := n)) :=
  fun x ↦ funext fun i ↦ Fin.ext (by have := (x i).isLt; simp [val_complBool]; omega)
private theorem complBool_injective {n : ℕ} : Function.Injective (complBool (n := n)) :=
  complBool_involutive.injective
private theorem coordSum_complBool {n : ℕ} (x : Fin n → Fin 2) :
    coordSum (complBool x) = n - coordSum x := by
  have hadd : coordSum (complBool x) + coordSum x = n := by
    rw [coordSum_apply, coordSum_apply, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
      (by rw [val_complBool]; have := (x i).isLt; omega : (complBool x i).val + (x i).val = 1)]
    simp
  omega
private theorem complBool_le_iff {n : ℕ} {x y : Fin n → Fin 2} :
    complBool x ≤ complBool y ↔ y ≤ x := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;>
    (have hi := Fin.le_def.mp (h i); have := (x i).isLt; have := (y i).isLt
     simp only [Fin.le_def, val_complBool] at hi ⊢; omega)
private theorem isBoundedWidthAntichain_image_complBool {n k : ℕ}
    {A : Finset (Fin n → Fin 2)} (hA : IsBoundedWidthAntichain 1 n k A) :
    IsBoundedWidthAntichain 1 n k (A.image complBool) := by
  rw [isBoundedWidthAntichain_iff]; intro u hu v hv hne huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  have hyx : y ≤ x := complBool_le_iff.mp huv
  have := (isBoundedWidthAntichain_iff.mp hA) y hy x hx (fun heq ↦ hne (heq ▸ rfl)) hyx
  have hc1 := (strictDiffCount_bool_of_le huv).2; have := (strictDiffCount_bool_of_le hyx).2
  have := coordSum_bool_le x; have := coordSum_bool_le y
  rw [coordSum_complBool, coordSum_complBool] at hc1; omega
private theorem cubeStep_complBool {n : ℕ} {x y : Fin n → Fin 2} (h : CubeStep x y) :
    CubeStep (complBool y) (complBool x) := by
  obtain ⟨j, hs⟩ := cubeStep_iff.mp h; obtain ⟨hoff, hj⟩ := cubeStepAt_iff.mp hs
  refine cubeStep_iff.mpr ⟨j, cubeStepAt_iff.mpr
    ⟨fun i hi ↦ by ext; rw [val_complBool, val_complBool, hoff i hi], ?_⟩⟩
  rw [val_complBool, val_complBool]; have := (x j).isLt; have := (y j).isLt; omega
private theorem reverse_map_complBool_mem_boolChainFamilyFinset {n k : ℕ}
    {γ : List (Fin n → Fin 2)} (hγ : γ ∈ boolChainFamilyFinset n k) :
    (γ.reverse.map complBool) ∈ boolChainFamilyFinset n k := by
  obtain ⟨hchain, hfam⟩ := isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hγ)
  rw [mem_boolChainFamilyFinset, isInBoolChainFamily_iff]
  have hne0 := isCubeChain_bool_ne_nil hchain; have hsteps := (isCubeChain_iff.mp hchain).2
  have hne : γ.reverse.map complBool ≠ [] := by simp [hne0]
  refine ⟨isCubeChain_iff.mpr ⟨hne, fun i hi ↦ ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_reverse, List.getElem_map,
      List.getElem_reverse] at hi ⊢
    have hstep := hsteps (γ.length - 1 - (i + 1)) (by omega)
    rw [show γ[γ.length - 1 - (i + 1) + 1]'(by omega) = γ[γ.length - 1 - i]'(by omega) by
      congr 1; omega] at hstep; exact cubeStep_complBool hstep
  · exact hfam.imp (fun hlen ↦ by simp [hlen]) fun ⟨hsymm, hlt⟩ ↦
      ⟨isSymmetricCubeChain_iff.mpr ⟨hne, by
        have := (isSymmetricCubeChain_iff.mp hsymm).2
        rw [List.head_map, List.head_reverse, List.getLast_map, List.getLast_reverse,
          coordSum_complBool, coordSum_complBool]
        have := coordSum_bool_le (γ.head hne0)
        have := coordSum_bool_le (γ.getLast hne0); omega⟩, by simp [hlt]⟩
private theorem card_filter_zero_bool {n : ℕ} (x : Fin n → Fin 2) :
    #(Finset.univ.filter fun i : Fin n ↦ x i = 0) = n - coordSum x := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ x i = 0) = (boolCubeOrderIsoFinset n x)ᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_boolCubeOrderIsoFinset]; rcases bool_eq_zero_or_one (x i) with h | h <;> simp [h]
  rw [heq, Finset.card_compl, Fintype.card_fin, coordSum_bool_eq_card_support]
private theorem propagate_down_boolChain {n k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : m₀ ≤ n)
    {B' : Finset (Fin n → Fin 2)} (hB' : IsBoundedWidthAntichain 1 n k B')
    (htight : ∀ γ ∈ boolChainFamilyFinset n k, ∃ x ∈ B', x ∈ γ)
    (hmid : cubeLayer 1 n m₀ ⊆ B') :
    ∀ r : ℕ, r * (k + 1) ≤ m₀ → cubeLayer 1 n (m₀ - r * (k + 1)) ⊆ B' := by
  intro r; induction r with
  | zero => intro _; simpa using hmid
  | succ r ih =>
    intro hr x hx; rw [mem_cubeLayer] at hx
    have hmul_r : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := by ring
    have hZ_card : k + 1 ≤ #(Finset.univ.filter fun i : Fin n ↦ x i = 0) := by
      rw [card_filter_zero_bool x, hx]; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hZ_card
    have hlen_ext : (boolChainOfCoords x S.toList).length = k + 2 := by simp [hS_card]
    have hchain_ext := isCubeChain_boolChainOfCoords S.nodup_toList fun j hj ↦
      (Finset.mem_filter.mp (hS_sub (Finset.mem_toList.mp hj))).2
    have h0_ext : (boolChainOfCoords x S.toList)[0]'(by omega) = x := by
      rw [← List.head_eq_getElem_zero (boolChainOfCoords_ne_nil _ _), head_boolChainOfCoords]
    let γ := (boolChainOfCoords x S.toList).take (k + 1)
    have hlen_γ : γ.length = k + 1 := by simp [γ, hlen_ext]
    have hchain : IsCubeChain 1 n γ := isCubeChain_iff.mpr ⟨by intro h; simp [h] at hlen_γ,
      fun i hi ↦ by
        simp only [γ, List.getElem_take]; exact (isCubeChain_iff.mp hchain_ext).2 i (by omega)⟩
    obtain ⟨_, huB', huγ⟩ := htight γ (mem_boolChainFamilyFinset.mpr
      (isInBoolChainFamily_iff.mpr ⟨hchain, Or.inl hlen_γ⟩))
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem huγ
    have ht_eq : γ[t] = (boolChainOfCoords x S.toList)[t]'(by omega) := List.getElem_take
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rwa [ht_eq, h0_ext] at huB'
    · exfalso; let y := (boolChainOfCoords x S.toList)[k + 1]'(by omega)
      have hy_sum : coordSum y = m₀ - r * (k + 1) := by
        have := isCubeChain_bool_coordSum_getElem hchain_ext (k + 1) (by omega)
        rw [h0_ext, hx] at *; dsimp [y]; omega
      have hyB' : y ∈ B' := ih (by omega) (mem_cubeLayer.mpr hy_sum)
      have hle_ty : γ[t] ≤ y :=
        ht_eq ▸ isCubeChain_bool_le_getElem hchain_ext (by omega) (by omega)
      have hct : coordSum (γ[t]) = coordSum x + t := by
        rw [ht_eq, isCubeChain_bool_coordSum_getElem hchain_ext t (by omega), h0_ext]
      have : strictDiffCount (γ[t]) y ≤ k := by
        rw [(strictDiffCount_bool_of_le hle_ty).2, hy_sum, hct, hx]; omega
      have hne_ty : γ[t] ≠ y := fun heq ↦ by rw [heq, hy_sum, hx] at hct; omega
      have := (isBoundedWidthAntichain_iff.mp hB') (γ[t]) huB' y hyB' hne_ty hle_ty; omega
private theorem odd_middle_swap_connectivity {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    {B' : Finset (Fin n → Fin 2)} (hB' : IsBoundedWidthAntichain 1 n k B')
    (htight : ∀ γ ∈ boolChainFamilyFinset n k, ∃ x ∈ B', x ∈ γ)
    {x₀ : Fin n → Fin 2} (hx₀B' : x₀ ∈ B') (hx₀L : x₀ ∈ cubeLayer 1 n (n / 2)) :
    cubeLayer 1 n (n / 2) ⊆ B' := by
  suffices hstep_ind : ∀ c : ℕ, ∀ x ∈ cubeLayer 1 n (n / 2), x ∈ B' →
      ∀ y ∈ cubeLayer 1 n (n / 2), #(Finset.univ.filter fun i : Fin n ↦ x i = 0 ∧ y i = 1) = c →
        y ∈ B' from fun y hy ↦ hstep_ind _ x₀ hx₀L hx₀B' y hy rfl
  have hlayer_sub {u v : Fin n → Fin 2} (hu : u ∈ cubeLayer 1 n (n / 2))
      (hv : v ∈ cubeLayer 1 n (n / 2)) (hsub : ∀ i : Fin n, u i = 1 → v i = 1) : u = v := by
    refine (boolCubeOrderIsoFinset n).injective (Finset.eq_of_subset_of_card_le
      (fun i hi ↦ mem_boolCubeOrderIsoFinset.mpr
        (hsub i (mem_boolCubeOrderIsoFinset.mp hi))) ?_)
    rw [← coordSum_bool_eq_card_support, ← coordSum_bool_eq_card_support,
      mem_cubeLayer.mp hu, mem_cubeLayer.mp hv]
  intro c; induction c with
  | zero =>
    intro x hxL hxB' y hyL hc0
    exact (hlayer_sub hyL hxL fun i hi ↦ (bool_eq_zero_or_one (x i)).resolve_left fun hx0 ↦
      Finset.notMem_empty i (Finset.card_eq_zero.mp hc0 ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx0, hi⟩)) ▸ hxB'
  | succ c ih =>
    intro x hxL hxB' y hyL hc; let D := Finset.univ.filter fun i : Fin n ↦ x i = 0 ∧ y i = 1
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by dsimp [D]; omega : 0 < #D)
    obtain ⟨_, hxj₁, hyj₁⟩ := Finset.mem_filter.mp hj₁
    have hex_j₀ : ∃ j₀ : Fin n, x j₀ = 1 ∧ y j₀ = 0 := by
      by_contra hall; push Not at hall
      have heq := hlayer_sub hxL hyL fun i hi ↦
        (bool_eq_zero_or_one (y i)).resolve_left (hall i hi)
      rw [heq, hyj₁] at hxj₁; exact absurd hxj₁ (by decide)
    rcases hex_j₀ with ⟨j₀, hxj₀, hyj₀⟩
    have hj₀_ne_j₁ : j₀ ≠ j₁ := fun h ↦ by rw [h, hxj₁] at hxj₀; exact absurd hxj₀ (by decide)
    let z := Function.update x j₁ 1; let x' := Function.update z j₀ 0
    have hstep_xz : CubeStep x z := cubeStep_iff.mpr ⟨j₁, cubeStepAt_iff.mpr
      ⟨fun i hi ↦ by simp [z, Function.update_of_ne hi], by simp [z, hxj₁]⟩⟩
    have hz_not : z ∉ B' := fun hzB' ↦ by
      obtain ⟨hle, hne, hsum⟩ := cubeStep_bool_props hstep_xz
      have hcnt : strictDiffCount x z = 1 := by
        rw [(strictDiffCount_bool_of_le hle).2, hsum]; omega
      have := (isBoundedWidthAntichain_iff.mp hB') x hxB' z hzB' hne hle; omega
    have hstep_x'z : CubeStep x' z := cubeStep_iff.mpr ⟨j₀, cubeStepAt_iff.mpr
      ⟨fun i hi ↦ by simp [x', Function.update_of_ne hi],
        by simp [x', z, Function.update_of_ne hj₀_ne_j₁, hxj₀]⟩⟩
    obtain ⟨t, rfl⟩ := hn; have hzL : z ∈ cubeLayer 1 (2 * t + 1) ((2 * t + 1 + 1) / 2) := by
      rw [mem_cubeLayer, (cubeStep_bool_props hstep_xz).2.2, mem_cubeLayer.mp hxL]; omega
    have hx'L : x' ∈ cubeLayer 1 (2 * t + 1) ((2 * t + 1) / 2) := by
      have := (cubeStep_bool_props hstep_x'z).2.2; have := mem_cubeLayer.mp hzL
      rw [mem_cubeLayer]; omega
    obtain ⟨_, hwB', hw_mem⟩ :=
      htight [x', z] (pair_mem_boolChainFamilyFinset ⟨t, rfl⟩ hk hx'L hzL hstep_x'z)
    have hx'B' : x' ∈ B' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
      exact hw_mem.elim (· ▸ hwB') fun h ↦ absurd (h ▸ hwB') hz_not
    have hc' : #(Finset.univ.filter fun i : Fin (2 * t + 1) ↦ x' i = 0 ∧ y i = 1) = c := by
      rw [show (Finset.univ.filter fun i : Fin (2 * t + 1) ↦ x' i = 0 ∧ y i = 1) = D.erase j₁ by
        ext i; simp only [D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hij₁ : i = j₁
        · subst hij₁; simp [x', z, hj₀_ne_j₁.symm]
        · exact (eq_or_ne i j₀).elim (fun h ↦ by subst h; simp [hyj₀])
            fun hij₀ ↦ by simp [hij₁, x', z, Function.update_of_ne hij₀],
        Finset.card_erase_of_mem hj₁]; dsimp [D] at hc ⊢; omega
    exact ih x' hx'L hx'B' y hyL hc'
/-- Positive chain weights on $\mathcal{C}$ with induced weight $1$ force extremal sets. -/
theorem bool_eq_optimal_of_pos_weights {n k : ℕ} (hk : 1 ≤ k) {w : List (Fin n → Fin 2) → ℚ}
    (hw_pos : ∀ γ ∈ boolChainFamilyFinset n k, 0 < w γ)
    (hw_sum : ∀ x : Fin n → Fin 2,
      (∑ γ ∈ (boolChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    {B' : Finset (Fin n → Fin 2)} (hB' : IsBoundedWidthAntichain 1 n k B')
    (hcard : #B' = #(boolOptimalFloor n k)) :
    B' = boolOptimalFloor n k ∨ B' = boolOptimalCeil n k := by
  have htight : ∀ γ ∈ boolChainFamilyFinset n k, ∃ x ∈ B', x ∈ γ := fun γ hγ ↦ by
    have heq_sum : ∑ δ ∈ boolChainFamilyFinset n k, (#(B'.filter (· ∈ δ)) : ℚ) * w δ =
        ∑ δ ∈ boolChainFamilyFinset n k, w δ := by
      have h1 := sum_card_filter_mul_boolWeight hw_sum B'
      rw [hcard, sum_card_filter_mul_boolWeight hw_sum (boolOptimalFloor n k)] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun δ hδ ↦ by
        rw [card_filter_boolOptimalFloor_mem_chain hδ, Nat.cast_one, one_mul])
    have hterm_le (δ : List (Fin n → Fin 2)) (hδ : δ ∈ boolChainFamilyFinset n k) :
        (#(B'.filter (· ∈ δ)) : ℚ) * w δ ≤ w δ := by
      simpa using mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_mem_boolChain_le_one hB' hδ :
          (#(B'.filter (· ∈ δ)) : ℚ) ≤ 1) (hw_pos δ hδ).le
    have hc1 : (#(B'.filter (· ∈ γ)) : ℚ) = 1 := mul_right_cancel₀ (hw_pos γ hγ).ne'
      (by simpa using (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq_sum γ hγ)
    have : #(B'.filter (· ∈ γ)) = 1 := by exact_mod_cast hc1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(B'.filter (· ∈ γ)))
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have htight_compl : ∀ γ ∈ boolChainFamilyFinset n k, ∃ x ∈ B'.image complBool, x ∈ γ :=
    fun γ hγ ↦ by
      obtain ⟨x, hxB', hx_mem⟩ :=
        htight (γ.reverse.map complBool) (reverse_map_complBool_mem_boolChainFamilyFinset hγ)
      obtain ⟨y, hy_rev, hy_eq⟩ := List.mem_map.mp hx_mem
      exact ⟨y, complBool_involutive y ▸ hy_eq ▸ Finset.mem_image_of_mem _ hxB',
        List.mem_reverse.mp hy_rev⟩
  have hfinish (m₀ : ℕ) (hm₀ : m₀ ≤ n) (hmid : cubeLayer 1 n m₀ ⊆ B')
      (hc : #(modSumLayer 1 n (k + 1) m₀) = #(boolOptimalFloor n k)) :
      B' = modSumLayer 1 n (k + 1) m₀ := by
    have hmid_c : cubeLayer 1 n (n - m₀) ⊆ B'.image complBool := fun x hx ↦ by
      have hx' : complBool x ∈ cubeLayer 1 n m₀ := by
        rw [mem_cubeLayer, coordSum_complBool, mem_cubeLayer.mp hx]; omega
      exact complBool_involutive x ▸ Finset.mem_image_of_mem _ (hmid hx')
    have hdown := propagate_down_boolChain hk hm₀ hB' htight hmid
    have hup := propagate_down_boolChain hk (Nat.sub_le n m₀)
      (isBoundedWidthAntichain_image_complBool hB') htight_compl hmid_c
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by omega)).symm
    rw [mem_modSumLayer] at hx; have hle_n := coordSum_bool_le x
    by_cases hle : coordSum x ≤ m₀
    · obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).mp hx
      exact hdown r (by rw [mul_comm]; omega) (mem_cubeLayer.mpr (by rw [mul_comm]; omega))
    · obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hx.symm
      have hcx : complBool x ∈ cubeLayer 1 n (n - m₀ - r * (k + 1)) := by
        rw [mem_cubeLayer, coordSum_complBool, mul_comm]; omega
      obtain ⟨y, hyB', hy_eq⟩ := Finset.mem_image.mp (hup r (by rw [mul_comm]; omega) hcx)
      exact complBool_injective hy_eq ▸ hyB'
  rcases Nat.even_or_odd n with hn_even | ⟨t, rfl⟩
  · left; rw [boolOptimalFloor_def]; refine hfinish (n / 2) (Nat.div_le_self n 2)
      (fun x hx ↦ ?_) (boolOptimalFloor_def n k ▸ rfl)
    obtain ⟨y, hyB', hy_mem⟩ := htight [x] (singleton_mem_boolChainFamilyFinset hn_even hk hx)
    exact (List.mem_singleton.mp hy_mem) ▸ hyB'
  · have hn_odd : Odd (2 * t + 1) := ⟨t, rfl⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
      (card_cubeLayer_bool (2 * t + 1) ((2 * t + 1) / 2) ▸ Nat.choose_pos (Nat.div_le_self _ 2))
    obtain ⟨j₀, hxj₀_mem⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ.filter fun j ↦ x₀ j = 0)
      by rw [card_filter_zero_bool, mem_cubeLayer.mp hx₀]; omega)
    let y₀ := Function.update x₀ j₀ 1
    have hstep₀ : CubeStep x₀ y₀ := cubeStep_iff.mpr ⟨j₀, cubeStepAt_iff.mpr
      ⟨fun i hi ↦ by simp [y₀, Function.update_of_ne hi],
        by simp [y₀, (Finset.mem_filter.mp hxj₀_mem).2]⟩⟩
    have hy₀ : y₀ ∈ cubeLayer 1 (2 * t + 1) ((2 * t + 1 + 1) / 2) := by
      rw [mem_cubeLayer, (cubeStep_bool_props hstep₀).2.2, mem_cubeLayer.mp hx₀]; omega
    obtain ⟨u₀, hu₀B', hu₀_mem⟩ :=
      htight [x₀, y₀] (pair_mem_boolChainFamilyFinset hn_odd hk hx₀ hy₀ hstep₀)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu₀_mem
    rcases hu₀_mem with rfl | rfl
    · left; exact boolOptimalFloor_def _ k ▸ hfinish _ (Nat.div_le_self _ 2)
        (odd_middle_swap_connectivity hn_odd hk hB' htight hu₀B' hx₀)
        (boolOptimalFloor_def _ k ▸ rfl)
    · right; have hcy₀ : complBool y₀ ∈ cubeLayer 1 (2 * t + 1) ((2 * t + 1) / 2) := by
        rw [mem_cubeLayer, coordSum_complBool, mem_cubeLayer.mp hy₀]; omega
      have hmid_c := odd_middle_swap_connectivity hn_odd hk
        (isBoundedWidthAntichain_image_complBool hB') htight_compl
        (Finset.mem_image_of_mem _ hu₀B') hcy₀
      refine boolOptimalCeil_def _ k ▸ hfinish _ (by omega) (fun x hx ↦ ?_)
        (boolOptimalCeil_def _ k ▸ card_boolOptimalCeil_eq_floor _ k)
      have hcx : complBool x ∈ cubeLayer 1 (2 * t + 1) ((2 * t + 1) / 2) := by
        rw [mem_cubeLayer, coordSum_complBool, mem_cubeLayer.mp hx]; omega
      obtain ⟨z, hzB', hz_eq⟩ := Finset.mem_image.mp (hmid_c hcx)
      exact complBool_injective hz_eq ▸ hzB'

/-! ### Recursive layer weights $W(m)$, canonical orbits, and induced weight $1$ -/

private def orbitFlip (n k i : ℕ) : ℕ := if n ≤ 2 * i + k ∧ 2 * i ≤ n then i else n - i
private theorem orbitFlip_props {n k i t : ℕ} (hi : i ≤ n) (ht : t ≤ n)
    (horb : 2 * i ≤ n ∨ n + k < 2 * i) :
    orbitFlip n k i ≤ n ∧ (2 * orbitFlip n k i ≤ n ∨ n + k < 2 * orbitFlip n k i) ∧
      orbitFlip n k (orbitFlip n k i) = i ∧
      Int.natAbs (2 * (orbitFlip n k i : ℤ) - (n : ℤ)) = Int.natAbs (2 * (i : ℤ) - (n : ℤ)) ∧
      (boolOrbitCovers n k (orbitFlip n k i) (n - t) ↔ boolOrbitCovers n k i t) := by
  by_cases hsymm : n ≤ 2 * i + k ∧ 2 * i ≤ n
  · have hf : orbitFlip n k i = i := by simp [orbitFlip, hsymm]
    rw [hf, hf, boolOrbitCovers_iff, boolOrbitCovers_iff]
    exact ⟨hi, Or.inl hsymm.2, rfl, rfl, by omega⟩
  · have hf : orbitFlip n k i = n - i := by simp [orbitFlip, hsymm]
    have hnot2 : ¬ (n ≤ 2 * (n - i) + k ∧ 2 * (n - i) ≤ n) := by omega
    have hf2 : orbitFlip n k (n - i) = i := by simp [orbitFlip, hnot2]; omega
    rw [hf, hf2, boolOrbitCovers_iff, boolOrbitCovers_iff]
    exact ⟨Nat.sub_le n i, by omega, rfl, by omega, by omega⟩
private theorem sum_orbitFlip_eq {n k t : ℕ} (ht : t ≤ n) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i : ℕ, i ≤ n → P (Int.natAbs (2 * (i : ℤ) - (n : ℤ))) →
      boolLayerWeightW n k ((n - i : ℕ) : ℤ) = boolLayerWeightW n k (i : ℤ)) :
    (∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ ↦ P (Int.natAbs (2 * (i : ℤ) - (n : ℤ))) ∧
        (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i t), boolLayerWeightW n k (i : ℤ)) =
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ ↦ P (Int.natAbs (2 * (i : ℤ) - (n : ℤ))) ∧
        (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i (n - t)),
      boolLayerWeightW n k (i : ℤ) := by
  refine Finset.sum_bij (fun i _ ↦ orbitFlip n k i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hp := orbitFlip_props (Nat.lt_succ_iff.mp hi.1) ht hi.2.2.1
    exact ⟨Nat.lt_succ_of_le hp.1, hp.2.2.2.1.symm ▸ hi.2.1, hp.2.1, hp.2.2.2.2.mpr hi.2.2.2⟩
  · intro i hi j hj hij; rw [Finset.mem_filter, Finset.mem_range] at hi hj
    rw [← (orbitFlip_props (Nat.lt_succ_iff.mp hi.1) ht hi.2.2.1).2.2.1, hij,
      (orbitFlip_props (Nat.lt_succ_iff.mp hj.1) ht hj.2.2.1).2.2.1]
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
    have hp := orbitFlip_props (Nat.lt_succ_iff.mp hj.1) (Nat.sub_le n t) hj.2.2.1
    have hcov := hp.2.2.2.2; rw [Nat.sub_sub_self ht] at hcov
    exact ⟨orbitFlip n k j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hp.1), hp.2.2.2.1.symm ▸ hj.2.1, hp.2.1, hcov.mpr hj.2.2.2⟩, hp.2.2.1⟩
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi; dsimp [orbitFlip]
    split_ifs <;> [rfl; exact (hP i (Nat.lt_succ_iff.mp hi.1) hi.2.1).symm]
/-- Reflection symmetry $W(n - m) = W(m)$ of `boolLayerWeightW`. -/
theorem boolLayerWeightW_symm (n k : ℕ) (m : ℤ) :
    boolLayerWeightW n k ((n : ℤ) - m) = boolLayerWeightW n k m := by
  by_cases h : m < 0 ∨ (n : ℤ) < m
  · exact h.elim
      (fun hm ↦ by rw [boolLayerWeightW_of_neg hm, boolLayerWeightW_of_gt (by omega)])
      fun hm ↦ by rw [boolLayerWeightW_of_gt hm, boolLayerWeightW_of_neg (by omega)]
  · suffices hind : ∀ d t : ℕ, t ≤ n → n - Int.natAbs (2 * (t : ℤ) - (n : ℤ)) = d →
        boolLayerWeightW n k ((n - t : ℕ) : ℤ) = boolLayerWeightW n k (t : ℤ) by
      rw [(by omega : (n : ℤ) - m = ((n - m.toNat : ℕ) : ℤ)),
        (Int.toNat_of_nonneg (by omega) : (m.toNat : ℤ) = m).symm]
      exact hind _ m.toNat (by omega) rfl
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t ht hd
      rw [boolLayerWeightW_eq_of_mem (Nat.sub_le n t), boolLayerWeightW_eq_of_mem ht,
        Nat.choose_symm ht]; congr 1
      rw [show Int.natAbs (2 * ((n - t : ℕ) : ℤ) - (n : ℤ)) = Int.natAbs (2 * (t : ℤ) - (n : ℤ))
        by omega]
      exact (sum_orbitFlip_eq ht (P := fun a ↦ Int.natAbs (2 * (t : ℤ) - (n : ℤ)) < a)
        fun i hi_le hlt ↦ ih _ (by omega) i hi_le rfl).symm
/-- Total weight of all canonical orbits covering layer $m \le n$ equals $\binom{n}{m}$. -/
theorem sum_boolOrbitCovers_boolLayerWeightW {n k m : ℕ} (hm : m ≤ n) :
    (∑ i ∈ (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i m),
      boolLayerWeightW n k (i : ℤ)) = (n.choose m : ℤ) := by
  have hmain (t : ℕ) (ht : t ≤ n) (horb : 2 * t ≤ n ∨ n + k < 2 * t) :
      (∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i t),
        boolLayerWeightW n k (i : ℤ)) = (n.choose t : ℤ) := by
    let S := (Finset.range (n + 1)).filter
      fun i : ℕ ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ht), horb, by rw [boolOrbitCovers_iff]; omega⟩ : t ∈ S),
      show S.erase t = (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ Int.natAbs (2 * (t : ℤ) - (n : ℤ)) < Int.natAbs (2 * (i : ℤ) - (n : ℤ)) ∧
          (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i t) by
        ext i; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range,
          boolOrbitCovers_iff]; omega, boolLayerWeightW_eq_of_mem ht]; ring
  by_cases horb : 2 * m ≤ n ∨ n + k < 2 * m
  · exact hmain m hm horb
  · rw [← Nat.choose_symm hm, ← hmain (n - m) (Nat.sub_le n m) (by omega)]
    simpa using sum_orbitFlip_eq hm (P := fun _ ↦ True) fun i hi_le _ ↦ by
      rw [Int.ofNat_sub hi_le, boolLayerWeightW_symm]
/-- Canonical orbit index of a nonempty Boolean chain $\gamma$ ($|x_1|$ if
$|x_1| + |x_l| \le n$, else $|x_l|$). -/
def boolChainCanonIndex (n : ℕ) (γ : List (Fin n → Fin 2)) : ℕ :=
  if hne : γ ≠ [] then
    if coordSum (γ.head hne) + coordSum (γ.getLast hne) ≤ n then coordSum (γ.head hne)
    else coordSum (γ.getLast hne) else 0
/-- Canonical orbit of chains in `boolChainFamilyFinset n k` with canonical index $i$. -/
noncomputable def boolChainOrbit (n k i : ℕ) : Finset (List (Fin n → Fin 2)) :=
  (boolChainFamilyFinset n k).filter fun γ ↦ boolChainCanonIndex n γ = i
theorem mem_boolChainOrbit {n k i : ℕ} {γ : List (Fin n → Fin 2)} :
    γ ∈ boolChainOrbit n k i ↔ γ ∈ boolChainFamilyFinset n k ∧ boolChainCanonIndex n γ = i :=
  Finset.mem_filter
private theorem boolChainCanonIndex_props {n k : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) :
    let i := boolChainCanonIndex n γ
    i ≤ n ∧ (2 * i ≤ n ∨ n + k < 2 * i) ∧
      ∀ m ≤ n, (∃ x ∈ γ, coordSum x = m) ↔ boolOrbitCovers n k i m := by
  obtain ⟨hchain, hfam⟩ := isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hγ)
  have hne := isCubeChain_bool_ne_nil hchain
  have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
  let a := coordSum (γ[0]'hpos); let b := coordSum (γ[γ.length - 1]'(by omega))
  have ha_eq : coordSum (γ.head hne) = a := by rw [List.head_eq_getElem_zero]
  have hb_eq : coordSum (γ.getLast hne) = b := by rw [List.getLast_eq_getElem]
  have hb_len : b = a + (γ.length - 1) := isCubeChain_bool_coordSum_getElem hchain _ (by omega)
  have hb_le_n : b ≤ n := coordSum_bool_le _
  have hrange_mem : ∀ m : ℕ, (∃ x ∈ γ, coordSum x = m) ↔ a ≤ m ∧ m ≤ b := fun m ↦ by
    refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ⟨γ[m - a]'(by omega), List.getElem_mem (by omega), ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have := isCubeChain_bool_coordSum_getElem hchain t ht
      change a ≤ coordSum (γ[t]) ∧ coordSum (γ[t]) ≤ b; omega
    · rw [isCubeChain_bool_coordSum_getElem hchain (m - a) (by omega)]; change a + (m - a) = m
      omega
  dsimp only; rw [boolChainCanonIndex, dite_eq_left_of_eq_true (eq_true hne), ha_eq, hb_eq]
  split_ifs with hab
  · refine ⟨by omega, Or.inl (by omega), fun m _ ↦ ?_⟩; rw [hrange_mem, boolOrbitCovers_iff]
    exact hfam.elim (fun _ ↦ by omega) fun ⟨hs, _⟩ ↦ by
      have hsum := (isSymmetricCubeChain_iff.mp hs).2; rw [ha_eq, hb_eq] at hsum; omega
  · rcases hfam with hlen | ⟨hsymm, _⟩
    · refine ⟨hb_le_n, Or.inr (by omega), fun m _ ↦ ?_⟩
      rw [hrange_mem, boolOrbitCovers_iff]; omega
    · obtain ⟨_, hsum⟩ := isSymmetricCubeChain_iff.mp hsymm; rw [ha_eq, hb_eq] at hsum; omega
private theorem boolChainOrbit_nonempty {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    (horb : 2 * i ≤ n ∨ n + k < 2 * i) : (boolChainOrbit n k i).Nonempty := by
  let a := if 2 * i ≤ n then i else i - k; let len := if 2 * i ≤ n then min k (n - 2 * i) else k
  have ha_le : a + len ≤ n := by dsimp [a, len]; split_ifs <;> omega
  obtain ⟨x₀, hx₀⟩ :=
    Finset.card_pos.mp (card_cubeLayer_bool n a ▸ Nat.choose_pos (by omega : a ≤ n))
  have hZ : len ≤ #(Finset.univ.filter fun j : Fin n ↦ x₀ j = 0) := by
    rw [card_filter_zero_bool, mem_cubeLayer.mp hx₀]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hZ
  let γ := boolChainOfCoords x₀ S.toList
  have hchain := isCubeChain_boolChainOfCoords S.nodup_toList fun j hj ↦
    (Finset.mem_filter.mp (hS_sub (Finset.mem_toList.mp hj))).2
  have hne := boolChainOfCoords_ne_nil x₀ S.toList
  have hlen_γ : γ.length = len + 1 := by simp [γ, hS_card]
  have hhead : coordSum (γ.head hne) = a := by rw [head_boolChainOfCoords, mem_cubeLayer.mp hx₀]
  have hlast : coordSum (γ.getLast hne) = a + len := by
    have hlt_len : γ.length - 1 < (boolChainOfCoords x₀ S.toList).length := by simp [γ]
    rw [List.getLast_eq_getElem,
      isCubeChain_bool_coordSum_getElem hchain (γ.length - 1) hlt_len,
      show γ[0]'(by omega) = x₀ by rw [← List.head_eq_getElem_zero hne, head_boolChainOfCoords],
      mem_cubeLayer.mp hx₀]; omega
  refine ⟨γ, mem_boolChainOrbit.mpr ⟨mem_boolChainFamilyFinset.mpr
    (isInBoolChainFamily_iff.mpr ⟨hchain, ?_⟩), ?_⟩⟩
  · by_cases hlow : 2 * i ≤ n
    · refine (le_or_gt k (n - 2 * i)).elim
        (fun _ ↦ Or.inl (by dsimp [len] at hlen_γ; split_ifs at hlen_γ; omega))
        fun _ ↦ Or.inr ⟨isSymmetricCubeChain_iff.mpr
          ⟨hne, by rw [hhead, hlast]; dsimp [a, len]; split_ifs; omega⟩,
          by dsimp [len] at hlen_γ; split_ifs at hlen_γ; omega⟩
    · exact Or.inl (by dsimp [len] at hlen_γ; split_ifs at hlen_γ; omega)
  · rw [boolChainCanonIndex, dite_eq_left_of_eq_true (eq_true hne), hhead, hlast]
    dsimp [a, len]; split_ifs <;> omega
private def permBool {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun j ↦ x (σ j)
private theorem coordSum_permBool {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    coordSum (permBool σ x) = coordSum x :=
  (coordSum_apply (permBool σ x)).symm ▸ (coordSum_apply x).symm ▸
    Equiv.sum_comp σ fun j ↦ (x j).val
private theorem map_permBool_mem_boolChainOrbit {n k i : ℕ} (σ : Equiv.Perm (Fin n))
    {γ : List (Fin n → Fin 2)} (hγ : γ ∈ boolChainOrbit n k i) :
    γ.map (permBool σ) ∈ boolChainOrbit n k i := by
  obtain ⟨hfam_mem, hcanon⟩ := mem_boolChainOrbit.mp hγ
  obtain ⟨hchain, hfam⟩ := isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hfam_mem)
  have hne0 := isCubeChain_bool_ne_nil hchain; have hsteps := (isCubeChain_iff.mp hchain).2
  have hne : γ.map (permBool σ) ≠ [] := by simp [hne0]
  have hchain' : IsCubeChain 1 n (γ.map (permBool σ)) := isCubeChain_iff.mpr ⟨hne, fun t ht ↦ by
    simp only [List.length_map, List.getElem_map] at ht ⊢
    obtain ⟨j, hs⟩ := cubeStep_iff.mp (hsteps t ht); obtain ⟨hoff, hj⟩ := cubeStepAt_iff.mp hs
    exact cubeStep_iff.mpr ⟨σ.symm j, cubeStepAt_iff.mpr
      ⟨fun c hc ↦ hoff (σ c) fun heq ↦ hc (σ.symm_apply_apply c ▸ heq ▸ rfl),
        by dsimp [permBool]; rw [σ.apply_symm_apply, hj]⟩⟩⟩
  have hhead : coordSum ((γ.map (permBool σ)).head hne) = coordSum (γ.head hne0) := by
    rw [List.head_map, coordSum_permBool]
  have hlast : coordSum ((γ.map (permBool σ)).getLast hne) = coordSum (γ.getLast hne0) := by
    rw [List.getLast_map, coordSum_permBool]
  refine mem_boolChainOrbit.mpr ⟨mem_boolChainFamilyFinset.mpr (isInBoolChainFamily_iff.mpr
    ⟨hchain', hfam.imp (fun hlen ↦ by simp [hlen]) fun ⟨hsymm, hlt⟩ ↦
      ⟨isSymmetricCubeChain_iff.mpr ⟨hne, by
        rw [hhead, hlast]; exact (isSymmetricCubeChain_iff.mp hsymm).2⟩, by simp [hlt]⟩⟩), ?_⟩
  rw [boolChainCanonIndex, dite_eq_left_of_eq_true (eq_true hne), hhead, hlast]
  rwa [boolChainCanonIndex, dite_eq_left_of_eq_true (eq_true hne0)] at hcanon
private theorem exists_permBool_eq_of_coordSum_eq {n : ℕ} {x y : Fin n → Fin 2}
    (hxy : coordSum x = coordSum y) : ∃ σ : Equiv.Perm (Fin n), permBool σ x = y := by
  let Sx := boolCubeOrderIsoFinset n x; let Sy := boolCubeOrderIsoFinset n y
  have hcard1 : Fintype.card Sx = Fintype.card Sy := by
    rw [Fintype.card_coe, Fintype.card_coe, ← coordSum_bool_eq_card_support,
      ← coordSum_bool_eq_card_support, hxy]
  have hcard0 : Fintype.card (Sxᶜ : Finset (Fin n)) = Fintype.card (Syᶜ : Finset (Fin n)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      ← coordSum_bool_eq_card_support, ← coordSum_bool_eq_card_support, hxy]
  let e₁ := Fintype.equivOfCardEq hcard1; let e₀ := Fintype.equivOfCardEq hcard0
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦
        if h : j ∈ Sy then (e₁.symm ⟨j, h⟩).1 else (e₀.symm ⟨j, Finset.mem_compl.mpr h⟩).1
      invFun := fun j ↦ if h : j ∈ Sx then (e₁ ⟨j, h⟩).1 else (e₀ ⟨j, Finset.mem_compl.mpr h⟩).1
      left_inv := fun j ↦ if hj : j ∈ Sy then by simp [hj, (e₁.symm ⟨j, hj⟩).2]
        else by simp [hj, Finset.mem_compl.mp (e₀.symm ⟨j, Finset.mem_compl.mpr hj⟩).2]
      right_inv := fun j ↦ if hj : j ∈ Sx then by simp [hj, (e₁ ⟨j, hj⟩).2]
        else by simp [hj, Finset.mem_compl.mp (e₀ ⟨j, Finset.mem_compl.mpr hj⟩).2] }
  refine ⟨σ, funext fun j ↦ ?_⟩; dsimp [permBool, σ]; by_cases hj : j ∈ Sy
  · rw [dite_eq_left_of_eq_true (eq_true hj)]
    exact (mem_boolCubeOrderIsoFinset.mp (e₁.symm ⟨j, hj⟩).2).trans
      (mem_boolCubeOrderIsoFinset.mp hj).symm
  · have hm := Finset.mem_compl.mp (e₀.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
    rw [dite_eq_right_of_eq_false (eq_false hj)]
    exact ((bool_eq_zero_or_one (x _)).resolve_right (hm ∘ mem_boolCubeOrderIsoFinset.mpr)).trans
      ((bool_eq_zero_or_one (y j)).resolve_right (hj ∘ mem_boolCubeOrderIsoFinset.mpr)).symm
private theorem card_orbit_filter_mem_mul_choose {n k i : ℕ} (x : Fin n → Fin 2) :
    #((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) * n.choose (coordSum x) =
      if boolOrbitCovers n k i (coordSum x) then #(boolChainOrbit n k i) else 0 := by
  let m := coordSum x; have hm_le : m ≤ n := coordSum_bool_le x
  have hmap_cancel : ∀ (τ : Equiv.Perm (Fin n)) (γ : List (Fin n → Fin 2)),
      (γ.map (permBool τ)).map (permBool τ.symm) = γ := fun τ γ ↦ by
    rw [List.map_map,
      show permBool τ.symm ∘ permBool τ = id by funext z j; simp [permBool], List.map_id]
  have hconst : ∀ y ∈ cubeLayer 1 n m, #((boolChainOrbit n k i).filter (fun γ ↦ y ∈ γ)) =
      #((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) := fun y hy ↦ by
    obtain ⟨σ, rfl⟩ := exists_permBool_eq_of_coordSum_eq (mem_cubeLayer.mp hy).symm
    refine Finset.card_bij (fun γ _ ↦ γ.map (permBool σ.symm)) ?_ ?_ ?_
    · intro γ hγ; rw [Finset.mem_filter] at hγ ⊢
      refine ⟨map_permBool_mem_boolChainOrbit σ.symm hγ.1, ?_⟩
      rw [show x = permBool σ.symm (permBool σ x) by funext j; simp [permBool]]
      exact List.mem_map_of_mem hγ.2
    · intro γ₁ _ γ₂ _ heq; have h1 := hmap_cancel σ.symm γ₁; have h2 := hmap_cancel σ.symm γ₂
      simp only [Equiv.symm_symm] at h1 h2; rw [← h1, heq, h2]
    · intro δ hδ; rw [Finset.mem_filter] at hδ
      exact ⟨δ.map (permBool σ), Finset.mem_filter.mpr
        ⟨map_permBool_mem_boolChainOrbit σ hδ.1, List.mem_map_of_mem hδ.2⟩, hmap_cancel σ δ⟩
  have hsum_x : (∑ y ∈ cubeLayer 1 n m, #((boolChainOrbit n k i).filter (fun γ ↦ y ∈ γ))) =
      #((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) * n.choose m := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_cubeLayer_bool, mul_comm]
  rw [← hsum_x, show (∑ y ∈ cubeLayer 1 n m, #((boolChainOrbit n k i).filter (fun γ ↦ y ∈ γ))) =
    ∑ γ ∈ boolChainOrbit n k i, #((cubeLayer 1 n m).filter (fun y ↦ y ∈ γ)) by
      simp only [Finset.card_filter]; exact Finset.sum_comm]
  by_cases hcov : boolOrbitCovers n k i m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcov h, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hfam, hcanon⟩ := mem_boolChainOrbit.mp hγ
    have hp := boolChainCanonIndex_props hfam; dsimp only at hp; rw [hcanon] at hp
    obtain ⟨z, hzγ, hzm⟩ := (hp.2.2 m hm_le).mpr hcov
    have hchain := (isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hfam)).1
    refine Finset.card_eq_one.mpr ⟨z, Finset.ext fun w ↦ ?_⟩
    simp only [Finset.mem_filter, mem_cubeLayer, Finset.mem_singleton]
    refine ⟨fun ⟨hwm, hwγ⟩ ↦ ?_, fun hw ↦ hw ▸ ⟨hzm, hzγ⟩⟩
    obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem hwγ
    obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem hzγ
    have h1 := isCubeChain_bool_coordSum_getElem hchain t₁ ht₁
    have h2 := isCubeChain_bool_coordSum_getElem hchain t₂ ht₂; have ht_eq : t₁ = t₂ := by omega
    subst ht_eq; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcov]
    refine Finset.sum_eq_zero fun γ hγ ↦ Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_)
    obtain ⟨hfam, hcanon⟩ := mem_boolChainOrbit.mp hγ
    have hp := boolChainCanonIndex_props hfam; dsimp only at hp; rw [hcanon] at hp
    rw [Finset.mem_filter, mem_cubeLayer] at hz
    exact hcov ((hp.2.2 m hm_le).mp ⟨z, hz.2, hz.1⟩)
/-- Rational chain weight dividing $W(i)$ equally across `boolChainOrbit n k i`. -/
noncomputable def boolChainWeight (n k : ℕ) (γ : List (Fin n → Fin 2)) : ℚ := by
  classical exact if γ ∈ boolChainFamilyFinset n k then
    (boolLayerWeightW n k (boolChainCanonIndex n γ : ℤ) : ℚ) /
      (#(boolChainOrbit n k (boolChainCanonIndex n γ)) : ℚ) else 0
theorem boolChainWeight_of_mem {n k : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n k) :
    boolChainWeight n k γ = (boolLayerWeightW n k (boolChainCanonIndex n γ : ℤ) : ℚ) /
      (#(boolChainOrbit n k (boolChainCanonIndex n γ)) : ℚ) := by
  classical rw [boolChainWeight, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
/-- Every point $x \in \{0, 1\}^n$ has induced weight $1$ under `boolChainWeight n k`. -/
theorem sum_boolChainWeight_eq_one {n k : ℕ} (hk : k ≤ n) (x : Fin n → Fin 2) :
    (∑ γ ∈ (boolChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), boolChainWeight n k γ) = 1 := by
  let I := (Finset.range (n + 1)).filter fun i : ℕ ↦ 2 * i ≤ n ∨ n + k < 2 * i
  have hpart : (boolChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ) =
      I.biUnion (fun i ↦ (boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) := by
    ext γ
    simp only [I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_boolChainOrbit]
    exact ⟨fun ⟨hγ, hx⟩ ↦ ⟨_, ⟨Nat.lt_succ_of_le (boolChainCanonIndex_props hγ).1,
      (boolChainCanonIndex_props hγ).2.1⟩, ⟨hγ, rfl⟩, hx⟩, fun ⟨_, _, ⟨hγ, _⟩, hx⟩ ↦ ⟨hγ, hx⟩⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint
      (fun i ↦ (boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) := fun _ _ _ _ hij ↦
    Finset.disjoint_left.mpr fun _ hγi hγj ↦ hij
      ((mem_boolChainOrbit.mp (Finset.mem_filter.mp hγi).1).2.symm.trans
        (mem_boolChainOrbit.mp (Finset.mem_filter.mp hγj).1).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hchoose_pos : (0 : ℚ) < (n.choose (coordSum x) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (coordSum_bool_le x))
  have hterm : ∀ i ∈ I,
      (∑ γ ∈ (boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ), boolChainWeight n k γ) =
        (if boolOrbitCovers n k i (coordSum x) then (boolLayerWeightW n k (i : ℤ) : ℚ) else 0) *
          (n.choose (coordSum x) : ℚ)⁻¹ := fun i hi ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have horb_pos : (0 : ℚ) < (#(boolChainOrbit n k i) : ℚ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr (boolChainOrbit_nonempty hk (Nat.lt_succ_iff.mp hi.1) hi.2))
    rw [Finset.sum_congr rfl fun γ hγ ↦ by
      obtain ⟨hfam, hcanon⟩ := mem_boolChainOrbit.mp (Finset.mem_filter.mp hγ).1
      rw [boolChainWeight_of_mem hfam, hcanon], Finset.sum_const, nsmul_eq_mul]
    have hmul_id : (#((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) : ℚ) *
        (n.choose (coordSum x) : ℚ) =
        if boolOrbitCovers n k i (coordSum x) then (#(boolChainOrbit n k i) : ℚ) else 0 := by
      simpa using
        congrArg (Nat.cast : ℕ → ℚ) (card_orbit_filter_mem_mul_choose (k := k) (i := i) x)
    rw [← div_eq_mul_inv, eq_div_iff hchoose_pos.ne',
      show (#((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) : ℚ) *
        ((boolLayerWeightW n k (i : ℤ) : ℚ) / (#(boolChainOrbit n k i) : ℚ)) *
        (n.choose (coordSum x) : ℚ) =
        ((#((boolChainOrbit n k i).filter (fun γ ↦ x ∈ γ)) : ℚ) * (n.choose (coordSum x) : ℚ)) *
        ((boolLayerWeightW n k (i : ℤ) : ℚ) / (#(boolChainOrbit n k i) : ℚ)) by ring, hmul_id]
    split_ifs <;> [exact mul_div_cancel₀ _ horb_pos.ne'; ring]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_filter,
    show I.filter (fun i ↦ boolOrbitCovers n k i (coordSum x)) = (Finset.range (n + 1)).filter
      (fun i ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i (coordSum x)) by
      ext i; simp [I, and_assoc]]
  have hsum_q : (∑ i ∈ (Finset.range (n + 1)).filter
      (fun i ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i (coordSum x)),
      (boolLayerWeightW n k (i : ℤ) : ℚ)) = (n.choose (coordSum x) : ℚ) := by
    exact_mod_cast sum_boolOrbitCovers_boolLayerWeightW (k := k) (coordSum_bool_le x)
  rw [hsum_q, mul_inv_cancel₀ hchoose_pos.ne']

/-! ### Outer/inner recurrences, auxiliary sum $U(m)$, positivity, and $d = 1$ theorem -/

private theorem boolAuxU_of_neg {n k : ℕ} {m : ℤ} (hm : m < 0) : boolAuxU n k m = 0 := by
  rw [boolAuxU_def]; split_ifs <;> omega
private theorem boolAuxU_of_gt {n k : ℕ} {m : ℤ} (hm : (n : ℤ) < m) : boolAuxU n k m = 0 := by
  rw [boolAuxU_def]; split_ifs <;> omega
private theorem boolAuxU_symm_of_lt {n k t : ℕ} (ht : 2 * t < n) :
    boolAuxU n k ((n - t : ℕ) : ℤ) = boolAuxU n k (t : ℤ) := by
  rw [boolAuxU_def n k ((n - t : ℕ) : ℤ), ite_eq_left_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), boolAuxU_def n k (t : ℤ),
    ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  simp only [Int.toNat_natCast]; symm; refine Finset.sum_bij (fun i _ ↦ n - i) ?_
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega) ?_ ?_
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.sub_le n i⟩, Int.ofNat_sub (by omega : i ≤ n) ▸
      Int.ofNat_sub (by omega : t ≤ n) ▸ Int.ModEq.sub_left (n : ℤ) hi.2⟩
  · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hsub := Int.ModEq.sub_left (n : ℤ) hj.2
    rwa [Int.ofNat_sub (by omega : t ≤ n), show (n : ℤ) - ((n : ℤ) - (t : ℤ)) = (t : ℤ) by ring,
      ← Int.ofNat_sub hj.1.2] at hsub
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [← Nat.choose_symm (by omega : i ≤ n)]; rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_pos.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - i + 1 ≤ n) h,
        show n - i + 1 = n - (i - 1) by omega, ← Nat.choose_symm (by omega : i - 1 ≤ n)]
/-- Reflection symmetry $U(n - m) = U(m)$ of `boolAuxU`. -/
theorem boolAuxU_symm (n k : ℕ) (m : ℤ) : boolAuxU n k ((n : ℤ) - m) = boolAuxU n k m := by
  by_cases h : m < 0 ∨ (n : ℤ) < m
  · exact h.elim (fun hm ↦ by rw [boolAuxU_of_neg hm, boolAuxU_of_gt (by omega)])
      fun hm ↦ by rw [boolAuxU_of_gt hm, boolAuxU_of_neg (by omega)]
  · let t := m.toNat; have ht_le : t ≤ n := by omega
    rw [(by omega : (n : ℤ) - m = ((n - t : ℕ) : ℤ)),
      (Int.toNat_of_nonneg (by omega) : (t : ℤ) = m).symm]
    rcases lt_trichotomy (2 * t) n with hlt | heq | hgt
    · exact boolAuxU_symm_of_lt hlt
    · rw [(by omega : n - t = t)]
    · rw [← boolAuxU_symm_of_lt (n := n) (k := k) (t := n - t) (by omega),
        Nat.sub_sub_self ht_le]
/-- Lower-half recurrence $U(m) = \binom{n}{m} - \binom{n}{m - 1} + U(m - k - 1)$, $2 m \le n$. -/
theorem boolAuxU_lower_rec {n k m : ℕ} (hm : 2 * m ≤ n) :
    boolAuxU n k (m : ℤ) = (n.choose m : ℤ) - (if m = 0 then 0 else (n.choose (m - 1) : ℤ)) +
      boolAuxU n k ((m : ℤ) - (k : ℤ) - 1) := by
  rw [boolAuxU_def n k (m : ℤ), ite_eq_left_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega), Int.toNat_natCast]
  let q : ℤ := ((k + 1 : ℕ) : ℤ)
  let S := (Finset.range (m + 1)).filter fun i : ℕ ↦ ((i : ℤ) ≡ (m : ℤ) [ZMOD q])
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Int.ModEq.rfl⟩ : m ∈ S)]; congr 1
  by_cases hmk : k + 1 ≤ m
  · let m' := m - (k + 1)
    rw [(by omega : (m : ℤ) - (k : ℤ) - 1 = (m' : ℤ)), boolAuxU_def n k (m' : ℤ),
      ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), Int.toNat_natCast]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    have hmod_step : (m : ℤ) ≡ (m' : ℤ) [ZMOD q] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [q]; omega⟩
    refine ⟨fun ⟨hne, hlt, hmod⟩ ↦ ⟨?_, hmod.trans hmod_step⟩,
      fun ⟨hlt, hmod⟩ ↦ ⟨by omega, by omega, hmod.trans hmod_step.symm⟩⟩
    have hge : q ≤ (m : ℤ) - (i : ℤ) := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hmod)
    dsimp [q] at hge; omega
  · rw [boolAuxU_of_neg (by omega : (m : ℤ) - (k : ℤ) - 1 < 0)]
    refine Finset.sum_eq_zero fun i hi ↦ False.elim ?_
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hi
    have hge : q ≤ (m : ℤ) - (i : ℤ) := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hi.2.2)
    dsimp [q] at hge; omega
private theorem boolLayerWeightW_zero (n k : ℕ) : boolLayerWeightW n k 0 = 1 := by
  have hsum := sum_boolOrbitCovers_boolLayerWeightW (n := n) (k := k) (m := 0) (Nat.zero_le n)
  rw [show ((Finset.range (n + 1)).filter
      fun i : ℕ ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i 0) = {0} by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      boolOrbitCovers_iff]; omega] at hsum; simpa using hsum
private theorem boolLayerWeightW_lower_step {n k m : ℕ} (hm_pos : 1 ≤ m) (hm : 2 * m ≤ n) :
    boolLayerWeightW n k (m : ℤ) +
      (if n < 2 * m + k then boolLayerWeightW n k ((m + k : ℕ) : ℤ) else 0) =
      (n.choose m : ℤ) - (n.choose (m - 1) : ℤ) +
        boolLayerWeightW n k ((m : ℤ) - (k : ℤ) - 1) := by
  let Slow (t : ℕ) := (Finset.range (n + 1)).filter fun i : ℕ ↦ i ≤ t ∧ t ≤ i + k
  let Supp (t : ℕ) := (Finset.range (n + 1)).filter fun i : ℕ ↦ n + k < 2 * i ∧ i ≤ t + k
  have hsplit (t : ℕ) (ht : 2 * t ≤ n) : (∑ i ∈ Slow t, boolLayerWeightW n k (i : ℤ)) +
      (∑ i ∈ Supp t, boolLayerWeightW n k (i : ℤ)) = (n.choose t : ℤ) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_filter] at h1 h2; omega),
      show Slow t ∪ Supp t = (Finset.range (n + 1)).filter
        fun i : ℕ ↦ (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i t by
        ext i; simp only [Slow, Supp, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          boolOrbitCovers_iff]; omega]
    exact sum_boolOrbitCovers_boolLayerWeightW (by omega)
  have hlow_diff : (∑ i ∈ Slow m, boolLayerWeightW n k (i : ℤ)) -
      (∑ i ∈ Slow (m - 1), boolLayerWeightW n k (i : ℤ)) =
      boolLayerWeightW n k (m : ℤ) - boolLayerWeightW n k ((m : ℤ) - (k : ℤ) - 1) := by
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩ : m ∈ Slow m)]
    by_cases hkm : k ≤ m - 1
    · rw [show (Slow m).erase m = (Slow (m - 1)).erase (m - 1 - k) by
        ext i; simp only [Slow, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega,
        ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩ : m - 1 - k ∈ Slow (m - 1)),
        show ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) - 1 by omega]; ring
    · rw [show (Slow m).erase m = Slow (m - 1) by
        ext i; simp only [Slow, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega,
        boolLayerWeightW_of_neg (by omega : (m : ℤ) - (k : ℤ) - 1 < 0)]; ring
  have hupp_diff : (∑ i ∈ Supp m, boolLayerWeightW n k (i : ℤ)) -
      (∑ i ∈ Supp (m - 1), boolLayerWeightW n k (i : ℤ)) =
      if n < 2 * m + k then boolLayerWeightW n k ((m + k : ℕ) : ℤ) else 0 := by
    by_cases hcond : n < 2 * m + k ∧ m + k ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond.1 h, ← Finset.add_sum_erase _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩ : m + k ∈ Supp m),
        show (Supp m).erase (m + k) = Supp (m - 1) by
          ext i; simp only [Supp, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega]
      ring
    · rw [show Supp m = Supp (m - 1) by
        ext i; simp only [Supp, Finset.mem_filter, Finset.mem_range]; omega, sub_self]
      split_ifs <;> [exact (boolLayerWeightW_of_gt (by omega)).symm; rfl]
  have := hsplit m hm; have := hsplit (m - 1) (by omega); omega
/-- Outer lower recurrence $W(m) = \binom{n}{m} - \binom{n}{m - 1} + W(m - k - 1)$
($2 m + k \le n$). -/
theorem boolLayerWeightW_outer_lower_rec {n k m : ℕ} (hm : 2 * m + k ≤ n) :
    boolLayerWeightW n k (m : ℤ) = (n.choose m : ℤ) -
      (if m = 0 then 0 else (n.choose (m - 1) : ℤ)) +
      boolLayerWeightW n k ((m : ℤ) - (k : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, boolLayerWeightW_zero, boolLayerWeightW_of_neg (by omega)]; simp
  · have hstep := boolLayerWeightW_lower_step (n := n) (k := k) hm_pos (by omega)
    rw [ite_eq_right_iff.mpr (by omega), add_zero] at hstep; simpa [hm_pos.ne'] using hstep
/-- On every outer layer $m \le n$, `boolLayerWeightW n k m` equals `boolAuxU n k m`. -/
theorem boolLayerWeightW_eq_boolAuxU_of_outer {n k m : ℕ} (hm : m ≤ n)
    (hout : IsBoolOuterLayer n k m) : boolLayerWeightW n k (m : ℤ) = boolAuxU n k (m : ℤ) := by
  have hlow_eq : ∀ t : ℕ, 2 * t + k ≤ n →
      boolLayerWeightW n k (t : ℤ) = boolAuxU n k (t : ℤ) := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; rw [boolLayerWeightW_outer_lower_rec ht, boolAuxU_lower_rec (by omega)]; congr 1
      by_cases hkt : k + 1 ≤ t
      · rw [show (t : ℤ) - (k : ℤ) - 1 = ((t - (k + 1) : ℕ) : ℤ) by omega]
        exact ih (t - (k + 1)) (by omega) (by omega)
      · rw [boolLayerWeightW_of_neg (by omega), boolAuxU_of_neg (by omega)]
  rw [isBoolOuterLayer_iff] at hout; exact (le_or_gt (2 * m + k) n).elim (hlow_eq m) fun _ ↦ by
    rw [← boolLayerWeightW_symm, ← boolAuxU_symm, ← Int.ofNat_sub hm]
    exact hlow_eq _ (by omega)
/-- Strict positivity $0 < W(m)$ on every outer layer $0 \le m \le n$. -/
theorem boolLayerWeightW_outer_pos {n k m : ℕ} (hm : m ≤ n) (hout : IsBoolOuterLayer n k m) :
    0 < boolLayerWeightW n k (m : ℤ) := by
  have hlow_pos : ∀ t : ℕ, 2 * t + k ≤ n → 0 < boolLayerWeightW n k (t : ℤ) := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; rw [boolLayerWeightW_outer_lower_rec ht]
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [Nat.cast_zero, boolLayerWeightW_of_neg (by omega)]; simp
      · have := (Nat.choose_lt_choose_iff_natAbs_lt (n := n) (i := t) (j := t - 1)
          (by omega) (by omega)).mpr (by omega)
        have hrec_nn : 0 ≤ boolLayerWeightW n k ((t : ℤ) - (k : ℤ) - 1) := by
          by_cases hkt : k + 1 ≤ t
          · rw [show (t : ℤ) - (k : ℤ) - 1 = ((t - (k + 1) : ℕ) : ℤ) by omega]
            exact (ih (t - (k + 1)) (by omega) (by omega)).le
          · rw [boolLayerWeightW_of_neg (by omega)]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h htp.ne']; omega
  rw [isBoolOuterLayer_iff] at hout; exact (le_or_gt (2 * m + k) n).elim (hlow_pos m) fun _ ↦ by
    rw [← boolLayerWeightW_symm, ← Int.ofNat_sub hm]; exact hlow_pos (n - m) (by omega)
/-- Inner lower step $W(m + 1) = \binom{n}{m + 1} - \binom{n}{m} - W(m + 1 + k) + W(m - k)$. -/
theorem boolLayerWeightW_inner_succ {n k m : ℕ} (hm : 2 * (m + 1) ≤ n)
    (hinn : n < 2 * (m + 1) + k) :
    boolLayerWeightW n k ((m + 1 : ℕ) : ℤ) = (n.choose (m + 1) : ℤ) - (n.choose m : ℤ) -
      boolLayerWeightW n k ((m + 1 + k : ℕ) : ℤ) +
        boolLayerWeightW n k ((m : ℤ) - (k : ℤ)) := by
  have hstep := boolLayerWeightW_lower_step (n := n) (k := k) (m := m + 1) (by omega) hm
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hinn h, Nat.add_sub_cancel,
    show ((m + 1 : ℕ) : ℤ) - (k : ℤ) - 1 = (m : ℤ) - (k : ℤ) by omega] at hstep; omega
/-- On every inner lower layer $m$, $W(m) = U(m) - U(m + k)$. -/
theorem boolLayerWeightW_eq_sub_boolAuxU_of_inner {n k m : ℕ} (hlow : IsBoolLowerLayer n m)
    (hinn : IsBoolInnerLayer n k m) :
    boolLayerWeightW n k (m : ℤ) = boolAuxU n k (m : ℤ) - boolAuxU n k ((m + k : ℕ) : ℤ) := by
  rw [isBoolLowerLayer_iff] at hlow; rw [isBoolInnerLayer_iff] at hinn
  have hinn' : n < 2 * m + k := by omega
  rcases m with _ | m'
  · rw [boolAuxU_lower_rec (by omega), Nat.cast_zero, boolLayerWeightW_zero, Nat.zero_add,
      boolAuxU_of_neg (by omega), boolAuxU_of_gt (by omega)]; simp
  · rw [boolLayerWeightW_inner_succ hlow hinn', boolAuxU_lower_rec hlow]
    have hw_hi : boolLayerWeightW n k ((m' + 1 + k : ℕ) : ℤ) =
        boolAuxU n k ((m' + 1 + k : ℕ) : ℤ) := (le_or_gt (m' + 1 + k) n).elim (fun hle ↦
        boolLayerWeightW_eq_boolAuxU_of_outer hle (isBoolOuterLayer_iff.mpr (by omega)))
      fun _ ↦ by rw [boolLayerWeightW_of_gt (by omega), boolAuxU_of_gt (by omega)]
    have hw_lo : boolLayerWeightW n k ((m' : ℤ) - (k : ℤ)) =
        boolAuxU n k (((m' + 1 : ℕ) : ℤ) - (k : ℤ) - 1) := by
      rw [show ((m' + 1 : ℕ) : ℤ) - (k : ℤ) - 1 = (m' : ℤ) - (k : ℤ) by omega]
      exact (le_or_gt k m').elim (fun _ ↦ by
        rw [show (m' : ℤ) - (k : ℤ) = ((m' - k : ℕ) : ℤ) by omega]
        exact boolLayerWeightW_eq_boolAuxU_of_outer (by omega)
          (isBoolOuterLayer_iff.mpr (by omega)))
        fun _ ↦ by rw [boolLayerWeightW_of_neg (by omega), boolAuxU_of_neg (by omega)]
    rw [hw_hi, hw_lo, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]; ring
/-- Telescoping identity expressing $U(m) - U(m + k)$ as a modular binomial sum difference. -/
theorem boolAuxU_sub_eq_modChooseSum_sub {n k m : ℕ} (hlow : 2 * m ≤ n) (hinn : n < 2 * m + k) :
    boolAuxU n k (m : ℤ) - boolAuxU n k ((m + k : ℕ) : ℤ) =
      (Nat.modChooseSum (k + 1) n (m : ℤ) : ℤ) -
        (Nat.modChooseSum (k + 1) n ((m : ℤ) - 1) : ℤ) := by
  let q : ℤ := ((k + 1 : ℕ) : ℤ)
  have hU_m : boolAuxU n k (m : ℤ) =
      (∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ ↦ ((i : ℤ) ≡ (m : ℤ) [ZMOD q])),
        (n.choose i : ℤ)) -
      (∑ j ∈ (Finset.range m).filter (fun j : ℕ ↦ ((j : ℤ) ≡ (m : ℤ) - 1 [ZMOD q])),
        (n.choose j : ℤ)) := by
    rw [boolAuxU_def n k (m : ℤ), ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), Int.toNat_natCast, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_filter, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, ite_self, add_zero, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ ite_congr (propext
      ⟨fun h ↦ by simpa [q, Nat.cast_add_one] using Int.ModEq.sub_right 1 h,
       fun h ↦ by simpa [q, Nat.cast_add_one] using Int.ModEq.add_right 1 h⟩) (fun _ ↦ rfl)
      (fun _ ↦ rfl)
  have hU_mk : boolAuxU n k ((m + k : ℕ) : ℤ) =
      (∑ j ∈ (Finset.Icc (m + k) n).filter (fun j : ℕ ↦ ((j : ℤ) ≡ (m : ℤ) - 1 [ZMOD q])),
        (n.choose j : ℤ)) -
      (∑ i ∈ (Finset.Icc (m + k + 1) n).filter (fun i : ℕ ↦ ((i : ℤ) ≡ (m : ℤ) [ZMOD q])),
        (n.choose i : ℤ)) := by
    have hmod_mk : (((m + k : ℕ) : ℤ) ≡ (m : ℤ) - 1 [ZMOD q]) :=
      Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [q]; omega⟩
    have hraw : boolAuxU n k ((m + k : ℕ) : ℤ) =
        ∑ j ∈ (Finset.Icc (m + k) n).filter (fun j : ℕ ↦ ((j : ℤ) ≡ (m : ℤ) - 1 [ZMOD q])),
          ((n.choose j : ℤ) - if j + 1 ≤ n then (n.choose (j + 1) : ℤ) else 0) := by
      by_cases hle : m + k ≤ n
      · rw [boolAuxU_def n k ((m + k : ℕ) : ℤ), ite_eq_left_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ h.trans hmod_mk, fun h ↦ h.trans hmod_mk.symm⟩
      · rw [boolAuxU_of_gt (by omega), Finset.Icc_eq_empty_of_lt (by omega : n < m + k),
          Finset.filter_empty, Finset.sum_empty]
    rw [hraw, Finset.sum_sub_distrib, ← Finset.sum_filter (p := fun j : ℕ ↦ j + 1 ≤ n)]
    congr 1; refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨by omega, hj.2⟩,
          by simpa [Nat.cast_add_one] using Int.ModEq.add_right 1 hj.1.2⟩)
      (fun _ _ _ _ _ ↦ by omega) (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, by omega⟩,
          (by omega : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1) ▸ Int.ModEq.sub_right 1 hi.2⟩,
          by omega⟩, by omega⟩) fun _ _ ↦ rfl
  have hpart (r : ℤ) (a : ℕ) (ha : a ≤ n + 1) (hr : r = (a : ℤ) - 1) :
      (Nat.modChooseSum (k + 1) n r : ℤ) =
        (∑ i ∈ (Finset.range a).filter (fun i : ℕ ↦ ((i : ℤ) ≡ r [ZMOD q])), (n.choose i : ℤ)) +
        (∑ i ∈ (Finset.Icc (a + k) n).filter (fun i : ℕ ↦ ((i : ℤ) ≡ r [ZMOD q])),
          (n.choose i : ℤ)) := by
    rw [Nat.modChooseSum_def, Nat.cast_sum, ← Finset.sum_union (Finset.disjoint_left.mpr fun i
      h1 h2 ↦ by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp only [Nat.mem_modChooseIndices,
      Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨hi_le, hmod⟩ ↦ (lt_or_ge i a).imp (fun hia ↦ ⟨hia, hmod⟩) fun _ ↦ ⟨⟨by
        have hge : q ≤ (i : ℤ) - r := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hmod.symm)
        dsimp [q] at hge; omega, hi_le⟩, hmod⟩,
      fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ <;> exact ⟨by omega, h2⟩⟩
  have hp1 := hpart (m : ℤ) (m + 1) (by omega) (by omega)
  rw [show m + 1 + k = m + k + 1 by omega] at hp1
  rw [hU_m, hU_mk, hp1, hpart ((m : ℤ) - 1) m (by omega) rfl]; ring
/-- Non-negativity $0 \le W(m)$ for all $1 \le k$ and $m \in \mathbb{Z}$. -/
theorem boolLayerWeightW_nonneg {n k : ℕ} (hk1 : 1 ≤ k) (m : ℤ) :
    0 ≤ boolLayerWeightW n k m := by
  have hlow_nn : ∀ t : ℕ, 2 * t ≤ n → 0 ≤ boolLayerWeightW n k (t : ℤ) := fun t ht ↦ by
    by_cases hout : IsBoolOuterLayer n k t
    · exact (boolLayerWeightW_outer_pos (by omega) hout).le
    · have hinn : IsBoolInnerLayer n k t := by
        rw [isBoolOuterLayer_iff] at hout; rw [isBoolInnerLayer_iff]; omega
      rw [boolLayerWeightW_eq_sub_boolAuxU_of_inner (isBoolLowerLayer_iff.mpr ht) hinn,
        boolAuxU_sub_eq_modChooseSum_sub ht (by rw [isBoolInnerLayer_iff] at hinn; omega)]
      have := Nat.modChooseSum_sub_one_le (q := k + 1) (n := n) (m := (t : ℤ))
        (by omega) (by rw [isBoolInnerLayer_iff] at hinn; omega) (by omega); omega
  by_cases h : m < 0 ∨ (n : ℤ) < m
  · exact h.elim (fun hm ↦ by rw [boolLayerWeightW_of_neg hm])
      fun hm ↦ by rw [boolLayerWeightW_of_gt hm]
  · rw [← (Int.toNat_of_nonneg (by omega) : (m.toNat : ℤ) = m)]
    exact (le_or_gt (2 * m.toNat) n).elim (hlow_nn _) fun _ ↦ by
      rw [← boolLayerWeightW_symm, ← Int.ofNat_sub (by omega : m.toNat ≤ n)]
      exact hlow_nn _ (by omega)
/-- Strict positivity $0 < W(m)$ for $m \le n$ when $1 \le k$ and $2 \le k$ or $n$ is odd. -/
theorem boolLayerWeightW_pos_of_two_le_or_odd {n k m : ℕ} (hk1 : 1 ≤ k) (hko : 2 ≤ k ∨ Odd n)
    (hm : m ≤ n) : 0 < boolLayerWeightW n k (m : ℤ) := by
  have hlow_pos : ∀ t : ℕ, 2 * t ≤ n → 0 < boolLayerWeightW n k (t : ℤ) := fun t ht ↦ by
    by_cases hout : IsBoolOuterLayer n k t
    · exact boolLayerWeightW_outer_pos (by omega) hout
    · have hinn : IsBoolInnerLayer n k t := by
        rw [isBoolOuterLayer_iff] at hout; rw [isBoolInnerLayer_iff]; omega
      by_cases hk2 : 2 ≤ k
      · rw [boolLayerWeightW_eq_sub_boolAuxU_of_inner (isBoolLowerLayer_iff.mpr ht) hinn,
          boolAuxU_sub_eq_modChooseSum_sub ht (by rw [isBoolInnerLayer_iff] at hinn; omega)]
        have := Nat.modChooseSum_sub_one_lt (q := k + 1) (n := n) (m := (t : ℤ))
          (by omega) (by omega) (by rw [isBoolInnerLayer_iff] at hinn; omega) (by omega); omega
      · exact hko.elim (fun h2 ↦ absurd h2 hk2) fun ⟨u, hu⟩ ↦ by
          exfalso; rw [isBoolInnerLayer_iff] at hinn; omega
  exact (le_or_gt (2 * m) n).elim (hlow_pos m) fun _ ↦ by
    rw [← boolLayerWeightW_symm, ← Int.ofNat_sub hm]; exact hlow_pos (n - m) (by omega)
/-- Strict positivity $0 < W(m)$ for every layer $m \le n$ whenever $2 \le k$. -/
theorem boolLayerWeightW_pos {n k m : ℕ} (hk2 : 2 ≤ k) (hm : m ≤ n) :
    0 < boolLayerWeightW n k (m : ℤ) :=
  boolLayerWeightW_pos_of_two_le_or_odd (by omega) (Or.inl hk2) hm
/-- **Boolean Hypercube Bound ($d = 1$)**: $|A| \le |B|$ for $1 \le k \le n$ and width-$k$. -/
theorem bool_card_le_optimal {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Finset (Fin n → Fin 2)} (hA : IsBoundedWidthAntichain 1 n k A) :
    #A ≤ #(boolOptimalFloor n k) :=
  bool_card_le_of_weights (w := boolChainWeight n k) (fun γ hγ ↦ by
    rw [boolChainWeight_of_mem hγ]
    exact div_nonneg (by exact_mod_cast boolLayerWeightW_nonneg hk1 _) (Nat.cast_nonneg _))
    (sum_boolChainWeight_eq_one hkn) hA
private theorem bool_eq_optimal_iff_of_two_le_or_odd {n k : ℕ} (hk1 : 1 ≤ k)
    (hko : 2 ≤ k ∨ Odd n) (hkn : k ≤ n) {A : Finset (Fin n → Fin 2)} :
    (IsBoundedWidthAntichain 1 n k A ∧ #A = #(boolOptimalFloor n k)) ↔
      (A = boolOptimalFloor n k ∨ A = boolOptimalCeil n k) := by
  refine ⟨fun ⟨hA, hcard⟩ ↦ bool_eq_optimal_of_pos_weights hk1 (w := boolChainWeight n k) ?_
    (sum_boolChainWeight_eq_one hkn) hA hcard, ?_⟩
  · intro γ hγ; have hp := boolChainCanonIndex_props hγ; rw [boolChainWeight_of_mem hγ]
    exact div_pos (by exact_mod_cast boolLayerWeightW_pos_of_two_le_or_odd hk1 hko hp.1)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (boolChainOrbit_nonempty hkn hp.1 hp.2.1)))
  · rintro (rfl | rfl) <;> [exact ⟨isBoundedWidthAntichain_boolOptimalFloor n k, rfl⟩;
      exact ⟨isBoundedWidthAntichain_boolOptimalCeil n k, card_boolOptimalCeil_eq_floor n k⟩]
/-- **Boolean Hypercube Equality ($d = 1$, $2 \le k \le n$)**: extremal sets are floor/ceil. -/
theorem bool_eq_optimal_iff {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {A : Finset (Fin n → Fin 2)} :
    (IsBoundedWidthAntichain 1 n k A ∧ #A = #(boolOptimalFloor n k)) ↔
      (A = boolOptimalFloor n k ∨ A = boolOptimalCeil n k) :=
  bool_eq_optimal_iff_of_two_le_or_odd (by omega) (Or.inl hk2) hkn
/-- Even-$n$ specialization of `bool_eq_optimal_iff` ($2 \le k \le n$): unique extremal set. -/
theorem bool_eq_optimal_iff_of_even {n k : ℕ} (hn : Even n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {A : Finset (Fin n → Fin 2)} :
    (IsBoundedWidthAntichain 1 n k A ∧ #A = #(boolOptimalFloor n k)) ↔
      A = boolOptimalFloor n k := by
  rw [bool_eq_optimal_iff hk2 hkn, boolOptimalCeil_eq_floor_of_even hn, or_self]
/-- Odd-$n$ equality ($1 \le k \le n$): uniqueness up to the two central layers. -/
theorem bool_eq_optimal_iff_of_odd {n k : ℕ} (hn : Odd n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Finset (Fin n → Fin 2)} :
    (IsBoundedWidthAntichain 1 n k A ∧ #A = #(boolOptimalFloor n k)) ↔
      (A = boolOptimalFloor n k ∨ A = boolOptimalCeil n k) :=
  bool_eq_optimal_iff_of_two_le_or_odd hk1 (Or.inr hn) hkn
/-- At $n = 2, k = 1$, `modSumLayer 1 2 2 0` witnesses sharpness of $2 \le k$ for $n$ even. -/
theorem counterexample_bool_unique_k_eq_one :
    IsBoundedWidthAntichain 1 2 1 (modSumLayer 1 2 2 0) ∧
      #(modSumLayer 1 2 2 0) = #(boolOptimalFloor 2 1) ∧
      modSumLayer 1 2 2 0 ≠ boolOptimalFloor 2 1 ∧
      modSumLayer 1 2 2 0 ≠ boolOptimalCeil 2 1 := by
  have hne : modSumLayer 1 2 2 0 ≠ boolOptimalFloor 2 1 := fun heq ↦ by
    have hz : (fun _ : Fin 2 ↦ (0 : Fin 2)) ∈ modSumLayer 1 2 2 0 := by
      rw [mem_modSumLayer, coordSum_apply]; decide
    have hz' : (fun _ : Fin 2 ↦ (0 : Fin 2)) ∈ boolOptimalFloor 2 1 := heq ▸ hz
    rw [mem_boolOptimalFloor, coordSum_apply] at hz'; exact absurd hz' (by decide)
  refine ⟨isBoundedWidthAntichain_modSumLayer_bool 2 1 0, ?_, hne,
    boolOptimalCeil_eq_floor_of_even ⟨1, rfl⟩ 1 ▸ hne⟩
  rw [card_modSumLayer_bool, card_boolOptimalFloor, Nat.modChooseSum_two (by decide),
    Nat.modChooseSum_two (by decide)]

/-! ### Weighted symmetric chain proof of Sperner's theorem -/

/-- At $k = n$, $W(i) = \binom{n}{i} - \binom{n}{i - 1}$ for $2 i \le n$. -/
theorem boolLayerWeightW_self {n i : ℕ} (hi : 2 * i ≤ n) :
    boolLayerWeightW n n (i : ℤ) =
      (n.choose i : ℤ) - if i = 0 then 0 else (n.choose (i - 1) : ℤ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [Nat.cast_zero, boolLayerWeightW_zero]; simp
  · rw [boolLayerWeightW_eq_sub_boolAuxU_of_inner (isBoolLowerLayer_iff.mpr hi)
      (isBoolInnerLayer_iff.mpr (by omega)), boolAuxU_lower_rec hi,
      boolAuxU_of_neg (by omega), boolAuxU_of_gt (by omega)]; ring
/-- Saturated symmetric chain in `Finset (Fin n)`: unit steps with $|X_1| + |X_l| = n$. -/
def IsSpernerSymmetricChain (n : ℕ) (C : List (Finset (Fin n))) : Prop := ∃ hne : C ≠ [],
  (∀ (t : ℕ) (ht : t + 1 < C.length), C[t] ⊆ C[t + 1] ∧ #(C[t + 1]) = #(C[t]) + 1) ∧
  #(C.head hne) + #(C.getLast hne) = n
private theorem cubeStep_symm_boolCubeOrderIso_iff {n : ℕ} {X Y : Finset (Fin n)} :
    CubeStep ((boolCubeOrderIsoFinset n).symm X) ((boolCubeOrderIsoFinset n).symm Y) ↔
      X ⊆ Y ∧ #Y = #X + 1 := by
  let e := boolCubeOrderIsoFinset n
  have hval (S : Finset (Fin n)) (i : Fin n) : (e.symm S i).val = if i ∈ S then 1 else 0 := by
    rcases bool_eq_zero_or_one (e.symm S i) with h0 | h1
    · simp [h0, show i ∉ S by
        rw [← e.apply_symm_apply S, mem_boolCubeOrderIsoFinset, h0]; decide]
    · simp [h1, show i ∈ S by rw [← e.apply_symm_apply S, mem_boolCubeOrderIsoFinset, h1]]
  refine ⟨fun hs ↦ ?_, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  · obtain ⟨hle, _, hsum⟩ := cubeStep_bool_props hs
    rw [coordSum_bool_eq_card_support, coordSum_bool_eq_card_support, e.apply_symm_apply,
      e.apply_symm_apply] at hsum
    exact ⟨by simpa [e] using (e.map_rel_iff.mpr hle : e (e.symm X) ≤ e (e.symm Y)), hsum⟩
  · have hu := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := X) (t := Y))
    rw [Finset.union_sdiff_of_subset hsub] at hu
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (by omega : #(Y \ X) = 1)
    have hj_mem : j ∈ Y ∧ j ∉ X := Finset.mem_sdiff.mp (hj_eq ▸ Finset.mem_singleton_self j)
    refine cubeStep_iff.mpr ⟨j, cubeStepAt_iff.mpr ⟨fun i hij ↦ Fin.ext ?_, ?_⟩⟩
    · rw [hval X i, hval Y i]
      have hnot : i ∉ Y \ X := by rw [hj_eq, Finset.mem_singleton]; exact hij
      by_cases hiX : i ∈ X <;> [simp [hiX, hsub hiX];
        simp [hiX, show i ∉ Y from fun hy ↦ hnot (Finset.mem_sdiff.mpr ⟨hy, hiX⟩)]]
    · rw [hval Y j, hval X j]; simp [hj_mem.1, hj_mem.2]
private theorem isSpernerSymmetricChain_iff_map_mem {n : ℕ} (C : List (Finset (Fin n))) :
    IsSpernerSymmetricChain n C ↔
      C.map (boolCubeOrderIsoFinset n).symm ∈ boolChainFamilyFinset n n := by
  rw [mem_boolChainFamilyFinset, isInBoolChainFamily_iff]
  refine ⟨fun ⟨hne, hsteps, hsum⟩ ↦ ?_, fun ⟨hchain, hfam⟩ ↦ ?_⟩
  · have hne' : C.map (boolCubeOrderIsoFinset n).symm ≠ [] := by simp [hne]
    have hchain : IsCubeChain 1 n (C.map (boolCubeOrderIsoFinset n).symm) :=
      isCubeChain_iff.mpr ⟨hne', fun t ht ↦ by
        simp only [List.length_map, List.getElem_map] at ht ⊢
        exact cubeStep_symm_boolCubeOrderIso_iff.mpr (hsteps t ht)⟩
    have hsymm : IsSymmetricCubeChain 1 n (C.map (boolCubeOrderIsoFinset n).symm) :=
      isSymmetricCubeChain_iff.mpr ⟨hne', by
        rw [List.head_map, List.getLast_map, coordSum_bool_eq_card_support,
          coordSum_bool_eq_card_support, (boolCubeOrderIsoFinset n).apply_symm_apply,
          (boolCubeOrderIsoFinset n).apply_symm_apply, one_mul, hsum]⟩
    exact ⟨hchain,
      (eq_or_lt_of_le (isCubeChain_bool_length_le hchain)).imp id fun h ↦ ⟨hsymm, h⟩⟩
  · obtain ⟨hne', hsteps'⟩ := isCubeChain_iff.mp hchain
    have hne : C ≠ [] := fun h ↦ by simp [h] at hne'
    refine ⟨hne, ⟨fun t ht ↦ cubeStep_symm_boolCubeOrderIso_iff.mp ?_, ?_⟩⟩
    · have hs := hsteps' t (by simp [ht]); rwa [List.getElem_map, List.getElem_map] at hs
    · rcases hfam with hlen | ⟨hsymm, _⟩
      · have hlenC : C.length = n + 1 := by simpa using hlen
        have hlast := isCubeChain_bool_coordSum_getElem hchain n (by omega)
        rw [List.getElem_map, List.getElem_map, coordSum_bool_eq_card_support,
          coordSum_bool_eq_card_support, (boolCubeOrderIsoFinset n).apply_symm_apply,
          (boolCubeOrderIsoFinset n).apply_symm_apply] at hlast
        have hle_n : #(C[n]'(by omega)) ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
        have hget : C[C.length - 1]'(by omega) = C[n]'(by omega) := by congr 1; omega
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem, hget]; omega
      · obtain ⟨_, hsum⟩ := isSymmetricCubeChain_iff.mp hsymm
        rwa [List.head_map, List.getLast_map, coordSum_bool_eq_card_support,
          coordSum_bool_eq_card_support, (boolCubeOrderIsoFinset n).apply_symm_apply,
          (boolCubeOrderIsoFinset n).apply_symm_apply, one_mul] at hsum
private def spernerListEmb (n : ℕ) : List (Fin n → Fin 2) ↪ List (Finset (Fin n)) :=
  ⟨List.map (boolCubeOrderIsoFinset n),
    List.map_injective_iff.mpr (boolCubeOrderIsoFinset n).injective⟩
/-- Finite set of all saturated symmetric chains in `Finset (Fin n)`. -/
noncomputable def spernerSymmetricChains (n : ℕ) : Finset (List (Finset (Fin n))) :=
  (boolChainFamilyFinset n n).map (spernerListEmb n)
@[simp] theorem mem_spernerSymmetricChains {n : ℕ} {C : List (Finset (Fin n))} :
    C ∈ spernerSymmetricChains n ↔ IsSpernerSymmetricChain n C := by
  rw [spernerSymmetricChains, Finset.mem_map, isSpernerSymmetricChain_iff_map_mem]
  refine ⟨fun ⟨γ, hγ, hC⟩ ↦ ?_, fun h ↦ ⟨C.map (boolCubeOrderIsoFinset n).symm, h, ?_⟩⟩
  · subst hC; simp only [spernerListEmb, Function.Embedding.coeFn_mk]
    rwa [List.map_map, show (boolCubeOrderIsoFinset n).symm ∘ boolCubeOrderIsoFinset n = id by
      funext x; simp, List.map_id]
  · simp [spernerListEmb, List.map_map,
      show boolCubeOrderIsoFinset n ∘ (boolCubeOrderIsoFinset n).symm = id by funext X; simp]
/-- Finite set of all saturated symmetric chains in `Finset (Fin n)` of length $l$. -/
noncomputable def spernerChainsOfLength (n l : ℕ) : Finset (List (Finset (Fin n))) :=
  (spernerSymmetricChains n).filter fun C ↦ C.length = l
/-- Rational weight $(\binom{n}{i} - \binom{n}{i - 1}) / c_l$ on saturated symmetric chains. -/
noncomputable def spernerChainWeight (n : ℕ) (C : List (Finset (Fin n))) : ℚ := by
  classical exact if C ∈ spernerSymmetricChains n then let i := (n + 1 - C.length) / 2
    (((n.choose i : ℚ) - if i = 0 then 0 else (n.choose (i - 1) : ℚ)) /
      (#(spernerChainsOfLength n C.length) : ℚ)) else 0
theorem spernerChainWeight_of_mem {n : ℕ} {C : List (Finset (Fin n))}
    (hC : C ∈ spernerSymmetricChains n) :
    spernerChainWeight n C = let i := (n + 1 - C.length) / 2
      (((n.choose i : ℚ) - if i = 0 then 0 else (n.choose (i - 1) : ℚ)) /
        (#(spernerChainsOfLength n C.length) : ℚ)) := by
  classical rw [spernerChainWeight, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
private theorem canonIndex_and_length_of_self {n : ℕ} {γ : List (Fin n → Fin 2)}
    (hγ : γ ∈ boolChainFamilyFinset n n) :
    2 * boolChainCanonIndex n γ ≤ n ∧ γ.length = n + 1 - 2 * boolChainCanonIndex n γ := by
  obtain ⟨_, _, hsum⟩ := mem_spernerSymmetricChains.mp
    (Finset.mem_map.mpr ⟨γ, hγ, rfl⟩ : γ.map (boolCubeOrderIsoFinset n) ∈ _)
  have hchain := (isInBoolChainFamily_iff.mp (mem_boolChainFamilyFinset.mp hγ)).1
  have hne := isCubeChain_bool_ne_nil hchain; have := List.length_pos_of_ne_nil hne
  rw [List.head_map, List.getLast_map, ← coordSum_bool_eq_card_support,
    ← coordSum_bool_eq_card_support] at hsum
  have hlast : coordSum (γ.getLast hne) = coordSum (γ.head hne) + (γ.length - 1) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    exact isCubeChain_bool_coordSum_getElem hchain (γ.length - 1) (by omega)
  rw [boolChainCanonIndex, dite_eq_left_of_eq_true (eq_true hne),
    ite_eq_left_iff.mpr fun h ↦ absurd hsum.le h]; omega
private theorem spernerChainWeight_map_eq {n : ℕ} (γ : List (Fin n → Fin 2)) :
    spernerChainWeight n (γ.map (boolCubeOrderIsoFinset n)) = boolChainWeight n n γ := by
  classical
  have hmem_iff : γ.map (boolCubeOrderIsoFinset n) ∈ spernerSymmetricChains n ↔
      γ ∈ boolChainFamilyFinset n n := Finset.mem_map' (spernerListEmb n)
  by_cases hγ : γ ∈ boolChainFamilyFinset n n
  · obtain ⟨hi_le, hlen_γ⟩ := canonIndex_and_length_of_self hγ
    rw [spernerChainWeight_of_mem (hmem_iff.mpr hγ), boolChainWeight_of_mem hγ]; dsimp only
    rw [List.length_map, show (n + 1 - γ.length) / 2 = boolChainCanonIndex n γ by omega,
      (by exact_mod_cast (boolLayerWeightW_self hi_le).symm :
        ((n.choose (boolChainCanonIndex n γ) : ℚ) - if boolChainCanonIndex n γ = 0 then 0
          else (n.choose (boolChainCanonIndex n γ - 1) : ℚ)) =
          (boolLayerWeightW n n (boolChainCanonIndex n γ : ℤ) : ℚ))]; congr 2
    have heq : spernerChainsOfLength n γ.length =
        (boolChainOrbit n n (boolChainCanonIndex n γ)).map (spernerListEmb n) := by
      ext C; simp only [spernerChainsOfLength, spernerSymmetricChains, Finset.mem_filter,
        Finset.mem_map, mem_boolChainOrbit, spernerListEmb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨δ, hδ, hC⟩, hl⟩ ↦ ⟨δ, ⟨hδ, by
          subst hC; obtain ⟨_, hd⟩ := canonIndex_and_length_of_self hδ
          rw [List.length_map] at hl; omega⟩, hC⟩,
        fun ⟨δ, ⟨hδ, hc⟩, hC⟩ ↦ ⟨⟨δ, hδ, hC⟩, by
          subst hC; rw [List.length_map, (canonIndex_and_length_of_self hδ).2, hc, hlen_γ]⟩⟩
    rw [heq, Finset.card_map]
  · rw [spernerChainWeight, ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.mp h) hγ,
      boolChainWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hγ]
private theorem boolLayerWeightW_self_pos {n i : ℕ} (hi : 2 * i ≤ n) :
    0 < boolLayerWeightW n n (i : ℤ) := by
  rw [boolLayerWeightW_self hi]; rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp
  · have := (Nat.choose_lt_choose_iff_natAbs_lt (n := n) (i := i) (j := i - 1)
      (by omega) (by omega)).mpr (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_pos.ne']; omega
/-- Every saturated symmetric chain in `spernerSymmetricChains n` receives positive weight. -/
theorem spernerChainWeight_pos {n : ℕ} {C : List (Finset (Fin n))}
    (hC : C ∈ spernerSymmetricChains n) : 0 < spernerChainWeight n C := by
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hC
  change 0 < spernerChainWeight n (γ.map (boolCubeOrderIsoFinset n))
  rw [spernerChainWeight_map_eq, boolChainWeight_of_mem hγ]
  obtain ⟨hi_le, _⟩ := canonIndex_and_length_of_self hγ
  exact div_pos (by exact_mod_cast boolLayerWeightW_self_pos hi_le) (Nat.cast_pos.mpr
    (Finset.card_pos.mpr (boolChainOrbit_nonempty le_rfl (by omega) (Or.inl hi_le))))
/-- Every $X \subseteq \mathrm{Fin}\,n$ has induced weight $1$ via `spernerChainWeight`. -/
theorem sum_spernerChainWeight_eq_one {n : ℕ} (X : Finset (Fin n)) :
    (∑ C ∈ (spernerSymmetricChains n).filter (fun C ↦ X ∈ C), spernerChainWeight n C) = 1 := by
  have heq : (spernerSymmetricChains n).filter (fun C ↦ X ∈ C) =
      ((boolChainFamilyFinset n n).filter (fun γ ↦ (boolCubeOrderIsoFinset n).symm X ∈ γ)).map
        (spernerListEmb n) := by
    ext C; simp only [spernerSymmetricChains, Finset.mem_filter, Finset.mem_map, spernerListEmb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨γ, hγ, hC⟩, hX⟩ ↦ ⟨γ, ⟨hγ, by
        subst hC; obtain ⟨y, hy, hyX⟩ := List.mem_map.mp hX
        rwa [← hyX, (boolCubeOrderIsoFinset n).symm_apply_apply]⟩, hC⟩,
      fun ⟨γ, ⟨hγ, hx⟩, hC⟩ ↦ ⟨⟨γ, hγ, hC⟩, by
        subst hC; simpa using List.mem_map_of_mem (f := boolCubeOrderIsoFinset n) hx⟩⟩
  rw [heq, Finset.sum_map]
  simp only [spernerListEmb, Function.Embedding.coeFn_mk, spernerChainWeight_map_eq]
  exact sum_boolChainWeight_eq_one le_rfl ((boolCubeOrderIsoFinset n).symm X)
private theorem map_boolOptimal_self (n r : ℕ) (hr : r ≤ n) :
    (modSumLayer 1 n (n + 1) r).map (boolCubeOrderIsoFinset n).toEquiv.toEmbedding =
      Finset.powersetCard r Finset.univ := by
  ext X; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    mem_modSumLayer, Finset.mem_powersetCard_univ]
  refine ⟨fun ⟨x, hx, hX⟩ ↦ ?_, fun hX ↦ ⟨(boolCubeOrderIsoFinset n).symm X, ?_, by simp⟩⟩
  · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (coordSum_bool_le x)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)] at hx
    exact hX ▸ (coordSum_bool_eq_card_support x).symm.trans hx
  · rw [coordSum_bool_eq_card_support, (boolCubeOrderIsoFinset n).apply_symm_apply, hX]
private theorem card_boolOptimalFloor_self (n : ℕ) :
    #(boolOptimalFloor n n) = n.choose (n / 2) := by
  simpa [boolOptimalFloor_def] using
    congrArg Finset.card (map_boolOptimal_self n (n / 2) (Nat.div_le_self n 2))
private theorem isBoundedWidthAntichain_of_isAntichain {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    IsBoundedWidthAntichain 1 n n
      (𝒜.map (boolCubeOrderIsoFinset n).symm.toEquiv.toEmbedding) := by
  rw [isBoundedWidthAntichain_iff]; intro x hx y hy hne hxy
  obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨Y, hY, rfl⟩ := Finset.mem_map.mp hy
  exact False.elim (h𝒜 hX hY (fun heq ↦ hne (heq ▸ rfl))
    (by simpa using (boolCubeOrderIsoFinset n).map_rel_iff.mpr hxy))
/-- **Sperner's Bound**: $|\mathcal{A}| \le \binom{n}{\lfloor n / 2 \rfloor}$ via chains. -/
theorem sperner_card_le_via_weighted_chains {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) : #𝒜 ≤ n.choose (n / 2) := by
  have hle := bool_card_le_of_weights (fun γ hγ ↦ spernerChainWeight_map_eq γ ▸
      (spernerChainWeight_pos (Finset.mem_map.mpr ⟨γ, hγ, rfl⟩)).le)
    (sum_boolChainWeight_eq_one le_rfl) (isBoundedWidthAntichain_of_isAntichain h𝒜)
  rw [card_boolOptimalFloor_self] at hle; simpa using hle
/-- **Sperner's Equality**: extremal antichains equal a middle layer via chains. -/
theorem sperner_eq_iff_via_weighted_chains {n : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    (IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) ∧ #𝒜 = n.choose (n / 2)) ↔
      (𝒜 = Finset.powersetCard (n / 2) Finset.univ ∨
        𝒜 = Finset.powersetCard ((n + 1) / 2) Finset.univ) := by
  refine ⟨fun ⟨h𝒜, hcard⟩ ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · left; obtain ⟨Y, hY⟩ := Finset.card_pos.mp (by simpa using hcard.symm.le : 0 < #𝒜)
      have hY0 : Y = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
      ext X; have hX0 : X = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
      rw [hY0] at hY; rw [hX0]; simp [hY]
    · let A := 𝒜.map (boolCubeOrderIsoFinset n).symm.toEquiv.toEmbedding
      have hopt := bool_eq_optimal_of_pos_weights hn_pos
        (fun γ hγ ↦ spernerChainWeight_map_eq γ ▸
          spernerChainWeight_pos (Finset.mem_map.mpr ⟨γ, hγ, rfl⟩))
        (sum_boolChainWeight_eq_one le_rfl) (isBoundedWidthAntichain_of_isAntichain h𝒜)
        (by rw [card_boolOptimalFloor_self]; simpa [A] using hcard)
      have hmapA : A.map (boolCubeOrderIsoFinset n).toEquiv.toEmbedding = 𝒜 := by ext X; simp [A]
      rcases hopt with h1 | h2
      · left; rw [← hmapA]; dsimp only [A]; rw [h1, boolOptimalFloor_def]
        exact map_boolOptimal_self _ _ (Nat.div_le_self n 2)
      · right; rw [← hmapA]; dsimp only [A]; rw [h2, boolOptimalCeil_def]
        exact map_boolOptimal_self _ _ (by omega)
  · have hanti (r : ℕ) : IsAntichain (· ⊆ ·)
        (Finset.powersetCard r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) :=
      fun _ hX _ hY hne hsub ↦ by
        rw [Finset.mem_coe, Finset.mem_powersetCard_univ] at hX hY
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    rintro (rfl | rfl) <;> [exact ⟨hanti (n / 2), by simp⟩; refine ⟨hanti ((n + 1) / 2), ?_⟩]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [(by omega : (t + t + 1) / 2 = (t + t) / 2)]
    · rw [(by omega : (2 * t + 1 + 1) / 2 = (2 * t + 1) - (2 * t + 1) / 2)]
      exact Nat.choose_symm (Nat.div_le_self _ 2)
end Papers.arxiv_2509_26493
