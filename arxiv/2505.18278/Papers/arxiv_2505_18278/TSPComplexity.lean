module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabab Alkhalifa, Fatima Alkhomayes, Boushra
   Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib, "A Comparative Review of
   Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the
   Traveling Salesman Problem", arXiv:2505.18278, https://arxiv.org/abs/2505.18278. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
public import CslibFrontier.Algorithms.WordRAM.HeldKarp
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import CslibFrontier.Computability.Complexity.Problems.TSP.Symmetric
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Problems.TSP.HeldKarp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traveling Salesman Problem Formulation, Complexity, Held–Karp, and MTZ ILP

Formalizes the Traveling Salesman Problem (TSP) mathematical formulation and exact-algorithm
complexity bounds presented in `arXiv:2505.18278` (Section 1, Section 2.1, Section 4.1.1 Eq. (1),
and Section 4.1.4 Eqs. (6)–(7)):

- Permutation-tour objective $\min_{\pi} \sum_{i=1}^n C_{\pi_i, \pi_{i+1}}$ ($\pi_{n+1} = \pi_1$),
  cyclic-shift and symmetric-reversal invariance, factorial tour counts, and existence of optimal
  tours (`tourCost`, `optimalTourCost`, `card_tsp_tours`, `card_rooted_tsp_tours`).
- NP-hardness and NP-completeness of directed and symmetric TSP recalled from `CslibFrontier`.
- Exact agreement between permutation tours and Bellman–Held–Karp
  (`optimalTourCost_nat_eq_heldKarp`), uniform $\mathcal{O}(2^n \cdot n^2)$ Word-RAM time
  complexity (Eq. (1)), and $\mathcal{O}(n^2 \cdot 2^n)$ space complexity (Eq. (6), together with
  the sharper $\mathcal{O}(n \cdot 2^n)$ DP-table bound).
- Soundness and completeness of the Miller–Tucker–Zemlin (MTZ) integer linear programming (ILP)
  formulation (`MTZSolution`, `isLeast_mtzCost_optimalTourCost`) together with its
  $\mathcal{O}(n^2)$ variable and constraint counts (Eq. (7)).
-/

public section

namespace Papers.arxiv_2505_18278

/-! ## Section 1: Permutation-Tour Formulation of TSP (§1, L91–99) -/

/-- Total cost of a closed Hamiltonian tour given by permutation `π` on `n` cities (`Fin n`),
matching $\sum_{i=1}^n C_{\pi_i, \pi_{i+1}}$ with $\pi_{n+1} = \pi_1$ via cyclic wraparound
`i + 1 : Fin n` (§1, `main.tex:93-97`). -/
@[expose] def tourCost {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, C (π i) (π (i + 1))

/-- Natural-number tour cost bridging permutation tours to `Cslib.Algorithms.Lean.TSP.heldKarp`. -/
@[expose] def tourCostNat {n : ℕ} [NeZero n] (d : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, d (π i) (π (i + 1))

theorem tourCost_natCast {n : ℕ} [NeZero n] (d : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    tourCost (fun i j => (d i j : ℝ)) π = (tourCostNat d π : ℝ) := by
  simp [tourCost, tourCostNat]

theorem tourCost_nonneg {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (π : Equiv.Perm (Fin n)) :
    0 ≤ tourCost C π :=
  Finset.sum_nonneg fun i _ => hC (π i) (π (i + 1))

/-- Rotating the starting position along a tour preserves its total cost. -/
theorem tourCost_comp_add {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    tourCost C ((Equiv.addRight k).trans π) = tourCost C π := by
  simp only [tourCost, Equiv.trans_apply, Equiv.coe_addRight]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => ?_
  simp [add_assoc, add_comm (1 : Fin n) k]

/-- Rotating the starting position along a natural-number tour preserves `tourCostNat`. -/
theorem tourCostNat_comp_add {n : ℕ} [NeZero n] (d : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    tourCostNat d ((Equiv.addRight k).trans π) = tourCostNat d π := by
  simp only [tourCostNat, Equiv.trans_apply, Equiv.coe_addRight]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => ?_
  simp [add_assoc, add_comm (1 : Fin n) k]

/-- Reversing the orientation of a tour preserves its cost when `C` is symmetric. -/
theorem tourCost_reverse_of_symm {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hsymm : ∀ i j, C i j = C j i) (π : Equiv.Perm (Fin n)) :
    tourCost C ((Equiv.neg (Fin n)).trans π) = tourCost C π := by
  simp only [tourCost, Equiv.trans_apply, Equiv.neg_apply]
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => -(i + 1)
      invFun := fun j => -j - 1
      left_inv := fun i => by simp [sub_eq_add_neg]
      right_inv := fun j => by simp [sub_eq_add_neg] }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have h1 : -(i + 1) + 1 = -i := by abel
  rw [show e i = -(i + 1) from rfl, h1, hsymm]

/-- Factorial size $n!$ of the permutation space on `n` cities (§1, `main.tex:99`; §2, L145). -/
theorem card_tsp_tours (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Factorial count $n!$ of cyclic tours on `n + 1` cities rooted at city `0`. -/
theorem card_rooted_tsp_tours (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (n + 1)) // π 0 = 0} = n.factorial := by
  let e : {π : Equiv.Perm (Fin (n + 1)) // π 0 = 0} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun ⟨π, h0⟩ =>
        { toFun := fun i =>
            (π i.succ).pred (fun h => Fin.succ_ne_zero i (π.injective (h.trans h0.symm)))
          invFun := fun i =>
            (π.symm i.succ).pred (fun h =>
              Fin.succ_ne_zero i (π.symm.injective (h.trans (π.symm_apply_eq.mpr h0.symm).symm)))
          left_inv := fun i => by
            apply Fin.succ_injective
            simp
          right_inv := fun i => by
            apply Fin.succ_injective
            simp }
      invFun := fun σ =>
        ⟨{ toFun := Fin.cases 0 (fun i => (σ i).succ)
           invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
           left_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp
           right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }, by simp⟩
      left_inv := fun ⟨π, h0⟩ => by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro i
          simp
      right_inv := fun σ => by
        ext i
        simp }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Optimal TSP tour cost $\min_{\pi} \sum_{i=1}^n C_{\pi_i, \pi_{i+1}}$ (§1, `main.tex:93-95`). -/
def optimalTourCost {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (tourCost C)

theorem optimalTourCost_le {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    optimalTourCost C ≤ tourCost C π :=
  Finset.inf'_le _ (Finset.mem_univ π)

theorem exists_tourCost_eq_optimal {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), tourCost C π = optimalTourCost C := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tourCost C)
  exact ⟨π, hπ.symm⟩

theorem exists_optimal_tour {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), ∀ σ : Equiv.Perm (Fin n), tourCost C π ≤ tourCost C σ := by
  obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
  exact ⟨π, fun σ => hπ.symm ▸ optimalTourCost_le C σ⟩

theorem isLeast_optimalTourCost {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    IsLeast (Set.range (tourCost C)) (optimalTourCost C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
    exact ⟨π, hπ⟩
  · rintro _ ⟨π, rfl⟩
    exact optimalTourCost_le C π

theorem optimalTourCost_le_iff {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (b : ℝ) :
    optimalTourCost C ≤ b ↔ ∃ π : Equiv.Perm (Fin n), tourCost C π ≤ b := by
  constructor
  · intro hb
    obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
    exact ⟨π, hπ.le.trans hb⟩
  · rintro ⟨π, hπ⟩
    exact (optimalTourCost_le C π).trans hπ

theorem le_optimalTourCost_iff {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (b : ℝ) :
    b ≤ optimalTourCost C ↔ ∀ π : Equiv.Perm (Fin n), b ≤ tourCost C π := by
  constructor
  · intro hb π
    exact hb.trans (optimalTourCost_le C π)
  · intro h
    obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
    exact hπ ▸ h π

theorem optimalTourCost_nonneg {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) :
    0 ≤ optimalTourCost C :=
  (le_optimalTourCost_iff C 0).mpr fun π => tourCost_nonneg hC π

theorem optimalTourCost_pos {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hC : ∀ i j, 0 < C i j) :
    0 < optimalTourCost C := by
  obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
  rw [← hπ]
  exact Finset.sum_pos (fun i _ => hC (π i) (π (i + 1))) Finset.univ_nonempty

/-! ## Section 2: Upstream NP-Hardness and NP-Completeness of TSP (§1, L72, L91) -/

/-- Directed TSP decision instance from `CslibFrontier`. -/
public abbrev TSPInstance := Cslib.Complexity.TSPInstance

/-- Directed TSP decision language from `CslibFrontier`. -/
public abbrev TSP := Cslib.Complexity.TSP

/-- Symmetric TSP decision instance from `CslibFrontier`. -/
public abbrev SymTSPInstance := Cslib.Complexity.SymTSPInstance

/-- Symmetric TSP decision language from `CslibFrontier`. -/
public abbrev SymTSP := Cslib.Complexity.SymTSP

/-- Directed `TSP` belongs to `NP`. -/
theorem tsp_mem_NP : TSP ∈ Cslib.Complexity.NP Cslib.Complexity.encTSP :=
  Cslib.Complexity.TSP.mem_NP

/-- Directed `TSP` is `NP`-hard (§1, `main.tex:72,91`). -/
theorem tsp_npHard : Cslib.Complexity.NPHard Cslib.Complexity.encTSP TSP :=
  Cslib.Complexity.TSP_npHard

/-- Directed `TSP` is `NP`-complete. -/
theorem tsp_npComplete : Cslib.Complexity.NPComplete Cslib.Complexity.encTSP TSP :=
  Cslib.Complexity.TSP_npComplete

/-- Symmetric `TSP` is `NP`-hard. -/
theorem symTsp_npHard : Cslib.Complexity.NPHard Cslib.Complexity.encSymTSP SymTSP :=
  Cslib.Complexity.SymTSP_npHard

/-- Symmetric `TSP` is `NP`-complete. -/
theorem symTsp_npComplete : Cslib.Complexity.NPComplete Cslib.Complexity.encSymTSP SymTSP :=
  Cslib.Complexity.SymTSP_npComplete

/-! ## Section 3: Held–Karp Exactness, Eq. (1) Time Bound & Eq. (6) Space Bound -/

/-- Bellman–Held–Karp optimal TSP tour cost on `n + 1` cities from `CslibFrontier`. -/
public abbrev heldKarp := @Cslib.Algorithms.Lean.TSP.heldKarp

/-- Exact optimality of Held–Karp over all city permutations (`CslibFrontier`). -/
theorem heldKarp_isLeast_permutations {n : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (d : Fin (n + 1) → Fin (n + 1) → W) :
    IsLeast
      {c | ∃ L ∈ (List.finRange n).permutations,
        Cslib.Algorithms.Lean.TSP.walkCost d 0 (L.map Fin.succ) 0 = c}
      (heldKarp d) :=
  Cslib.Algorithms.Lean.TSP.isLeast_heldKarp_permutations d

/-- Decision-problem equivalence via Held–Karp (`CslibFrontier`). -/
theorem mem_TSP_iff_heldKarp_le {x : TSPInstance} {n : ℕ} (hn : x.dist.length = n + 1) :
    x ∈ TSP ↔ heldKarp (fun i j : Fin (n + 1) => Cslib.Complexity.TSP.dist x.dist i j) ≤ x.bound :=
  Cslib.Complexity.TSP.mem_TSP_iff_heldKarp_le hn

private theorem walkCost_finRange_map_eq_sum {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ)
    (f : Fin (n + 1) → Fin (n + 1)) :
    Cslib.Algorithms.Lean.TSP.walkCost d (f 0)
      ((List.finRange n).map fun k => f k.succ) (f 0) =
      ∑ i : Fin (n + 1), d (f i) (f (i + 1)) := by
  have hgen_end : ∀ (r : ℕ) (hr : r ≤ n) (t : Fin (n + 1)),
      Cslib.Algorithms.Lean.TSP.walkCost d (f 0)
        ((List.finRange r).map fun k => f ⟨k.val + 1, by omega⟩) t =
        (∑ k : Fin r, d (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩)) +
          d (f ⟨r, by omega⟩) t := by
    intro r
    induction r with
    | zero =>
      intro _ t
      simp [Cslib.Algorithms.Lean.TSP.walkCost]
    | succ r ihr =>
      intro hr t
      have hrr : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [Fin.last r] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_finRange] at h1
          by_cases hir : i < r
          · rw [List.getElem_append_left (by simp [hir])]
            simp
          · have hi : i = r := by omega
            subst hi
            rw [List.getElem_append_right (by simp)]
            simp [Fin.ext_iff]
      rw [hrr, List.map_append, List.map_singleton,
        Cslib.Algorithms.Lean.TSP.walkCost_append_singleton]
      have hmapr : ((List.finRange r).map Fin.castSucc).map (fun k : Fin (r + 1) =>
          f ⟨k.val + 1, by omega⟩) =
          (List.finRange r).map (fun k : Fin r => f ⟨k.val + 1, by omega⟩) := by
        rw [List.map_map]
        rfl
      simp only [Fin.val_last]
      rw [hmapr, ihr (by omega) (f ⟨r + 1, by omega⟩), Fin.sum_univ_castSucc]
      simp [Fin.last, add_assoc]
  have h0 := hgen_end n le_rfl (f 0)
  have hmap_eq : ((List.finRange n).map fun k => f k.succ) =
      ((List.finRange n).map fun k => f ⟨k.val + 1, by omega⟩) := by
    rfl
  rw [hmap_eq, h0, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hsucc : (k.castSucc : Fin (n + 1)) + 1 = ⟨k.val + 1, by omega⟩ := by
      ext
      rw [Fin.val_add]
      have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 % (n + 1) := rfl
      have hk1 : k.val + 1 < n + 1 := by omega
      rcases n with _ | m
      · exact absurd k.isLt (Nat.not_lt_zero _)
      · simp [Fin.val_castSucc, Nat.mod_eq_of_lt hk1]
    rw [hsucc]
    rfl
  · have hlast : (Fin.last n : Fin (n + 1)) + 1 = 0 := by
      ext
      simp [Fin.val_add, Fin.last]
    rw [hlast]
    rfl

/-- Exact agreement between `Cslib.Algorithms.Lean.TSP.heldKarp` and the minimum of
`tourCostNat d π` over all permutations `π : Equiv.Perm (Fin (n + 1))`. -/
theorem isLeast_heldKarp_tourCostNat {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    IsLeast (Set.range (tourCostNat d)) (heldKarp d) := by
  have hhk := heldKarp_isLeast_permutations d
  constructor
  · obtain ⟨L, hLperm, hLcost⟩ := hhk.1
    rw [List.mem_permutations] at hLperm
    have hLlen : L.length = n := by simpa using hLperm.length_eq
    have hLnd : L.Nodup := hLperm.nodup_iff.mpr (List.nodup_finRange n)
    have hLbij : Function.Bijective (fun k : Fin n => L.get (k.cast hLlen.symm)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij => ?_, rfl⟩
      have hidx := (List.nodup_iff_injective_get.mp hLnd) hij
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ hLbij
    let π : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun k => (σ k).succ)
        invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
        left_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp
        right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
    refine ⟨π, ?_⟩
    rw [← hLcost]
    have hL_eq : L.map Fin.succ = (List.finRange n).map fun k => π k.succ := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i hi1 hi2
        simp [π, σ, Equiv.ofBijective_apply]
    have hπ0 : π 0 = 0 := by simp [π]
    rw [hL_eq, ← hπ0, walkCost_finRange_map_eq_sum]
    rfl
  · rintro _ ⟨π, rfl⟩
    let π' : Equiv.Perm (Fin (n + 1)) := (Equiv.addRight (π.symm 0)).trans π
    have hπ'0 : π' 0 = 0 := by simp [π']
    have hrot : tourCostNat d π' = tourCostNat d π := tourCostNat_comp_add d π (π.symm 0)
    rw [← hrot]
    let L : List (Fin n) := (List.finRange n).map fun k =>
      (π' k.succ).pred (fun h => Fin.succ_ne_zero k (π'.injective (h.trans hπ'0.symm)))
    have hLnd : L.Nodup := by
      refine (List.nodup_finRange n).map fun i j hij => ?_
      have hsucc : (π' i.succ) = (π' j.succ) := by
        have h1 := congrArg Fin.succ hij
        simpa using h1
      exact Fin.succ_injective _ (π'.injective hsucc)
    have hLperm : L ∈ (List.finRange n).permutations := by
      rw [List.mem_permutations]
      refine (List.perm_ext_iff_of_nodup hLnd (List.nodup_finRange n)).mpr fun y => ?_
      simp only [List.mem_finRange, iff_true, L, List.mem_map]
      have hy0 : π'.symm y.succ ≠ 0 := by
        intro h
        have := congrArg π' h
        simp [hπ'0] at this
      refine ⟨(π'.symm y.succ).pred hy0, trivial, ?_⟩
      apply Fin.succ_injective
      simp
    have hLmap : L.map Fin.succ = (List.finRange n).map fun k => π' k.succ := by
      simp [L]
    have hcost : Cslib.Algorithms.Lean.TSP.walkCost d 0 (L.map Fin.succ) 0 =
        tourCostNat d π' := by
      rw [hLmap, ← hπ'0, walkCost_finRange_map_eq_sum]
      rfl
    exact hhk.2 ⟨L, hLperm, hcost⟩

/-- Real-valued optimal tour cost on an integer distance matrix equals `heldKarp d`. -/
theorem optimalTourCost_nat_eq_heldKarp {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    optimalTourCost (fun i j => (d i j : ℝ)) = ((heldKarp d : ℕ) : ℝ) := by
  have hleast := isLeast_heldKarp_tourCostNat d
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := hleast.1
    calc
      optimalTourCost (fun i j => (d i j : ℝ))
        ≤ tourCost (fun i j => (d i j : ℝ)) π := optimalTourCost_le _ π
      _ = (tourCostNat d π : ℝ) := tourCost_natCast d π
      _ = ((heldKarp d : ℕ) : ℝ) := by rw [hπ]
  · rw [le_optimalTourCost_iff]
    intro π
    rw [tourCost_natCast]
    exact Nat.cast_le.mpr (hleast.2 ⟨π, rfl⟩)

/-- **Eq. (1)** (§4.1.1, `main.tex:369-372`): uniform $\mathcal{O}(n^2 \cdot 2^n)$ standard-basis
Word-RAM running time of the Bellman–Held–Karp algorithm, recalled from `CslibFrontier`. -/
theorem heldKarp_wordRAM_time_isBigO :
    Cslib.WordRAM.UniformComputableInO .standard
      (fun I : Cslib.Algorithms.WordRAM.HeldKarp.Instance => heldKarp I.dist)
      (fun _ => Cslib.Algorithms.WordRAM.HeldKarp.Instance.encode)
      Cslib.Algorithms.WordRAM.HeldKarp.Instance.n
      (fun n _ => n ^ 2 * 2 ^ n)
      Cslib.Algorithms.WordRAM.HeldKarp.Instance.FitsWidth :=
  Cslib.Algorithms.WordRAM.HeldKarp.uniformComputableInO_heldKarp

/-- Exact halting instruction count of the Word-RAM Bellman–Held–Karp `program` on instance `I`
at word width `w` (defined via `Nat.find` on `Cslib.WordRAM.Executes`, defaulting to `0` when
`I.FitsWidth w` fails). -/
@[expose] noncomputable def heldKarpWordRAMSteps
    (I : Cslib.Algorithms.WordRAM.HeldKarp.Instance) (w : ℕ) : ℕ :=
  @dite ℕ
    (∃ m, Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.HeldKarp.program
      (.init I.encode) (heldKarp I.dist) m)
    (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred _) h)
    (fun _ => 0)

theorem heldKarpWordRAMSteps_executes
    {I : Cslib.Algorithms.WordRAM.HeldKarp.Instance} {w : ℕ} (hw : I.FitsWidth w) :
    Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.HeldKarp.program
      (.init I.encode) (heldKarp I.dist) (heldKarpWordRAMSteps I w) := by
  classical
  obtain ⟨m, _, hm⟩ := Cslib.Algorithms.WordRAM.HeldKarp.executes_program hw
  have hex : ∃ m, Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.HeldKarp.program
      (.init I.encode) (heldKarp I.dist) m := ⟨m, hm⟩
  simp only [heldKarpWordRAMSteps, hex, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem heldKarpWordRAMSteps_le
    {I : Cslib.Algorithms.WordRAM.HeldKarp.Instance} {w : ℕ} (hw : I.FitsWidth w) :
    heldKarpWordRAMSteps I w ≤ 80 * (I.n ^ 2 * 2 ^ I.n + 1) := by
  classical
  obtain ⟨m, hm_le, hm_exec⟩ := Cslib.Algorithms.WordRAM.HeldKarp.executes_program hw
  have hex : ∃ m, Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.HeldKarp.program
      (.init I.encode) (heldKarp I.dist) m := ⟨m, hm_exec⟩
  simp only [heldKarpWordRAMSteps, hex, ↓reduceDIte]
  exact (Nat.find_le hm_exec).trans hm_le

/-- **Eq. (1)** (§4.1.1, `main.tex:369-372`): real-valued `Asymptotics.IsBigO` time complexity
$T(n) = \mathcal{O}(2^n \cdot n^2)$ for the actual Word-RAM halting step count
`heldKarpWordRAMSteps (I n) (w n)` across any family of `(n + 1)`-city instances with fitting
word widths. -/
theorem heldKarp_time_bound_isBigO
    (I : ℕ → Cslib.Algorithms.WordRAM.HeldKarp.Instance) (w : ℕ → ℕ)
    (hn : ∀ n, (I n).n = n) (hw : ∀ n, (I n).FitsWidth (w n)) :
    (fun n : ℕ => (heldKarpWordRAMSteps (I n) (w n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (2 : ℝ) ^ n * (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨160, Filter.eventually_atTop.mpr ⟨1, fun n hn1_nat => ?_⟩⟩
  have hsteps : heldKarpWordRAMSteps (I n) (w n) ≤ 80 * (n ^ 2 * 2 ^ n + 1) := by
    simpa [hn n] using heldKarpWordRAMSteps_le (hw n)
  have hstepsR : (heldKarpWordRAMSteps (I n) (w n) : ℝ) ≤
      80 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n + 1) := by
    exact_mod_cast hsteps
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpos1 : (0 : ℝ) ≤ (heldKarpWordRAMSteps (I n) (w n) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
  have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Memory footprint of the Word-RAM Held–Karp dynamic-programming table on `n + 1` cities
(input header + `(n + 1)²` distance entries + `2ⁿ · (n + 1)` DP table). -/
@[expose] def heldKarpSpace (n : ℕ) : ℕ :=
  3 + (n + 1) * (n + 1) + 2 ^ n * (n + 1)

theorem heldKarpSpace_eq_wordRAM_spaceBound
    (I : Cslib.Algorithms.WordRAM.HeldKarp.Instance) :
    heldKarpSpace I.n = I.spaceBound :=
  rfl

/-- Sharp $\mathcal{O}(n \cdot 2^n)$ space complexity of the Held–Karp DP table. -/
theorem heldKarpSpace_isBigO_sharp :
    (fun n : ℕ => (heldKarpSpace n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨12, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnat_pow : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_ge_n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat_pow
  have hpow_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hcast : (heldKarpSpace n : ℝ) =
      3 + ((n : ℝ) + 1) * ((n : ℝ) + 1) + (2 : ℝ) ^ n * ((n : ℝ) + 1) := by
    simp [heldKarpSpace]
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Eq. (6)** (§4.1.4, `main.tex:469-472`): $M(n) = \mathcal{O}(n^2 \cdot 2^n)$ space bound
for the Held–Karp dynamic-programming algorithm. -/
theorem heldKarpSpace_isBigO :
    (fun n : ℕ => (heldKarpSpace n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨12, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnat_pow : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_ge_n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat_pow
  have hpow_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hcast : (heldKarpSpace n : ℝ) =
      3 + ((n : ℝ) + 1) * ((n : ℝ) + 1) + (2 : ℝ) ^ n * ((n : ℝ) + 1) := by
    simp [heldKarpSpace]
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsq : (n : ℝ) * (2 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hnsq (by positivity)
  nlinarith

/-! ## Section 4: MTZ ILP Formulation and Eq. (7) $\mathcal{O}(n^2)$ Space Complexity -/

/-- Feasible solution to the Miller–Tucker–Zemlin (MTZ) integer linear program for TSP on
`n + 2` cities (`Fin (n + 2)`): binary edge matrix `x`, auxiliary ordering potentials `u`,
degree-1 constraints, zero diagonal, and MTZ subtour-elimination inequalities. -/
@[ext] structure MTZSolution (n : ℕ) where
  /-- Binary edge-selection variables $x_{ij} \in \{0, 1\}$. -/
  x : Fin (n + 2) → Fin (n + 2) → ℕ
  /-- Node-ordering potential variables $u_i \in \mathbb{R}$. -/
  u : Fin (n + 2) → ℝ
  /-- Each edge variable is binary ($0$ or $1$). -/
  binary : ∀ i j, x i j = 0 ∨ x i j = 1
  /-- No self-loops ($x_{ii} = 0$). -/
  no_diag : ∀ i, x i i = 0
  /-- Out-degree constraint: each city has exactly one outgoing edge. -/
  out_deg : ∀ i, ∑ j : Fin (n + 2), x i j = 1
  /-- In-degree constraint: each city has exactly one incoming edge. -/
  in_deg : ∀ j, ∑ i : Fin (n + 2), x i j = 1
  /-- MTZ subtour-elimination inequalities for all non-origin cities $i, j \ne 0$:
  $u_i - u_j + (n + 1) x_{ij} \le n$. -/
  mtz : ∀ i j : Fin (n + 2), i ≠ 0 → j ≠ 0 →
    u i - u j + ((n + 1 : ℕ) : ℝ) * (x i j : ℝ) ≤ (n : ℝ)

/-- Linear objective value $\sum_{i,j} C_{ij} x_{ij}$ of an MTZ feasible solution. -/
@[expose] def mtzCost {n : ℕ} (C : Fin (n + 2) → Fin (n + 2) → ℝ) (sol : MTZSolution n) : ℝ :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), C i j * (sol.x i j : ℝ)

/-- Every rooted Hamiltonian tour permutation induces an MTZ-feasible ILP solution. -/
def mtzOfPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (h0 : π 0 = 0) : MTZSolution n where
  x i j := if j = π (π.symm i + 1) then 1 else 0
  u i := ((π.symm i).val : ℝ)
  binary i j := by split_ifs <;> simp
  no_diag i := by
    have hne : i ≠ π (π.symm i + 1) := by
      intro h
      have h1 : π.symm i = π.symm i + 1 := by
        simpa using congrArg π.symm h
      have h2 : (1 : Fin (n + 2)) = 0 := by
        have := congrArg (· - π.symm i) h1
        simpa using this.symm
      have h3 : ((1 : Fin (n + 2)) : ℕ) = 0 := congrArg Fin.val h2
      simp at h3
    simp [hne]
  out_deg i := by
    simp
  in_deg j := by
    have huniq : ∀ i : Fin (n + 2), (j = π (π.symm i + 1)) ↔ i = π (π.symm j - 1) := by
      intro i
      constructor
      · intro h
        have h1 : π.symm j = π.symm i + 1 := by simpa using congrArg π.symm h
        have h2 : π.symm i = π.symm j - 1 := by
          rw [h1]
          abel
        simpa [h2] using (π.apply_symm_apply i).symm
      · intro h
        subst h
        simp
    simp_rw [huniq]
    simp
  mtz i j hi hj := by
    have hi_pos : 1 ≤ (π.symm i).val := by
      have hne : π.symm i ≠ 0 := fun h => hi (by simpa [h, h0] using (π.apply_symm_apply i).symm)
      exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hj_pos : 1 ≤ (π.symm j).val := by
      have hne : π.symm j ≠ 0 := fun h => hj (by simpa [h, h0] using (π.apply_symm_apply j).symm)
      exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hi_le : (π.symm i).val ≤ n + 1 := Nat.le_of_lt_succ (π.symm i).isLt
    have hj_le : (π.symm j).val ≤ n + 1 := Nat.le_of_lt_succ (π.symm j).isLt
    split_ifs with hij
    · have hsucc_ne : π.symm i + 1 ≠ 0 := by
        intro h
        exact hj (by simpa [h, h0] using hij)
      have hlt : (π.symm i).val + 1 < n + 2 := by
        by_contra hge
        have heq : (π.symm i).val = n + 1 := by omega
        apply hsucc_ne
        ext
        simp [Fin.val_add, heq]
      have hval : (π.symm j).val = (π.symm i).val + 1 := by
        have hsymj : π.symm j = π.symm i + 1 := by simpa using congrArg π.symm hij
        rw [hsymj, Fin.val_add]
        simp [Nat.mod_eq_of_lt hlt]
      have hvalR : ((π.symm j).val : ℝ) = ((π.symm i).val : ℝ) + 1 := by exact_mod_cast hval
      push_cast
      linarith
    · have hi1 : (1 : ℝ) ≤ ((π.symm i).val : ℝ) := by exact_mod_cast hi_pos
      have hj1 : (1 : ℝ) ≤ ((π.symm j).val : ℝ) := by exact_mod_cast hj_pos
      have hi2 : ((π.symm i).val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi_le
      have hj2 : ((π.symm j).val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj_le
      push_cast
      linarith

theorem mtzCost_mtzOfPerm {n : ℕ} (C : Fin (n + 2) → Fin (n + 2) → ℝ)
    (π : Equiv.Perm (Fin (n + 2))) (h0 : π 0 = 0) :
    mtzCost C (mtzOfPerm π h0) = tourCost C π := by
  have hinner : ∀ i : Fin (n + 2),
      ∑ j : Fin (n + 2), C i j * ((mtzOfPerm π h0).x i j : ℝ) =
        C i (π (π.symm i + 1)) := by
    intro i
    rw [Finset.sum_eq_single (π (π.symm i + 1))]
    · simp [mtzOfPerm]
    · intro j _ hj
      simp [mtzOfPerm, hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [mtzCost, tourCost, hinner]
  refine Fintype.sum_equiv π.symm _ _ fun i => ?_
  rw [π.apply_symm_apply]

private lemma eq_one_iff_of_sum_eq_one {α : Type*} [Fintype α]
    {f : α → ℕ} (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, f a = 1 := by
  classical
  have hne : ∃ a : α, f a ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ a : α, f a = 0 := Finset.sum_eq_zero fun a _ => hall a
    omega
  obtain ⟨a, ha⟩ := hne
  have hfa : f a = 1 := by
    have hle : f a ≤ ∑ b : α, f b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine ⟨a, hfa, fun b hb => ?_⟩
  by_contra hba
  have hsum2 : f a + f b ≤ ∑ c : α, f c :=
    Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) (Finset.mem_univ b)
      (Ne.symm hba)
  omega

/-- Every feasible MTZ solution is the adjacency matrix of a single rooted Hamiltonian tour
permutation `π` on `n + 2` cities (no subtours are possible). -/
theorem exists_perm_of_mtz {n : ℕ} (sol : MTZSolution n) :
    ∃ (π : Equiv.Perm (Fin (n + 2))) (_ : π 0 = 0),
      ∀ i j : Fin (n + 2), sol.x i j = if j = π (π.symm i + 1) then 1 else 0 := by
  have hout : ∀ i : Fin (n + 2), ∃! j : Fin (n + 2), sol.x i j = 1 :=
    fun i => eq_one_iff_of_sum_eq_one (sol.out_deg i)
  have hin : ∀ j : Fin (n + 2), ∃! i : Fin (n + 2), sol.x i j = 1 :=
    fun j => eq_one_iff_of_sum_eq_one (sol.in_deg j)
  let σFun : Fin (n + 2) → Fin (n + 2) := fun i => (hout i).choose
  have hσ_spec : ∀ i, sol.x i (σFun i) = 1 := fun i => (hout i).choose_spec.1
  have hσ_iff : ∀ i j, sol.x i j = 1 ↔ j = σFun i := fun i j =>
    ⟨fun h => (hout i).choose_spec.2 j h, fun h => h ▸ hσ_spec i⟩
  have hσ_inj : Function.Injective σFun := fun i₁ i₂ h => by
    have h1 : sol.x i₁ (σFun i₂) = 1 := h ▸ hσ_spec i₁
    have h2 : sol.x i₂ (σFun i₂) = 1 := hσ_spec i₂
    exact ((hin (σFun i₂)).choose_spec.2 i₁ h1).trans ((hin (σFun i₂)).choose_spec.2 i₂ h2).symm
  let σ : Equiv.Perm (Fin (n + 2)) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, rfl⟩)
  have hσ_apply : ∀ i, σ i = σFun i := fun _ => rfl
  -- Every vertex lies in the orbit of 0 under σ; otherwise its cycle avoids 0 and violates MTZ.
  have horbit_all : ∀ v : Fin (n + 2), ∃ k : ℕ, σ^[k] 0 = v := by
    intro v
    by_contra hnot
    push Not at hnot
    have hfin : ∃ m : ℕ, 0 < m ∧ σ^[m] v = v := by
      have hcard : Fintype.card (Fin (n + 2)) < Fintype.card (Fin (n + 3)) := by simp
      obtain ⟨a, b, hab, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 3) => σ^[k.val] v) hcard
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · refine ⟨b.val - a.val, by omega, ?_⟩
        have hstep : σ^[a.val] (σ^[b.val - a.val] v) = σ^[a.val] v := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq.symm
        exact σ.injective.iterate a.val hstep
      · refine ⟨a.val - b.val, by omega, ?_⟩
        have hstep : σ^[b.val] (σ^[a.val - b.val] v) = σ^[b.val] v := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq
        exact σ.injective.iterate b.val hstep
    obtain ⟨m, hm_pos, hm_eq⟩ := hfin
    have hnonzero : ∀ k : ℕ, k ≤ m → σ^[k] v ≠ 0 := by
      intro k hk hzero
      apply hnot (m - k)
      rw [← hzero, ← Function.iterate_add_apply, Nat.sub_add_cancel hk, hm_eq]
    have hstep_u : ∀ k : ℕ, k ≤ m → sol.u v + (k : ℝ) ≤ sol.u (σ^[k] v) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hmtz := sol.mtz (σ^[k] v) (σ^[k + 1] v) (hnonzero k (by omega)) (hnonzero (k + 1) hk)
        have hx1 : sol.x (σ^[k] v) (σ^[k + 1] v) = 1 := by
          rw [Function.iterate_succ_apply', hσ_apply]
          exact hσ_spec (σ^[k] v)
        rw [hx1] at hmtz
        push_cast at hmtz ⊢
        linarith
    have hcontra := hstep_u m le_rfl
    rw [hm_eq] at hcontra
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hper_ex : ∃ p : ℕ, 0 < p ∧ σ^[p] 0 = 0 := by
    obtain ⟨k, hk⟩ := horbit_all (σ.symm 0)
    exact ⟨k + 1, Nat.succ_pos k, by rw [Function.iterate_succ_apply', hk, σ.apply_symm_apply]⟩
  classical
  let p : ℕ := Nat.find hper_ex
  have hp_spec : 0 < p ∧ σ^[p] 0 = 0 := Nat.find_spec hper_ex
  have hp_min : ∀ k, 0 < k → k < p → σ^[k] 0 ≠ 0 := fun k hk1 hk2 h =>
    Nat.find_min hper_ex hk2 ⟨hk1, h⟩
  have hmod : ∀ k : ℕ, σ^[k] 0 = σ^[k % p] 0 := by
    intro k
    have hmul : ∀ q : ℕ, σ^[p * q] 0 = 0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_comm (p * q) p, Function.iterate_add_apply, ih, hp_spec.2]
    have hdiv := (Nat.div_add_mod k p).symm
    calc
      σ^[k] 0 = σ^[p * (k / p) + k % p] 0 := congrArg (fun m => σ^[m] 0) hdiv
      _ = σ^[k % p + p * (k / p)] 0 := congrArg (fun m => σ^[m] 0) (Nat.add_comm _ _)
      _ = σ^[k % p] (σ^[p * (k / p)] 0) := Function.iterate_add_apply _ _ _ _
      _ = σ^[k % p] 0 := by rw [hmul (k / p)]
  have hinj_p : Function.Injective (fun k : Fin p => σ^[k.val] 0) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h0 : σ^[b.val - a.val] 0 = 0 := by
        apply σ.injective.iterate a.val
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hab.symm
      exact hp_min (b.val - a.val) (by omega) (by omega) h0
    · have h0 : σ^[a.val - b.val] 0 = 0 := by
        apply σ.injective.iterate b.val
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hab
      exact hp_min (a.val - b.val) (by omega) (by omega) h0
  have hsurj_p : Function.Surjective (fun k : Fin p => σ^[k.val] 0) := by
    intro v
    obtain ⟨k, hk⟩ := horbit_all v
    refine ⟨⟨k % p, Nat.mod_lt k hp_spec.1⟩, ?_⟩
    dsimp only
    rw [← hmod k, hk]
  have hp_eq : p = n + 2 := by
    have hcard := Fintype.card_of_bijective (⟨hinj_p, hsurj_p⟩ :
      Function.Bijective (fun k : Fin p => σ^[k.val] 0))
    simpa using hcard
  have hbij : Function.Bijective (fun k : Fin (n + 2) => σ^[k.val] 0) := by
    refine ⟨fun a b hab => ?_, fun v => ?_⟩
    · have ha : a.val < p := by omega
      have hb : b.val < p := by omega
      have h1 : (⟨a.val, ha⟩ : Fin p) = ⟨b.val, hb⟩ :=
        hinj_p (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb⟩) hab
      exact Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin p → ℕ) h1)
    · obtain ⟨k, hk⟩ := hsurj_p v
      exact ⟨⟨k.val, by omega⟩, hk⟩
  let π : Equiv.Perm (Fin (n + 2)) := Equiv.ofBijective _ hbij
  have hπ0 : π 0 = 0 := rfl
  have hπ_step : ∀ k : Fin (n + 2), π (k + 1) = σ (π k) := by
    intro k
    change σ^[(k + 1 : Fin (n + 2)).val] 0 = σ (σ^[k.val] 0)
    have hval1 : (k + 1 : Fin (n + 2)).val = (k.val + 1) % p := by
      rw [hp_eq, Fin.val_add]
      simp
    rw [hval1, ← hmod (k.val + 1), Function.iterate_succ_apply']
  refine ⟨π, hπ0, fun i j => ?_⟩
  have hnext : π (π.symm i + 1) = σFun i := by
    rw [hπ_step, π.apply_symm_apply, hσ_apply]
  rw [hnext]
  rcases sol.binary i j with h0 | h1
  · have hne : j ≠ σFun i := fun h => by
      have := (hσ_iff i j).mpr h
      omega
    rw [h0]
    simp [hne]
  · have heq : j = σFun i := (hσ_iff i j).mp h1
    rw [h1]
    simp [heq]

/-- Every MTZ feasible solution has objective value equal to a rooted Hamiltonian tour. -/
theorem exists_tourCost_eq_mtzCost {n : ℕ} (C : Fin (n + 2) → Fin (n + 2) → ℝ)
    (sol : MTZSolution n) :
    ∃ π : Equiv.Perm (Fin (n + 2)), mtzCost C sol = tourCost C π := by
  obtain ⟨π, h0, hx⟩ := exists_perm_of_mtz sol
  refine ⟨π, ?_⟩
  rw [← mtzCost_mtzOfPerm C π h0]
  simp only [mtzCost, mtzOfPerm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hx i j]

/-- Exact equivalence between the MTZ ILP optimum and `optimalTourCost C`. -/
theorem isLeast_mtzCost_optimalTourCost {n : ℕ} (C : Fin (n + 2) → Fin (n + 2) → ℝ) :
    IsLeast (Set.range (mtzCost C)) (optimalTourCost C) := by
  constructor
  · obtain ⟨π, hπ⟩ := exists_tourCost_eq_optimal C
    let π' : Equiv.Perm (Fin (n + 2)) := (Equiv.addRight (π.symm 0)).trans π
    have hπ'0 : π' 0 = 0 := by simp [π']
    refine ⟨mtzOfPerm π' hπ'0, ?_⟩
    rw [mtzCost_mtzOfPerm C π' hπ'0]
    have hrot : tourCost C π' = tourCost C π := by
      simpa [π'] using tourCost_comp_add C π (π.symm 0)
    rw [hrot, hπ]
  · rintro _ ⟨sol, rfl⟩
    obtain ⟨π, hπ⟩ := exists_tourCost_eq_mtzCost C sol
    rw [hπ]
    exact optimalTourCost_le C π

/-- Number of decision variables in the MTZ ILP on `m` cities ($m^2$ edge variables + $m$
ordering variables). -/
@[expose] def mtzVarCount (m : ℕ) : ℕ :=
  m ^ 2 + m

/-- Number of linear constraints in the MTZ ILP on `m` cities ($m$ no-self-loop diagonal
constraints $x_{ii} = 0$, $2m$ degree constraints, and $(m - 1)^2$ MTZ subtour-elimination
inequalities). -/
@[expose] def mtzConstraintCount (m : ℕ) : ℕ :=
  m + 2 * m + (m - 1) ^ 2

/-- Number of nonzero coefficient entries in the sparse constraint matrix of the MTZ ILP on
`m` cities ($m$ diagonal entries, $2m^2$ degree-row entries, and $3(m - 1)^2$ MTZ-row entries). -/
@[expose] def mtzSparseMatrixNNZ (m : ℕ) : ℕ :=
  m + 2 * m ^ 2 + 3 * (m - 1) ^ 2

/-- `mtzVarCount (n + 2)` matches the total number of scalar decision variables `(x, u)` in
`MTZSolution n`. -/
theorem card_mtzVars_eq (n : ℕ) :
    Fintype.card (Fin (n + 2) × Fin (n + 2)) + Fintype.card (Fin (n + 2)) =
      mtzVarCount (n + 2) := by
  simp [mtzVarCount, pow_two]

/-- `mtzConstraintCount (n + 2)` matches the total number of structural constraints
(`no_diag`, `out_deg`, `in_deg`, `mtz`) in `MTZSolution n`. -/
theorem card_mtzConstraints_eq (n : ℕ) :
    Fintype.card (Fin (n + 2)) + Fintype.card (Fin (n + 2)) + Fintype.card (Fin (n + 2)) +
        Fintype.card ({i : Fin (n + 2) // i ≠ 0} × {j : Fin (n + 2) // j ≠ 0}) =
      mtzConstraintCount (n + 2) := by
  let e : {i : Fin (n + 2) // i ≠ 0} ≃ Fin (n + 1) :=
    { toFun := fun i => i.1.pred i.2
      invFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
      left_inv := fun i => by ext; simp
      right_inv := fun k => by simp }
  have hcard : Fintype.card {i : Fin (n + 2) // i ≠ 0} = n + 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_fin, hcard, mtzConstraintCount]
  rw [show n + 2 - 1 = n + 1 from rfl]
  ring

/-- **Eq. (7)** (§4.1.4, `main.tex:476-479`): the MTZ ILP variable count scales as
$M(n) = \mathcal{O}(n^2)$. -/
theorem mtzVarCount_isBigO :
    (fun m : ℕ => (mtzVarCount m : ℝ)) =O[Filter.atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : (mtzVarCount m : ℝ) = (m : ℝ) ^ 2 + (m : ℝ) := by simp [mtzVarCount]
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Eq. (7)** (§4.1.4, `main.tex:476-479`): the MTZ ILP constraint count scales as
$M(n) = \mathcal{O}(n^2)$. -/
theorem mtzConstraintCount_isBigO :
    (fun m : ℕ => (mtzConstraintCount m : ℝ)) =O[Filter.atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hcast : (mtzConstraintCount m : ℝ) = (m : ℝ) + 2 * (m : ℝ) + ((m : ℝ) - 1) ^ 2 := by
    simp [mtzConstraintCount, hsub]
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Eq. (7)** (§4.1.4, `main.tex:476-479`): the sparse MTZ constraint-matrix nonzero count
scales as $\mathcal{O}(m^2)$. -/
theorem mtzSparseMatrixNNZ_isBigO :
    (fun m : ℕ => (mtzSparseMatrixNNZ m : ℝ)) =O[Filter.atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hcast :
      (mtzSparseMatrixNNZ m : ℝ) = (m : ℝ) + 2 * (m : ℝ) ^ 2 + 3 * ((m : ℝ) - 1) ^ 2 := by
    simp [mtzSparseMatrixNNZ, hsub]
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Eq. (7)** (§4.1.4, `main.tex:474-479`): generic ILP solver memory bound
$M(n) = \mathcal{O}(n^2)$. Any ILP formulation whose variable count `vars n` and constraint
count `cons n` are $\mathcal{O}(n^2)$, and whose memory footprint `M n` grows at most linearly
with `vars n + cons n`, satisfies $M(n) = \mathcal{O}(n^2)$. -/
theorem ilpMemory_isBigO {vars cons M : ℕ → ℝ}
    (hvars : vars =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2))
    (hcons : cons =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2))
    (hmem : M =O[Filter.atTop] (fun n : ℕ => vars n + cons n)) :
    M =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
  hmem.trans (hvars.add hcons)

/-- **Eq. (7)** (§4.1.4, `main.tex:474-479`) instantiated for the MTZ ILP formulation: any
memory model bounded linearly by `mtzVarCount m + mtzConstraintCount m + mtzSparseMatrixNNZ m`
satisfies $M(m) = \mathcal{O}(m^2)$. -/
theorem mtzMemory_isBigO {M : ℕ → ℝ}
    (hmem : M =O[Filter.atTop]
      (fun m : ℕ =>
        (mtzVarCount m : ℝ) + (mtzConstraintCount m : ℝ) + (mtzSparseMatrixNNZ m : ℝ))) :
    M =O[Filter.atTop] (fun m : ℕ => (m : ℝ) ^ 2) :=
  hmem.trans ((mtzVarCount_isBigO.add mtzConstraintCount_isBigO).add mtzSparseMatrixNNZ_isBigO)

end Papers.arxiv_2505_18278
