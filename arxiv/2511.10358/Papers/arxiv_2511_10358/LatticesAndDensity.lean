module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2511_10358.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.LiminfLimsup

/-!
# Canonical Lattices, Discrete Tori, Arithmetic Conditions, and Density (`arXiv:2511.10358`)

This module defines the geometric graphs and arithmetic/density predicates used throughout the
formalization of Zhiqiang Wan and Heng Zhang (`arXiv:2511.10358`):

* Canonical lattices `lattice1Graph` (`ℤ`), `latticeGraph d` (`Fin d → ℤ`, bridged directly to
  `DiscreteBox.discreteLaplacian`), and discrete tori `torusGraph N d` (`Fin d → ZMod N`).
* Asymptotically constant potential boundedness `bounded_of_tendsto_cofinite` and
  `tendsto_cofinite_iff_abs_ge`.
* Local arithmetic definitions `localWindow`, `localGcd`, `SatisfiesLAC`, `γ`-thickness
  (`boxLinf`, `IsThick`, `IsThickZ`), and lower Beurling density `lowerBeurlingDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Asymptotically constant potentials on `ℤ` -/

section Potentials

/-- Boundedness of an asymptotically constant potential `V(n) → c` as `|n| → ∞` on `ℤ`. -/
theorem bounded_of_tendsto_cofinite {V_pot : ℤ → ℝ} {c : ℝ}
    (hV : Tendsto V_pot cofinite (𝓝 c)) :
    ∃ M : ℝ, ∀ n : ℤ, |V_pot n| ≤ M := by
  classical
  have h1 : ∀ᶠ n : ℤ in cofinite, |V_pot n| ≤ |c| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hV 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    calc |V_pot n| = |(V_pot n - c) + c| := by ring_nf
      _ ≤ |V_pot n - c| + |c| := abs_add_le _ _
      _ ≤ |c| + 1 := by linarith
  have hfin : {n : ℤ | ¬ (|V_pot n| ≤ |c| + 1)}.Finite := h1
  let S : Finset ℤ := hfin.toFinset
  refine ⟨(|c| + 1) + ∑ m ∈ S, |V_pot m|, fun n ↦ ?_⟩
  by_cases hn : |V_pot n| ≤ |c| + 1
  · exact hn.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · have hnS : n ∈ S := hfin.mem_toFinset.mpr hn
    have hle : |V_pot n| ≤ ∑ m ∈ S, |V_pot m| :=
      Finset.single_le_sum (f := fun m ↦ |V_pot m|) (fun _ _ ↦ abs_nonneg _) hnS
    exact hle.trans (le_add_of_nonneg_left (by positivity))

theorem tendsto_cofinite_iff_abs_ge {V_pot : ℤ → ℝ} {c : ℝ} :
    Tendsto V_pot cofinite (𝓝 c) ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℤ, ∀ n : ℤ, R ≤ |n| → |V_pot n - c| < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hfin : {n : ℤ | ¬ (dist (V_pot n) c < ε)}.Finite := h ε hε
    by_cases hne : hfin.toFinset.Nonempty
    · refine ⟨(hfin.toFinset.image (|·|)).max' (hne.image _) + 1, fun n hn ↦ ?_⟩
      by_contra hbad
      have hmem : |n| ∈ hfin.toFinset.image (|·|) :=
        Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr (by simpa [Real.dist_eq] using hbad))
      have hle := Finset.le_max' _ _ hmem
      omega
    · refine ⟨0, fun n _ ↦ ?_⟩
      by_contra hbad
      exact hne ⟨n, hfin.mem_toFinset.mpr (by simpa [Real.dist_eq] using hbad)⟩
  · intro h ε hε
    obtain ⟨R, hR⟩ := h ε hε
    rw [eventually_cofinite]
    refine (Set.finite_Icc (-R) R).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hn
    have hlt : |n| < R := by
      by_contra hge
      exact hn (hR n (not_lt.mp hge))
    exact Set.mem_Icc.mpr ⟨by linarith [abs_lt.mp hlt |>.1], by linarith [abs_lt.mp hlt |>.2]⟩

end Potentials

/-! ### 2. Integer lattices `ℤ`, `ℤ^d`, and discrete tori `T_N^d` -/

section LatticesAndTori

/-- Nearest-neighbor graph structure on `ℤ`. -/
@[expose]
def lattice1Graph : SimpleGraph ℤ where
  Adj m n := |m - n| = 1
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun m h ↦ by simp at h⟩

theorem lattice1Graph_adj_iff (m n : ℤ) :
    lattice1Graph.Adj m n ↔ n = m + 1 ∨ n = m - 1 := by
  have hdef : lattice1Graph.Adj m n ↔ |m - n| = 1 := Iff.rfl
  rw [hdef, abs_eq zero_le_one]
  omega

instance instDecidableRelLattice1Graph : DecidableRel lattice1Graph.Adj :=
  fun m n ↦ decidable_of_iff (n = m + 1 ∨ n = m - 1) (lattice1Graph_adj_iff m n).symm

instance instLocallyFiniteLattice1Graph : lattice1Graph.LocallyFinite := fun m ↦
  Fintype.ofFinset {m + 1, m - 1} fun n ↦ by
    simp [SimpleGraph.mem_neighborSet, lattice1Graph_adj_iff]

theorem neighborFinset_lattice1Graph (m : ℤ) :
    lattice1Graph.neighborFinset m = {m + 1, m - 1} := by
  ext n
  simp only [SimpleGraph.mem_neighborFinset, lattice1Graph_adj_iff, Finset.mem_insert,
    Finset.mem_singleton]

theorem degree_lattice1Graph (m : ℤ) : lattice1Graph.degree m = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_lattice1Graph,
    Finset.card_pair (by omega)]

theorem boundedDegree_lattice1Graph : ∃ D : ℕ, ∀ m : ℤ, lattice1Graph.degree m ≤ D :=
  ⟨2, fun m ↦ (degree_lattice1Graph m).le⟩

theorem graphLaplacianFun_lattice1Graph (f : ℤ → ℂ) (n : ℤ) :
    graphLaplacianFun lattice1Graph f n = f (n + 1) + f (n - 1) - 2 * f n := by
  rw [graphLaplacianFun_apply, neighborFinset_lattice1Graph,
    Finset.sum_pair (by omega : n + 1 ≠ n - 1)]
  ring

/-- Nearest-neighbor graph structure on `Fin d → ℤ` via `DiscreteBox.IsLatticeEdge`. -/
@[expose]
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := DiscreteBox.IsLatticeEdge x y
  symm := ⟨fun _ _ h ↦ DiscreteBox.isLatticeEdge_symm h⟩
  loopless := ⟨fun x h ↦ DiscreteBox.not_isLatticeEdge_self x h⟩

instance instDecidableRelLatticeGraph (d : ℕ) : DecidableRel (latticeGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (DiscreteBox.IsLatticeEdge x y))

/-- Finite set of nearest neighbors of `x : Fin d → ℤ`. -/
@[expose]
def latticeNeighborFinset (d : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d × Bool)).image fun p ↦
    if p.2 then x + Pi.single p.1 (1 : ℤ) else x - Pi.single p.1 (1 : ℤ)

private lemma mem_latticeNeighborFinset_iff (d : ℕ) (x y : Fin d → ℤ) :
    y ∈ latticeNeighborFinset d x ↔ (latticeGraph d).Adj x y := by
  have hadj : (latticeGraph d).Adj x y ↔ DiscreteBox.IsLatticeEdge x y := Iff.rfl
  rw [hadj, DiscreteBox.isLatticeEdge_iff_exists, latticeNeighborFinset]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inr h.symm⟩
    · exact ⟨i, Or.inl h.symm⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl rfl⟩

instance instLocallyFiniteLatticeGraph (d : ℕ) : (latticeGraph d).LocallyFinite := fun x ↦
  Fintype.ofFinset (latticeNeighborFinset d x) fun y ↦ by
    rw [SimpleGraph.mem_neighborSet, mem_latticeNeighborFinset_iff]

theorem neighborFinset_latticeGraph (d : ℕ) (x : Fin d → ℤ) :
    (latticeGraph d).neighborFinset x = latticeNeighborFinset d x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, mem_latticeNeighborFinset_iff]

theorem degree_latticeGraph (d : ℕ) (x : Fin d → ℤ) : (latticeGraph d).degree x = 2 * d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_latticeGraph,
    latticeNeighborFinset,
    Finset.card_image_of_injective _ (DiscreteBox.lattice_neighbor_injective x),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem boundedDegree_latticeGraph (d : ℕ) :
    ∃ D : ℕ, ∀ x : Fin d → ℤ, (latticeGraph d).degree x ≤ D :=
  ⟨2 * d, fun x ↦ (degree_latticeGraph d x).le⟩

theorem graphLaplacianFun_latticeGraph {d : ℕ} (f : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    graphLaplacianFun (latticeGraph d) f x = DiscreteBox.discreteLaplacian f x := by
  rw [graphLaplacianFun_eq_sum_sub_degree, degree_latticeGraph, DiscreteBox.discreteLaplacian_def,
    neighborFinset_latticeGraph, latticeNeighborFinset,
    Finset.sum_image (fun p _ q _ h ↦ DiscreteBox.lattice_neighbor_injective x h),
    Fintype.sum_prod_type]
  have hsum : ∑ i : Fin d, ∑ b : Bool,
      f (if b then x + Pi.single i (1 : ℤ) else x - Pi.single i (1 : ℤ)) =
      ∑ i : Fin d, (f (x + Pi.single i (1 : ℤ)) + f (x - Pi.single i (1 : ℤ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  rw [hsum]
  push_cast
  ring

/-- Nearest-neighbor graph structure on the discrete torus `T_N^d = (Fin d → ZMod N)`. -/
@[expose]
def torusGraph (N d : ℕ) : SimpleGraph (Fin d → ZMod N) where
  Adj x y :=
    x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j (1 : ZMod N) ∨ y = x - Pi.single j (1 : ZMod N)
  symm := ⟨by
    rintro x y ⟨hne, j, rfl | rfl⟩
    · refine ⟨hne.symm, j, Or.inr ?_⟩
      simp [add_sub_cancel_right]
    · refine ⟨hne.symm, j, Or.inl ?_⟩
      simp [sub_add_cancel]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelTorusGraph (N d : ℕ) : DecidableRel (torusGraph N d).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j (1 : ZMod N) ∨ y = x - Pi.single j (1 : ZMod N))
    Iff.rfl

theorem boundedDegree_torusGraph (N d : ℕ) [NeZero N] :
    ∃ D : ℕ, ∀ x : Fin d → ZMod N, (torusGraph N d).degree x ≤ D :=
  ⟨Fintype.card (Fin d → ZMod N), fun x ↦ (SimpleGraph.degree_lt_card_verts x).le⟩

theorem torus_neighbor_injective {N d : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    Function.Injective fun p : Fin d × Bool ↦
      if p.2 then x + Pi.single p.1 (1 : ZMod N) else x - Pi.single p.1 (1 : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    have h1n : 1 < N := by omega
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1n, ZMod.val_zero] at this
    exact one_ne_zero this
  have h20 : (2 : ZMod N) ≠ 0 := by
    intro h
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h)
    have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
  have hval := congr_fun heq i
  cases b₁ <;> cases b₂ <;> by_cases hij : i = j
  · subst hij; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij] at hval
    exact absurd (by linear_combination -hval : (1 : ZMod N) = 0) h10
  · subst hij; simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.add_apply,
      Pi.single_eq_same] at hval
    have : (2 : ZMod N) = 0 := by
      calc (2 : ZMod N) = (x i + 1) - (x i - 1) := by ring
        _ = (x i - 1) - (x i - 1) := by rw [← hval]
        _ = 0 := sub_self _
    exact absurd this h20
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij] at hval
    exact absurd (by linear_combination -hval : (1 : ZMod N) = 0) h10
  · subst hij; simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_same] at hval
    have : (2 : ZMod N) = 0 := by
      calc (2 : ZMod N) = (x i + 1) - (x i - 1) := by ring
        _ = (x i - 1) - (x i - 1) := by rw [hval]
        _ = 0 := sub_self _
    exact absurd this h20
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij] at hval
    exact absurd (by linear_combination hval : (1 : ZMod N) = 0) h10
  · subst hij; rfl
  · simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij] at hval
    exact absurd (by linear_combination hval : (1 : ZMod N) = 0) h10

theorem graphLaplacianFun_torusGraph {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    (f : (Fin d → ZMod N) → ℂ) (x : Fin d → ZMod N) :
    graphLaplacianFun (torusGraph N d) f x =
      (∑ j : Fin d, (f (x + Pi.single j (1 : ZMod N)) + f (x - Pi.single j (1 : ZMod N)))) -
        2 * (d : ℂ) * f x := by
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    have h1n : 1 < N := by omega
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1n, ZMod.val_zero] at this
    exact one_ne_zero this
  let S : Finset (Fin d → ZMod N) := (Finset.univ : Finset (Fin d × Bool)).image fun p ↦
    if p.2 then x + Pi.single p.1 (1 : ZMod N) else x - Pi.single p.1 (1 : ZMod N)
  have hnf : (torusGraph N d).neighborFinset x = S := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    have hadj : (torusGraph N d).Adj x y ↔
        x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j (1 : ZMod N) ∨
          y = x - Pi.single j (1 : ZMod N) := Iff.rfl
    rw [hadj]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool,
      Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨_, j, rfl | rfl⟩
      · exact ⟨j, Or.inr rfl⟩
      · exact ⟨j, Or.inl rfl⟩
    · rintro ⟨j, h | h⟩
      · refine ⟨fun hxy ↦ ?_, j, Or.inr h.symm⟩
        have hv := congr_fun (h.trans hxy.symm) j
        simp only [Pi.sub_apply, Pi.single_eq_same] at hv
        exact h10 (by linear_combination -hv)
      · refine ⟨fun hxy ↦ ?_, j, Or.inl h.symm⟩
        have hv := congr_fun (h.trans hxy.symm) j
        simp only [Pi.add_apply, Pi.single_eq_same] at hv
        exact h10 (by linear_combination hv)
  have hdeg : (torusGraph N d).degree x = 2 * d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
    rw [Finset.card_image_of_injective _ (torus_neighbor_injective hN x), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [graphLaplacianFun_eq_sum_sub_degree, hdeg, hnf,
    Finset.sum_image (fun p _ q _ h ↦ torus_neighbor_injective hN x h), Fintype.sum_prod_type]
  have hsum : ∑ i : Fin d, ∑ b : Bool,
      f (if b then x + Pi.single i (1 : ZMod N) else x - Pi.single i (1 : ZMod N)) =
      ∑ i : Fin d, (f (x + Pi.single i (1 : ZMod N)) + f (x - Pi.single i (1 : ZMod N))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  rw [hsum]
  push_cast
  ring

end LatticesAndTori

/-! ### 3. Local arithmetic condition (LAC), thickness, and Beurling density -/

section ArithmeticAndDensity

/-- The finite slice `E ∩ [m - L, m + L]` on `ℤ`. -/
@[expose]
def localWindow (E : Set ℤ) (m : ℤ) (L : ℕ) : Finset ℤ := by
  classical exact (Finset.Icc (m - (L : ℤ)) (m + (L : ℤ))).filter (· ∈ E)

@[simp]
theorem mem_localWindow {E : Set ℤ} {m : ℤ} {L : ℕ} {s : ℤ} :
    s ∈ localWindow E m L ↔ m - (L : ℤ) ≤ s ∧ s ≤ m + (L : ℤ) ∧ s ∈ E := by
  classical
  simp [localWindow, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The local greatest common divisor `𝔤(S)` of pairwise differences in a finite set `S ⊂ ℤ`,
returning `0` when `|S| ≤ 1`. -/
@[expose]
def localGcd (S : Finset ℤ) : ℕ :=
  (S ×ˢ S).gcd fun p ↦ (p.1 - p.2).natAbs

theorem localGcd_eq_zero_of_card_le_one {S : Finset ℤ} (hS : S.card ≤ 1) : localGcd S = 0 := by
  rw [localGcd, Finset.gcd_eq_zero_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  have heq : p.1 = p.2 := Finset.card_le_one.mp hS p.1 hp.1 p.2 hp.2
  simp [heq]

theorem localGcd_dvd_natAbs {S : Finset ℤ} {s s' : ℤ} (hs : s ∈ S) (hs' : s' ∈ S) :
    localGcd S ∣ (s - s').natAbs := by
  rw [localGcd]
  exact Finset.gcd_dvd (f := fun p : ℤ × ℤ ↦ (p.1 - p.2).natAbs) (b := (s, s'))
    (Finset.mem_product.mpr ⟨hs, hs'⟩)

theorem localGcd_dvd_sub {S : Finset ℤ} {s s' : ℤ} (hs : s ∈ S) (hs' : s' ∈ S) :
    (localGcd S : ℤ) ∣ s - s' :=
  Int.natCast_dvd.mpr (localGcd_dvd_natAbs hs hs')

theorem dvd_localGcd {S : Finset ℤ} {d : ℕ}
    (hd : ∀ s ∈ S, ∀ s' ∈ S, (d : ℤ) ∣ s - s') : d ∣ localGcd S := by
  rw [localGcd, Finset.dvd_gcd_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact Int.natCast_dvd.mp (hd p.1 hp.1 p.2 hp.2)

theorem two_le_card_of_localGcd_eq_one {S : Finset ℤ} (h : localGcd S = 1) : 2 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  rw [localGcd_eq_zero_of_card_le_one hle] at h
  exact zero_ne_one h

theorem localGcd_pos_of_two_le_card {S : Finset ℤ} (h : 2 ≤ S.card) : 0 < localGcd S := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [localGcd, Finset.gcd_eq_zero_iff] at h0
  obtain ⟨s, hs, s', hs', hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le one_lt_two h)
  have hzero := h0 (s, s') (Finset.mem_product.mpr ⟨hs, hs'⟩)
  exact hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero))

/-- Local Arithmetic Condition (LAC) for `E ⊂ ℤ`: there exists `L > 0` such that the pairwise
differences in `E ∩ [m - L, m + L]` have greatest common divisor `1` for every `m ∈ ℤ`. -/
@[expose]
def SatisfiesLAC (E : Set ℤ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ m : ℤ, localGcd (localWindow E m L) = 1

/-- Discrete `ℓ^∞`-ball `{y ∈ ℤ^d : ‖y - x‖_∞ ≤ L}` centered at `x` of radius `L`. -/
@[expose]
def boxLinf {d : ℕ} (x : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (x i - (L : ℤ)) (x i + (L : ℤ))

@[simp]
theorem mem_boxLinf {d : ℕ} {x y : Fin d → ℤ} {L : ℕ} :
    y ∈ boxLinf x L ↔ ∀ i : Fin d, |y i - x i| ≤ (L : ℤ) := by
  simp only [boxLinf, Fintype.mem_piFinset, Finset.mem_Icc, abs_sub_le_iff]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem card_boxLinf {d : ℕ} (x : Fin d → ℤ) (L : ℕ) :
    (boxLinf x L).card = (2 * L + 1) ^ d := by
  rw [boxLinf, Fintype.card_piFinset]
  have hterm : ∀ i : Fin d, (Finset.Icc (x i - (L : ℤ)) (x i + (L : ℤ))).card = 2 * L + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [hterm]

/-- Counting-measure `γ`-thickness of a subset `E ⊂ ℤ^d`. -/
@[expose]
def IsThick {d : ℕ} (γ : ℝ) (E : Set (Fin d → ℤ)) : Prop :=
  ∃ L : ℕ, 0 < L ∧ by
    classical exact ∀ x : Fin d → ℤ,
      γ * ((boxLinf x L).card : ℝ) ≤ (((boxLinf x L).filter (· ∈ E)).card : ℝ)

/-- Counting-measure `γ`-thickness of a one-dimensional subset `E ⊂ ℤ`. -/
@[expose]
def IsThickZ (γ : ℝ) (E : Set ℤ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ x : ℤ, γ * (2 * (L : ℝ) + 1) ≤ ((localWindow E x L).card : ℝ)

/-- Number of elements of `E ⊂ ℤ` in `[x - R, x + R]`. -/
@[expose]
def beurlingCount (E : Set ℤ) (x R : ℝ) : ℕ := by
  classical exact ((Finset.Icc (⌈x - R⌉ : ℤ) (⌊x + R⌋ : ℤ)).filter (· ∈ E)).card

theorem beurlingCount_eq_ncard (E : Set ℤ) (x R : ℝ) :
    beurlingCount E x R = {n : ℤ | n ∈ E ∧ (n : ℝ) ∈ Set.Icc (x - R) (x + R)}.ncard := by
  classical
  have hset : ((Finset.Icc (⌈x - R⌉ : ℤ) (⌊x + R⌋ : ℤ)).filter (· ∈ E) : Set ℤ) =
      {n : ℤ | n ∈ E ∧ (n : ℝ) ∈ Set.Icc (x - R) (x + R)} := by
    ext n
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_Icc,
      Int.ceil_le, Int.le_floor]
    tauto
  rw [← hset, Set.ncard_coe_finset]
  rfl

private lemma beurlingCount_div_le_two (E : Set ℤ) (x R : ℝ) (hR : 1 ≤ R) :
    (beurlingCount E x R : ℝ) / (2 * R) ≤ 2 := by
  classical
  have hR0 : 0 < 2 * R := by linarith
  rw [div_le_iff₀ hR0]
  have hcard : beurlingCount E x R ≤ (Finset.Icc (⌈x - R⌉ : ℤ) (⌊x + R⌋ : ℤ)).card :=
    Finset.card_filter_le _ _
  have hreal : ((Finset.Icc (⌈x - R⌉ : ℤ) (⌊x + R⌋ : ℤ)).card : ℝ) ≤ 2 * R + 2 := by
    rw [Int.card_Icc]
    by_cases hle : (⌈x - R⌉ : ℤ) ≤ (⌊x + R⌋ : ℤ) + 1
    · have hsub : (((⌊x + R⌋ : ℤ) + 1 - (⌈x - R⌉ : ℤ)).toNat : ℝ) =
          (⌊x + R⌋ : ℝ) + 1 - (⌈x - R⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hsub]
      have h1 : (⌊x + R⌋ : ℝ) ≤ x + R := Int.floor_le _
      have h2 : x - R ≤ (⌈x - R⌉ : ℝ) := Int.le_ceil _
      linarith
    · have hzero : ((⌊x + R⌋ : ℤ) + 1 - (⌈x - R⌉ : ℤ)).toNat = 0 :=
        Int.toNat_of_nonpos (by omega)
      rw [hzero]
      simp only [Nat.cast_zero]
      linarith
  have hle_real : (beurlingCount E x R : ℝ) ≤ 2 * R + 2 :=
    (by exact_mod_cast hcard : (beurlingCount E x R : ℝ) ≤ _).trans hreal
  linarith

/-- Lower Beurling density `d⁻(E)` of a discrete subset `E ⊂ ℤ`. -/
@[expose]
def lowerBeurlingDensity (E : Set ℤ) : ℝ :=
  Filter.liminf (fun R : ℝ ↦ ⨅ x : ℝ, (beurlingCount E x R : ℝ) / (2 * R)) Filter.atTop

theorem lt_lowerBeurlingDensity_iff {E : Set ℤ} {σ : ℝ} :
    σ < lowerBeurlingDensity E ↔
      ∃ σ' : ℝ, σ < σ' ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ x : ℝ, σ' ≤ (beurlingCount E x R : ℝ) / (2 * R) := by
  let f : ℝ → ℝ := fun R ↦ ⨅ x : ℝ, (beurlingCount E x R : ℝ) / (2 * R)
  have hf_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f := by
    refine ⟨0, Filter.eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩⟩
    change 0 ≤ ⨅ x : ℝ, (beurlingCount E x R : ℝ) / (2 * R)
    exact le_ciInf fun x ↦ by
      have hRpos : 0 ≤ 2 * R := by linarith
      exact div_nonneg (Nat.cast_nonneg _) hRpos
  have hf_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f := by
    refine ⟨2, fun b hb ↦ ?_⟩
    obtain ⟨R, hbR, hR1⟩ :=
      ((Filter.eventually_map.mp hb).and (Filter.eventually_ge_atTop (1 : ℝ))).exists
    have hbdx : BddBelow (Set.range fun y : ℝ ↦ (beurlingCount E y R : ℝ) / (2 * R)) :=
      ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ div_nonneg (Nat.cast_nonneg _) (by linarith)⟩
    have hfR : f R ≤ 2 := (ciInf_le hbdx 0).trans (beurlingCount_div_le_two E 0 R hR1)
    exact le_trans hbR hfR
  constructor
  · intro hlt
    obtain ⟨σ', hlt1, hlt2⟩ := exists_between hlt
    have hev : ∀ᶠ R : ℝ in Filter.atTop, σ' < f R :=
      Filter.eventually_lt_of_lt_liminf hlt2 hf_bdd
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev
    refine ⟨σ', hlt1, max R₁ 1, by positivity, fun R hR x ↦ ?_⟩
    have hfR := (hR₁ R ((le_max_left _ _).trans hR)).le
    have hbdx : BddBelow (Set.range fun y : ℝ ↦ (beurlingCount E y R : ℝ) / (2 * R)) :=
      ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ div_nonneg (Nat.cast_nonneg _)
        (by have : (1 : ℝ) ≤ R := (le_max_right _ _).trans hR; linarith)⟩
    exact hfR.trans (ciInf_le hbdx x)
  · rintro ⟨σ', hlt, R₀, hR₀, hbd⟩
    have hev : ∀ᶠ R : ℝ in Filter.atTop, σ' ≤ f R := by
      filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
      exact le_ciInf fun x ↦ hbd R hR x
    exact hlt.trans_le (Filter.le_liminf_of_le hf_cobdd hev)

end ArithmeticAndDensity

end Papers.arxiv_2511_10358

end
