module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Order Bounds on Proximity, Remoteness, and Radius

Formalizes the classical order bounds on proximity, remoteness, and radius recalled in Section 1 of
`arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with bounded faces" by Peter
Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under standard Lean axioms.

## Main declarations

- **Path and cycle metric calculations**:
  `distWeight_pathGraph`, `graphWeight_pathGraph`, `maxDistWeight_pathGraph`,
  `proximity_pathGraph`, `remoteness_pathGraph`,
  `distWeight_cycleGraph`, `graphWeight_cycleGraph`, `proximity_cycleGraph`.
- **Proximity and remoteness bounds given order (Zelinka, Aouchiche–Hansen)**:
  `one_le_proximity`, `proximity_eq_one_iff`, `proximity_eq_one_iff_exists_degree`,
  `proximity_le_upper`, `proximity_eq_upper_iff`,
  `one_le_remoteness`, `remoteness_eq_one_iff`,
  `remoteness_le_half`, `remoteness_eq_half_iff`.
- **Radius bound given order**:
  `two_mul_radius_le_card`, `toNat_radius_le_half_card`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Helper arithmetic and path/cycle calculations -/

section PathCycleCalculations

private lemma sum_range_succ_id (m : ℕ) :
    ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hmul : 2 * (m * (m + 1) / 2 + (m + 1)) = 2 * ((m + 1) * (m + 2) / 2) := by
      rw [Nat.mul_add, h1, h2]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul

private lemma two_dvd_mul_sub_one (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases n with _ | n
  · simp
  · rw [Nat.succ_sub_one, mul_comm]
    exact (Nat.even_mul_succ_self n).two_dvd

private lemma nat_sq_div_four_eq (n : ℕ) :
    n ^ 2 / 4 = (n ^ 2 - if Even n then 0 else 1) / 4 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    simp [he]
  · have ho : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    simp only [ho, ↓reduceIte]
    have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega

private lemma nat_sq_div_four_eq_ite (n : ℕ) :
    n ^ 2 / 4 = if Even n then n ^ 2 / 4 else (n ^ 2 - 1) / 4 := by
  split_ifs with h
  · rfl
  · rw [nat_sq_div_four_eq n]
    simp [h]

private lemma cast_sq_div_four_div_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ((n ^ 2 / 4 : ℕ) : ℝ) / ((n : ℝ) - 1) =
      if Even n then ((n : ℝ) + 1) / 4 + 1 / (4 * ((n : ℝ) - 1)) else ((n : ℝ) + 1) / 4 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    have hdiv : (k + k) ^ 2 / 4 = k ^ 2 := by
      have hsq : (k + k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have hk1 : 1 ≤ k := by omega
    have hden' : (2 : ℝ) * (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    simp only [he, ↓reduceIte, hdiv]
    rw [show ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring]
    push_cast
    have h4 : (4 : ℝ) * (2 * (k : ℝ) - 1) ≠ 0 := mul_ne_zero (by norm_num) hden'
    rw [div_add_div _ _ (by norm_num) h4, div_eq_div_iff hden' (mul_ne_zero (by norm_num) h4)]
    ring
  · have ho : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    have hdiv : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ho, ↓reduceIte, hdiv]
    push_cast
    rw [show (2 : ℝ) * k + 1 - 1 = 2 * k by ring,
      show (2 : ℝ) * k + 1 + 1 = 2 * (k + 1) by ring]
    field_simp [hk0]
    ring

/-- Transmission of vertex `i` in `pathGraph n`. -/
theorem distWeight_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).distWeight i = i.val * (i.val + 1) / 2 + (n - 1 - i.val) * (n - i.val) / 2 := by
  rw [SimpleGraph.distWeight_def]
  have hdist : ∀ j : Fin n, (pathGraph n).dist i j = Nat.dist i.val j.val :=
    dist_pathGraph_eq_natDist i
  simp_rw [hdist]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Nat.dist i.val k)]
  have hsplit : Finset.range n = Finset.range ((i.val + 1) + (n - 1 - i.val)) := by
    congr 1
    omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  · have hleft : ∑ k ∈ Finset.range (i.val + 1), Nat.dist i.val k =
        ∑ k ∈ Finset.range (i.val + 1), (i.val - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
    rw [hleft]
    have hrefl := Finset.sum_range_reflect (fun k : ℕ ↦ k) (i.val + 1)
    have hsub : ∑ k ∈ Finset.range (i.val + 1), (i.val - k) =
        ∑ k ∈ Finset.range (i.val + 1), k := by
      simpa [Nat.add_sub_cancel] using hrefl
    rw [hsub, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  · have hright : ∑ k ∈ Finset.range (n - 1 - i.val), Nat.dist i.val (i.val + 1 + k) =
        ∑ k ∈ Finset.range (n - 1 - i.val), (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    rw [hright, sum_range_succ_id]
    have heq : n - 1 - i.val + 1 = n - i.val := by omega
    rw [heq]

private lemma pathGraph_distWeight_ge_sq_div_four {n : ℕ} (i : Fin n) :
    n ^ 2 / 4 ≤ (pathGraph n).distWeight i := by
  rw [distWeight_pathGraph]
  have h1 : 2 ∣ i.val * (i.val + 1) := (Nat.even_mul_succ_self i.val).two_dvd
  have h2 : 2 ∣ (n - 1 - i.val) * (n - i.val) := by
    have : n - i.val = (n - 1 - i.val) + 1 := by omega
    rw [this]
    exact (Nat.even_mul_succ_self (n - 1 - i.val)).two_dvd
  have hmul : 2 * (i.val * (i.val + 1) / 2 + (n - 1 - i.val) * (n - i.val) / 2) =
      i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
  have halg : n ^ 2 ≤ 2 * (i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val)) + 1 := by
    have hi : i.val < n := i.isLt
    zify [show i.val ≤ n - 1 by omega, show i.val ≤ n by omega, show 1 ≤ n by omega]
    nlinarith [sq_nonneg (2 * (i.val : ℤ) - ((n : ℤ) - 1))]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h4 : (k + k) ^ 2 ≤
        2 * (i.val * (i.val + 1) + (k + k - 1 - i.val) * (k + k - i.val)) := by
      have hi : i.val < k + k := i.isLt
      have hne : 2 * (i.val : ℤ) - ((k + k : ℤ) - 1) ≠ 0 := by omega
      have hodd : 1 ≤ (2 * (i.val : ℤ) - ((k + k : ℤ) - 1)) ^ 2 := by
        nlinarith [sq_abs (2 * (i.val : ℤ) - ((k + k : ℤ) - 1)), Int.one_le_abs hne]
      zify [show i.val ≤ k + k - 1 by omega, show i.val ≤ k + k by omega,
        show 1 ≤ k + k by omega]
      nlinarith
    omega
  · have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega

private lemma pathGraph_distWeight_mid {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).distWeight ⟨n / 2, by omega⟩ = n ^ 2 / 4 := by
  rw [distWeight_pathGraph]
  dsimp only
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    have h1 : k + k - 1 - k = k - 1 := by omega
    have h2 : k + k - k = k := by omega
    have hsq : (k + k) ^ 2 / 4 = k ^ 2 := by
      have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    rw [hdiv, h1, h2, hsq]
    have hd1 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have hd2 : 2 ∣ (k - 1) * k := by
      rw [mul_comm]
      exact two_dvd_mul_sub_one k
    have hsum : k * (k + 1) + (k - 1) * k = 2 * k ^ 2 := by
      zify [show 1 ≤ k by omega]; ring
    omega
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have h1 : 2 * k + 1 - 1 - k = k := by omega
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    have hsq : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
      have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    rw [hdiv, h1, h2, hsq]
    have hd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    omega

/-- Minimum transmission (`graphWeight`) of `pathGraph n` for `n ≥ 2`. -/
theorem graphWeight_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).graphWeight = (n ^ 2 - if Even n then 0 else 1) / 4 := by
  rw [← nat_sq_div_four_eq]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · calc (pathGraph n).graphWeight
        ≤ (pathGraph n).distWeight ⟨n / 2, by omega⟩ := (pathGraph n).graphWeight_le_distWeight _
      _ = n ^ 2 / 4 := pathGraph_distWeight_mid (by omega)
  · obtain ⟨i, hi⟩ := (pathGraph n).exists_distWeight_eq_graphWeight
    exact hi ▸ pathGraph_distWeight_ge_sq_div_four i

/-- Maximum transmission (`maxDistWeight`) of `pathGraph n` for `n ≥ 2`. -/
theorem maxDistWeight_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxDistWeight (pathGraph n) = n * (n - 1) / 2 := by
  rw [maxDistWeight_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [distWeight_pathGraph]
    have h1 : 2 ∣ i.val * (i.val + 1) := (Nat.even_mul_succ_self i.val).two_dvd
    have h2 : 2 ∣ (n - 1 - i.val) * (n - i.val) := by
      have : n - i.val = (n - 1 - i.val) + 1 := by omega
      rw [this]
      exact (Nat.even_mul_succ_self (n - 1 - i.val)).two_dvd
    have h3 : 2 ∣ n * (n - 1) := two_dvd_mul_sub_one n
    have hle : i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val) ≤ n * (n - 1) := by
      have hi : i.val < n := i.isLt
      zify [show i.val ≤ n - 1 by omega, show i.val ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    omega
  · have h0 : (pathGraph n).distWeight ⟨0, by omega⟩ = n * (n - 1) / 2 := by
      rw [distWeight_pathGraph]
      simp [mul_comm]
    rw [← h0]
    exact Finset.le_sup (f := (pathGraph n).distWeight) (Finset.mem_univ _)

/-- Exact proximity of `pathGraph n` for `n ≥ 2`. -/
theorem proximity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    proximity (pathGraph n) =
      if Even n then ((n : ℝ) + 1) / 4 + 1 / (4 * ((n : ℝ) - 1)) else ((n : ℝ) + 1) / 4 := by
  rw [proximity_def, Fintype.card_fin, graphWeight_pathGraph hn, ← nat_sq_div_four_eq]
  exact cast_sq_div_four_div_sub_one hn

/-- Exact remoteness of `pathGraph n` for `n ≥ 2`. -/
theorem remoteness_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    remoteness (pathGraph n) = (n : ℝ) / 2 := by
  rw [remoteness_def, Fintype.card_fin, maxDistWeight_pathGraph hn]
  have hdvd : 2 ∣ n * (n - 1) := two_dvd_mul_sub_one n
  have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdvd
    have hmulR : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      simpa using this
    linarith
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hcast]
  field_simp

private lemma sum_range_min_sub (n : ℕ) :
    ∑ d ∈ Finset.range n, min d (n - d) = n ^ 2 / 4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : min 0 (m + 2 - 0) = 0 := by simp
      have hlast : min (m + 1) (m + 2 - (m + 1)) = 1 := by omega
      have hmid : ∑ k ∈ Finset.range m, min (k + 1) (m + 2 - (k + 1)) =
          ∑ k ∈ Finset.range m, (min k (m - k) + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        omega
      rw [h0, hlast, hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, ih m (by omega)]
      have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
      omega

/-- Every vertex of `cycleGraph n` (`n ≥ 2`) has transmission `⌊n² / 4⌋`. -/
theorem distWeight_cycleGraph {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (cycleGraph n).distWeight i = if Even n then n ^ 2 / 4 else (n ^ 2 - 1) / 4 := by
  have : NeZero n := ⟨by omega⟩
  rw [← nat_sq_div_four_eq_ite, SimpleGraph.distWeight_def]
  simp_rw [dist_cycleGraph, cycleDist_def]
  let e : Fin n ≃ Fin n := Equiv.subRight i
  have hsum : ∑ j : Fin n, min (j - i).val (i - j).val =
      ∑ d : Fin n, min d.val (-d).val := by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    have hneg : -(j - i) = i - j := by abel
    simp [e, hneg]
  rw [hsum]
  have hval : ∀ d : Fin n, min d.val (-d).val = min d.val (n - d.val) := fun d ↦ by
    rw [Fin.val_neg]
    split_ifs with h0
    · simp [h0]
    · rfl
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ min d (n - d))]
  exact sum_range_min_sub n

/-- Minimum transmission (`graphWeight`) of `cycleGraph n` for `n ≥ 2`. -/
theorem graphWeight_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).graphWeight = if Even n then n ^ 2 / 4 else (n ^ 2 - 1) / 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := (cycleGraph n).exists_distWeight_eq_graphWeight
  rw [← hi, distWeight_cycleGraph hn i]

/-- For `n ≥ 2`, `cycleGraph n` has the same proximity as `pathGraph n`. -/
theorem proximity_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    proximity (cycleGraph n) = proximity (pathGraph n) := by
  rw [proximity_def, proximity_def, Fintype.card_fin, graphWeight_cycleGraph hn,
    graphWeight_pathGraph hn, ← nat_sq_div_four_eq_ite, ← nat_sq_div_four_eq]

end PathCycleCalculations

/-! ### Shared structural helpers for shortest paths and trees -/

section StructuralHelpers

private lemma dist_getVert_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k := by
  have h1 : G.dist u (p.getVert k) ≤ k :=
    (G.dist_le (p.take k)).trans (by simp [Walk.take_length, hk])
  have h2 : G.dist (p.getVert k) v ≤ p.length - k :=
    (G.dist_le (p.drop k)).trans (by simp [Walk.drop_length])
  have htri : G.dist u v ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) v :=
    Reachable.dist_triangle_left ⟨p.take k⟩ v
  omega

private lemma dist_getVert_le_natDist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (a b : ℕ) : G.dist (p.getVert a) (p.getVert b) ≤ Nat.dist a b := by
  wlog hab : a ≤ b
  · rw [SimpleGraph.dist_comm, Nat.dist_comm]
    exact this p b a (Nat.le_of_not_ge hab)
  calc G.dist (p.getVert a) (p.getVert b)
      ≤ (((p.drop a).take (b - a)).copy rfl
          (by simp [Walk.drop_getVert, Nat.add_sub_of_le hab])).length := G.dist_le _
    _ ≤ b - a := by simp [Walk.take_length]
    _ = Nat.dist a b := (Nat.dist_eq_sub_of_le hab).symm

private lemma exists_iso_pathGraph_of_exists_dist_eq_card_sub_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hdist : G.dist u v = Fintype.card V - 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have hlen : p.length = Fintype.card V - 1 := hp.trans hdist
  let f : Fin (Fintype.card V) → V := fun k ↦ p.getVert k.val
  have hf_dist : ∀ k : Fin (Fintype.card V), G.dist u (f k) = k.val := fun k ↦
    dist_getVert_of_length_eq_dist p hp (by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    apply Fin.ext
    rw [← hf_dist i, ← hf_dist j, hij]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  have iso : pathGraph (Fintype.card V) ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        constructor
        · intro hadj
          rw [pathGraph_adj]
          have hne : i ≠ j := fun h ↦ G.ne_of_adj hadj (by simp [e, h])
          have h1 : G.dist u (f j) ≤ G.dist u (f i) + G.dist (f i) (f j) := hconn.dist_triangle
          have h2 : G.dist u (f i) ≤ G.dist u (f j) + G.dist (f j) (f i) := hconn.dist_triangle
          have hd1 : G.dist (f i) (f j) = 1 := G.dist_eq_one_iff_adj.mpr hadj
          have hd2 : G.dist (f j) (f i) = 1 := G.dist_eq_one_iff_adj.mpr hadj.symm
          rw [hf_dist i, hf_dist j, hd1] at h1
          rw [hf_dist i, hf_dist j, hd2] at h2
          have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
          omega
        · intro hadj
          rw [pathGraph_adj] at hadj
          rcases hadj with h | h
          · have := p.adj_getVert_succ (i := i.val) (by omega)
            simpa [e, f, h] using this
          · have := (p.adj_getVert_succ (i := j.val) (by omega)).symm
            simpa [e, f, h] using this }
  exact ⟨iso.symm⟩

private lemma card_sub_one_le_distWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) : Fintype.card V - 1 ≤ G.distWeight v := by
  classical
  rw [G.distWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.dist_self, zero_add]
  have h1 : ∀ u ∈ Finset.univ.erase v, 1 ≤ G.dist v u := fun u hu ↦
    hconn.pos_dist_of_ne (Finset.ne_of_mem_erase hu).symm
  calc Fintype.card V - 1
      = (Finset.univ.erase v).card := by simp
    _ = ∑ _ ∈ Finset.univ.erase v, 1 := by simp
    _ ≤ ∑ u ∈ Finset.univ.erase v, G.dist v u := Finset.sum_le_sum h1

private lemma distWeight_eq_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    G.distWeight v = Fintype.card V - 1 ↔ G.IsUniversal v := by
  classical
  rw [G.distWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.dist_self, zero_add]
  have h1 : ∀ u ∈ Finset.univ.erase v, 1 ≤ G.dist v u := fun u hu ↦
    hconn.pos_dist_of_ne (Finset.ne_of_mem_erase hu).symm
  have hcard : Fintype.card V - 1 = ∑ _ ∈ Finset.univ.erase v, 1 := by simp
  constructor
  · intro heq u huv
    have hu : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩
    have hall : ∀ x ∈ Finset.univ.erase v, G.dist v x = 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨x, hx, hne1⟩ := hnot
      have hgt : 1 < G.dist v x := by have := h1 x hx; omega
      have hlt : ∑ y ∈ Finset.univ.erase v, 1 < ∑ y ∈ Finset.univ.erase v, G.dist v y :=
        Finset.sum_lt_sum h1 ⟨x, hx, hgt⟩
      omega
    exact G.dist_eq_one_iff_adj.mp (hall u hu)
  · intro huniv
    rw [hcard]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact G.dist_eq_one_iff_adj.mpr (huniv (Finset.ne_of_mem_erase hu).symm)

private lemma distWeight_le_eccent_formula {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    let d := (G.eccent v).toNat
    d + 1 ≤ Fintype.card V ∧
      G.distWeight v ≤ d * (d + 1) / 2 + (Fintype.card V - (d + 1)) * d := by
  classical
  set n := Fintype.card V
  set d := (G.eccent v).toNat
  obtain ⟨w, hw⟩ := hconn.exists_dist_eq_toNat_eccent v
  obtain ⟨p, hp⟩ := (hconn v w).exists_walk_length_eq_dist
  have hlen : p.length = d := hp.trans hw
  let f : Fin (d + 1) → V := fun k ↦ p.getVert k.val
  have hf_dist : ∀ k : Fin (d + 1), G.dist v (f k) = k.val := fun k ↦
    dist_getVert_of_length_eq_dist p hp (by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    apply Fin.ext
    rw [← hf_dist i, ← hf_dist j, hij]
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hd_le : d + 1 ≤ n := by
    rw [← hScard]
    exact Finset.card_le_univ S
  have hSsum : ∑ u ∈ S, G.dist v u = d * (d + 1) / 2 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hf_inj h)]
    simp_rw [hf_dist]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id,
      Nat.add_sub_cancel, Nat.mul_comm]
  have hCsum : ∑ u ∈ Finset.univ \ S, G.dist v u ≤ (n - (d + 1)) * d := by
    calc ∑ u ∈ Finset.univ \ S, G.dist v u
        ≤ ∑ _ ∈ Finset.univ \ S, d :=
          Finset.sum_le_sum fun u _ ↦ hconn.dist_le_toNat_eccent v u
      _ = (Finset.univ \ S).card * d := by simp
      _ = (n - (d + 1)) * d := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
  refine ⟨hd_le, ?_⟩
  rw [G.distWeight_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm, hSsum]
  exact Nat.add_le_add_left hCsum _

private lemma distWeight_le_half_prod {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    G.distWeight v ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  set n := Fintype.card V
  set d := (G.eccent v).toNat
  obtain ⟨hd_le, htot⟩ := distWeight_le_eccent_formula hconn v
  have hd_le' : d + 1 ≤ n := hd_le
  have htot' : G.distWeight v ≤ d * (d + 1) / 2 + (n - (d + 1)) * d := htot
  have hdvd1 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
  have hdvd2 : 2 ∣ n * (n - 1) := two_dvd_mul_sub_one n
  have halg : d * (d + 1) + 2 * ((n - (d + 1)) * d) ≤ n * (n - 1) := by
    have hn1 : 1 ≤ n := by omega
    zify [hd_le', hn1]
    nlinarith
  have hmul : 2 * G.distWeight v ≤ 2 * (n * (n - 1) / 2) := by
    calc 2 * G.distWeight v
        ≤ 2 * (d * (d + 1) / 2 + (n - (d + 1)) * d) := Nat.mul_le_mul_left 2 htot'
      _ = 2 * (d * (d + 1) / 2) + 2 * ((n - (d + 1)) * d) := Nat.mul_add _ _ _
      _ = d * (d + 1) + 2 * ((n - (d + 1)) * d) := by rw [Nat.mul_div_cancel' hdvd1]
      _ ≤ n * (n - 1) := halg
      _ = 2 * (n * (n - 1) / 2) := (Nat.mul_div_cancel' hdvd2).symm
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma distWeight_eq_half_prod_implies_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V)
    (heq : G.distWeight v = Fintype.card V * (Fintype.card V - 1) / 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  set n := Fintype.card V
  set d := (G.eccent v).toNat
  obtain ⟨w, hw⟩ := hconn.exists_dist_eq_toNat_eccent v
  obtain ⟨hd_le, htot⟩ := distWeight_le_eccent_formula hconn v
  have hd_le' : d + 1 ≤ n := hd_le
  have htot' : G.distWeight v ≤ d * (d + 1) / 2 + (n - (d + 1)) * d := htot
  have hdvd1 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
  have hdvd2 : 2 ∣ n * (n - 1) := two_dvd_mul_sub_one n
  have hd_eq : d = n - 1 := by
    have hle : n * (n - 1) ≤ d * (d + 1) + 2 * ((n - (d + 1)) * d) := by
      calc n * (n - 1)
          = 2 * (n * (n - 1) / 2) := (Nat.mul_div_cancel' hdvd2).symm
        _ = 2 * G.distWeight v := by rw [heq]
        _ ≤ 2 * (d * (d + 1) / 2 + (n - (d + 1)) * d) := Nat.mul_le_mul_left 2 htot'
        _ = d * (d + 1) + 2 * ((n - (d + 1)) * d) := by
            rw [Nat.mul_add, Nat.mul_div_cancel' hdvd1]
    have hn1 : 1 ≤ n := by omega
    have hdiff : ((n : ℤ) - (d : ℤ) - 1) * ((n : ℤ) - (d : ℤ)) ≤ 0 := by
      zify [hd_le', hn1] at hle
      nlinarith
    have hpos : (0 : ℤ) < (n : ℤ) - (d : ℤ) := by omega
    have : (n : ℤ) - (d : ℤ) - 1 ≤ 0 := by nlinarith
    omega
  exact exists_iso_pathGraph_of_exists_dist_eq_card_sub_one hconn (hw.trans hd_eq)

private lemma sum_sq_le_sq_sum_and_eq {α : Type*} (s : Finset α) (f : α → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 ∧
      (∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 → s.card ≤ 1) := by
  classical
  have hsq : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
    rw [sq, Finset.sum_mul_sum]
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, f i * f j =
      ∑ i ∈ s, f i ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase _ _ hi, sq]
  constructor
  · rw [hsq, hsplit]
    exact Nat.le_add_right _ _
  · intro heq
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hpos_ab : 0 < f a * f b := Nat.mul_pos (hpos a ha) (hpos b hb)
    have hpos_inner : 0 < ∑ j ∈ s.erase a, f a * f j :=
      lt_of_lt_of_le hpos_ab
        (Finset.single_le_sum (f := fun j ↦ f a * f j) (fun _ _ ↦ Nat.zero_le _) hb')
    have hpos_outer : 0 < ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j :=
      lt_of_lt_of_le hpos_inner
        (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ s.erase i, f i * f j)
          (fun _ _ ↦ Nat.zero_le _) ha)
    omega

private lemma branch_dist_sum_le {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {w y : V} (hwy : T.Adj w y) :
    let C : Finset V := (Set.toFinite (T.bridgeReachSet y w)).toFinset
    ∑ u ∈ C, T.dist w u ≤ C.card * (C.card + 1) / 2 ∧
      (∑ u ∈ C, T.dist w u = C.card * (C.card + 1) / 2 →
        ∃ u ∈ C, T.dist w u = C.card) := by
  classical
  intro C
  have hCne : C.Nonempty := ⟨y, (Set.Finite.mem_toFinset _).mpr (T.self_mem_bridgeReachSet y w)⟩
  obtain ⟨umax, humaxC, humax⟩ := Finset.exists_max_image C (T.dist w) hCne
  set m := T.dist w umax
  set p := hT.uniquePath w umax
  have hp_len : p.length = m := hT.uniquePath_length_eq_dist w umax
  have hy_mem : y ∈ p.support := by
    have hsec : umax ∈ hT.sector w y := by
      rw [← hT.bridgeReachSet_eq_sector hwy]
      exact (Set.Finite.mem_toFinset _).mp humaxC
    exact (hT.isAncestor_def w y umax).mp ((hT.mem_sector_iff).mp hsec)
  have hm_pos : 1 ≤ m := by
    have hne : w ≠ umax := by
      intro h
      subst h
      have hmem : w ∈ T.bridgeReachSet y w := (Set.Finite.mem_toFinset _).mp humaxC
      have hsec : w ∈ hT.sector w y := by rwa [← hT.bridgeReachSet_eq_sector hwy]
      have hanc : hT.IsAncestor w y w := (hT.mem_sector_iff).mp hsec
      exact hwy.ne ((hT.isAncestor_root_iff).mp hanc).symm
    exact hT.connected.pos_dist_of_ne hne
  have hp_dist : ∀ j ≤ m, T.dist w (p.getVert j) = j := fun j hj ↦
    dist_getVert_of_length_eq_dist p hp_len (by omega)
  have hp_getVert_one : p.getVert 1 = y := by
    obtain ⟨k, hk_eq, hk_le⟩ := p.mem_support_iff_exists_getVert.mp hy_mem
    have h1 : T.dist w y = 1 := T.dist_eq_one_iff_adj.mpr hwy
    have hk1 : k = 1 := by
      have := hp_dist k (by omega)
      rw [hk_eq, h1] at this
      exact this.symm
    exact hk1 ▸ hk_eq
  let f : Fin m → V := fun j ↦ p.getVert (j.val + 1)
  have hf_dist : ∀ j : Fin m, T.dist w (f j) = j.val + 1 := fun j ↦ hp_dist (j.val + 1) (by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    apply Fin.ext
    have hi := hf_dist i
    have hj := hf_dist j
    rw [hij] at hi
    omega
  have hf_mem_C : ∀ j : Fin m, f j ∈ C := fun j ↦ by
    rw [Set.Finite.mem_toFinset, hT.bridgeReachSet_eq_sector hwy, hT.mem_sector_iff,
      hT.isAncestor_iff_dist_add_dist_eq]
    have h1 : T.dist w y = 1 := T.dist_eq_one_iff_adj.mpr hwy
    have hsub : T.dist y (f j) ≤ j.val := by
      let q : T.Walk y (f j) :=
        ((p.drop 1).take j.val).copy hp_getVert_one (by simp [f, Walk.drop_getVert, Nat.add_comm])
      exact (T.dist_le q).trans (by simp [q, Walk.take_length])
    have htri : T.dist w (f j) ≤ T.dist w y + T.dist y (f j) := hT.connected.dist_triangle
    rw [h1, hf_dist j] at htri ⊢
    omega
  let S : Finset V := Finset.univ.image f
  have hSsub : S ⊆ C := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact hf_mem_C j
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hm_le : m ≤ C.card := by
    rw [← hScard]
    exact Finset.card_le_card hSsub
  have hSsum : ∑ u ∈ S, T.dist w u = m * (m + 1) / 2 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hf_inj h)]
    simp_rw [hf_dist]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1), sum_range_succ_id]
  have hrem : ∑ u ∈ C \ S, T.dist w u ≤ (C.card - m) * m := by
    calc ∑ u ∈ C \ S, T.dist w u
        ≤ ∑ _ ∈ C \ S, m := Finset.sum_le_sum fun u hu ↦ humax u (Finset.mem_sdiff.mp hu).1
      _ = (C \ S).card * m := by simp
      _ = (C.card - m) * m := by rw [Finset.card_sdiff_of_subset hSsub, hScard]
  have htot : ∑ u ∈ C, T.dist w u ≤ m * (m + 1) / 2 + (C.card - m) * m := by
    rw [← Finset.sum_sdiff hSsub, add_comm, hSsum]
    exact Nat.add_le_add_left hrem _
  have hd1 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have hd2 : 2 ∣ C.card * (C.card + 1) := (Nat.even_mul_succ_self C.card).two_dvd
  have hbound : m * (m + 1) + 2 * ((C.card - m) * m) ≤ C.card * (C.card + 1) := by
    zify [hm_le]
    nlinarith
  constructor
  · omega
  · intro heq
    have hm_eq : m = C.card := by
      have hge : C.card * (C.card + 1) ≤ m * (m + 1) + 2 * ((C.card - m) * m) := by omega
      have hdiff : ((C.card : ℤ) - (m : ℤ)) * ((C.card : ℤ) - (m : ℤ) + 1) ≤ 0 := by
        zify [hm_le] at hge
        nlinarith
      nlinarith
    exact ⟨umax, humaxC, hm_eq⟩

private lemma sum_branch_triangular_le {α : Type*} (I : Finset α) (k : α → ℕ)
    {n : ℕ} (hn : 2 ≤ n) (hpos : ∀ i ∈ I, 1 ≤ k i) (hle : ∀ i ∈ I, k i ≤ n / 2)
    (hsum : ∑ i ∈ I, k i = n - 1) :
    ∑ i ∈ I, k i * (k i + 1) / 2 ≤ n ^ 2 / 4 ∧
      (∑ i ∈ I, k i * (k i + 1) / 2 = n ^ 2 / 4 → I.card ≤ 2) := by
  classical
  have h2sum : 2 * ∑ i ∈ I, k i * (k i + 1) / 2 = ∑ i ∈ I, k i ^ 2 + (n - 1) := by
    rw [Finset.mul_sum, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : 2 ∣ k i * (k i + 1) := (Nat.even_mul_succ_self (k i)).two_dvd
    have : 2 * (k i * (k i + 1) / 2) = k i * (k i + 1) := Nat.mul_div_cancel' hd
    rw [this]
    ring
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : 1 ≤ r := by omega
    have hhalf : (r + r) / 2 = r := by omega
    have hsq4 : (r + r) ^ 2 / 4 = r ^ 2 := by
      have : (r + r) ^ 2 = 4 * r ^ 2 := by ring
      omega
    rw [hsq4]
    by_cases hex : ∃ i₀ ∈ I, k i₀ = r
    · obtain ⟨i₀, hi₀, hki₀⟩ := hex
      have hrem_sum : ∑ i ∈ I.erase i₀, k i = r - 1 := by
        have := Finset.add_sum_erase I k hi₀
        omega
      obtain ⟨hsq_le, hsq_eq⟩ := sum_sq_le_sq_sum_and_eq (I.erase i₀) k
        (fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi))
      have hsum_sq : ∑ i ∈ I, k i ^ 2 = r ^ 2 + ∑ i ∈ I.erase i₀, k i ^ 2 := by
        rw [← Finset.add_sum_erase I (fun i ↦ k i ^ 2) hi₀, hki₀]
      have hbound : ∑ i ∈ I, k i ^ 2 ≤ r ^ 2 + (r - 1) ^ 2 := by
        rw [hsum_sq, ← hrem_sum]
        exact Nat.add_le_add_left hsq_le _
      have halg : r ^ 2 + (r - 1) ^ 2 + (r + r - 1) = 2 * r ^ 2 := by
        zify [hr, show 1 ≤ r + r by omega]; ring
      constructor
      · omega
      · intro heq
        rw [hrem_sum] at hsq_le
        have heq_rem : ∑ i ∈ I.erase i₀, k i ^ 2 = (∑ i ∈ I.erase i₀, k i) ^ 2 := by
          rw [hrem_sum]; omega
        have hcard_er : (I.erase i₀).card ≤ 1 := hsq_eq heq_rem
        have := Finset.card_erase_add_one hi₀
        omega
    · push Not at hex
      have hlt : ∀ i ∈ I, k i ≤ r - 1 := fun i hi ↦ by
        have h1 := hle i hi
        have h2 := hex i hi
        omega
      have hsum_sq : ∑ i ∈ I, k i ^ 2 ≤ (r - 1) * (r + r - 1) := by
        calc ∑ i ∈ I, k i ^ 2
            = ∑ i ∈ I, k i * k i := by simp [sq]
          _ ≤ ∑ i ∈ I, (r - 1) * k i :=
              Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right (k i) (hlt i hi)
          _ = (r - 1) * ∑ i ∈ I, k i := by rw [← Finset.mul_sum]
          _ = (r - 1) * (r + r - 1) := by rw [hsum]
      have hstrict : (r - 1) * (r + r - 1) + (r + r - 1) < 2 * r ^ 2 := by
        zify [hr, show 1 ≤ r + r by omega]; nlinarith
      exact ⟨by omega, fun heq ↦ by omega⟩
  · have hr : 1 ≤ r := by omega
    have hhalf : (2 * r + 1) / 2 = r := by omega
    have hsq4 : (2 * r + 1) ^ 2 / 4 = r * (r + 1) := by
      have : (2 * r + 1) ^ 2 = 4 * (r * (r + 1)) + 1 := by ring
      omega
    rw [hsq4]
    have hsum_sq : ∑ i ∈ I, k i ^ 2 ≤ r * (2 * r) := by
      calc ∑ i ∈ I, k i ^ 2
          = ∑ i ∈ I, k i * k i := by simp [sq]
        _ ≤ ∑ i ∈ I, r * k i :=
            Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right (k i) (by have := hle i hi; omega)
        _ = r * ∑ i ∈ I, k i := by rw [← Finset.mul_sum]
        _ = r * (2 * r) := by rw [hsum]; congr 1
    have halg : r * (2 * r) + (2 * r + 1 - 1) = 2 * (r * (r + 1)) := by
      rw [Nat.add_sub_cancel]; ring
    constructor
    · omega
    · intro heq
      have hsq_eq : ∑ i ∈ I, k i ^ 2 = ∑ i ∈ I, r * k i := by
        have hrhs : ∑ i ∈ I, r * k i = r * (2 * r) := by
          rw [← Finset.mul_sum, hsum]; congr 1
        omega
      have hall : ∀ i ∈ I, k i = r := fun i hi ↦ by
        by_contra hne
        have hlt_i : k i ^ 2 < r * k i := by
          have h1 := hle i hi
          have h2 := hpos i hi
          rw [sq]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hlt_sum : ∑ j ∈ I, k j ^ 2 < ∑ j ∈ I, r * k j :=
          Finset.sum_lt_sum (fun j hj ↦ by
            rw [sq]; exact Nat.mul_le_mul_right (k j) (by have := hle j hj; omega))
            ⟨i, hi, hlt_i⟩
        omega
      have hcard_mul : I.card * r = 2 * r := by
        calc I.card * r = ∑ _ ∈ I, r := by simp
          _ = ∑ i ∈ I, k i := Finset.sum_congr rfl fun i hi ↦ (hall i hi).symm
          _ = 2 * r := by rw [hsum]; omega
      have hcard2 : I.card = 2 := Nat.eq_of_mul_eq_mul_right (by omega) hcard_mul
      omega

private lemma tree_graphWeight_le_and_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.graphWeight ≤ Fintype.card V ^ 2 / 4 ∧
      (T.graphWeight = Fintype.card V ^ 2 / 4 → Nonempty (T ≃g pathGraph (Fintype.card V))) := by
  classical
  set n := Fintype.card V
  obtain ⟨w, hw⟩ := hT.exists_centroid
  let B : V → Finset V := fun y ↦ (Set.toFinite (T.bridgeReachSet y w)).toFinset
  have hB_disj : Set.PairwiseDisjoint (T.neighborFinset w : Set V) B := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.mem_coe, mem_neighborFinset] at hy₁ hy₂
    have hpd := hT.pairwise_disjoint_bridgeReachSet_neighborSet w
    have hdisj : Disjoint (T.bridgeReachSet y₁ w) (T.bridgeReachSet y₂ w) :=
      hpd (show (⟨y₁, hy₁⟩ : T.neighborSet w) ≠ ⟨y₂, hy₂⟩ from fun h ↦ hne (congrArg Subtype.val h))
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact Set.disjoint_left.mp hdisj
      ((Set.Finite.mem_toFinset _).mp hu₁) ((Set.Finite.mem_toFinset _).mp hu₂)
  have hB_biUnion : (T.neighborFinset w).biUnion B = Finset.univ.erase w := by
    ext u
    simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
      and_true, B, Set.Finite.mem_toFinset]
    have hbu := hT.biUnion_bridgeReachSet_neighborSet w
    constructor
    · rintro ⟨y, hy, hu⟩
      have : u ∈ ({w}ᶜ : Set V) := by
        rw [← hbu]
        exact Set.mem_biUnion hy hu
      exact this
    · intro hu
      have : u ∈ ⋃ y ∈ T.neighborSet w, T.bridgeReachSet y w := by
        rw [hbu]
        exact hu
      simpa [mem_neighborSet] using Set.mem_iUnion₂.mp this
  have hdistW : T.distWeight w = ∑ y ∈ T.neighborFinset w, ∑ u ∈ B y, T.dist w u := by
    rw [T.distWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ w), T.dist_self, zero_add,
      ← hB_biUnion, Finset.sum_biUnion hB_disj]
  have hcard_eq : ∀ y, (B y).card = (T.bridgeReachSet y w).ncard := fun y ↦ by
    rw [← Set.ncard_coe_finset (B y)]
    congr 1
    ext u
    simp [B]
  have hpos : ∀ y ∈ T.neighborFinset w, 1 ≤ (B y).card := fun y _ ↦
    Finset.card_pos.mpr ⟨y, (Set.Finite.mem_toFinset _).mpr (T.self_mem_bridgeReachSet y w)⟩
  have hle : ∀ y ∈ T.neighborFinset w, (B y).card ≤ n / 2 := fun y hy ↦ by
    rw [hcard_eq y]
    exact hw y ((mem_neighborFinset T w y).mp hy)
  have hsum : ∑ y ∈ T.neighborFinset w, (B y).card = n - 1 := by
    have h1 := hT.sum_ncard_bridgeReachSet_neighborFinset w
    simp_rw [hcard_eq]
    omega
  have hbr_le : ∀ y ∈ T.neighborFinset w,
      ∑ u ∈ B y, T.dist w u ≤ (B y).card * ((B y).card + 1) / 2 :=
    fun y hy ↦ (branch_dist_sum_le hT ((mem_neighborFinset T w y).mp hy)).1
  obtain ⟨htri_le, htri_eq⟩ := sum_branch_triangular_le (T.neighborFinset w) (fun y ↦ (B y).card)
    hn hpos hle hsum
  have hw_le : T.distWeight w ≤ n ^ 2 / 4 := by
    rw [hdistW]
    exact (Finset.sum_le_sum hbr_le).trans htri_le
  constructor
  · exact (T.graphWeight_le_distWeight w).trans hw_le
  · intro hgw
    have hw_eq : T.distWeight w = n ^ 2 / 4 :=
      le_antisymm hw_le (hgw ▸ T.graphWeight_le_distWeight w)
    have hsum_eq : ∑ y ∈ T.neighborFinset w, (B y).card * ((B y).card + 1) / 2 = n ^ 2 / 4 :=
      le_antisymm htri_le (by rw [← hw_eq, hdistW]; exact Finset.sum_le_sum hbr_le)
    have hbr_eq : ∀ y ∈ T.neighborFinset w,
        ∑ u ∈ B y, T.dist w u = (B y).card * ((B y).card + 1) / 2 := fun y hy ↦ by
      by_contra hne
      have hlt : ∑ u ∈ B y, T.dist w u < (B y).card * ((B y).card + 1) / 2 :=
        lt_of_le_of_ne (hbr_le y hy) hne
      have hsum_lt := Finset.sum_lt_sum hbr_le ⟨y, hy, hlt⟩
      omega
    have hdeg_le : (T.neighborFinset w).card ≤ 2 := htri_eq hsum_eq
    have hdeg_pos : 1 ≤ (T.neighborFinset w).card := by
      by_contra h0
      have hemp : T.neighborFinset w = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum
      omega
    have hdeg_cases : (T.neighborFinset w).card = 1 ∨ (T.neighborFinset w).card = 2 := by omega
    rcases hdeg_cases with h1 | h2
    · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1
      have hy_mem : y ∈ T.neighborFinset w := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hBy : (B y).card = n - 1 := by simpa [hy_eq] using hsum
      obtain ⟨u, _, hu_dist⟩ :=
        (branch_dist_sum_le hT ((mem_neighborFinset T w y).mp hy_mem)).2 (hbr_eq y hy_mem)
      exact exists_iso_pathGraph_of_exists_dist_eq_card_sub_one hT.connected (hu_dist.trans hBy)
    · obtain ⟨y₁, y₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
      have hy₁ : y₁ ∈ T.neighborFinset w := by rw [hpair]; simp
      have hy₂ : y₂ ∈ T.neighborFinset w := by rw [hpair]; simp
      have hadj₁ : T.Adj w y₁ := (mem_neighborFinset T w y₁).mp hy₁
      have hadj₂ : T.Adj w y₂ := (mem_neighborFinset T w y₂).mp hy₂
      obtain ⟨u₁, hu₁, hdu₁⟩ := (branch_dist_sum_le hT hadj₁).2 (hbr_eq y₁ hy₁)
      obtain ⟨u₂, hu₂, hdu₂⟩ := (branch_dist_sum_le hT hadj₂).2 (hbr_eq y₂ hy₂)
      have hu₁' : u₁ ∈ T.bridgeReachSet y₁ w := (Set.Finite.mem_toFinset _).mp hu₁
      have hu₂' : u₂ ∈ T.bridgeReachSet y₂ w := (Set.Finite.mem_toFinset _).mp hu₂
      have hd12 : T.dist u₁ u₂ = T.dist u₁ y₁ + 2 + T.dist y₂ u₂ :=
        hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hadj₁ hadj₂ hne hu₁' hu₂'
      have hdw1 : T.dist w u₁ = 1 + T.dist y₁ u₁ := by
        have hbr := hT.isBridge_of_adj hadj₁
        have := hbr.dist_eq_add_one_add_of_adj hadj₁ (T.self_mem_bridgeReachSet w y₁) hu₁'
        simpa [T.dist_self] using this
      have hdw2 : T.dist w u₂ = 1 + T.dist y₂ u₂ := by
        have hbr := hT.isBridge_of_adj hadj₂
        have := hbr.dist_eq_add_one_add_of_adj hadj₂ (T.self_mem_bridgeReachSet w y₂) hu₂'
        simpa [T.dist_self] using this
      have hsum12 : (B y₁).card + (B y₂).card = n - 1 := by
        simpa [hpair, Finset.sum_pair hne] using hsum
      have hdist_u12 : T.dist u₁ u₂ = n - 1 := by
        calc T.dist u₁ u₂
            = T.dist u₁ y₁ + 2 + T.dist y₂ u₂ := hd12
          _ = T.dist y₁ u₁ + 2 + T.dist y₂ u₂ := by rw [SimpleGraph.dist_comm]
          _ = (1 + T.dist y₁ u₁) + (1 + T.dist y₂ u₂) := by omega
          _ = T.dist w u₁ + T.dist w u₂ := by rw [← hdw1, ← hdw2]
          _ = (B y₁).card + (B y₂).card := by rw [hdu₁, hdu₂]
          _ = n - 1 := hsum12
      exact exists_iso_pathGraph_of_exists_dist_eq_card_sub_one hT.connected hdist_u12

private lemma pathGraph_degree_le_two {n : ℕ} (v : Fin n) :
    ((pathGraph n).neighborFinset v).card ≤ 2 := by
  have hsub : (pathGraph n).neighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro u hu
    rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma exists_spanning_tree_deg_ge_three {n : ℕ} {H : SimpleGraph (Fin n)}
    (hHconn : H.Connected) (c x₁ x₂ x₃ : Fin n)
    (h₁ : H.Adj c x₁) (h₂ : H.Adj c x₂) (h₃ : H.Adj c x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ T ≤ H, T.IsTree ∧ ¬ Nonempty (T ≃g pathGraph n) := by
  classical
  let S : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(c, x₁), s(c, x₂), s(c, x₃)}
  have hS_le_H : S ≤ H := by
    intro u v huv
    simp only [S, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff] at huv
    rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h₁
    · exact h₁.symm
    · exact h₂
    · exact h₂.symm
    · exact h₃
    · exact h₃.symm
  have hS_le_star : S ≤ starGraph c := by
    intro u v huv
    simp only [S, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff] at huv
    rw [starGraph_adj]
    rcases huv.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h₁.ne, Or.inl rfl⟩
    · exact ⟨h₁.ne.symm, Or.inr rfl⟩
    · exact ⟨h₂.ne, Or.inl rfl⟩
    · exact ⟨h₂.ne.symm, Or.inr rfl⟩
    · exact ⟨h₃.ne, Or.inl rfl⟩
    · exact ⟨h₃.ne.symm, Or.inr rfl⟩
  have hS_acyclic : S.IsAcyclic := (isTree_starGraph c).isAcyclic.anti hS_le_star
  obtain ⟨T, hST, hTH, hT⟩ := hHconn.exists_isTree_le_of_le_of_isAcyclic hS_le_H hS_acyclic
  refine ⟨T, hTH, hT, ?_⟩
  rintro ⟨e⟩
  have hsub : ({x₁, x₂, x₃} : Finset (Fin n)) ⊆ T.neighborFinset c := by
    intro u hu
    rw [mem_neighborFinset]
    apply hST
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨Set.mem_insert _ _, h₁.ne⟩
    · exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), h₂.ne⟩
    · exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), h₃.ne⟩
  have hcard3 : 3 ≤ (T.neighborFinset c).card := by
    have h3 : ({x₁, x₂, x₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    exact h3 ▸ Finset.card_le_card hsub
  have hdeg_eq : (T.neighborFinset c).card = ((pathGraph n).neighborFinset (e c)).card := by
    rw [T.card_neighborFinset_eq_degree, (pathGraph n).card_neighborFinset_eq_degree, e.degree_eq c]
  have hle2 : ((pathGraph n).neighborFinset (e c)).card ≤ 2 := pathGraph_degree_le_two (e c)
  omega

private lemma eq_pathGraph_or_cycleGraph_of_spanning_trees_iso_pathGraph {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin n)} (hpath : pathGraph n ≤ H)
    (hHtree : ∀ T ≤ H, T.IsTree → Nonempty (T ≃g pathGraph n)) :
    H = pathGraph n ∨ H = cycleGraph n := by
  have hHconn : H.Connected := (connected_pathGraph.mpr (by omega)).mono hpath
  have hno_chord : ∀ a b : Fin n, H.Adj a b → ¬ (pathGraph n).Adj a b →
      (a.val = 0 ∧ b.val = n - 1) ∨ (b.val = 0 ∧ a.val = n - 1) := by
    have haux : ∀ a b : Fin n, H.Adj a b → a.val + 2 ≤ b.val → a.val = 0 ∧ b.val = n - 1 := by
      intro a b hab hgap
      by_contra hnot
      have hor : 0 < a.val ∨ b.val + 1 < n := by omega
      rcases hor with ha0 | hbn
      · let x₁ : Fin n := ⟨a.val - 1, by omega⟩
        let x₂ : Fin n := ⟨a.val + 1, by omega⟩
        have h1 : H.Adj a x₁ := hpath (pathGraph_adj.mpr (Or.inr (by dsimp [x₁]; omega)))
        have h2 : H.Adj a x₂ := hpath (pathGraph_adj.mpr (Or.inl rfl))
        obtain ⟨T, hTH, hT, hno⟩ := exists_spanning_tree_deg_ge_three hHconn a x₁ x₂ b h1 h2 hab
          (by intro h; have := congrArg Fin.val h; dsimp [x₁, x₂] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [x₁] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [x₂] at this; omega)
        exact hno (hHtree T hTH hT)
      · let x₁ : Fin n := ⟨b.val - 1, by omega⟩
        let x₂ : Fin n := ⟨b.val + 1, by omega⟩
        have h1 : H.Adj b x₁ := hpath (pathGraph_adj.mpr (Or.inr (by dsimp [x₁]; omega)))
        have h2 : H.Adj b x₂ := hpath (pathGraph_adj.mpr (Or.inl rfl))
        obtain ⟨T, hTH, hT, hno⟩ :=
          exists_spanning_tree_deg_ge_three hHconn b x₁ x₂ a h1 h2 hab.symm
          (by intro h; have := congrArg Fin.val h; dsimp [x₁, x₂] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [x₁] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [x₂] at this; omega)
        exact hno (hHtree T hTH hT)
    intro a b hab hnp
    rw [pathGraph_adj] at hnp
    have hne : a.val ≠ b.val := fun h ↦ hab.ne (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (haux a b hab (by omega))
    · exact Or.inr (haux b a hab.symm (by omega))
  by_cases hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  · by_cases hn2 : n = 2
    · subst hn2
      left
      ext a b
      rw [pathGraph_two_eq_top]
      exact ⟨fun h ↦ h.ne, fun h ↦ hpath (by rw [pathGraph_two_eq_top]; exact h)⟩
    · right
      ext a b
      have : NeZero n := ⟨by omega⟩
      constructor
      · intro hab
        by_cases hp : (pathGraph n).Adj a b
        · rw [pathGraph_adj] at hp
          rw [cycleGraph_adj']
          rcases hp with h | h
          · right
            rw [Fin.coe_sub_iff_le.mpr (by omega)]
            omega
          · left
            rw [Fin.coe_sub_iff_le.mpr (by omega)]
            omega
        · rcases hno_chord a b hab hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [cycleGraph_adj']
            left
            have : (a - b).val = 1 := by
              rw [Fin.coe_sub_iff_lt.mpr (by omega)]
              omega
            exact this
          · rw [cycleGraph_adj']
            right
            have : (b - a).val = 1 := by
              rw [Fin.coe_sub_iff_lt.mpr (by omega)]
              omega
            exact this
      · intro hcyc
        rw [cycleGraph_adj'] at hcyc
        rcases hcyc with h | h
        · by_cases hlt : b.val < a.val
          · have h1 : a.val - b.val = 1 := by
              rw [Fin.coe_sub_iff_le.mpr (by omega)] at h
              exact h
            exact hpath (pathGraph_adj.mpr (Or.inr (by omega)))
          · have hgt : a.val < b.val := by
              by_contra hge
              have heq : a = b := Fin.ext (by omega)
              subst heq
              simp at h
            have h1 : n + a.val - b.val = 1 := by
              rw [Fin.coe_sub_iff_lt.mpr (by omega)] at h
              exact h
            have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hb1 : b = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha0, hb1]
            exact hwrap
        · by_cases hlt : a.val < b.val
          · have h1 : b.val - a.val = 1 := by
              rw [Fin.coe_sub_iff_le.mpr (by omega)] at h
              exact h
            exact hpath (pathGraph_adj.mpr (Or.inl (by omega)))
          · have hgt : b.val < a.val := by
              by_contra hge
              have heq : a = b := Fin.ext (by omega)
              subst heq
              simp at h
            have h1 : n + b.val - a.val = 1 := by
              rw [Fin.coe_sub_iff_lt.mpr (by omega)] at h
              exact h
            have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have ha1 : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha1, hb0]
            exact hwrap.symm
  · left
    ext a b
    constructor
    · intro hab
      by_contra hnp
      rcases hno_chord a b hab hnp with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact hwrap (by
          rw [show (⟨0, by omega⟩ : Fin n) = a from Fin.ext ha.symm,
            show (⟨n - 1, by omega⟩ : Fin n) = b from Fin.ext hb.symm]
          exact hab)
      · exact hwrap (by
          rw [show (⟨0, by omega⟩ : Fin n) = b from Fin.ext hb.symm,
            show (⟨n - 1, by omega⟩ : Fin n) = a from Fin.ext ha.symm]
          exact hab.symm)
    · exact fun h ↦ hpath h

end StructuralHelpers

/-! ### Theorem 1.1: Classical bounds on proximity and remoteness given order -/

section ProximityRemotenessBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every connected graph of order `n ≥ 2` has proximity at least `1`. -/
theorem one_le_proximity (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ proximity G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_distWeight_eq_graphWeight
  have hle : Fintype.card V - 1 ≤ G.graphWeight := hv ▸ card_sub_one_le_distWeight hconn v
  rw [proximity_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [one_le_div hden]
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.graphWeight : ℝ) := Nat.cast_le.mpr hle
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast

/-- Proximity equals `1` iff `G` has a universal vertex (adjacent to all other vertices). -/
theorem proximity_eq_one_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    proximity G = 1 ↔ ∃ v : V, G.IsUniversal v := by
  have : Nonempty V := hconn.nonempty
  have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [proximity_def, div_eq_one_iff_eq hden]
  have hgw_iff : (G.graphWeight : ℝ) = (Fintype.card V : ℝ) - 1 ↔
      G.graphWeight = Fintype.card V - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega), Nat.cast_inj]
  rw [hgw_iff]
  constructor
  · intro hgw
    obtain ⟨v, hv⟩ := G.exists_distWeight_eq_graphWeight
    exact ⟨v, (distWeight_eq_card_sub_one_iff hconn v).mp (hv.trans hgw)⟩
  · rintro ⟨v, hv⟩
    have hv_eq : G.distWeight v = Fintype.card V - 1 :=
      (distWeight_eq_card_sub_one_iff hconn v).mpr hv
    obtain ⟨w, hw⟩ := G.exists_distWeight_eq_graphWeight
    exact le_antisymm (hv_eq ▸ G.graphWeight_le_distWeight v)
      (hw ▸ card_sub_one_le_distWeight hconn w)

/-- Proximity equals `1` iff `G` has a vertex of degree `n - 1`. -/
theorem proximity_eq_one_iff_exists_degree [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    proximity G = 1 ↔ ∃ v : V, G.degree v = Fintype.card V - 1 := by
  rw [proximity_eq_one_iff hconn hn]
  simp only [SimpleGraph.degree_eq_card_sub_one_iff_isUniversal]

/-- Upper bound on proximity in terms of order (Zelinka, Aouchiche–Hansen). -/
theorem proximity_le_upper (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    proximity G ≤
      if Even (Fintype.card V) then
        ((Fintype.card V : ℝ) + 1) / 4 + 1 / (4 * ((Fintype.card V : ℝ) - 1))
      else ((Fintype.card V : ℝ) + 1) / 4 := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hle : G.graphWeight ≤ Fintype.card V ^ 2 / 4 :=
    (graphWeight_le_of_le hTG hT.connected).trans (tree_graphWeight_le_and_eq hT hn).1
  rw [proximity_def, ← cast_sq_div_four_div_sub_one hn]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hden.le

/-- Equality in the proximity upper bound holds iff `G` is isomorphic to a path or a cycle. -/
theorem proximity_eq_upper_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    proximity G =
      (if Even (Fintype.card V) then
        ((Fintype.card V : ℝ) + 1) / 4 + 1 / (4 * ((Fintype.card V : ℝ) - 1))
      else ((Fintype.card V : ℝ) + 1) / 4) ↔
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  constructor
  · intro heq
    rw [proximity_def, ← cast_sq_div_four_div_sub_one hn, div_left_inj₀ hden, Nat.cast_inj] at heq
    have htree_iso : ∀ T ≤ G, T.IsTree → Nonempty (T ≃g pathGraph (Fintype.card V)) := by
      intro T hTG hT
      have h1 := graphWeight_le_of_le hTG hT.connected
      have h2 := (tree_graphWeight_le_and_eq hT hn).1
      exact (tree_graphWeight_le_and_eq hT hn).2 (le_antisymm h2 (heq ▸ h1))
    obtain ⟨T₀, hT₀G, hT₀⟩ := hconn.exists_isTree_le
    obtain ⟨e⟩ := htree_iso T₀ hT₀G hT₀
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm.toEmbedding
    have heGH : G ≃g H :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    have hpathH : pathGraph (Fintype.card V) ≤ H := fun i j hij ↦
      hT₀G (e.symm.map_rel_iff.mpr hij)
    have hHtree : ∀ T ≤ H, T.IsTree → Nonempty (T ≃g pathGraph (Fintype.card V)) := by
      intro T hTH hT
      let T' : SimpleGraph V := T.comap e.toEmbedding
      have heT : T' ≃g T :=
        { toEquiv := e.toEquiv
          map_rel_iff' := fun {a b} ↦ by simp [T'] }
      have hT'G : T' ≤ G := fun a b hab ↦ by
        have := hTH hab
        simpa [H] using this
      have hT'tree : T'.IsTree := heT.isTree_iff.mpr hT
      obtain ⟨iso⟩ := htree_iso T' hT'G hT'tree
      exact ⟨heT.symm.trans iso⟩
    rcases eq_pathGraph_or_cycleGraph_of_spanning_trees_iso_pathGraph hn hpathH hHtree with
      hP | hC
    · exact Or.inl ⟨heGH.trans
        { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hP]; intro _ _; rfl }⟩
    · exact Or.inr ⟨heGH.trans
        { toEquiv := Equiv.refl _, map_rel_iff' := by rw [hC]; intro _ _; rfl }⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      rw [← proximity_congr e, proximity_pathGraph hn]
    · obtain ⟨e⟩ := h
      rw [← proximity_congr e, proximity_cycleGraph hn, proximity_pathGraph hn]

/-- Every connected graph of order `n ≥ 2` has remoteness at least `1`. -/
theorem one_le_remoteness (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ remoteness G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := exists_avgDist_eq_proximity G
  calc (1 : ℝ) ≤ proximity G := one_le_proximity hconn hn
    _ = avgDist G v := hv.symm
    _ ≤ remoteness G := avgDist_le_remoteness G hn v

/-- Remoteness equals `1` iff `G` is the complete graph `⊤`. -/
theorem remoteness_eq_one_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    remoteness G = 1 ↔ G = ⊤ := by
  have : Nonempty V := hconn.nonempty
  have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [remoteness_def, div_eq_one_iff_eq hden]
  have hmw_iff : (maxDistWeight G : ℝ) = (Fintype.card V : ℝ) - 1 ↔
      maxDistWeight G = Fintype.card V - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega), Nat.cast_inj]
  rw [hmw_iff]
  constructor
  · intro hmw
    ext u v
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hle : G.distWeight u ≤ Fintype.card V - 1 := hmw ▸ distWeight_le_maxDistWeight G u
    have heq : G.distWeight u = Fintype.card V - 1 :=
      le_antisymm hle (card_sub_one_le_distWeight hconn u)
    exact (distWeight_eq_card_sub_one_iff hconn u).mp heq hne
  · rintro rfl
    rw [maxDistWeight_def]
    refine le_antisymm (Finset.sup_le fun v _ ↦ by rw [SimpleGraph.distWeight_top]) ?_
    obtain ⟨v⟩ := hconn.nonempty
    rw [← SimpleGraph.distWeight_top (V := V) v]
    exact Finset.le_sup (Finset.mem_univ v)

/-- Upper bound on remoteness in terms of order: `ρ(G) ≤ n / 2` (Zelinka, Aouchiche–Hansen). -/
theorem remoteness_le_half (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    remoteness G ≤ (Fintype.card V : ℝ) / 2 := by
  have hle : maxDistWeight G ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [maxDistWeight_def]
    exact Finset.sup_le fun v _ ↦ distWeight_le_half_prod hconn v
  rw [remoteness_def, ← remoteness_pathGraph hn, remoteness_def, Fintype.card_fin,
    maxDistWeight_pathGraph hn]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hden.le

/-- Remoteness equals `n / 2` iff `G` is isomorphic to `pathGraph n`. -/
theorem remoteness_eq_half_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    remoteness G = (Fintype.card V : ℝ) / 2 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hconn.nonempty
  have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  constructor
  · intro heq
    rw [remoteness_def, ← remoteness_pathGraph hn, remoteness_def, Fintype.card_fin,
      maxDistWeight_pathGraph hn, div_left_inj₀ hden, Nat.cast_inj] at heq
    obtain ⟨v, hv⟩ := exists_distWeight_eq_maxDistWeight G
    exact distWeight_eq_half_prod_implies_iso_pathGraph hconn v (hv.trans heq)
  · rintro ⟨e⟩
    rw [← remoteness_congr e, remoteness_pathGraph hn]

end ProximityRemotenessBounds

/-! ### Proposition 1.2: Folklore bound on radius given order -/

section RadiusBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma two_mul_toNat_radius_tree_le_card {T : SimpleGraph V} (hT : T.IsTree) :
    2 * T.radius.toNat ≤ Fintype.card V := by
  classical
  have : Nonempty V := hT.connected.nonempty
  let P : Finset (V × V) := Finset.univ
  have hPne : P.Nonempty := Finset.univ_nonempty
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := Finset.exists_max_image P (fun p ↦ T.dist p.1 p.2) hPne
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  have hp_len : p.length = d := hT.uniquePath_length_eq_dist u₀ v₀
  have hp_dist : ∀ j ≤ d, T.dist u₀ (p.getVert j) = j := fun j hj ↦
    dist_getVert_of_length_eq_dist p hp_len (by omega)
  have hd_le_card : d + 1 ≤ Fintype.card V := by
    let f : Fin (d + 1) → V := fun j ↦ p.getVert j.val
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      apply Fin.ext
      have hi := hp_dist i.val (by omega)
      have hj := hp_dist j.val (by omega)
      have hij' : p.getVert i.val = p.getVert j.val := hij
      rw [hij'] at hi
      omega
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  let c : V := p.getVert (d / 2)
  have hc_ecc : ∀ x : V, T.dist c x ≤ (d + 1) / 2 := by
    intro x
    let A : Finset V := hT.ancestorFinset u₀ v₀ ∩ hT.ancestorFinset u₀ x
    have hAne : A.Nonempty := ⟨u₀, Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root u₀ v₀),
       (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root u₀ x)⟩⟩
    obtain ⟨z, hzA, hzmax⟩ := Finset.exists_max_image A (T.dist u₀) hAne
    have hz_v₀ : hT.IsAncestor u₀ z v₀ :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hzA).1
    have hz_x : hT.IsAncestor u₀ z x :=
      (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hzA).2
    have hdist_zv₀ : T.dist u₀ z + T.dist z v₀ = d :=
      (hT.isAncestor_iff_dist_add_dist_eq).mp hz_v₀
    have hdist_zx : T.dist u₀ z + T.dist z x = T.dist u₀ x :=
      (hT.isAncestor_iff_dist_add_dist_eq).mp hz_x
    have hux_le : T.dist u₀ x ≤ d := hmax (u₀, x) (Finset.mem_univ _)
    have hvx_le : T.dist v₀ x ≤ d := hmax (v₀, x) (Finset.mem_univ _)
    have hdzx_le_right : T.dist z x ≤ d - T.dist u₀ z := by omega
    have hdzx_le_left : T.dist z x ≤ T.dist u₀ z := by
      by_cases hzv : z = v₀
      · subst hzv
        rw [T.dist_self] at hdist_zv₀
        omega
      · by_cases hzx : z = x
        · subst hzx
          simp
        · obtain ⟨c₁, ⟨hc₁_ch, hv₀_c₁⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child).mp
              ⟨(hT.mem_sector_iff).mpr hz_v₀, Ne.symm hzv⟩
          obtain ⟨c₂, ⟨hc₂_ch, hx_c₂⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child).mp
              ⟨(hT.mem_sector_iff).mpr hz_x, Ne.symm hzx⟩
          have hc12 : c₁ ≠ c₂ := by
            intro heq
            subst heq
            have hc₁A : c₁ ∈ A := Finset.mem_inter.mpr
              ⟨(hT.mem_ancestorFinset_iff).mpr ((hT.mem_sector_iff).mp hv₀_c₁),
               (hT.mem_ancestorFinset_iff).mpr ((hT.mem_sector_iff).mp hx_c₂)⟩
            have hle := hzmax c₁ hc₁A
            have hstep := (hT.isChild_iff_adj_and_dist_eq).mp hc₁_ch
            omega
          have hv₀_br : v₀ ∈ T.bridgeReachSet c₁ z := by
            rw [hT.bridgeReachSet_eq_sector hc₁_ch.adj, hT.mem_sector_iff,
              hT.isAncestor_iff_dist_add_dist_eq]
            have hstep := (hT.isChild_iff_adj_and_dist_eq).mp hc₁_ch
            have hanc := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.mem_sector_iff).mp hv₀_c₁)
            have hzc1 : T.dist z c₁ = 1 := T.dist_eq_one_iff_adj.mpr hc₁_ch.adj
            omega
          have hx_br : x ∈ T.bridgeReachSet c₂ z := by
            rw [hT.bridgeReachSet_eq_sector hc₂_ch.adj, hT.mem_sector_iff,
              hT.isAncestor_iff_dist_add_dist_eq]
            have hstep := (hT.isChild_iff_adj_and_dist_eq).mp hc₂_ch
            have hanc := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.mem_sector_iff).mp hx_c₂)
            have hzc2 : T.dist z c₂ = 1 := T.dist_eq_one_iff_adj.mpr hc₂_ch.adj
            omega
          have hdist_v₀x : T.dist v₀ x = T.dist v₀ c₁ + 2 + T.dist c₂ x :=
            hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor
              hc₁_ch.adj hc₂_ch.adj hc12 hv₀_br hx_br
          have hdzv : T.dist z v₀ = 1 + T.dist c₁ v₀ := by
            have hbr := hT.isBridge_of_adj hc₁_ch.adj
            simpa [T.dist_self] using
              hbr.dist_eq_add_one_add_of_adj hc₁_ch.adj (T.self_mem_bridgeReachSet z c₁) hv₀_br
          have hdzx' : T.dist z x = 1 + T.dist c₂ x := by
            have hbr := hT.isBridge_of_adj hc₂_ch.adj
            simpa [T.dist_self] using
              hbr.dist_eq_add_one_add_of_adj hc₂_ch.adj (T.self_mem_bridgeReachSet z c₂) hx_br
          rw [SimpleGraph.dist_comm (v := c₁)] at hdist_v₀x
          omega
    have hz_mem_p : z ∈ p.support := (hT.isAncestor_def u₀ z v₀).mp hz_v₀
    obtain ⟨i, hi_eq, hi_le⟩ := p.mem_support_iff_exists_getVert.mp hz_mem_p
    have hi_dist : T.dist u₀ z = i := by
      rw [← hi_eq]
      exact hp_dist i (by omega)
    have hcz_le : T.dist c z ≤ Nat.dist (d / 2) i := by
      simpa [c, ← hi_eq] using dist_getVert_le_natDist p (d / 2) i
    have htri : T.dist c x ≤ T.dist c z + T.dist z x := hT.connected.dist_triangle
    rw [Nat.dist] at hcz_le
    omega
  have hrad_le : T.radius.toNat ≤ (d + 1) / 2 := by
    have h1 := hT.connected.toNat_radius_le_toNat_eccent c
    obtain ⟨x, hx⟩ := hT.connected.exists_dist_eq_toNat_eccent c
    exact h1.trans (hx ▸ hc_ecc x)
  omega

/-- Folklore bound on the radius of a finite connected graph: `2 * rad(G) ≤ n`. -/
theorem two_mul_radius_le_card (hconn : G.Connected) :
    2 * G.radius ≤ (Fintype.card V : ℕ∞) := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hrad_mono : G.radius ≤ T.radius := by
    rw [SimpleGraph.radius, SimpleGraph.radius]
    refine iInf_mono fun u ↦ ?_
    rw [SimpleGraph.eccent_def, SimpleGraph.eccent_def]
    exact iSup_mono fun v ↦ SimpleGraph.edist_anti hTG
  have hT_le : 2 * T.radius ≤ (Fintype.card V : ℕ∞) := by
    rw [← hT.connected.coe_toNat_radius]
    exact_mod_cast two_mul_toNat_radius_tree_le_card hT
  exact (by gcongr : 2 * G.radius ≤ 2 * T.radius).trans hT_le

/-- Real-valued folklore radius bound: `rad(G) ≤ n / 2`. -/
theorem toNat_radius_le_half_card (hconn : G.Connected) :
    (G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have h1 := two_mul_radius_le_card hconn
  rw [← hconn.coe_toNat_radius] at h1
  have h2 : 2 * G.radius.toNat ≤ Fintype.card V := by
    exact_mod_cast h1
  have h3 : (2 : ℝ) * (G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
  linarith

end RadiusBound

end Papers.arxiv_2508_10077
