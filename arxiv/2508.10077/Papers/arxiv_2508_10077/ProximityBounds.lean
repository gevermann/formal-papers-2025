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
public import Papers.arxiv_2508_10077.ClassicalBounds
public import Papers.arxiv_2508_10077.WeightedTreesAndCycles
public import Papers.arxiv_2508_10077.OuterplanarCycles
public import Papers.arxiv_2508_10077.WeakDual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Proximity and Remoteness Bounds in 2-Connected and Maximal Outerplanar Graphs

Formalizes Theorem 3.7, Corollary 3.8, and Proposition 3.9 (including the maximal outerplanar
sharpness family $G_n$) of `arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with
bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under standard
Lean axioms.

## Main declarations

- **Theorem 3.7 (`theo:proximity in 2-connected outerplana graph`)**:
  `proximity_le_of_isOuterplanar_isVertexConnected`.
- **Corollary 3.8 (`coro:proximity-in-mops`)**:
  `proximity_le_of_isMaximalOuterplanar`.
- **Proposition 3.9 (remoteness upper bound and maximal outerplanar sharpness)**:
  `remoteness_cycleGraph`, `remoteness_le_of_isOuterplanar_isVertexConnected`,
  `zigzagMop`, `isMaximalOuterplanar_zigzagMop`, `remoteness_zigzagMop`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Theorem 3.7: Proximity of 2-Connected Outerplanar Graphs with Bounded Faces -/

section Theorem3_7

private lemma sum_range_min_succ_sub (p : ℕ) :
    ∑ m ∈ Finset.range p, min (m + 1) (p - m) = (p + 1) ^ 2 / 4 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : min (0 + 1) (m + 2 - 0) = 1 := by omega
      have hlast : min (m + 1 + 1) (m + 2 - (m + 1)) = 1 := by omega
      have hmid : ∑ x ∈ Finset.range m, min (x + 1 + 1) (m + 2 - (x + 1)) =
          ∑ x ∈ Finset.range m, (min (x + 1) (m - x) + 1) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        omega
      rw [h0, hlast, hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, ih m (by omega)]
      have hsq : (m + 2 + 1) ^ 2 = (m + 1) ^ 2 + 4 * (m + 2) := by ring
      omega

private lemma sum_fin_min_succ_sub (p : ℕ) :
    ∑ m : Fin p, min (m.val + 1) (p - m.val) = (p + 1) ^ 2 / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ min (m + 1) (p - m))]
  exact sum_range_min_succ_sub p

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt hk

private lemma cycleGraph_adj_succ {k : ℕ} (hk : 3 ≤ k) [NeZero k] (i : Fin k) :
    (cycleGraph k).Adj i (i + 1) :=
  TauCeti.cycleGraph_adj_add_one hk i

private lemma sum_arcVert_dist_le {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (j i : Fin F.1.card) :
    (∑ m : Fin (arcFinset F.orderEmb i).card,
        (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ)) ≤
      ((arcFinset F.orderEmb i).card : ℝ) / 2 *
        (((cycleGraph F.1.card).dist j i : ℝ) +
          ((cycleGraph F.1.card).dist j (arcNext i) : ℝ)) +
      ((((arcFinset F.orderEmb i).card + 1) ^ 2 / 4 : ℕ) : ℝ) := by
  set p : ℕ := (arcFinset F.orderEmb i).card
  set dL : ℝ := ((cycleGraph F.1.card).dist j i : ℝ)
  set dR : ℝ := ((cycleGraph F.1.card).dist j (arcNext i) : ℝ)
  have hrev_sum :
      (∑ m : Fin p, (H.dist (F.orderEmb j) (arcVert F.orderEmb i m.rev) : ℝ)) =
        ∑ m : Fin p, (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hpair : ∀ m : Fin p,
      (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ) +
        (H.dist (F.orderEmb j) (arcVert F.orderEmb i m.rev) : ℝ) ≤
      dL + dR + 2 * ((min (m.val + 1) (p - m.val) : ℕ) : ℝ) := by
    intro m
    have hL1 : (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ) ≤
        dL + ((m.val + 1 : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr (dist_orderEmb_arcVert_le_left hn hNI hwrap F j i m)
      simpa [dL] using this
    have hR1 : (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ) ≤
        dR + ((p - m.val : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr (dist_orderEmb_arcVert_le_right hn hNI hwrap F j i m)
      simpa [dR, p] using this
    have hL2 : (H.dist (F.orderEmb j) (arcVert F.orderEmb i m.rev) : ℝ) ≤
        dL + ((m.rev.val + 1 : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr
        (dist_orderEmb_arcVert_le_left hn hNI hwrap F j i m.rev)
      simpa [dL] using this
    have hR2 : (H.dist (F.orderEmb j) (arcVert F.orderEmb i m.rev) : ℝ) ≤
        dR + ((p - m.rev.val : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr
        (dist_orderEmb_arcVert_le_right hn hNI hwrap F j i m.rev)
      simpa [dR, p] using this
    have hmrev : m.rev.val = p - (m.val + 1) := Fin.val_rev m
    have hlt := m.isLt
    by_cases hle : m.val + 1 ≤ p - m.val
    · rw [Nat.min_eq_left hle]
      have hsub : p - m.rev.val = m.val + 1 := by omega
      rw [hsub] at hR2
      linarith
    · have hge : p - m.val ≤ m.val + 1 := by omega
      rw [Nat.min_eq_right hge]
      have hadd : m.rev.val + 1 = p - m.val := by omega
      rw [hadd] at hL2
      linarith
  have hsum_pair := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpair m
  rw [Finset.sum_add_distrib, hrev_sum] at hsum_pair
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_pair
  have hmin_sum : (∑ m : Fin p, ((min (m.val + 1) (p - m.val) : ℕ) : ℝ)) =
      (((p + 1) ^ 2 / 4 : ℕ) : ℝ) := by
    exact_mod_cast sum_fin_min_succ_sub p
  rw [hmin_sum] at hsum_pair
  linarith

private lemma distWeight_orderEmb_le_weightedDist {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (j : Fin F.1.card) :
    let k := F.1.card
    let p : Fin k → ℕ := fun i ↦ (arcFinset F.orderEmb i).card
    have : NeZero k := ⟨by have := F.2.1; omega⟩
    let c : Fin k → ℝ := fun i ↦ 1 + ((p i : ℝ) + (p (i - 1) : ℝ)) / 2
    (H.distWeight (F.orderEmb j) : ℝ) ≤
      weightedDist (cycleGraph k) c j + ∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ) := by
  intro k p _ c
  have hk3 : 3 ≤ k := F.2.1
  have hk1 : 1 < k := by omega
  have hdw : (H.distWeight (F.orderEmb j) : ℝ) =
      (∑ i : Fin k, (H.dist (F.orderEmb j) (F.orderEmb i) : ℝ)) +
        ∑ i : Fin k, ∑ m : Fin (p i), (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ) := by
    rw [SimpleGraph.distWeight_def, Nat.cast_sum]
    exact sum_univ_eq_sum_face_add_sum_arcVert F (fun u ↦ (H.dist (F.orderEmb j) u : ℝ))
  have hface_le : (∑ i : Fin k, (H.dist (F.orderEmb j) (F.orderEmb i) : ℝ)) ≤
      ∑ i : Fin k, ((cycleGraph k).dist j i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦
      Nat.cast_le.mpr (dist_orderEmb_le_cycleGraph F hNI.hasNoncrossingEdges j i)
  have harc_le :
      (∑ i : Fin k, ∑ m : Fin (p i), (H.dist (F.orderEmb j) (arcVert F.orderEmb i m) : ℝ)) ≤
        (∑ i : Fin k, (p i : ℝ) / 2 *
          (((cycleGraph k).dist j i : ℝ) + ((cycleGraph k).dist j (arcNext i) : ℝ))) +
        ∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sum_arcVert_dist_le hn hNI hwrap F j i
  have hwd_eq : weightedDist (cycleGraph k) c j =
      (∑ i : Fin k, ((cycleGraph k).dist j i : ℝ)) +
        ∑ i : Fin k, (p i : ℝ) / 2 *
          (((cycleGraph k).dist j i : ℝ) + ((cycleGraph k).dist j (arcNext i) : ℝ)) := by
    rw [weightedDist_def]
    have hsplit : (∑ i : Fin k, c i * ((cycleGraph k).dist j i : ℝ)) =
        (∑ i : Fin k, ((cycleGraph k).dist j i : ℝ)) +
        (∑ i : Fin k, (p i : ℝ) / 2 * ((cycleGraph k).dist j i : ℝ)) +
        (∑ i : Fin k, (p (i - 1) : ℝ) / 2 * ((cycleGraph k).dist j i : ℝ)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      ring
    rw [hsplit]
    have hshift : (∑ i : Fin k, (p (i - 1) : ℝ) / 2 * ((cycleGraph k).dist j i : ℝ)) =
        ∑ i : Fin k, (p i : ℝ) / 2 * ((cycleGraph k).dist j (arcNext i) : ℝ) := by
      refine (Fintype.sum_equiv (Equiv.addRight (1 : Fin k)) _ _ fun i ↦ ?_).symm
      simp only [Equiv.coe_addRight, add_sub_cancel_right, arcNext_eq_add_one hk1]
    rw [hshift, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private lemma cycleGraph_dist_add_arcNext_le {k : ℕ} (hk : 3 ≤ k) {i₀ i : Fin k} (hi : i ≠ i₀) :
    (cycleGraph k).dist i₀ i + (cycleGraph k).dist i₀ (arcNext i) ≤ k - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : 1 < k := by omega
  rw [arcNext_eq_add_one hk1, dist_cycleGraph, dist_cycleGraph, cycleDist_def, cycleDist_def]
  set d : Fin k := i - i₀ with hd_def
  have hd0 : d.val ≠ 0 := by
    intro h0
    apply hi
    have hd_eq : d = 0 := Fin.ext h0
    exact sub_eq_zero.mp hd_eq
  have hd_lt : d.val < k := d.isLt
  have hneg_d : (-d).val = k - d.val := by
    rw [Fin.val_neg]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_val_ne hd0)
  have h1 : (i₀ - i).val = k - d.val := by
    have : i₀ - i = -d := by simp [d]
    rw [this, hneg_d]
  have hsub_next : i + 1 - i₀ = d + 1 := by simp [d]; abel
  have hsub_next' : i₀ - (i + 1) = -(d + 1) := by simp [d]; abel
  rw [hsub_next, hsub_next', h1]
  by_cases hlast : d.val + 1 = k
  · have hd1 : d + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, fin_val_one hk1, hlast]
      simp
    rw [hd1]
    simp only [neg_zero, Fin.val_zero, min_self, add_zero]
    have hmin : min d.val (k - d.val) ≤ k - d.val := min_le_right _ _
    omega
  · have hd1_val : (d + 1).val = d.val + 1 := by
      rw [Fin.val_add, fin_val_one hk1]
      exact Nat.mod_eq_of_lt (by omega)
    have hd1_ne : d + 1 ≠ 0 := Fin.ne_of_val_ne (by rw [hd1_val, Fin.val_zero]; omega)
    have hneg_d1 : (-(d + 1)).val = k - (d.val + 1) := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hd1_ne, hd1_val]
    rw [hd1_val, hneg_d1]
    have hle1 : min d.val (k - d.val) ≤ d.val := min_le_left _ _
    have hle2 : min (d.val + 1) (k - (d.val + 1)) ≤ k - (d.val + 1) := min_le_right _ _
    omega

private lemma cycleGraph_dist_self_arcNext {k : ℕ} (hk : 3 ≤ k) (i₀ : Fin k) :
    (cycleGraph k).dist i₀ (arcNext i₀) = 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [arcNext_eq_add_one (by omega : 1 < k)]
  exact (cycleGraph k).dist_eq_one_iff_adj.mpr (cycleGraph_adj_succ hk i₀)

private lemma distWeight_cycleGraph_eq_sq_div_four {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (cycleGraph k).distWeight i = k ^ 2 / 4 := by
  rw [distWeight_cycleGraph hk i]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
  · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega

/-- **Theorem 3.7 (`theo:proximity in 2-connected outerplana graph`)**: if `G` is a finite
`2`-vertex-connected outerplanar graph of order `n` whose interior faces have lengths at most `q`,
then
$$\pi(G) \le \frac{n + 5}{8} + \frac{q^2 - 4q + 9}{8(n - 1)}.$$ -/
theorem proximity_le_of_isOuterplanar_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2)
    {q : ℕ} (hq : ∀ F : InteriorFace G, F.1.card ≤ q) :
    proximity G ≤
      ((Fintype.card V : ℝ) + 5) / 8 +
        ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((Fintype.card V : ℝ) - 1)) := by
  set n : ℕ := Fintype.card V
  obtain ⟨hn, e, F, hNI, hwrap, hp_bound, hsum_card⟩ :=
    exists_median_face_arc_decomposition hO h2
  change 3 ≤ n at hn
  let H : SimpleGraph (Fin n) := G.comap e.toEmbedding
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  set k : ℕ := F.1.card
  have hk3 : 3 ≤ k := F.2.1
  have : NeZero k := ⟨by omega⟩
  have hkn : k ≤ n := by omega
  have hkq : k ≤ q := by
    have hcard_eq : (InteriorFace.congrEquiv hiso F).1.card = k := by
      simp [k]
    simpa [hcard_eq] using hq (InteriorFace.congrEquiv hiso F)
  let p : Fin k → ℕ := fun i ↦ (arcFinset F.orderEmb i).card
  have hsum_p : ∑ i : Fin k, p i = n - k := by
    have hsc : k + ∑ i : Fin k, p i = n := hsum_card
    omega
  let c : Fin k → ℝ := fun i ↦ 1 + ((p i : ℝ) + (p (i - 1) : ℝ)) / 2
  have hc_nonneg : ∀ i : Fin k, 0 ≤ c i := fun i ↦ by
    dsimp only [c]; positivity
  have hsum_c : ∑ i : Fin k, c i = (n : ℝ) := by
    have hshift : (∑ i : Fin k, (p (i - 1) : ℝ)) = ∑ i : Fin k, (p i : ℝ) :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin k)) _ _ fun _ ↦ rfl
    have hsum_pR : (∑ i : Fin k, (p i : ℝ)) = (n : ℝ) - (k : ℝ) := by
      have : (∑ i : Fin k, (p i : ℝ)) = ((n - k : ℕ) : ℝ) := by exact_mod_cast hsum_p
      rw [this, Nat.cast_sub hkn]
    have hcalc : ∑ i : Fin k, c i =
        (∑ _ : Fin k, (1 : ℝ)) +
          ((∑ i : Fin k, (p i : ℝ)) + ∑ i : Fin k, (p (i - 1) : ℝ)) / 2 := by
      simp only [c, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    rw [hcalc, hshift, hsum_pR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hex_vert : ∃ j : Fin k,
      (H.distWeight (F.orderEmb j) : ℝ) ≤
        ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4) / 8 := by
    by_cases hcase1 : ∀ i : Fin k, 2 * p i ≤ n - k
    · obtain ⟨j, hj⟩ := exists_weightedDist_le_cycleGraph hk3 hc_nonneg
      refine ⟨j, ?_⟩
      have hj_le : weightedDist (cycleGraph k) c j ≤ (k : ℝ) * (n : ℝ) / 4 := by
        rw [hsum_c] at hj
        split_ifs at hj with hev
        · exact hj
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
          have hsub : ((k : ℝ) ^ 2 - 1) * (n : ℝ) / (4 * (k : ℝ)) ≤ (k : ℝ) * (n : ℝ) / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact hj.trans hsub
      have hdw : (H.distWeight (F.orderEmb j) : ℝ) ≤
          weightedDist (cycleGraph k) c j + ∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ) :=
        distWeight_orderEmb_le_weightedDist hn hNI hwrap F j
      have hhalf := sum_halfSq_le_case1 p hsum_p hcase1 hkn
      have halg : (k : ℝ) * (n : ℝ) / 4 + ((n : ℝ) - (k : ℝ) + 2) ^ 2 / 8 =
          ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4) / 8 := by ring
      linarith
    · push Not at hcase1
      obtain ⟨i₀, hi₀⟩ := hcase1
      refine ⟨i₀, ?_⟩
      have hp₀_lo : n - k + 1 ≤ 2 * p i₀ := by omega
      have hp₀_hi : 2 * p i₀ ≤ n - 2 := by
        have hbi : p i₀ ≤ (n - 2) / 2 := hp_bound i₀
        omega
      have hp₀_le : p i₀ ≤ n - k := by
        have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (p i)) (Finset.mem_univ i₀)
        omega
      have hdw : (H.distWeight (F.orderEmb i₀) : ℝ) ≤
          weightedDist (cycleGraph k) c i₀ + ∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ) :=
        distWeight_orderEmb_le_weightedDist hn hNI hwrap F i₀
      have hhalf := sum_halfSq_le_two_parts_real p hsum_p i₀
      have hwd_bound : weightedDist (cycleGraph k) c i₀ ≤
          ((k ^ 2 / 4 : ℕ) : ℝ) + (p i₀ : ℝ) / 2 +
            ((n - k - p i₀ : ℕ) : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hwd_expand : weightedDist (cycleGraph k) c i₀ =
            (∑ i : Fin k, ((cycleGraph k).dist i₀ i : ℝ)) +
              ∑ i : Fin k, (p i : ℝ) / 2 *
                (((cycleGraph k).dist i₀ i : ℝ) +
                  ((cycleGraph k).dist i₀ (arcNext i) : ℝ)) := by
          rw [weightedDist_def]
          have hsplit : (∑ i : Fin k, c i * ((cycleGraph k).dist i₀ i : ℝ)) =
              (∑ i : Fin k, ((cycleGraph k).dist i₀ i : ℝ)) +
              (∑ i : Fin k, (p i : ℝ) / 2 * ((cycleGraph k).dist i₀ i : ℝ)) +
              (∑ i : Fin k, (p (i - 1) : ℝ) / 2 * ((cycleGraph k).dist i₀ i : ℝ)) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [c]; ring
          rw [hsplit]
          have hshift :
              (∑ i : Fin k, (p (i - 1) : ℝ) / 2 * ((cycleGraph k).dist i₀ i : ℝ)) =
                ∑ i : Fin k, (p i : ℝ) / 2 * ((cycleGraph k).dist i₀ (arcNext i) : ℝ) := by
            refine (Fintype.sum_equiv (Equiv.addRight (1 : Fin k)) _ _ fun i ↦ ?_).symm
            simp only [Equiv.coe_addRight, add_sub_cancel_right,
              arcNext_eq_add_one (by omega : 1 < k)]
          rw [hshift, add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hwd_expand]
        have hcyc_wt : (∑ i : Fin k, ((cycleGraph k).dist i₀ i : ℝ)) =
            ((k ^ 2 / 4 : ℕ) : ℝ) := by
          have := distWeight_cycleGraph_eq_sq_div_four (by omega : 2 ≤ k) i₀
          rw [SimpleGraph.distWeight_def] at this
          exact_mod_cast this
        rw [hcyc_wt, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_term : (p i₀ : ℝ) / 2 *
            (((cycleGraph k).dist i₀ i₀ : ℝ) + ((cycleGraph k).dist i₀ (arcNext i₀) : ℝ)) =
            (p i₀ : ℝ) / 2 := by
          rw [(cycleGraph k).dist_self, cycleGraph_dist_self_arcNext hk3 i₀]
          simp
        rw [hi₀_term]
        have hrest_le : (∑ i ∈ Finset.univ.erase i₀, (p i : ℝ) / 2 *
              (((cycleGraph k).dist i₀ i : ℝ) + ((cycleGraph k).dist i₀ (arcNext i) : ℝ))) ≤
            ((n - k - p i₀ : ℕ) : ℝ) * ((k : ℝ) - 1) / 2 := by
          have hterm : ∀ i ∈ Finset.univ.erase i₀,
              (p i : ℝ) / 2 *
                (((cycleGraph k).dist i₀ i : ℝ) + ((cycleGraph k).dist i₀ (arcNext i) : ℝ)) ≤
              (p i : ℝ) / 2 * ((k : ℝ) - 1) := by
            intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hdist : (((cycleGraph k).dist i₀ i : ℝ) +
                ((cycleGraph k).dist i₀ (arcNext i) : ℝ)) ≤ (k : ℝ) - 1 := by
              have hnat := cycleGraph_dist_add_arcNext_le hk3 hne
              have := (Nat.cast_le (α := ℝ)).mpr hnat
              push_cast [show 1 ≤ k by omega] at this
              exact this
            exact mul_le_mul_of_nonneg_left hdist (by positivity)
          have hsum_er : (∑ i ∈ Finset.univ.erase i₀, (p i : ℝ)) =
              ((n - k - p i₀ : ℕ) : ℝ) := by
            have hnat : ∑ i ∈ Finset.univ.erase i₀, p i = n - k - p i₀ := by
              have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
              omega
            exact_mod_cast hnat
          calc (∑ i ∈ Finset.univ.erase i₀, (p i : ℝ) / 2 *
                  (((cycleGraph k).dist i₀ i : ℝ) +
                    ((cycleGraph k).dist i₀ (arcNext i) : ℝ)))
              ≤ ∑ i ∈ Finset.univ.erase i₀, (p i : ℝ) / 2 * ((k : ℝ) - 1) :=
                Finset.sum_le_sum hterm
            _ = (∑ i ∈ Finset.univ.erase i₀, (p i : ℝ)) * ((k : ℝ) - 1) / 2 := by
                have hfac : ∀ i : Fin k,
                    (p i : ℝ) / 2 * ((k : ℝ) - 1) = (p i : ℝ) * (((k : ℝ) - 1) / 2) :=
                  fun _ ↦ by ring
                simp_rw [hfac, ← Finset.sum_mul]
                ring
            _ = ((n - k - p i₀ : ℕ) : ℝ) * ((k : ℝ) - 1) / 2 := by rw [hsum_er]
        linarith
      have hquad := case2_convex_quadratic_bound hk3 hkn hp₀_lo hp₀_hi hp₀_le
      linarith
  obtain ⟨j, hj⟩ := hex_vert
  rw [proximity_congr hiso]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmono : (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4 ≤ (q : ℝ) ^ 2 - 4 * (q : ℝ) + 4 := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hkqR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
    nlinarith
  have hprox_le : proximity H ≤ avgDist H (F.orderEmb j) :=
    proximity_le_avgDist H (by simpa [n] using (by omega : 2 ≤ n)) (F.orderEmb j)
  rw [avgDist_def, Fintype.card_fin] at hprox_le
  have hrhs_eq : ((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((n : ℝ) - 1)) =
      (((n : ℝ) ^ 2 + 4 * (n : ℝ) + (q : ℝ) ^ 2 - 4 * (q : ℝ) + 4) / 8) / ((n : ℝ) - 1) := by
    have hden0 : (n : ℝ) - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  rw [hrhs_eq]
  exact hprox_le.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

end Theorem3_7

/-! ### Corollary 3.8: Proximity of Maximal Outerplanar Graphs -/

section Corollary3_8

private lemma interiorFace_card_le_three_of_isMaximalOuterplanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hmax : IsMaximalOuterplanar G) (F : InteriorFace G) :
    F.1.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hch := isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hmax.isChordal F.1.card hgt
  obtain ⟨e⟩ := F.2.2
  exact hch.false ((Embedding.induce (F.1 : Set V)).comp e.symm.toEmbedding)

/-- **Corollary 3.8 (`coro:proximity-in-mops`)**: every finite maximal outerplanar graph of order
`n ≥ 2` satisfies $\pi(G) \le \frac{n + 5}{8} + \frac{3}{4(n - 1)}$. -/
theorem proximity_le_of_isMaximalOuterplanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmax : IsMaximalOuterplanar G) (hn : 2 ≤ Fintype.card V) :
    proximity G ≤
      ((Fintype.card V : ℝ) + 5) / 8 + 3 / (4 * ((Fintype.card V : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hn with hn2 | hn3
  · have htop : G = ⊤ := by
      have htop_O : (⊤ : SimpleGraph V).IsOuterplanar :=
        isOuterplanar_of_card_le_three ⊤ (by omega)
      exact le_antisymm le_top (hmax.2 htop_O le_top)
    have hiso : G ≃g cycleGraph 2 := by
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hn2.symm
      refine { toEquiv := e, map_rel_iff' := @fun u v ↦ ?_ }
      rw [htop, cycleGraph_two_eq_top]
      simp [e.injective.eq_iff]
    rw [← proximity_congr hiso, proximity_cycleGraph le_rfl, proximity_pathGraph le_rfl, ← hn2]
    norm_num
  · have h2 : G.IsVertexConnected 2 := hmax.isVertexConnected_two hn3
    have hbound := proximity_le_of_isOuterplanar_isVertexConnected hmax.isOuterplanar h2
      (interiorFace_card_le_three_of_isMaximalOuterplanar hmax)
    have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have hEq : (((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 9) /
        (8 * ((Fintype.card V : ℝ) - 1)) = 3 / (4 * ((Fintype.card V : ℝ) - 1)) := by
      push_cast
      field_simp
      ring
    rwa [hEq] at hbound

end Corollary3_8

/-! ### Proposition 3.9: Remoteness of 2-Connected Outerplanar Graphs and Sharpness -/

section Proposition3_9

/-- Exact remoteness of `cycleGraph n` for `n ≥ 2`. -/
theorem remoteness_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    remoteness (cycleGraph n) =
      if Even n then ((n : ℝ) + 1) / 4 + 1 / (4 * ((n : ℝ) - 1))
      else ((n : ℝ) + 1) / 4 := by
  have hmax : maxDistWeight (cycleGraph n) =
      if Even n then n ^ 2 / 4 else (n ^ 2 - 1) / 4 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i, hi⟩ := exists_distWeight_eq_maxDistWeight (cycleGraph n)
    rw [← hi, distWeight_cycleGraph hn i]
  rw [remoteness_def, Fintype.card_fin, hmax]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hdiv : (m + m) ^ 2 / 4 = m ^ 2 := by
      have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    rw [hdiv]
    push_cast at hden ⊢
    rw [div_add_div _ _ (by norm_num : (4 : ℝ) ≠ 0) (mul_ne_zero (by norm_num) hden),
      div_eq_div_iff hden (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hden))]
    ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    subst hm
    have hdiv : ((2 * m + 1) ^ 2 - 1) / 4 = m * (m + 1) := by
      have : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
        have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
        omega
      omega
    rw [hdiv]
    push_cast at hden ⊢
    rw [div_eq_div_iff hden (by norm_num : (4 : ℝ) ≠ 0)]
    ring

/-- **Proposition 3.9 (upper bound)**: every finite `2`-vertex-connected outerplanar graph `G`
of order `n` satisfies
$$\rho(G) \le \begin{cases} \frac{n + 1}{4} + \frac{1}{4(n - 1)} & \text{if } n \text{ is even,} \\
\frac{n + 1}{4} & \text{if } n \text{ is odd.} \end{cases}$$ -/
theorem remoteness_le_of_isOuterplanar_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    remoteness G ≤
      if Even (Fintype.card V) then
        ((Fintype.card V : ℝ) + 1) / 4 + 1 / (4 * ((Fintype.card V : ℝ) - 1))
      else ((Fintype.card V : ℝ) + 1) / 4 := by
  have hn3 : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨C, ⟨hCG, ⟨e⟩⟩, _⟩ :=
    existsUnique_spanning_cycleGraph_of_isOuterplanar_isVertexConnected hO h2
  have hCconn : C.Connected :=
    (e.symm.connected_iff).mp (connected_cycleGraph (by omega))
  calc remoteness G ≤ remoteness C := remoteness_le_of_le hCG hCconn (by omega)
    _ = remoteness (cycleGraph (Fintype.card V)) := (remoteness_congr e).symm
    _ = _ := remoteness_cycleGraph (by omega)

/-- The fan/zig-zag maximal outerplanar graph $G_n$ on `Fin n` (Proposition 3.9), labeled in
cyclic order along its outer Hamiltonian cycle: $a_i \mapsto i$ for
$0 \le i \le \lfloor(n-1)/2\rfloor$ and $b_j \mapsto n - j$ for
$1 \le j \le \lceil(n-1)/2\rceil$. In this cyclic ordering the chords $a_i b_i$ and
$a_i b_{i+1}$ are precisely the pairs with $u + v \in \{n - 1, n\}$. -/
@[expose] def zigzagMop (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((cycleGraph n).Adj u v ∨ u.val + v.val = n ∨ u.val + v.val = n - 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hc | hs1 | hs2
    · exact Or.inl hc.symm
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma zigzagMop_adj {n : ℕ} {u v : Fin n} :
    (zigzagMop n).Adj u v ↔
      u ≠ v ∧ ((cycleGraph n).Adj u v ∨ u.val + v.val = n ∨ u.val + v.val = n - 1) :=
  Iff.rfl

private lemma cycleGraph_le_zigzagMop (n : ℕ) : cycleGraph n ≤ zigzagMop n :=
  fun _ _ h ↦ ⟨h.ne, Or.inl h⟩

/-- `zigzagMop n` has non-crossing edges in the canonical cyclic order on `Fin n`. -/
theorem hasNoncrossingEdges_zigzagMop (n : ℕ) : (zigzagMop n).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [Fin.lt_def] at hij hjk hkl
  have hl : l.val < n := l.isLt
  have hnc_ik : ¬ (cycleGraph n).Adj i k :=
    isChordlessInterval_cycleGraph n i k (by omega) (fun ⟨_, hkn⟩ ↦ by omega)
  have hnc_jl : ¬ (cycleGraph n).Adj j l :=
    isChordlessInterval_cycleGraph n j l (by omega) (fun ⟨hj0, _⟩ ↦ by omega)
  rcases hik.2 with h | hs1 | hs2
  · exact hnc_ik h
  · rcases hjl.2 with h' | ht1 | ht2 <;> [exact hnc_jl h'; omega; omega]
  · rcases hjl.2 with h' | ht1 | ht2 <;> [exact hnc_jl h'; omega; omega]

private lemma finCycle_sub_eq_add_neg {n : ℕ} [NeZero n] (s x : Fin n) :
    (finCycle s).symm x = x - s := by
  apply (finCycle s).injective
  simp [finCycle]

private lemma cycleGraph_aut_eq_id {n : ℕ} (hn : 3 ≤ n) (e : cycleGraph n ≃g cycleGraph n)
    (h0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : e ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    ∀ k : ℕ, (hk : k < n) → e ⟨k, hk⟩ = ⟨k, hk⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hval1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      have hm1 : e ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ := ih (m + 1) (by omega) (by omega)
      have hm0 : e ⟨m, by omega⟩ = ⟨m, by omega⟩ := ih m (by omega) (by omega)
      have hadj_orig : (cycleGraph n).Adj ⟨m + 1, by omega⟩ ⟨m + 2, hk⟩ := by
        have hstep := cycleGraph_adj_succ hn ⟨m + 1, by omega⟩
        have hadd : (⟨m + 1, by omega⟩ : Fin n) + 1 = ⟨m + 2, hk⟩ := by
          apply Fin.ext
          rw [Fin.val_add, hval1]
          exact Nat.mod_eq_of_lt hk
        rwa [hadd] at hstep
      have hadj_img : (cycleGraph n).Adj ⟨m + 1, by omega⟩ (e ⟨m + 2, hk⟩) := by
        rw [← hm1]; exact e.map_rel_iff.mpr hadj_orig
      have hne_prev : e ⟨m + 2, hk⟩ ≠ ⟨m, by omega⟩ := by
        rw [← hm0]
        exact e.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_img with heq | heq
      · have hval : (e ⟨m + 2, hk⟩).val = m + 2 := by
          have := congrArg Fin.val heq
          rw [Fin.val_add, hval1] at this
          dsimp only at this
          rw [Nat.mod_eq_of_lt hk] at this
          exact this
        exact Fin.ext hval
      · exfalso
        apply hne_prev
        apply Fin.ext
        have := congrArg Fin.val heq
        rw [Fin.val_add, hval1] at this
        dsimp only at this ⊢
        have hlt := (e ⟨m + 2, hk⟩).isLt
        by_cases hwrap : (e ⟨m + 2, hk⟩).val + 1 < n
        · rw [Nat.mod_eq_of_lt hwrap] at this; omega
        · have hlast : (e ⟨m + 2, hk⟩).val + 1 = n := by omega
          rw [hlast, Nat.mod_self] at this
          omega

private lemma cycleGraph_adj_iff_add_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (x y : Fin n) :
    (cycleGraph n).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact cycleGraph_adj_succ hn x
  · exact (cycleGraph_adj_succ hn y).symm

private lemma hasNoncrossingEdges_of_comap_cycleGraph_aut {n : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph (Fin n)} (e : Fin n ≃ Fin n)
    (he_cyc : (cycleGraph n).comap e.toEmbedding = cycleGraph n)
    (hNC : (H.comap e.toEmbedding).HasNoncrossingEdges) :
    H.HasNoncrossingEdges := by
  have : NeZero n := ⟨by omega⟩
  have hval1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
  let σ : cycleGraph n ≃g cycleGraph n :=
    { toEquiv := e
      map_rel_iff' := @fun x y ↦ by
        change ((cycleGraph n).comap e.toEmbedding).Adj x y ↔ (cycleGraph n).Adj x y
        rw [he_cyc] }
  let s : Fin n := e ⟨0, by omega⟩
  have hrot_iff : ∀ a b : Fin n, a + -s = b + -s + 1 ↔ a = b + 1 := fun a b ↦
    ⟨fun h ↦ by
      calc a = (a + -s) + s := by abel
        _ = (b + -s + 1) + s := by rw [h]
        _ = b + 1 := by abel,
      fun h ↦ by rw [h]; abel⟩
  let rotIso : cycleGraph n ≃g cycleGraph n :=
    { toEquiv := finCycle (-s)
      map_rel_iff' := @fun x y ↦ by
        change (cycleGraph n).Adj (x + -s) (y + -s) ↔ (cycleGraph n).Adj x y
        simp only [cycleGraph_adj_iff_add_one hn, hrot_iff] }
  let τ : cycleGraph n ≃g cycleGraph n := σ.trans rotIso
  have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change e ⟨0, by omega⟩ + -s = 0
    simp [s]
  have hτ_adj01 : (cycleGraph n).Adj ⟨0, by omega⟩ (τ ⟨1, by omega⟩) := by
    rw [← hτ0]
    refine τ.map_rel_iff.mpr ?_
    have hstep := cycleGraph_adj_succ hn ⟨0, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
      apply Fin.ext; rw [Fin.val_add, hval1]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    rwa [h01] at hstep
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hτ_adj01 with hτ1 | hτ1
  · have hτ1' : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext
      have := congrArg Fin.val hτ1
      rw [Fin.val_add, hval1] at this
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using this
    have hτ_id : ∀ x : Fin n, τ x = x := fun x ↦
      cycleGraph_aut_eq_id hn τ hτ0 hτ1' x.val x.isLt
    have he_eq : ∀ x : Fin n, e x = finCycle s x := fun x ↦ by
      have hx := hτ_id x
      change e x + -s = x at hx
      change e x = x + s
      calc e x = (e x + -s) + s := by abel
        _ = x + s := by rw [hx]
    have hH_eq : H.comap e.toEmbedding = H.comap (finCycle s).toEmbedding := by
      ext x y
      simp only [comap_adj, Equiv.coe_toEmbedding, he_eq]
    rw [hH_eq] at hNC
    exact (hasNoncrossingEdges_comap_finCycle_iff H s).mp hNC
  · let revRot : Fin n ≃ Fin n := Fin.revPerm.trans (finCycle (1 : Fin n))
    have hrevRot_val : ∀ x : Fin n,
        revRot x = if hx0 : x.val = 0 then ⟨0, by omega⟩ else ⟨n - x.val, by omega⟩ := by
      intro x
      change Fin.rev x + 1 = _
      split_ifs with hx0
      · apply Fin.ext
        rw [Fin.val_add, Fin.val_rev, hx0, hval1]
        dsimp only
        have : n - (0 + 1) + 1 = n := by omega
        rw [this, Nat.mod_self]
      · apply Fin.ext
        rw [Fin.val_add, Fin.val_rev, hval1]
        dsimp only
        have hxlt := x.isLt
        have : n - (x.val + 1) + 1 = n - x.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hneg_iff : ∀ a b : Fin n, -a = -b + 1 ↔ b = a + 1 := fun a b ↦
      ⟨fun h ↦ by
        calc b = -a + a + b := by abel
          _ = (-b + 1) + a + b := by rw [h]
          _ = a + 1 := by abel,
        fun h ↦ by rw [h]; abel⟩
    let revRotIso : cycleGraph n ≃g cycleGraph n :=
      { toEquiv := revRot
        map_rel_iff' := @fun x y ↦ by
          have hstep : ∀ z : Fin n, revRot z = -z := fun z ↦ by
            rw [hrevRot_val z]
            apply Fin.ext
            rw [Fin.val_neg]
            split_ifs with hz0 hz hz
            · rfl
            · exact absurd (Fin.ext hz0) hz
            · exact absurd (congrArg Fin.val hz) hz0
            · rfl
          rw [hstep x, hstep y]
          simp only [cycleGraph_adj_iff_add_one hn, hneg_iff, or_comm] }
    let τ' : cycleGraph n ≃g cycleGraph n := τ.trans revRotIso
    have hτ'0 : τ' ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      change revRot (τ ⟨0, by omega⟩) = ⟨0, by omega⟩
      rw [hτ0, hrevRot_val]
      simp
    have hτ1_val : (τ ⟨1, by omega⟩).val = n - 1 := by
      have := congrArg Fin.val hτ1
      rw [Fin.val_add, hval1] at this
      dsimp only at this
      have hlt := (τ ⟨1, by omega⟩).isLt
      by_cases hwrap : (τ ⟨1, by omega⟩).val + 1 < n
      · rw [Nat.mod_eq_of_lt hwrap] at this; omega
      · omega
    have hτ'1 : τ' ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      change revRot (τ ⟨1, by omega⟩) = ⟨1, by omega⟩
      rw [hrevRot_val]
      split_ifs with h0
      · exfalso; omega
      · apply Fin.ext
        dsimp only
        omega
    have hτ'_id : ∀ x : Fin n, τ' x = x := fun x ↦
      cycleGraph_aut_eq_id hn τ' hτ'0 hτ'1 x.val x.isLt
    have he_eq : ∀ x : Fin n, e x = (finCycle s) (Fin.revPerm ((finCycle (1 : Fin n)).symm x)) := by
      intro x
      have hx := hτ'_id x
      change Fin.rev (e x + -s) + 1 = x at hx
      have h1 : Fin.rev (e x + -s) = x - 1 := by
        calc Fin.rev (e x + -s) = (Fin.rev (e x + -s) + 1) - 1 := by abel
          _ = x - 1 := by rw [hx]
      have h2 : e x + -s = Fin.rev (x - 1) := by
        rw [← h1, Fin.rev_rev]
      change e x = Fin.rev ((finCycle (1 : Fin n)).symm x) + s
      rw [finCycle_sub_eq_add_neg, ← h2]
      abel
    have hH_eq : H.comap e.toEmbedding =
        ((H.comap (finCycle s).toEmbedding).comap Fin.revPerm.toEmbedding).comap
          (finCycle (1 : Fin n)).symm.toEmbedding := by
      ext x y
      simp only [comap_adj, Equiv.coe_toEmbedding, he_eq]
    rw [hH_eq] at hNC
    have hNC1 :
        ((H.comap (finCycle s).toEmbedding).comap Fin.revPerm.toEmbedding).HasNoncrossingEdges := by
      have hrot := hNC.comap_finCycle (1 : Fin n)
      have heq1 : (((H.comap (finCycle s).toEmbedding).comap Fin.revPerm.toEmbedding).comap
          (finCycle (1 : Fin n)).symm.toEmbedding).comap (finCycle (1 : Fin n)).toEmbedding =
          (H.comap (finCycle s).toEmbedding).comap Fin.revPerm.toEmbedding := by
        ext x y; simp
      rwa [heq1] at hrot
    have hNC2 : (H.comap (finCycle s).toEmbedding).HasNoncrossingEdges := by
      have hrev := hNC1.comap_revPerm
      have heq2 : ((H.comap (finCycle s).toEmbedding).comap Fin.revPerm.toEmbedding).comap
          Fin.revPerm.toEmbedding = H.comap (finCycle s).toEmbedding := by
        ext x y; simp
      rwa [heq2] at hrev
    exact (hasNoncrossingEdges_comap_finCycle_iff H s).mp hNC2

/-- `zigzagMop n` is a maximal outerplanar graph for every `n ≥ 3`. -/
theorem isMaximalOuterplanar_zigzagMop {n : ℕ} (hn : 3 ≤ n) :
    IsMaximalOuterplanar (zigzagMop n) := by
  rw [isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge]
  refine ⟨(hasNoncrossingEdges_zigzagMop n).isOuterplanar, fun u v huv hnad hsup ↦ ?_⟩
  let H := zigzagMop n ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hcyc_le_H : cycleGraph n ≤ H := (cycleGraph_le_zigzagMop n).trans le_sup_left
  obtain ⟨e₀, hNC_e₀⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hsup
  let fc : Fin n ≃o Fin (Fintype.card (Fin n)) :=
    { toEquiv := finCongr (Fintype.card_fin n).symm
      map_rel_iff' := by intro a b; rfl }
  let e : Fin n ≃ Fin n := fc.toEquiv.trans e₀
  have hNC_e : (H.comap e.toEmbedding).HasNoncrossingEdges := by
    have hcomp : H.comap e.toEmbedding =
        (H.comap e₀.toEmbedding).comap fc.toOrderEmbedding.toEmbedding := by
      ext x y; rfl
    rw [hcomp]
    exact hNC_e₀.comap_orderEmb fc.toOrderEmbedding
  have hC_NC : ((cycleGraph n).comap e.toEmbedding).HasNoncrossingEdges :=
    hNC_e.mono (fun _ _ h ↦ hcyc_le_H h)
  have hC_iso : Nonempty ((cycleGraph n).comap e.toEmbedding ≃g cycleGraph n) :=
    ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩
  have he_cyc : (cycleGraph n).comap e.toEmbedding = cycleGraph n :=
    eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph hC_NC hC_iso
  have hH_NC : H.HasNoncrossingEdges :=
    hasNoncrossingEdges_of_comap_cycleGraph_aut hn e he_cyc hNC_e
  have hcross : ∀ a b : Fin n, a < b → ¬ (zigzagMop n).Adj a b → H.Adj a b → False := by
    intro a b hab hnad' hadjH
    rw [Fin.lt_def] at hab
    have hnot_cyc : ¬ (cycleGraph n).Adj a b := fun hc ↦ hnad' ⟨Fin.ne_of_lt hab, Or.inl hc⟩
    have hnot_s1 : a.val + b.val ≠ n := fun hs ↦ hnad' ⟨Fin.ne_of_lt hab, Or.inr (Or.inl hs)⟩
    have hnot_s2 : a.val + b.val ≠ n - 1 := fun hs ↦ hnad' ⟨Fin.ne_of_lt hab, Or.inr (Or.inr hs)⟩
    have hb_ge : a.val + 2 ≤ b.val := by
      by_contra hlt
      have hstep : b.val = a.val + 1 := by omega
      have : NeZero n := ⟨by omega⟩
      apply hnot_cyc
      have h1 := cycleGraph_adj_succ hn a
      have heq : a + 1 = b := by
        apply Fin.ext
        rw [Fin.val_add, fin_val_one (by omega : 1 < n), ← hstep]
        exact Nat.mod_eq_of_lt b.isLt
      rwa [heq] at h1
    by_cases hsum : a.val + b.val < n - 1
    · let j : Fin n := ⟨a.val + 1, by omega⟩
      let l : Fin n := ⟨n - 1 - a.val, by omega⟩
      have haj : a < j := Fin.lt_def.mpr (by dsimp [j]; omega)
      have hjb : j < b := Fin.lt_def.mpr (by dsimp [j]; omega)
      have hbl : b < l := Fin.lt_def.mpr (by dsimp [l]; omega)
      have hjl : H.Adj j l := Or.inl ⟨Fin.ne_of_lt (hjb.trans hbl),
        Or.inr (Or.inl (by dsimp [j, l]; omega))⟩
      exact hH_NC.not_adj_of_lt haj hjb hbl hadjH hjl
    · have hgt : n < a.val + b.val := by omega
      let i : Fin n := ⟨n - b.val, by omega⟩
      let k : Fin n := ⟨b.val - 1, by omega⟩
      have hia : i < a := Fin.lt_def.mpr (by dsimp [i]; omega)
      have hak : a < k := Fin.lt_def.mpr (by dsimp [k]; omega)
      have hkb : k < b := Fin.lt_def.mpr (by dsimp [k]; omega)
      have hik : H.Adj i k := Or.inl ⟨Fin.ne_of_lt (hia.trans hak),
        Or.inr (Or.inr (by dsimp [i, k]; omega))⟩
      exact hH_NC.not_adj_of_lt hia hak hkb hik hadjH
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hcross u v hlt hnad (Or.inr ⟨Set.mem_singleton _, huv⟩)
  · exact hcross v u hgt (fun h ↦ hnad h.symm)
      (Or.inr ⟨Set.mem_singleton_iff.mpr Sym2.eq_swap, huv.symm⟩)

private lemma dist_zigzagMop_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (zigzagMop n).dist ⟨0, by omega⟩ v = (cycleGraph n).dist ⟨0, by omega⟩ v := by
  have : NeZero n := ⟨by omega⟩
  have hle : (zigzagMop n).dist ⟨0, by omega⟩ v ≤ (cycleGraph n).dist ⟨0, by omega⟩ v :=
    ((connected_cycleGraph (by omega)).preconnected _ _).dist_anti (cycleGraph_le_zigzagMop n)
  refine le_antisymm hle ?_
  let f : Fin n → ℕ := fun x ↦ min x.val (n - x.val)
  have hf_eq : ∀ x : Fin n, (cycleGraph n).dist ⟨0, by omega⟩ x = f x := fun x ↦ by
    rw [dist_cycleGraph, cycleDist_def]
    change min (x - 0).val (0 - x).val = min x.val (n - x.val)
    rw [sub_zero, zero_sub, Fin.val_neg]
    split_ifs with h0
    · subst h0; simp
    · rfl
  rw [hf_eq v]
  have hlip : ∀ {x y : Fin n}, (zigzagMop n).Adj x y → f y ≤ f x + 1 := by
    intro x y hadj
    rcases hadj.2 with hc | hs1 | hs2
    · rw [← hf_eq x, ← hf_eq y]
      have htri := (connected_cycleGraph (by omega : 1 ≤ n)).dist_triangle
        (u := ⟨0, by omega⟩) (v := x) (w := y)
      rw [(cycleGraph n).dist_eq_one_iff_adj.mpr hc] at htri
      exact htri
    · dsimp only [f]; omega
    · dsimp only [f]; omega
  have hwalk : ∀ {u w : Fin n} (p : (zigzagMop n).Walk u w), f w ≤ f u + p.length := by
    intro u w p
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      have h1 := hlip hab
      simp only [Walk.length_cons]
      omega
  have hconn : (zigzagMop n).Connected :=
    (connected_cycleGraph (by omega)).mono (cycleGraph_le_zigzagMop n)
  obtain ⟨p, hp⟩ := (hconn.preconnected ⟨0, by omega⟩ v).exists_walk_length_eq_dist
  have hf0 : f ⟨0, by omega⟩ = 0 := by simp [f]
  have := hwalk p
  omega

/-- **Proposition 3.9 (sharpness)**: for every `n ≥ 3`, the maximal outerplanar graph
`zigzagMop n` attains the exact remoteness upper bound of Proposition 3.9. -/
theorem remoteness_zigzagMop {n : ℕ} (hn : 3 ≤ n) :
    remoteness (zigzagMop n) =
      if Even n then ((n : ℝ) + 1) / 4 + 1 / (4 * ((n : ℝ) - 1))
      else ((n : ℝ) + 1) / 4 := by
  have hmax : IsMaximalOuterplanar (zigzagMop n) := isMaximalOuterplanar_zigzagMop hn
  have h2 : (zigzagMop n).IsVertexConnected 2 := hmax.isVertexConnected_two (by simpa)
  have hupper := remoteness_le_of_isOuterplanar_isVertexConnected hmax.isOuterplanar h2
  rw [Fintype.card_fin] at hupper
  refine le_antisymm hupper ?_
  have hdw0 : (zigzagMop n).distWeight ⟨0, by omega⟩ =
      (cycleGraph n).distWeight ⟨0, by omega⟩ := by
    rw [SimpleGraph.distWeight_def, SimpleGraph.distWeight_def]
    exact Finset.sum_congr rfl fun v _ ↦ dist_zigzagMop_zero hn v
  have havg0 : avgDist (zigzagMop n) ⟨0, by omega⟩ = remoteness (cycleGraph n) := by
    rw [avgDist_def, remoteness_def, Fintype.card_fin, hdw0]
    congr 1
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i, hi⟩ := exists_distWeight_eq_maxDistWeight (cycleGraph n)
    rw [← hi, distWeight_cycleGraph (by omega) ⟨0, by omega⟩, distWeight_cycleGraph (by omega) i]
  rw [← remoteness_cycleGraph (by omega), ← havg0]
  exact avgDist_le_remoteness (zigzagMop n) (by simpa using (by omega : 2 ≤ n)) ⟨0, by omega⟩

end Proposition3_9

end Papers.arxiv_2508_10077
