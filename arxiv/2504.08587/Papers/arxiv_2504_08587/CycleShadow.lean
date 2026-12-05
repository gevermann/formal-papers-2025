module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared DeLeo, "Graph shadows and
   edge-regular graphs", arXiv:2504.08587, https://arxiv.org/abs/2504.08587. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08587.ShadowER

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers

/-!
# Edge-Regularity of Shadows of Cycle Graphs

Exact edge-regularity characterization for the `(m, x)`-shadow graph
`shadowGraph (cycleGraph n) m x` of a cycle graph `C_n` (`n ≥ 3`, `m ≥ 2`, `1 ≤ x ≤ r(C_n)`),
together with exact distance-sphere and sphere-intersection counting APIs on `cycleGraph n`
(`arXiv:2504.08587`).

## Main declarations

* `Papers.arxiv_2504_08587.isEdgeRegularWith_cycleGraph`,
  `Papers.arxiv_2504_08587.isEdgeRegular_cycleGraph`: edge-regularity of `cycleGraph n` for
  `3 ≤ n` with parameters `(n, 2, if n = 3 then 1 else 0)`.
* `Papers.arxiv_2504_08587.mem_distSphere_cycleGraph_iff`,
  `Papers.arxiv_2504_08587.coe_distSphere_cycleGraph`,
  `Papers.arxiv_2504_08587.card_distSphere_cycleGraph_of_two_mul_lt`,
  `Papers.arxiv_2504_08587.card_distSphere_cycleGraph_of_two_mul_eq`,
  `Papers.arxiv_2504_08587.card_distSphere_cycleGraph`: exact distance-sphere membership and
  cardinality on `cycleGraph n` for `3 ≤ n` and `1 ≤ x ≤ n / 2`.
* `Papers.arxiv_2504_08587.ncard_distSphere_cycleGraph_inter_of_adj`,
  `Papers.arxiv_2504_08587.ncard_distSphere_cycleGraph_inter_one`,
  `Papers.arxiv_2504_08587.ncard_distSphere_one_inter_cycleGraph`,
  `Papers.arxiv_2504_08587.ncard_distSphere_cycleGraph_inter_self`: exact sphere-intersection
  cardinalities on `cycleGraph n`.
* `Papers.arxiv_2504_08587.toNat_radius_cycleGraph`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_cycleGraph_iff`,
  `Papers.arxiv_2504_08587.isEdgeRegular_shadowGraph_cycleGraph_iff_half`,
  `Papers.arxiv_2504_08587.isEdgeRegularWith_shadowGraph_cycleGraph`: exact radius formula and
  edge-regularity characterization and parameter formulas for `shadowGraph (cycleGraph n) m x`.
* Concrete positive and negative witnesses on `cycleGraph 3`, `cycleGraph 4`, `cycleGraph 5`, and
  `cycleGraph 6`.

## Source correspondence

Corresponds to the cycle-shadow corollary in Section 2 (`main.tex`,
lines 111–129):
* Radius formula `r(C_n) = ⌊n / 2⌋` for `n ≥ 1` (and `n ≥ 3`): `toNat_radius_cycleGraph`
  (proved using `SimpleGraph.edist_cycleGraph` from `Bandwidth.DistancePowers`).
* Cycle-shadow edge-regularity corollary (`1 ≤ x ≤ r(C_n)`):
  `isEdgeRegular_shadowGraph_cycleGraph_iff` and
  `isEdgeRegular_shadowGraph_cycleGraph_iff_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

section CycleHelpers

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

private lemma fin_three_ne_zero {n : ℕ} [NeZero n] (hn : 4 ≤ n) : (3 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 3 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_adj_iff_sub_eq {n : ℕ} {u v : Fin (n + 2)} :
    (cycleGraph (n + 2)).Adj u v ↔ u - v = 1 ∨ u - v = -1 := by
  rw [cycleGraph_adj]
  refine or_congr Iff.rfl ?_
  rw [← neg_sub u v, neg_eq_iff_eq_neg, eq_comm]

private lemma val_ofNat_of_lt {n x : ℕ} [NeZero n] (hx : x < n) :
    (Fin.ofNat n x).val = x := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hx]

private lemma ofNat_ne_zero {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x) (hxn : x < n) :
    Fin.ofNat n x ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_ofNat_of_lt hxn, Fin.val_zero] at hv
  omega

private lemma ofNat_add_self_eq_zero_iff {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x) (hx2 : 2 * x ≤ n) :
    Fin.ofNat n x + Fin.ofNat n x = 0 ↔ 2 * x = n := by
  have hxn : x < n := by omega
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, val_ofNat_of_lt hxn, Fin.val_zero, ← two_mul] at hv
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · intro heq
    ext
    rw [Fin.val_add, val_ofNat_of_lt hxn, Fin.val_zero, ← two_mul, heq, Nat.mod_self]

private lemma ofNat_add_self_ne_one {n x : ℕ} [NeZero n] (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : 2 * x ≤ n) :
    Fin.ofNat n x + Fin.ofNat n x ≠ 1 := by
  have hxn : x < n := by omega
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, val_ofNat_of_lt hxn, Fin.val_one' n,
    Nat.mod_eq_of_lt (by omega : 1 < n), ← two_mul] at hv
  rcases eq_or_lt_of_le hx2 with heq | hlt
  · rw [heq, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega

private lemma ofNat_add_self_add_one_eq_zero_iff {n x : ℕ} [NeZero n] (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : 2 * x ≤ n) :
    Fin.ofNat n x + Fin.ofNat n x + 1 = 0 ↔ 2 * x + 1 = n := by
  have hxn : x < n := by omega
  have hval : (Fin.ofNat n x + Fin.ofNat n x + 1).val = (2 * x + 1) % n := by
    rw [Fin.val_add, Fin.val_add, val_ofNat_of_lt hxn, Fin.val_one' n,
      Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_add_mod, ← two_mul]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [hval, Fin.val_zero] at hv
    rcases eq_or_lt_of_le hx2 with heq | hlt
    · rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
    · by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · intro heq
    ext
    rw [hval, Fin.val_zero, heq, Nat.mod_self]

private lemma ofNat_three_mul_eq_zero_iff {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x) (hx2 : 2 * x ≤ n) :
    Fin.ofNat n x + Fin.ofNat n x + Fin.ofNat n x = 0 ↔ 3 * x = n := by
  have hxn : x < n := by omega
  have hval : (Fin.ofNat n x + Fin.ofNat n x + Fin.ofNat n x).val = (3 * x) % n := by
    rw [Fin.val_add, Fin.val_add, val_ofNat_of_lt hxn, Nat.mod_add_mod]
    ring_nf
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [hval, Fin.val_zero] at hv
    rcases lt_trichotomy (3 * x) n with hlt | heq | hgt
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · exact heq
    · have h3lt : 3 * x < 2 * n := by omega
      rw [Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · intro heq
    ext
    rw [hval, Fin.val_zero, heq, Nat.mod_self]

private lemma min_val_neg_val_eq_iff {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x)
    (hx2 : 2 * x ≤ n) (d : Fin n) :
    min d.val (-d).val = x ↔ d = Fin.ofNat n x ∨ d = -Fin.ofNat n x := by
  have hxn : x < n := by omega
  constructor
  · intro hmin
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, neg_zero, min_self] at hmin
      omega
    have hneg : (-d).val = n - d.val := by
      rw [Fin.val_neg]
      split_ifs with h
      · exact absurd h hd0
      · rfl
    rw [hneg] at hmin
    rcases min_eq_iff.mp hmin with ⟨hdx, _⟩ | ⟨hndx, _⟩
    · left
      ext
      rw [hdx, val_ofNat_of_lt hxn]
    · right
      apply neg_injective
      rw [neg_neg]
      ext
      rw [hneg, hndx, val_ofNat_of_lt hxn]
  · rintro (rfl | rfl)
    · have hne : Fin.ofNat n x ≠ 0 := ofNat_ne_zero hx1 hxn
      have hneg : (-Fin.ofNat n x).val = n - x := by
        rw [Fin.val_neg]
        split_ifs with h
        · exact absurd h hne
        · rw [val_ofNat_of_lt hxn]
      rw [hneg, val_ofNat_of_lt hxn]
      exact min_eq_left (by omega)
    · have hne : Fin.ofNat n x ≠ 0 := ofNat_ne_zero hx1 hxn
      have hneg : (-Fin.ofNat n x).val = n - x := by
        rw [Fin.val_neg]
        split_ifs with h
        · exact absurd h hne
        · rw [val_ofNat_of_lt hxn]
      rw [neg_neg, hneg, val_ofNat_of_lt hxn]
      exact min_eq_right (by omega)

end CycleHelpers

/-! ### Edge-regularity and distance spheres on `cycleGraph n` -/

section CycleGraphAPI

/-- For `3 ≤ n`, `cycleGraph n` is edge-regular with parameters `(n, 2, if n = 3 then 1 else 0)`. -/
theorem isEdgeRegularWith_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsEdgeRegularWith n 2 (if n = 3 then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨Fintype.card_fin _, by omega, fun v ↦ cycleGraph_degree_three_le, fun u v huv ↦ ?_⟩
  rcases m with _ | k
  · simp only [zero_add, ↓reduceIte]
    have hne : u ≠ v := (cycleGraph 3).ne_of_adj huv
    have hset : (cycleGraph 3).commonNeighbors u v =
        (⊤ : SimpleGraph (Fin 3)).commonNeighbors u v := by
      ext z; simp [commonNeighbors, cycleGraph_three_eq_top]
    rw [Set.fintypeCard_eq_ncard, hset, ← Set.fintypeCard_eq_ncard,
      card_commonNeighbors_top hne, Fintype.card_fin]
  · rw [show (if k + 1 + 3 = 3 then 1 else 0) = 0 by simp,
      Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨z, huz, hvz⟩ ↦ ?_⟩
    have ha : u - v = 1 ∨ u - v = -1 := cycleGraph_adj_iff_sub_eq.mp huv
    have hb : v - z = 1 ∨ v - z = -1 := cycleGraph_adj_iff_sub_eq.mp hvz
    have hc : u - z = 1 ∨ u - z = -1 := cycleGraph_adj_iff_sub_eq.mp huz
    have hsum : (u - v) + (v - z) = u - z := sub_add_sub_cancel u v z
    have h1 : (1 : Fin (k + 1 + 3)) ≠ 0 := fin_one_ne_zero (by omega)
    have h3 : (3 : Fin (k + 1 + 3)) ≠ 0 := fin_three_ne_zero (by omega)
    have h3eq : (3 : Fin (k + 1 + 3)) = 1 + 1 + 1 := by
      ext
      have h1v : (1 : Fin (k + 1 + 3)).val = 1 := by
        rw [Fin.val_one' (k + 1 + 3), Nat.mod_eq_of_lt (by omega)]
      have h3v : (3 : Fin (k + 1 + 3)).val = 3 := by
        change 3 % (k + 1 + 3) = 3
        exact Nat.mod_eq_of_lt (by omega)
      rw [h3v, Fin.val_add, Fin.val_add, h1v,
        Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 1 + 3),
        Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < k + 1 + 3)]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hsum <;>
      rcases hc with hc | hc <;> rw [hc] at hsum
    · exact h1 (add_left_cancel (hsum.trans (add_zero (1 : Fin _)).symm))
    · exact h3 (by rw [h3eq, hsum, neg_add_cancel])
    · exact h1 (by rw [add_neg_cancel] at hsum; exact hsum.symm)
    · exact h1 (by rw [add_neg_cancel, zero_eq_neg] at hsum; exact hsum)
    · exact h1 (by rw [neg_add_cancel] at hsum; exact hsum.symm)
    · exact h1 (by rw [neg_add_cancel, zero_eq_neg] at hsum; exact hsum)
    · exact h3 (by calc
        (3 : Fin _) = 1 - (-1 + -1) := by rw [h3eq]; abel
        _ = 1 - 1 := by rw [hsum]
        _ = 0 := sub_self _)
    · exact h1 (neg_eq_zero.mp (add_left_cancel (hsum.trans (add_zero (-1 : Fin _)).symm)))

/-- Exact membership characterization of the `x`-distance sphere in `cycleGraph n` for
`1 ≤ x ≤ n / 2`. -/
theorem mem_distSphere_cycleGraph_iff {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) {v w : Fin n} :
    w ∈ (cycleGraph n).distSphereFinset v x ↔ w = v + Fin.ofNat n x ∨ w = v - Fin.ofNat n x := by
  rw [SimpleGraph.mem_distSphereFinset, edist_cycleGraph, Nat.cast_inj, min_comm]
  have hneg : v - w = -(w - v) := (neg_sub w v).symm
  rw [hneg, min_val_neg_val_eq_iff hx1 (by omega)]
  constructor
  · rintro (h | h)
    · left; exact eq_add_of_sub_eq' h
    · right; rw [eq_add_of_sub_eq h, add_comm, ← sub_eq_add_neg]
  · rintro (rfl | rfl)
    · left; exact add_sub_cancel_left v _
    · right; rw [sub_sub_cancel_left]

private lemma min_sub_val_le_half {n : ℕ} (i j : Fin n) :
    min (i - j).val (j - i).val ≤ n / 2 := by
  have : NeZero n := i.neZero
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_lt.mpr hlt
      have h2 := Fin.coe_sub_iff_le.mpr hlt.le
      omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt
      omega

private lemma eccent_cycleGraph_eq {n : ℕ} (i : Fin n) :
    (cycleGraph n).eccent i = ↑(n / 2) := by
  have : NeZero n := i.neZero
  refine le_antisymm (eccent_le_iff _ _ |>.mpr fun j ↦ by
    rw [edist_cycleGraph, Nat.cast_le]
    exact min_sub_val_le_half i j) ?_
  let j : Fin n := i + Fin.ofNat n (n / 2)
  have h1 : (j - i).val = n / 2 := by
    rw [show j - i = Fin.ofNat n (n / 2) by dsimp [j]; abel, Fin.val_ofNat,
      Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
  have h2 : (i - j).val = (-Fin.ofNat n (n / 2)).val := by
    congr 1
    dsimp [j]
    abel
  have hmin : min (i - j).val (j - i).val = n / 2 := by
    rw [h1, h2, Fin.val_neg, Fin.val_ofNat,
      Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
    split_ifs with h0
    · have hv := congrArg Fin.val h0
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := NeZero.pos n; omega), Fin.val_zero] at hv
      rw [hv, min_self]
    · have := NeZero.pos n; omega
  calc (↑(n / 2) : ℕ∞) = (cycleGraph n).edist i j := by rw [edist_cycleGraph, hmin]
    _ ≤ (cycleGraph n).eccent i := (cycleGraph n).edist_le_eccent

/-- For `1 ≤ n`, the `ℕ`-valued radius of `cycleGraph n` equals `n / 2`. -/
theorem toNat_radius_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph n).radius.toNat = n / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrad : (cycleGraph n).radius = ↑(n / 2) := by
    simp [SimpleGraph.radius, eccent_cycleGraph_eq]
  rw [hrad, ENat.toNat_natCast]

/-- Exact set characterization of the `x`-distance sphere in `cycleGraph n` for
`1 ≤ x ≤ n / 2`. -/
theorem coe_distSphere_cycleGraph {n x : ℕ} [NeZero n] (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) (v : Fin n) :
    ((cycleGraph n).distSphereFinset v x : Set (Fin n)) =
      {v + Fin.ofNat n x, v - Fin.ofNat n x} := by
  ext w
  simp only [Finset.mem_coe, mem_distSphere_cycleGraph_iff hx1 hx2, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is edge-regular. -/
theorem isEdgeRegular_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsEdgeRegular :=
  (isEdgeRegularWith_cycleGraph hn).isEdgeRegular

/-- When `2 * x < n`, the two antipodal-offset vertices `v + Fin.ofNat n x` and
`v - Fin.ofNat n x` are distinct, so the `x`-distance sphere in `cycleGraph n` has size `2`. -/
theorem card_distSphere_cycleGraph_of_two_mul_lt {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hlt : 2 * x < n) (v : Fin n) :
    ((cycleGraph n).distSphereFinset v x).card = 2 := by
  have : NeZero n := ⟨by omega⟩
  have hx2 : x ≤ n / 2 := by omega
  have hne : v + Fin.ofNat n x ≠ v - Fin.ofNat n x := by
    intro h
    have h0 : Fin.ofNat n x + Fin.ofNat n x = 0 := by
      have h' : v + (Fin.ofNat n x + Fin.ofNat n x) = v + 0 := by calc
        v + (Fin.ofNat n x + Fin.ofNat n x) = (v + Fin.ofNat n x) + Fin.ofNat n x := by
          rw [add_assoc]
        _ = (v - Fin.ofNat n x) + Fin.ofNat n x := by rw [h]
        _ = v + 0 := by rw [sub_add_cancel, add_zero]
      exact add_left_cancel h'
    exact absurd ((ofNat_add_self_eq_zero_iff hx1 hlt.le).mp h0) (by omega)
  have hset : ((cycleGraph n).distSphereFinset v x : Set (Fin n)) =
      {v + Fin.ofNat n x, v - Fin.ofNat n x} := coe_distSphere_cycleGraph hx1 hx2 v
  rw [← Set.ncard_coe_finset, hset, Set.ncard_pair hne]

/-- When `2 * x = n`, the two offset vertices `v + Fin.ofNat n x` and `v - Fin.ofNat n x`
coincide, so the `x`-distance sphere in `cycleGraph n` has size `1`. -/
theorem card_distSphere_cycleGraph_of_two_mul_eq {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (heq : 2 * x = n) (v : Fin n) :
    ((cycleGraph n).distSphereFinset v x).card = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hx2 : x ≤ n / 2 := by omega
  have heqv : v + Fin.ofNat n x = v - Fin.ofNat n x := by
    have h0 : Fin.ofNat n x + Fin.ofNat n x = 0 :=
      (ofNat_add_self_eq_zero_iff hx1 heq.le).mpr heq
    calc v + Fin.ofNat n x = (v - Fin.ofNat n x) + (Fin.ofNat n x + Fin.ofNat n x) := by abel
      _ = v - Fin.ofNat n x := by rw [h0, add_zero]
  have hset : ((cycleGraph n).distSphereFinset v x : Set (Fin n)) = {v + Fin.ofNat n x} := by
    rw [coe_distSphere_cycleGraph hx1 hx2 v, ← heqv, Set.pair_eq_singleton]
  rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]

/-- Unified cardinality formula for the `x`-distance sphere in `cycleGraph n` (`3 ≤ n`,
`1 ≤ x ≤ n / 2`). -/
theorem card_distSphere_cycleGraph {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x) (hx2 : x ≤ n / 2)
    (v : Fin n) :
    ((cycleGraph n).distSphereFinset v x).card = if 2 * x = n then 1 else 2 := by
  split_ifs with heq
  · exact card_distSphere_cycleGraph_of_two_mul_eq hn hx1 heq v
  · exact card_distSphere_cycleGraph_of_two_mul_lt hn hx1 (by omega) v

private lemma ncard_distSphere_cycleGraph_inter_add_one {n x : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hx1 : 1 ≤ x) (hx2 : x ≤ n / 2) (u : Fin n) :
    (((cycleGraph n).distSphereFinset u x : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset (u + 1) x).ncard =
      if 2 * x + 1 = n then 1 else 0 := by
  rw [coe_distSphere_cycleGraph hx1 hx2 u, coe_distSphere_cycleGraph hx1 hx2 (u + 1)]
  set s : Fin n := Fin.ofNat n x
  have h1 : (1 : Fin n) ≠ 0 := fin_one_ne_zero (by omega)
  have hne1 : u + s ≠ u + 1 + s := fun h ↦ h1 (by
    calc (1 : Fin n) = (u + 1 + s) - (u + s) := by abel
      _ = 0 := by rw [← h, sub_self])
  have hne2 : u - s ≠ u + 1 - s := fun h ↦ h1 (by
    calc (1 : Fin n) = (u + 1 - s) - (u - s) := by abel
      _ = 0 := by rw [← h, sub_self])
  have hne3 : u + s ≠ u + 1 - s := fun h ↦ ofNat_add_self_ne_one hn hx1 (by omega) (by
    calc s + s = (u + s) - (u + 1 - s) + 1 := by abel
      _ = 1 := by rw [h, sub_self, zero_add])
  have heq4 : u - s = u + 1 + s ↔ 2 * x + 1 = n := by
    rw [← ofNat_add_self_add_one_eq_zero_iff hn hx1 (by omega)]
    have key : (u + 1 + s) - (u - s) = s + s + 1 := by abel
    rw [← key, sub_eq_zero, eq_comm]
  split_ifs with hodd
  · have h4 : u - s = u + 1 + s := heq4.mpr hodd
    have hinter : ({u + s, u - s} : Set (Fin n)) ∩ {u + 1 + s, u + 1 - s} = {u - s} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · exact (hne1 h).elim
        · exact (hne3 h).elim
        · rfl
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, Or.inl h4⟩
    rw [hinter, Set.ncard_singleton]
  · have hne4 : u - s ≠ u + 1 + s := mt heq4.mp hodd
    have hinter : ({u + s, u - s} : Set (Fin n)) ∩ {u + 1 + s, u + 1 - s} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, h | h⟩
      · exact hne1 h
      · exact hne3 h
      · exact hne4 h
      · exact hne2 h
    rw [hinter, Set.ncard_empty]

/-- For adjacent vertices `u, v` in `cycleGraph n` (`3 ≤ n`, `1 ≤ x ≤ n / 2`), their
`x`-distance spheres intersect in `1` vertex when `n` is odd and `x = n / 2`, and `0` vertices
otherwise. -/
theorem ncard_distSphere_cycleGraph_inter_of_adj {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) {u v : Fin n} (huv : (cycleGraph n).Adj u v) :
    (((cycleGraph n).distSphereFinset u x : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset v x).ncard =
      if n % 2 = 1 ∧ x = n / 2 then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have heqv : (n % 2 = 1 ∧ x = n / 2) ↔ 2 * x + 1 = n := by omega
  simp only [heqv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmem : v ∈ (cycleGraph (m + 2)).neighborSet u := huv
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · rw [Set.inter_comm]
    simpa [sub_add_cancel] using ncard_distSphere_cycleGraph_inter_add_one hn hx1 hx2 (u - 1)
  · exact ncard_distSphere_cycleGraph_inter_add_one hn hx1 hx2 u

private lemma ncard_distSphere_cycleGraph_inter_one_aux {n x : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hx1 : 1 ≤ x) (hx2 : x ≤ n / 2) {v w : Fin n} (hw : w ∈ (cycleGraph n).distSphereFinset v x) :
    (((cycleGraph n).distSphereFinset v x : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset w 1).ncard =
      if 2 * x + 1 = n then 1 else 0 := by
  have h1x : 1 ≤ n / 2 := by omega
  rw [coe_distSphere_cycleGraph hx1 hx2 v, coe_distSphere_cycleGraph le_rfl h1x w]
  set s : Fin n := Fin.ofNat n x
  have h1 : (Fin.ofNat n 1 : Fin n) = 1 := by
    ext; rw [val_ofNat_of_lt (by omega), Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have h1ne0 : (1 : Fin n) ≠ 0 := fin_one_ne_zero (by omega)
  have hw' := (mem_distSphere_cycleGraph_iff hx1 hx2).mp hw
  change (({v + s, v - s} : Set (Fin n)) ∩ {w + 1, w - 1}).ncard = _
  rcases hw' with rfl | rfl
  · have hne1 : v + s ≠ v + s + 1 := fun h ↦ h1ne0 (by
      calc (1 : Fin n) = (v + s + 1) - (v + s) := by abel
        _ = 0 := by rw [← h, sub_self])
    have hne2 : v + s ≠ v + s - 1 := fun h ↦ h1ne0 (by
      calc (1 : Fin n) = (v + s) - (v + s - 1) := by abel
        _ = (v + s - 1) - (v + s - 1) := congrArg (· - _) h
        _ = 0 := sub_self _)
    have hne3 : v - s ≠ v + s - 1 := fun h ↦ ofNat_add_self_ne_one hn hx1 (by omega) (by
      calc s + s = (v + s - 1) - (v - s) + 1 := by abel
        _ = 1 := by rw [← h, sub_self, zero_add])
    have heq4 : v - s = v + s + 1 ↔ 2 * x + 1 = n := by
      rw [← ofNat_add_self_add_one_eq_zero_iff hn hx1 (by omega)]
      have key : (v + s + 1) - (v - s) = s + s + 1 := by abel
      rw [← key, sub_eq_zero, eq_comm]
    split_ifs with hodd
    · have h4 : v - s = v + s + 1 := heq4.mpr hodd
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v + s + 1, v + s - 1} = {v - s} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact (hne1 h).elim
          · exact (hne2 h).elim
          · rfl
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Or.inl h4⟩
      rw [hinter, Set.ncard_singleton]
    · have hne4 : v - s ≠ v + s + 1 := mt heq4.mp hodd
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v + s + 1, v + s - 1} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h | h⟩
        · exact hne1 h
        · exact hne2 h
        · exact hne4 h
        · exact hne3 h
      rw [hinter, Set.ncard_empty]
  · have hne1 : v - s ≠ v - s + 1 := fun h ↦ h1ne0 (by
      calc (1 : Fin n) = (v - s + 1) - (v - s) := by abel
        _ = 0 := by rw [← h, sub_self])
    have hne2 : v - s ≠ v - s - 1 := fun h ↦ h1ne0 (by
      calc (1 : Fin n) = (v - s) - (v - s - 1) := by abel
        _ = (v - s - 1) - (v - s - 1) := congrArg (· - _) h
        _ = 0 := sub_self _)
    have hne3 : v + s ≠ v - s + 1 := fun h ↦ ofNat_add_self_ne_one hn hx1 (by omega) (by
      calc s + s = (v + s) - (v - s + 1) + 1 := by abel
        _ = 1 := by rw [h, sub_self, zero_add])
    have heq4 : v + s = v - s - 1 ↔ 2 * x + 1 = n := by
      rw [← ofNat_add_self_add_one_eq_zero_iff hn hx1 (by omega)]
      have key : (v + s) - (v - s - 1) = s + s + 1 := by abel
      rw [← key, sub_eq_zero]
    split_ifs with hodd
    · have h4 : v + s = v - s - 1 := heq4.mpr hodd
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v - s + 1, v - s - 1} = {v + s} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · rfl
          · rfl
          · exact (hne1 h).elim
          · exact (hne2 h).elim
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inr h4⟩
      rw [hinter, Set.ncard_singleton]
    · have hne4 : v + s ≠ v - s - 1 := mt heq4.mp hodd
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v - s + 1, v - s - 1} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h | h⟩
        · exact hne3 h
        · exact hne4 h
        · exact hne1 h
        · exact hne2 h
      rw [hinter, Set.ncard_empty]

/-- For `w ∈ (cycleGraph n).distSphereFinset v x` (`3 ≤ n`, `1 ≤ x ≤ n / 2`), the intersection
`N^x(v) ∩ N(w)` has size `1` when `n` is odd and `x = n / 2`, and `0` otherwise. -/
theorem ncard_distSphere_cycleGraph_inter_one {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) {v w : Fin n} (hw : w ∈ (cycleGraph n).distSphereFinset v x) :
    (((cycleGraph n).distSphereFinset v x : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset w 1).ncard =
      if n % 2 = 1 ∧ x = n / 2 then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have heqv : (n % 2 = 1 ∧ x = n / 2) ↔ 2 * x + 1 = n := by omega
  simp only [heqv]
  exact ncard_distSphere_cycleGraph_inter_one_aux hn hx1 hx2 hw

/-- Symmetric counterpart of `ncard_distSphere_cycleGraph_inter_one` for `N(v) ∩ N^x(w)`. -/
theorem ncard_distSphere_one_inter_cycleGraph {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) {v w : Fin n} (hw : w ∈ (cycleGraph n).distSphereFinset v x) :
    (((cycleGraph n).distSphereFinset v 1 : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset w x).ncard =
      if n % 2 = 1 ∧ x = n / 2 then 1 else 0 := by
  rw [Set.inter_comm]
  exact ncard_distSphere_cycleGraph_inter_one hn hx1 hx2
    (SimpleGraph.mem_distSphereFinset_comm.mp hw)

/-- For `w ∈ (cycleGraph n).distSphereFinset v x` (`3 ≤ n`, `1 ≤ x ≤ n / 2`), the intersection
`N^x(v) ∩ N^x(w)` has size `1` when `3 * x = n`, and `0` otherwise. -/
theorem ncard_distSphere_cycleGraph_inter_self {n x : ℕ} (hn : 3 ≤ n) (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) {v w : Fin n} (hw : w ∈ (cycleGraph n).distSphereFinset v x) :
    (((cycleGraph n).distSphereFinset v x : Set (Fin n)) ∩
        (cycleGraph n).distSphereFinset w x).ncard =
      if 3 * x = n then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [coe_distSphere_cycleGraph hx1 hx2 v, coe_distSphere_cycleGraph hx1 hx2 w]
  set s : Fin n := Fin.ofNat n x
  have hs0 : s ≠ 0 := ofNat_ne_zero hx1 (by omega)
  have hw' := (mem_distSphere_cycleGraph_iff hx1 hx2).mp hw
  change (({v + s, v - s} : Set (Fin n)) ∩ {w + s, w - s}).ncard = _
  rcases hw' with rfl | rfl
  · have hne1 : v + s ≠ v + s + s := fun h ↦ hs0 (by
      calc s = (v + s + s) - (v + s) := by abel
        _ = 0 := by rw [← h, sub_self])
    have hne2 : v + s ≠ v + s - s := fun h ↦ hs0 (by
      calc s = (v + s) - (v + s - s) := by abel
        _ = (v + s - s) - (v + s - s) := congrArg (· - _) h
        _ = 0 := sub_self _)
    have hne3 : v - s ≠ v + s - s := fun h ↦ hs0 (by
      calc s = (v + s - s) - (v - s) := by abel
        _ = 0 := by rw [← h, sub_self])
    have heq4 : v - s = v + s + s ↔ 3 * x = n := by
      rw [← ofNat_three_mul_eq_zero_iff hx1 (by omega)]
      have key : (v + s + s) - (v - s) = s + s + s := by abel
      rw [← key, sub_eq_zero, eq_comm]
    split_ifs with h3
    · have h4 : v - s = v + s + s := heq4.mpr h3
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v + s + s, v + s - s} = {v - s} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact (hne1 h).elim
          · exact (hne2 h).elim
          · rfl
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Or.inl h4⟩
      rw [hinter, Set.ncard_singleton]
    · have hne4 : v - s ≠ v + s + s := mt heq4.mp h3
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v + s + s, v + s - s} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h | h⟩
        · exact hne1 h
        · exact hne2 h
        · exact hne4 h
        · exact hne3 h
      rw [hinter, Set.ncard_empty]
  · have hne1 : v - s ≠ v - s + s := fun h ↦ hs0 (by
      calc s = (v - s + s) - (v - s) := by abel
        _ = 0 := by rw [← h, sub_self])
    have hne2 : v - s ≠ v - s - s := fun h ↦ hs0 (by
      calc s = (v - s) - (v - s - s) := by abel
        _ = (v - s - s) - (v - s - s) := congrArg (· - _) h
        _ = 0 := sub_self _)
    have hne3 : v + s ≠ v - s + s := fun h ↦ hs0 (by
      calc s = (v + s) - (v - s + s) := by abel
        _ = 0 := by rw [h, sub_self])
    have heq4 : v + s = v - s - s ↔ 3 * x = n := by
      rw [← ofNat_three_mul_eq_zero_iff hx1 (by omega)]
      have key : (v + s) - (v - s - s) = s + s + s := by abel
      rw [← key, sub_eq_zero]
    split_ifs with h3
    · have h4 : v + s = v - s - s := heq4.mpr h3
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v - s + s, v - s - s} = {v + s} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · rfl
          · rfl
          · exact (hne1 h).elim
          · exact (hne2 h).elim
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inr h4⟩
      rw [hinter, Set.ncard_singleton]
    · have hne4 : v + s ≠ v - s - s := mt heq4.mp h3
      have hinter : ({v + s, v - s} : Set (Fin n)) ∩ {v - s + s, v - s - s} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h | h⟩
        · exact hne3 h
        · exact hne4 h
        · exact hne1 h
        · exact hne2 h
      rw [hinter, Set.ncard_empty]

end CycleGraphAPI

/-! ### Edge-regularity characterization of `(m, x)`-shadows of cycle graphs -/

section CycleShadowMain

private lemma cycleShadow_arith_iff {n m x : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) (hx1 : 1 ≤ x)
    (hx2 : x ≤ n / 2) :
    ((if n % 2 = 1 ∧ x = n / 2 then 1 else 0) +
        (if n % 2 = 1 ∧ x = n / 2 then 1 else 0) +
        (m - 2) * (if 3 * x = n then 1 else 0) =
      (if n = 3 then 1 else 0) +
        (m - 1) * (if n % 2 = 1 ∧ x = n / 2 then 1 else 0)) ↔
    ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 3 * k ∧ x = k ∧ m ≠ 2) ∧
    ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 2 * k + 1 ∧ x = k ∧ m ≠ 3) := by
  by_cases hn3 : n = 3
  · subst hn3
    have hx : x = 1 := by omega
    subst hx
    simp only [Nat.reduceMod, Nat.reduceDiv, and_self, ↓reduceIte, mul_one]
    constructor
    · intro _
      refine ⟨?_, ?_⟩ <;> rintro ⟨k, hk, hnk, _⟩ <;> omega
    · intro _; omega
  · have hn4 : 4 ≤ n := by omega
    have hif_n : (if n = 3 then 1 else 0) = 0 := by split_ifs; rfl
    by_cases h3 : 3 * x = n
    · have hodd : ¬ (n % 2 = 1 ∧ x = n / 2) := by omega
      have hkx : 2 ≤ x := by omega
      have hif_odd : (if n % 2 = 1 ∧ x = n / 2 then 1 else 0) = 0 := by split_ifs; rfl
      have hif_3 : (if 3 * x = n then 1 else 0) = 1 := by split_ifs; rfl
      rw [hif_odd, hif_3, hif_n]
      constructor
      · intro hm2
        refine ⟨?_, ?_⟩
        · rintro ⟨k, _, _, rfl, hmne⟩; exact hmne (by omega)
        · rintro ⟨k, _, hnk, rfl, _⟩; omega
      · rintro ⟨hno, _⟩
        have hm2 : m = 2 := by
          by_contra hmne
          exact hno ⟨x, hkx, h3.symm, rfl, hmne⟩
        rw [hm2]
    · by_cases hodd : n % 2 = 1 ∧ x = n / 2
      · have hkx : 2 ≤ x := by omega
        have hif_odd : (if n % 2 = 1 ∧ x = n / 2 then 1 else 0) = 1 := by split_ifs; rfl
        have hif_3 : (if 3 * x = n then 1 else 0) = 0 := by split_ifs; rfl
        rw [hif_odd, hif_3, hif_n]
        constructor
        · intro hm3
          refine ⟨?_, ?_⟩
          · rintro ⟨k, _, hnk, rfl, _⟩; omega
          · rintro ⟨k, _, _, rfl, hmne⟩; exact hmne (by omega)
        · rintro ⟨_, hno⟩
          have hm3 : m = 3 := by
            by_contra hmne
            exact hno ⟨x, hkx, by omega, rfl, hmne⟩
          rw [hm3]
      · have hif_odd : (if n % 2 = 1 ∧ x = n / 2 then 1 else 0) = 0 := by split_ifs; rfl
        have hif_3 : (if 3 * x = n then 1 else 0) = 0 := by split_ifs; rfl
        rw [hif_odd, hif_3, hif_n]
        constructor
        · intro _
          refine ⟨?_, ?_⟩
          · rintro ⟨k, _, hnk, rfl, _⟩; exact h3 hnk.symm
          · rintro ⟨k, _, hnk, rfl, _⟩; exact hodd ⟨by omega, by omega⟩
        · intro _; rfl

/-- Exact edge-regularity characterization for `(m, x)`-shadows of `cycleGraph n` with
`1 ≤ x ≤ n / 2`. -/
theorem isEdgeRegular_shadowGraph_cycleGraph_iff_half {n m x : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ n / 2) :
    (shadowGraph (cycleGraph n) m x).IsEdgeRegular ↔
      ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 3 * k ∧ x = k ∧ m ≠ 2) ∧
      ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 2 * k + 1 ∧ x = k ∧ m ≠ 3) := by
  have : NeZero n := ⟨by omega⟩
  have hC := isEdgeRegularWith_cycleGraph hn
  rw [isEdgeRegular_shadowGraph_iff_of_pos hC (by omega) (by omega),
    ← cycleShadow_arith_iff hn hm hx1 hx2]
  let v₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin n := ⟨1, by omega⟩
  have hadj01 : (cycleGraph n).Adj v₀ u₀ := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    rw [cycleGraph_adj]
    right
    ext
    simp [v₀, u₀]
  have hw0 : v₀ + Fin.ofNat n x ∈ (cycleGraph n).distSphereFinset v₀ x :=
    (mem_distSphere_cycleGraph_iff hx1 hx2).mpr (Or.inl rfl)
  refine ⟨fun ⟨d_x, l_x, h1, h2, h3⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hlx : l_x = if n % 2 = 1 ∧ x = n / 2 then 1 else 0 := by
      have hh := h2 v₀ u₀ hadj01
      rw [ncard_distSphere_cycleGraph_inter_of_adj hn hx1 hx2 hadj01] at hh
      exact hh.symm
    have hh := h3 v₀ (v₀ + Fin.ofNat n x) hw0
    rw [ncard_distSphere_cycleGraph_inter_one hn hx1 hx2 hw0,
      ncard_distSphere_one_inter_cycleGraph hn hx1 hx2 hw0,
      ncard_distSphere_cycleGraph_inter_self hn hx1 hx2 hw0, hlx] at hh
    exact hh
  · refine ⟨if 2 * x = n then 1 else 2, if n % 2 = 1 ∧ x = n / 2 then 1 else 0,
      fun v ↦ card_distSphere_cycleGraph hn hx1 hx2 v,
      fun u v huv ↦ ncard_distSphere_cycleGraph_inter_of_adj hn hx1 hx2 huv,
      fun v w hw ↦ ?_⟩
    rw [ncard_distSphere_cycleGraph_inter_one hn hx1 hx2 hw,
      ncard_distSphere_one_inter_cycleGraph hn hx1 hx2 hw,
      ncard_distSphere_cycleGraph_inter_self hn hx1 hx2 hw]
    exact heq

/-- Edge-regularity characterization for `(m, x)`-shadows of `cycleGraph n` with
`1 ≤ x ≤ (cycleGraph n).radius.toNat` (Theorem in Section 2 of `arXiv:2504.08587`):
`shadowGraph (cycleGraph n) m x` is edge-regular for all `n ≥ 3`, `m ≥ 2`, and
`1 ≤ x ≤ (cycleGraph n).radius.toNat` except when `(n, x) = (3k, k)` with `m ≠ 2` or
`(n, x) = (2k + 1, k)` with `m ≠ 3` for some `k ≥ 2`. -/
theorem isEdgeRegular_shadowGraph_cycleGraph_iff {n m x : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hx1 : 1 ≤ x) (hxr : x ≤ (cycleGraph n).radius.toNat) :
    (shadowGraph (cycleGraph n) m x).IsEdgeRegular ↔
      ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 3 * k ∧ x = k ∧ m ≠ 2) ∧
      ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 2 * k + 1 ∧ x = k ∧ m ≠ 3) := by
  rw [toNat_radius_cycleGraph (by omega)] at hxr
  exact isEdgeRegular_shadowGraph_cycleGraph_iff_half hn hm hx1 hxr

/-- Explicit `IsEdgeRegularWith` parameters for edge-regular `(m, x)`-shadows of `cycleGraph n`. -/
theorem isEdgeRegularWith_shadowGraph_cycleGraph {n m x : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hx1 : 1 ≤ x) (hxr : x ≤ (cycleGraph n).radius.toNat)
    (hnot1 : ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 3 * k ∧ x = k ∧ m ≠ 2))
    (hnot2 : ¬ (∃ k : ℕ, 2 ≤ k ∧ n = 2 * k + 1 ∧ x = k ∧ m ≠ 3)) :
    (shadowGraph (cycleGraph n) m x).IsEdgeRegularWith
      (m * n)
      (2 + (m - 1) * (if 2 * x = n then 1 else 2))
      ((if n = 3 then 1 else 0) + (m - 1) * (if n % 2 = 1 ∧ x = n / 2 then 1 else 0)) := by
  rw [toNat_radius_cycleGraph (by omega)] at hxr
  have hC := isEdgeRegularWith_cycleGraph hn
  refine isEdgeRegularWith_shadowGraph_of_conditions hC (by omega)
    (fun v ↦ card_distSphere_cycleGraph hn hx1 hxr v)
    (fun u v huv ↦ ncard_distSphere_cycleGraph_inter_of_adj hn hx1 hxr huv)
    (fun v w hw ↦ ?_)
  rw [ncard_distSphere_cycleGraph_inter_one hn hx1 hxr hw,
    ncard_distSphere_one_inter_cycleGraph hn hx1 hxr hw,
    ncard_distSphere_cycleGraph_inter_self hn hx1 hxr hw]
  exact (cycleShadow_arith_iff hn hm hx1 hxr).mpr ⟨hnot1, hnot2⟩

end CycleShadowMain

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- `D_2^2(C_6)` is edge-regular (satisfying exception-1 boundary `m = 2`). -/
theorem isEdgeRegular_shadowGraph_cycleGraph_six_two_two :
    (shadowGraph (cycleGraph 6) 2 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  constructor <;> rintro ⟨k, hk, hnk, hxk, hmne⟩ <;> omega

/-- `D_3^2(C_6)` is not edge-regular (`n = 3 * 2`, `x = 2`, `m = 3 ≠ 2`). -/
theorem not_isEdgeRegular_shadowGraph_cycleGraph_six_three_two :
    ¬ (shadowGraph (cycleGraph 6) 3 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  intro ⟨hno, _⟩
  exact hno ⟨2, by decide, rfl, rfl, by decide⟩

/-- `D_3^2(C_5)` is edge-regular (satisfying exception-2 boundary `m = 3`). -/
theorem isEdgeRegular_shadowGraph_cycleGraph_five_three_two :
    (shadowGraph (cycleGraph 5) 3 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  constructor <;> rintro ⟨k, hk, hnk, hxk, hmne⟩ <;> omega

/-- `D_2^2(C_5)` is not edge-regular (`n = 2 * 2 + 1`, `x = 2`, `m = 2 ≠ 3`). -/
theorem not_isEdgeRegular_shadowGraph_cycleGraph_five_two_two_of_cycle :
    ¬ (shadowGraph (cycleGraph 5) 2 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  intro ⟨_, hno⟩
  exact hno ⟨2, by decide, rfl, rfl, by decide⟩

/-- `D_4^1(C_3)` is edge-regular (`k = 1` does not trigger the `2 ≤ k` exceptions). -/
theorem isEdgeRegular_shadowGraph_cycleGraph_three_four_one :
    (shadowGraph (cycleGraph 3) 4 1).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  constructor <;> rintro ⟨k, hk, hnk, hxk, hmne⟩ <;> omega

/-- `D_3^2(C_4)` is edge-regular (even-cycle antipodal shadow with `x = n / 2`). -/
theorem isEdgeRegular_shadowGraph_cycleGraph_four_three_two :
    (shadowGraph (cycleGraph 4) 3 2).IsEdgeRegular := by
  rw [isEdgeRegular_shadowGraph_cycleGraph_iff_half (by decide) (by decide) (by decide) (by decide)]
  constructor <;> rintro ⟨k, hk, hnk, hxk, hmne⟩ <;> omega

end Witnesses

end Papers.arxiv_2504_08587
