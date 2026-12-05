module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Papers.arxiv_2508_02939.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Modulo-3 Analysis of Cycle Squares and the $C_8^2$ High-Odd-Hole Witness

This module establishes the modulo-`3` structural dichotomy for cycle squares
`(cycleGraph n).graphPower 2` (`n ≥ 5`) used in Rachel Galindo, Jessica McDonald, and Songling
Shan, *Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree*
(`arXiv:2508.02939v2`, `2025-08-13`), together with the concrete witness `cycleEightSquare`
realizing $C_8^2$ on `Fin 8`:

1. When `3 ∣ n`, `(cycleGraph n).graphPower 2` is `3`-colorable.
2. When `n ≥ 7` and `n % 3 = 2`, `(cycleGraph n).graphPower 2` is not `4`-vertex-critical.
3. For `n = 7`, `(cycleGraph 7).graphPower 2` is canonically isomorphic to `(cycleGraph 7)ᶜ`.
4. For `n = 3 * k + 1` with `k ≥ 3`, `(cycleGraph n).graphPower 2` contains an induced odd cycle of
   length `2 * k - 1 ≥ 5`.
5. For `n = 8`, both `(cycleGraph 8).graphPower 2` and the computable model `cycleEightSquare` are
   connected, `4`-regular with `χ = Δ = 4`, not isomorphic to `(cycleGraph 7)ᶜ`, `K₄`-free, and
   contain a high odd hole.

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2508_02939

/-! ### 1. Private Distance-Two and Cycle-Square Adjacency Helpers -/

section Helpers

private lemma graphPower_two_adj_iff {V : Type*} {H : SimpleGraph V} {u v : V} :
    (H.graphPower 2).Adj u v ↔ H.Adj u v ∨ (u ≠ v ∧ (H.commonNeighbors u v).Nonempty) := by
  rw [graphPower_adj]
  constructor
  · rintro ⟨hne, hle⟩
    by_cases hadj : H.Adj u v
    · exact Or.inl hadj
    · refine Or.inr ⟨hne, Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_⟩
      exact (two_lt_edist_iff.mpr ⟨hne, hadj, hemp⟩).not_ge hle
  · rintro (hadj | ⟨hne, hcn⟩)
    · exact ⟨hadj.ne, (edist_eq_one_iff_adj.mpr hadj).trans_le (by decide)⟩
    · by_cases hadj : H.Adj u v
      · exact ⟨hne, (edist_eq_one_iff_adj.mpr hadj).trans_le (by decide)⟩
      · exact ⟨hne, (edist_eq_two_iff.mpr ⟨hne, hadj, hcn⟩).le⟩

private lemma cycleGraph_adj_iff_eq_add_or_sub {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · exact Or.inl h
    · exact Or.inr (eq_sub_of_add_eq h.symm)
  · rintro (h | h)
    · rw [h]
      exact TauCeti.cycleGraph_adj_add_one hn u
    · rw [h]
      have hadj := (TauCeti.cycleGraph_adj_add_one hn (u - 1)).symm
      rwa [sub_add_cancel] at hadj

private lemma cycleGraph_adj_of_lt {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (hlt : u.val < v.val) :
    (cycleGraph n).Adj u v ↔ v.val = u.val + 1 ∨ u.val + n = v.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hu := u.isLt
  have hv := v.isLt
  have heq_add1 : v = u + 1 ↔ v.val = u.val + 1 := by
    rw [Fin.ext_iff, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
  have heq_sub1 : v = u - 1 ↔ u.val + n = v.val + 1 := by
    rw [eq_sub_iff_add_eq, eq_comm, Fin.ext_iff, Fin.val_add, h1]
    by_cases hlt1 : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt1]; omega
    · have hv1 : v.val + 1 = n := by omega
      rw [hv1, Nat.mod_self]; omega
  rw [cycleGraph_adj_iff_eq_add_or_sub hn, heq_add1, heq_sub1]

private lemma cycleGraph_graphPower_two_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    ((cycleGraph n).graphPower 2).Adj u v ↔
      v = u + 1 ∨ v = u - 1 ∨ v = u + 2 ∨ v = u - 2 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 : Fin n) + 1 = 2 := by
    ext
    rw [Fin.val_add, h1, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have htwo_ne : (2 : Fin n) ≠ 0 := by
    intro h2
    have hv : (2 : Fin n).val = 0 := congrArg Fin.val h2
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [graphPower_two_adj_iff, cycleGraph_adj_iff_eq_add_or_sub hn]
  constructor
  · rintro ((h | h) | ⟨hne, w, hw⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [mem_commonNeighbors, cycleGraph_adj_iff_eq_add_or_sub hn,
        cycleGraph_adj_iff_eq_add_or_sub hn] at hw
      rcases hw with ⟨hwu | hwu, hwv⟩
      · rcases hwv with h1 | h2
        · rw [hwu] at h1
          exact absurd (add_right_cancel h1) hne
        · rw [hwu, eq_sub_iff_add_eq, add_assoc, h11] at h2
          exact Or.inr (Or.inr (Or.inl h2.symm))
      · rcases hwv with h1 | h2
        · rw [hwu, sub_eq_iff_eq_add, add_assoc, h11] at h1
          exact Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq h1.symm)))
        · rw [hwu, sub_left_inj] at h2
          exact absurd h2 hne
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · rw [h]
      refine Or.inr ⟨fun heq ↦ htwo_ne ?_, u + 1, ?_⟩
      · rw [← add_sub_cancel_left u 2, ← heq, sub_self]
      · rw [mem_commonNeighbors, cycleGraph_adj_iff_eq_add_or_sub hn,
          cycleGraph_adj_iff_eq_add_or_sub hn]
        refine ⟨Or.inl rfl, Or.inr ?_⟩
        rw [← h11, ← add_assoc, add_sub_cancel_right]
    · rw [h]
      refine Or.inr ⟨fun heq ↦ htwo_ne (sub_eq_self.mp heq.symm), u - 1, ?_⟩
      rw [mem_commonNeighbors, cycleGraph_adj_iff_eq_add_or_sub hn,
        cycleGraph_adj_iff_eq_add_or_sub hn]
      refine ⟨Or.inr rfl, Or.inl ?_⟩
      rw [← h11, ← sub_sub, sub_add_cancel]

private lemma cycleGraph_graphPower_two_adj_of_lt {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hlt : u.val < v.val) :
    ((cycleGraph n).graphPower 2).Adj u v ↔
      v.val = u.val + 1 ∨ v.val = u.val + 2 ∨
        u.val + n = v.val + 1 ∨ u.val + n = v.val + 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Fin n).val = 2 := by
    rw [Fin.coe_ofNat_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hu := u.isLt
  have hv := v.isLt
  have heq_add1 : v = u + 1 ↔ v.val = u.val + 1 := by
    rw [Fin.ext_iff, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
  have heq_add2 : v = u + 2 ↔ v.val = u.val + 2 := by
    rw [Fin.ext_iff, Fin.val_add, h2]
    by_cases hlt2 : u.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2]
    · have hmod : (u.val + 2) % n = u.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  have heq_sub1 : v = u - 1 ↔ u.val + n = v.val + 1 := by
    rw [eq_sub_iff_add_eq, eq_comm, Fin.ext_iff, Fin.val_add, h1]
    by_cases hlt1 : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt1]; omega
    · have hv1 : v.val + 1 = n := by omega
      rw [hv1, Nat.mod_self]; omega
  have heq_sub2 : v = u - 2 ↔ u.val + n = v.val + 2 := by
    rw [eq_sub_iff_add_eq, eq_comm, Fin.ext_iff, Fin.val_add, h2]
    by_cases hlt2 : v.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2]; omega
    · have hmod : (v.val + 2) % n = v.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  rw [cycleGraph_graphPower_two_adj_iff hn, heq_add1, heq_sub1, heq_add2, heq_sub2]
  tauto

private lemma three_color_triangle_step {V : Type*} {G : SimpleGraph V}
    (C : G.Coloring (Fin 3)) {x₀ x₁ x₂ x₃ : V}
    (h01 : G.Adj x₀ x₁) (h02 : G.Adj x₀ x₂) (h12 : G.Adj x₁ x₂)
    (h13 : G.Adj x₁ x₃) (h23 : G.Adj x₂ x₃) :
    C x₃ = C x₀ := by
  have hc01 := Fin.val_ne_of_ne (C.valid h01)
  have hc02 := Fin.val_ne_of_ne (C.valid h02)
  have hc12 := Fin.val_ne_of_ne (C.valid h12)
  have hc13 := Fin.val_ne_of_ne (C.valid h13)
  have hc23 := Fin.val_ne_of_ne (C.valid h23)
  have hb0 := (C x₀).isLt
  have hb1 := (C x₁).isLt
  have hb2 := (C x₂).isLt
  have hb3 := (C x₃).isLt
  exact Fin.ext (by omega)

private def oddHolePos (k i : ℕ) : ℕ :=
  if i ≤ 2 * (k - 3) then 3 * (i / 2) + 2 * (i % 2)
  else 3 * (k - 3) + 2 * (i - 2 * (k - 3))

private lemma oddHolePos_lt {k i : ℕ} (hk : 3 ≤ k) (hi : i < 2 * k - 1) :
    oddHolePos k i < 3 * k + 1 := by
  dsimp only [oddHolePos]
  split_ifs <;> omega

private lemma oddHolePos_strictMono {k i j : ℕ} (hij : i < j) :
    oddHolePos k i < oddHolePos k j := by
  dsimp only [oddHolePos]
  split_ifs <;> omega

private lemma oddHolePos_adj_iff_of_lt {k i j : ℕ} (hk : 3 ≤ k) (hij : i < j)
    (hj : j < 2 * k - 1) :
    ((cycleGraph (3 * k + 1)).graphPower 2).Adj
        ⟨oddHolePos k i, oddHolePos_lt hk (hij.trans hj)⟩
        ⟨oddHolePos k j, oddHolePos_lt hk hj⟩ ↔
      (cycleGraph (2 * k - 1)).Adj ⟨i, hij.trans hj⟩ ⟨j, hj⟩ := by
  rw [cycleGraph_graphPower_two_adj_of_lt (by omega) (oddHolePos_strictMono hij),
    cycleGraph_adj_of_lt (by omega) hij]
  dsimp only [oddHolePos]
  split_ifs <;> omega

private lemma isNClique_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    H.IsNClique n (s.map f.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
  rw [Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact f.map_adj_iff.mpr (hs.isClique ha hb (f.injective.ne_iff.mp hne))

private lemma cycleGraph_eight_edist_le_two_iff {u v : Fin 8} (hne : u ≠ v) :
    (cycleGraph 8).edist u v ≤ 2 ↔
      ((cycleGraph 8).Adj u v ∨ ∃ w : Fin 8, (cycleGraph 8).Adj u w ∧ (cycleGraph 8).Adj w v) := by
  constructor
  · intro hle
    by_cases hadj : (cycleGraph 8).Adj u v
    · exact .inl hadj
    · refine .inr ?_
      have hne_empty : (cycleGraph 8).commonNeighbors u v ≠ ∅ := fun hemp ↦
        (two_lt_edist_iff.mpr ⟨hne, hadj, hemp⟩).not_ge hle
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      exact ⟨w, hw.1, hw.2.symm⟩
  · rintro (hadj | ⟨w, huw, hwv⟩)
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · exact (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le

end Helpers

/-! ### 2. Modulo-`3` Analysis of `(cycleGraph n).graphPower 2` -/

section CycleSquareModThree

/-- When `n ≥ 5` is divisible by `3`, the cycle square `(cycleGraph n).graphPower 2` is
`3`-colorable via the periodic coloring `v ↦ v mod 3`. -/
theorem colorable_three_cycleGraph_graphPower_two_of_dvd {n : ℕ} (hn : 5 ≤ n) (hdvd : 3 ∣ n) :
    ((cycleGraph n).graphPower 2).Colorable 3 := by
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨Coloring.mk (fun u ↦ ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj heq
  have hmod : u.val % 3 = v.val % 3 := congrArg Fin.val heq
  rcases lt_trichotomy u.val v.val with hlt | hval_eq | hgt
  · have hadj' := (cycleGraph_graphPower_two_adj_of_lt (by omega) hlt).mp hadj
    omega
  · exact hadj.ne (Fin.ext hval_eq)
  · have hadj' := (cycleGraph_graphPower_two_adj_of_lt (by omega) hgt).mp hadj.symm
    omega

/-- When `n ≥ 7` satisfies `n % 3 = 2`, the cycle square `(cycleGraph n).graphPower 2` is not
`4`-vertex-critical, because deleting a single vertex leaves a subgraph with forced `3`-periodic
color classes whose endpoints remain adjacent across the deleted vertex. -/
theorem not_isVertexCritical_four_cycleGraph_graphPower_two_of_mod_eq_two
    {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 2) :
    ¬ ((cycleGraph n).graphPower 2).IsVertexCritical 4 := by
  intro hcrit
  let v₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨C⟩ := (isVertexCritical_succ_iff_colorable.mp hcrit).2 v₀
  let vert (j : ℕ) (hj : j + 1 < n) : ({v₀}ᶜ : Set (Fin n)) :=
    ⟨⟨j + 1, hj⟩, fun h ↦ by
      have hv : j + 1 = 0 := congrArg Fin.val h
      omega⟩
  have hadj_ind {a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n) (hlt : a < b)
      (hstep : b = a + 1 ∨ b = a + 2 ∨ a + n = b + 2) :
      (((cycleGraph n).graphPower 2).induce ({v₀}ᶜ : Set (Fin n))).Adj
        (vert a ha) (vert b hb) := by
    change ((cycleGraph n).graphPower 2).Adj ⟨a + 1, ha⟩ ⟨b + 1, hb⟩
    rw [cycleGraph_graphPower_two_adj_of_lt (by omega) (show a + 1 < b + 1 by omega)]
    dsimp only
    omega
  have hstep3 : ∀ j : ℕ, (hj : j + 4 < n) →
      C (vert (j + 3) (by omega)) = C (vert j (by omega)) := by
    intro j hj
    exact three_color_triangle_step C
      (hadj_ind (by omega) (by omega) (by omega) (Or.inl rfl))
      (hadj_ind (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)))
      (hadj_ind (by omega) (by omega) (by omega) (Or.inl rfl))
      (hadj_ind (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)))
      (hadj_ind (by omega) (by omega) (by omega) (Or.inl rfl))
  have hper : ∀ m : ℕ, (hm : 3 * m + 1 < n) →
      C (vert (3 * m) hm) = C (vert 0 (by omega)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 := hstep3 (3 * m) (by omega)
      exact h1.trans (ih (by omega))
  have hm_lt : 3 * (n / 3) + 1 < n := by omega
  have hadj_end : (((cycleGraph n).graphPower 2).induce ({v₀}ᶜ : Set (Fin n))).Adj
      (vert 0 (by omega)) (vert (3 * (n / 3)) hm_lt) :=
    hadj_ind (by omega) hm_lt (by omega) (Or.inr (Or.inr (by omega)))
  exact C.valid hadj_end (hper (n / 3) hm_lt).symm

/-- Canonical graph isomorphism between the cycle square `(cycleGraph 7).graphPower 2` and the odd
antihole `(cycleGraph 7)ᶜ`, given on `Fin 7` by `u ↦ 2 * u` with inverse `v ↦ 4 * v`. -/
@[expose] def cycleGraphSevenGraphPowerTwoIsoCompl :
    (cycleGraph 7).graphPower 2 ≃g (cycleGraph 7)ᶜ where
  toFun u := 2 * u
  invFun v := 4 * v
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro u v
    rw [cycleGraph_graphPower_two_adj_iff (by decide : 3 ≤ 7)]
    revert u v
    decide

/-- Forward evaluation of `cycleGraphSevenGraphPowerTwoIsoCompl`. -/
@[simp, grind =]
theorem cycleGraphSevenGraphPowerTwoIsoCompl_apply (u : Fin 7) :
    cycleGraphSevenGraphPowerTwoIsoCompl u = 2 * u := rfl

/-- Inverse evaluation of `cycleGraphSevenGraphPowerTwoIsoCompl`. -/
@[simp, grind =]
theorem cycleGraphSevenGraphPowerTwoIsoCompl_symm_apply (v : Fin 7) :
    cycleGraphSevenGraphPowerTwoIsoCompl.symm v = 4 * v := rfl

/-- For every `k ≥ 3`, the cycle square `(cycleGraph (3 * k + 1)).graphPower 2` contains an odd
hole (explicitly realized by an induced cycle of odd length `2 * k - 1 ≥ 5`). -/
theorem hasOddHole_cycleGraph_graphPower_two_of_three_mul_add_one {k : ℕ} (hk : 3 ≤ k) :
    ((cycleGraph (3 * k + 1)).graphPower 2).HasOddHole := by
  let emb : cycleGraph (2 * k - 1) ↪g (cycleGraph (3 * k + 1)).graphPower 2 :=
    { toFun := fun a ↦ ⟨oddHolePos k a.val, oddHolePos_lt hk a.isLt⟩
      inj' := fun a b hab ↦ by
        have hv : oddHolePos k a.val = oddHolePos k b.val := congrArg Fin.val hab
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact absurd hv (oddHolePos_strictMono hlt).ne
        · exact Fin.ext heq
        · exact absurd hv.symm (oddHolePos_strictMono hgt).ne
      map_rel_iff' := fun {a b} ↦ by
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact oddHolePos_adj_iff_of_lt hk hlt b.isLt
        · have hab : a = b := Fin.ext heq
          subst hab
          simp
        · rw [adj_comm, @adj_comm _ (cycleGraph (2 * k - 1))]
          exact oddHolePos_adj_iff_of_lt hk hgt a.isLt }
  exact hasOddHole_iff.mpr ⟨2 * k - 1, ⟨k - 1, by omega⟩, by omega, ⟨emb⟩⟩

end CycleSquareModThree

/-! ### 3. Intended-Domain Witness: `(cycleGraph 8).graphPower 2` and `cycleEightSquare` -/

section CycleSquareEightWitness

/-- The cycle square `(cycleGraph 8).graphPower 2` is connected. -/
theorem connected_cycleGraph_eight_graphPower_two :
    ((cycleGraph 8).graphPower 2).Connected := by
  have hconn : (cycleGraph 8).Connected := connected_cycleGraph_add_one (n := 7)
  have hle : cycleGraph 8 ≤ (cycleGraph 8).graphPower 2 := by
    simpa only [graphPower_one] using graphPower_mono (le_refl (cycleGraph 8)) (by decide : 1 ≤ 2)
  exact Connected.mk fun u v ↦ (hconn u v).mono hle

/-- The cycle square `(cycleGraph 8).graphPower 2` has chromatic number `4`. -/
theorem chromaticNumber_cycleGraph_eight_graphPower_two :
    ((cycleGraph 8).graphPower 2).chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_, ?_⟩
  · refine ⟨Coloring.mk (fun u ↦ ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v hadj heq
    have hmod : u.val % 4 = v.val % 4 := congrArg Fin.val heq
    rcases lt_trichotomy u.val v.val with hlt | hval_eq | hgt
    · have hadj' := (cycleGraph_graphPower_two_adj_of_lt (by decide) hlt).mp hadj
      omega
    · exact hadj.ne (Fin.ext hval_eq)
    · have hadj' := (cycleGraph_graphPower_two_adj_of_lt (by decide) hgt).mp hadj.symm
      omega
  · rintro ⟨C⟩
    have hadj (u v : Fin 8) (h : v = u + 1 ∨ v = u - 1 ∨ v = u + 2 ∨ v = u - 2) :
        ((cycleGraph 8).graphPower 2).Adj u v :=
      (cycleGraph_graphPower_two_adj_iff (by decide)).mpr h
    have h30 : C 3 = C 0 :=
      three_color_triangle_step C
        (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 1 2 (by decide))
        (hadj 1 3 (by decide)) (hadj 2 3 (by decide))
    have h63 : C 6 = C 3 :=
      three_color_triangle_step C
        (hadj 3 4 (by decide)) (hadj 3 5 (by decide)) (hadj 4 5 (by decide))
        (hadj 4 6 (by decide)) (hadj 5 6 (by decide))
    exact C.valid (hadj 0 6 (by decide)) (h63.trans h30).symm

/-- The cycle square `(cycleGraph 8).graphPower 2` is `4`-clique-free. -/
theorem cliqueFree_four_cycleGraph_eight_graphPower_two :
    ((cycleGraph 8).graphPower 2).CliqueFree 4 := by
  intro s hs
  obtain ⟨a, t₁, hat₁, rfl, ht₁⟩ := Finset.card_eq_succ.mp hs.card_eq
  obtain ⟨b, t₂, hbt₂, rfl, ht₂⟩ := Finset.card_eq_succ.mp ht₁
  obtain ⟨c, t₃, hct₃, rfl, ht₃⟩ := Finset.card_eq_succ.mp ht₂
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp ht₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat₁ hbt₂ hct₃
  have hmem_val {u v : Fin 8} (h : ((cycleGraph 8).graphPower 2).Adj u v) :
      (v - u).val = 1 ∨ (v - u).val = 2 ∨ (v - u).val = 6 ∨ (v - u).val = 7 := by
    rcases (cycleGraph_graphPower_two_adj_iff (by decide)).mp h with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inr (by rw [sub_sub_cancel_left]; rfl)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [sub_sub_cancel_left]; rfl)))
  have hab := hmem_val (hs.isClique (by simp) (by simp) hat₁.1)
  have hac := hmem_val (hs.isClique (by simp) (by simp) hat₁.2.1)
  have had := hmem_val (hs.isClique (by simp) (by simp) hat₁.2.2)
  have hbc := hmem_val (hs.isClique (by simp) (by simp) hbt₂.1)
  have hbd := hmem_val (hs.isClique (by simp) (by simp) hbt₂.2)
  have hcd := hmem_val (hs.isClique (by simp) (by simp) hct₃)
  have hsub_eq (u v : Fin 8) :
      (v - u).val = if u.val ≤ v.val then v.val - u.val else 8 + v.val - u.val := by
    by_cases huv : u.val ≤ v.val
    · simp only [huv, ↓reduceIte, Fin.sub_val_of_le (Fin.le_def.mpr huv)]
    · simp only [huv, ↓reduceIte]
      push Not at huv
      exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr huv)
  rw [hsub_eq] at hab hac had hbc hbd hcd
  have ha8 := a.isLt
  have hb8 := b.isLt
  have hc8 := c.isLt
  have hd8 := d.isLt
  split_ifs at hab hac had hbc hbd hcd <;> omega

/-- The cycle square `(cycleGraph 8).graphPower 2` contains an odd hole (realized by the induced
`5`-cycle `(0, 1, 3, 4, 6)`). -/
theorem hasOddHole_cycleGraph_eight_graphPower_two :
    ((cycleGraph 8).graphPower 2).HasOddHole := by
  let emb : cycleGraph 5 ↪g (cycleGraph 8).graphPower 2 :=
    { toFun := ![0, 1, 3, 4, 6]
      inj' := by decide
      map_rel_iff' := by
        intro u v
        dsimp only [Function.Embedding.coeFn_mk]
        rw [cycleGraph_graphPower_two_adj_iff (by decide : 3 ≤ 8)]
        revert u v
        decide }
  exact hasOddHole_iff.mpr ⟨5, ⟨2, rfl⟩, le_rfl, ⟨emb⟩⟩

/-- The `8`-vertex cycle square `(cycleGraph 8).graphPower 2` is not isomorphic to the `7`-vertex
odd antihole `(cycleGraph 7)ᶜ`. -/
theorem isEmpty_iso_cycleGraph_eight_graphPower_two_compl_seven :
    ¬ Nonempty ((cycleGraph 8).graphPower 2 ≃g (cycleGraph 7)ᶜ) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

/-- Computable model on `Fin 8` of the cycle square $C_8^2$, in which distinct vertices `u, v` are
adjacent whenever their cyclic distance modulo `8` is at most `2`. This connected graph satisfies
`χ = Δ = 4`, is not isomorphic to `(cycleGraph 7)ᶜ`, is `K₄`-free, and contains a high odd hole. -/
@[expose] def cycleEightSquare : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((v.val + 8 - u.val) % 8 ≤ 2 ∨ (u.val + 8 - v.val) % 8 ≤ 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Constructive decidability of adjacency in `cycleEightSquare`. -/
instance instDecidableRelCycleEightSquare : DecidableRel cycleEightSquare.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((v.val + 8 - u.val) % 8 ≤ 2 ∨ (u.val + 8 - v.val) % 8 ≤ 2)))

/-- Definitional expansion of `cycleEightSquare`. -/
lemma cycleEightSquare_def :
    cycleEightSquare =
      SimpleGraph.mk
        (fun u v : Fin 8 ↦ u ≠ v ∧ ((v.val + 8 - u.val) % 8 ≤ 2 ∨ (u.val + 8 - v.val) % 8 ≤ 2))
        ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ :=
  rfl

/-- Adjacency characterization for `cycleEightSquare`. -/
@[simp, grind =]
theorem cycleEightSquare_adj {u v : Fin 8} :
    cycleEightSquare.Adj u v ↔
      u ≠ v ∧ ((v.val + 8 - u.val) % 8 ≤ 2 ∨ (u.val + 8 - v.val) % 8 ≤ 2) :=
  Iff.rfl

/-- Canonical graph isomorphism identifying `cycleEightSquare` with the cycle square
`(cycleGraph 8).graphPower 2` via the identity map on `Fin 8`. -/
@[expose] def cycleEightSquareIsoGraphPower :
    cycleEightSquare ≃g (cycleGraph 8).graphPower 2 where
  toEquiv := Equiv.refl (Fin 8)
  map_rel_iff' := by
    intro u v
    rw [graphPower_adj, cycleEightSquare_adj]
    change (u ≠ v ∧ (cycleGraph 8).edist u v ≤ 2) ↔
      (u ≠ v ∧ ((v.val + 8 - u.val) % 8 ≤ 2 ∨ (u.val + 8 - v.val) % 8 ≤ 2))
    have hdec : ∀ a b : Fin 8,
        (a ≠ b ∧ ((cycleGraph 8).Adj a b ∨
          ∃ w : Fin 8, (cycleGraph 8).Adj a w ∧ (cycleGraph 8).Adj w b)) ↔
        (a ≠ b ∧ ((b.val + 8 - a.val) % 8 ≤ 2 ∨ (a.val + 8 - b.val) % 8 ≤ 2)) := by
      decide
    refine (and_congr_right fun hne ↦ cycleGraph_eight_edist_le_two_iff hne).trans (hdec u v)

/-- Forward evaluation of `cycleEightSquareIsoGraphPower`. -/
@[simp, grind =]
theorem cycleEightSquareIsoGraphPower_apply (u : Fin 8) :
    cycleEightSquareIsoGraphPower u = u := rfl

/-- Inverse evaluation of `cycleEightSquareIsoGraphPower`. -/
@[simp, grind =]
theorem cycleEightSquareIsoGraphPower_symm_apply (u : Fin 8) :
    cycleEightSquareIsoGraphPower.symm u = u := rfl

private lemma isRegularOfDegree_cycleEightSquare : cycleEightSquare.IsRegularOfDegree 4 := by
  intro v
  fin_cases v <;> decide

/-- `cycleEightSquare` is connected. -/
theorem connected_cycleEightSquare : cycleEightSquare.Connected := by
  have : Nonempty (Fin 8) := inferInstance
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := connected_cycleGraph_eight_graphPower_two u v
  exact ⟨p.map cycleEightSquareIsoGraphPower.symm.toHom⟩

/-- `cycleEightSquare` has maximum degree `4`. -/
theorem maxDegree_cycleEightSquare : cycleEightSquare.maxDegree = 4 :=
  isRegularOfDegree_cycleEightSquare.maxDegree_eq

/-- `cycleEightSquare` satisfies `chromaticNumber = maxDegree`. -/
theorem chromaticNumber_eq_maxDegree_cycleEightSquare :
    cycleEightSquare.chromaticNumber = cycleEightSquare.maxDegree := by
  rw [chromaticNumber_congr cycleEightSquareIsoGraphPower,
    chromaticNumber_cycleGraph_eight_graphPower_two, maxDegree_cycleEightSquare]
  rfl

/-- `cycleEightSquare` is not isomorphic to `(cycleGraph 7)ᶜ`. -/
theorem not_nonempty_iso_cycleEightSquare_compl_cycleGraph_seven :
    ¬ Nonempty (cycleEightSquare ≃g (cycleGraph 7)ᶜ) := by
  rintro ⟨e⟩
  exact isEmpty_iso_cycleGraph_eight_graphPower_two_compl_seven
    ⟨cycleEightSquareIsoGraphPower.symm.trans e⟩

/-- `cycleEightSquare` is `K₄`-free. -/
theorem cliqueFree_four_cycleEightSquare : cycleEightSquare.CliqueFree 4 :=
  fun _ hs ↦ cliqueFree_four_cycleGraph_eight_graphPower_two _
    (isNClique_map_embedding cycleEightSquareIsoGraphPower.toEmbedding hs)

/-- `cycleEightSquare` contains a high odd hole. -/
theorem hasHighOddHole_cycleEightSquare : HasHighOddHole cycleEightSquare := by
  have hodd : cycleEightSquare.HasOddHole :=
    cycleEightSquareIsoGraphPower.hasOddHole_iff.mpr hasOddHole_cycleGraph_eight_graphPower_two
  obtain ⟨n, hn_odd, hn5, ⟨f⟩⟩ := hasOddHole_iff.mp hodd
  refine hasHighOddHole_iff.mpr ⟨n, hn_odd, hn5, f, fun i ↦ ?_⟩
  rw [maxDegree_cycleEightSquare, isRegularOfDegree_cycleEightSquare (f i)]
  decide

end CycleSquareEightWitness

end Papers.arxiv_2508_02939
