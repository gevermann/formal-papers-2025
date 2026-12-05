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
public import Papers.arxiv_2508_10077.OuterplanarCycles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Construction, Maximal Outerplanarity, and Metric Coordinates for `H_{n,3}`

Base module for Example 3.2 of `arXiv:2508.10077` ("Proximity and radius in outerplanar graphs
with bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under
standard Lean axioms.

Defines the maximal outerplanar graph `HThree n hn` ($H_{n,3}$ for $n \ge 10$) with vertices
ordered along its outer Hamiltonian cycle:
`a_0, a_1..a_{k-1}, x^1_k..x^{k'}_k, b_{k-1}..b_1, c_1..c_{k-1}, d_{k-2}..d_1`,
where `k = (n + 2) / 4` and `k' = n + 4 - 4 * k ∈ {2, 3, 4, 5}`, proves maximal outerplanarity,
sets up the `1`-Lipschitz metric coordinates `HThreeLayer`, `HThreeU`, `HThreeW`, and computes the
exact transmission and average distance of `a₀`.

## Main declarations

- **Non-crossing criterion**: `hasNoncrossingEdges_of_cycleGraph_le_of_isOuterplanar`.
- **Construction and maximal outerplanarity**: `HThreeK`, `HThreeK'`, `HThreeB0`, `HThree`,
  `HThree_a0`, `HThree_a`, `HThree_x`, `HThree_b`, `HThree_b1`, `HThree_b2`, `HThree_c`,
  `HThree_d`, `isOuterplanar_HThree`, `isMaximalOuterplanar_HThree`.
- **Metric coordinates and `a₀` transmission**: `HThreeLayer`, `HThreeU`, `HThreeW`,
  `HThreeLayer_lip`, `HThreeU_lip`, `HThreeW_lip`, `dist_HThree_a0`, `distWeight_HThree_a0`,
  `avgDist_HThree_a0`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Cycle-automorphism invariance of `HasNoncrossingEdges` -/

section CycleAutoNoncrossing

private lemma fin_val_one {m : ℕ} (hm : 1 < m) [NeZero m] : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt hm

private lemma cycleGraph_auto_eq_finCycle_or_rev {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    (e : cycleGraph m ≃g cycleGraph m) :
    (∀ i : Fin m, e i = finCycle (e 0) i) ∨
      (∀ i : Fin m, e i = finCycle (e 0 + 1) (Fin.revPerm i)) := by
  have h1m : (1 : Fin m).val = 1 := fin_val_one (by omega)
  let s : Fin m := e 0
  have h01 : (cycleGraph m).Adj (0 : Fin m) 1 := by
    simpa using TauCeti.cycleGraph_adj_add_one hm (0 : Fin m)
  have he01 : (cycleGraph m).Adj s (e 1) := e.map_rel_iff.mpr h01
  have hfin_add : ∀ t (ht : t + 1 < m),
      (⟨t + 1, ht⟩ : Fin m) = ⟨t, by omega⟩ + 1 := fun t ht ↦
    Fin.ext (by rw [Fin.val_add, h1m]; dsimp; rw [Nat.mod_eq_of_lt ht])
  have hadj_step : ∀ t (ht : t + 1 < m),
      (cycleGraph m).Adj (⟨t, by omega⟩ : Fin m) ⟨t + 1, ht⟩ := fun t ht ↦ by
    rw [hfin_add t ht]
    exact TauCeti.cycleGraph_adj_add_one hm _
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he01 with hplus | hminus
  · left
    have hstep : ∀ t, ∀ (ht : t < m), e ⟨t, ht⟩ = s + ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases t with _ | t
        · simp [s]
        · rcases t with _ | t
          · have h1eq : (⟨1, ht⟩ : Fin m) = 1 := Fin.ext h1m.symm
            rw [h1eq, hplus]
          · have hprev := ih (t + 1) (by omega) (by omega)
            have hpprev := ih t (by omega) (by omega)
            have ha := e.map_rel_iff.mpr (hadj_step (t + 1) ht)
            rw [hprev] at ha
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h1 | h2
            · rw [h1, add_assoc, ← hfin_add (t + 1) ht]
            · exfalso
              have hne : e ⟨t + 2, ht⟩ ≠ e ⟨t, by omega⟩ :=
                e.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              apply hne
              rw [hpprev]
              have hstep1 : s + ⟨t + 1, by omega⟩ = (s + ⟨t, by omega⟩) + 1 := by
                rw [add_assoc, ← hfin_add t (by omega)]
              exact add_right_cancel (h2.symm.trans hstep1)
    intro i
    have hi := hstep i.val i.isLt
    change e i = s + i at hi
    rw [hi]
    simp [finCycle, s, add_comm]
  · right
    have hstep : ∀ t, ∀ (ht : t < m), e ⟨t, ht⟩ = s - ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases t with _ | t
        · simp [s]
        · rcases t with _ | t
          · have h1eq : (⟨1, ht⟩ : Fin m) = 1 := Fin.ext h1m.symm
            rw [h1eq]
            exact eq_sub_of_add_eq hminus.symm
          · have hprev := ih (t + 1) (by omega) (by omega)
            have hpprev := ih t (by omega) (by omega)
            have ha := e.map_rel_iff.mpr (hadj_step (t + 1) ht)
            rw [hprev] at ha
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h1 | h2
            · exfalso
              have hne : e ⟨t + 2, ht⟩ ≠ e ⟨t, by omega⟩ :=
                e.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              apply hne
              rw [h1, hpprev, hfin_add t (by omega)]
              abel
            · have hsub : e ⟨t + 1 + 1, ht⟩ + (⟨t + 1, by omega⟩ + 1) = s := by
                calc e ⟨t + 1 + 1, ht⟩ + (⟨t + 1, by omega⟩ + 1)
                    = (e ⟨t + 1 + 1, ht⟩ + 1) + ⟨t + 1, by omega⟩ := by abel
                  _ = (s - ⟨t + 1, by omega⟩) + ⟨t + 1, by omega⟩ := by rw [← h2]
                  _ = s := sub_add_cancel _ _
              rw [← hfin_add (t + 1) ht] at hsub
              exact eq_sub_of_add_eq hsub
    intro i
    have hi := hstep i.val i.isLt
    change e i = s - i at hi
    rw [hi]
    apply Fin.ext
    have hrev : (Fin.revPerm i).val = m - 1 - i.val := by
      simp [Fin.revPerm, Fin.val_rev]; omega
    change (s - i).val = (Fin.revPerm i + (s + 1)).val
    rw [add_comm (Fin.revPerm i) (s + 1), Fin.val_add, Fin.val_add, h1m, hrev]
    have hi_lt := i.isLt
    have hs_lt := s.isLt
    by_cases h0 : i.val = 0
    · rw [h0]
      have h2 : ((s.val + 1) % m + (m - 1 - 0)) % m = s.val := by
        rw [Nat.sub_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show s.val + 1 + (m - 1) = s.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
      rw [h2]
      have hi0 : i = 0 := Fin.ext h0
      rw [hi0, sub_zero]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show s.val + 1 + (m - 1 - i.val) = s.val + (m - i.val) by omega]
      by_cases his : i.val ≤ s.val
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr his),
          show s.val + (m - i.val) = (s.val - i.val) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)),
          show s.val + (m - i.val) = m + s.val - i.val by omega,
          Nat.mod_eq_of_lt (by omega)]

/-- Any outerplanar graph `H` on `Fin m` (`3 ≤ m`) containing `cycleGraph m` has
`H.HasNoncrossingEdges` in the standard cyclic ordering of `Fin m`. -/
theorem hasNoncrossingEdges_of_cycleGraph_le_of_isOuterplanar {m : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph (Fin m)} (hcyc : cycleGraph m ≤ H) (hO : H.IsOuterplanar) :
    H.HasNoncrossingEdges := by
  have h2_cyc : (cycleGraph m).IsVertexConnected 2 :=
    IsHamiltonian.isVertexConnected_two (by simpa) (isHamiltonian_cycleGraph hm)
  have h2 : H.IsVertexConnected 2 := h2_cyc.mono hcyc
  have : NeZero m := ⟨by omega⟩
  obtain ⟨e₀, _, hNI, _⟩ :=
    hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 (0 : Fin m)
  have hcard : Nat.card (Fin m) = m := by simp
  let e : Fin m ≃ Fin m := (finCongr hcard.symm).trans e₀
  have hNC : (H.comap e.toEmbedding).HasNoncrossingEdges := by
    let f : Fin m ↪o Fin (Nat.card (Fin m)) :=
      OrderEmbedding.ofStrictMono (fun i ↦ finCongr hcard.symm i) (fun i j hij ↦ by
        rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]
        exact Fin.lt_def.mp hij)
    exact hNI.hasNoncrossingEdges.comap_orderEmb f
  have hcyc_le : (cycleGraph m).comap e.toEmbedding ≤ H.comap e.toEmbedding :=
    fun _ _ h ↦ hcyc h
  have hcyc_NC : ((cycleGraph m).comap e.toEmbedding).HasNoncrossingEdges :=
    hNC.mono hcyc_le
  have hcyc_iso : (cycleGraph m).comap e.toEmbedding ≃g cycleGraph m :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hcyc_eq : (cycleGraph m).comap e.toEmbedding = cycleGraph m :=
    eq_cycleGraph_of_hasNoncrossingEdges_of_iso_cycleGraph hcyc_NC ⟨hcyc_iso⟩
  let eAuto : cycleGraph m ≃g cycleGraph m :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        have := congrArg (fun G : SimpleGraph (Fin m) ↦ G.Adj u v) hcyc_eq
        exact iff_of_eq this }
  have hinv_NC : ((H.comap e.toEmbedding).comap e.symm.toEmbedding) = H := by
    ext u v
    simp
  rw [← hinv_NC]
  rcases cycleGraph_auto_eq_finCycle_or_rev hm eAuto.symm with hrot | hrev
  · have heq : (H.comap e.toEmbedding).comap e.symm.toEmbedding =
        (H.comap e.toEmbedding).comap (finCycle (eAuto.symm 0)).toEmbedding := by
      ext u v
      simp only [comap_adj, Equiv.coe_toEmbedding]
      have hu : e.symm u = finCycle (eAuto.symm 0) u := hrot u
      have hv : e.symm v = finCycle (eAuto.symm 0) v := hrot v
      rw [hu, hv]
    rw [heq]
    exact hNC.comap_finCycle _
  · have heq : (H.comap e.toEmbedding).comap e.symm.toEmbedding =
        ((H.comap e.toEmbedding).comap (finCycle (eAuto.symm 0 + 1)).toEmbedding).comap
          Fin.revPerm.toEmbedding := by
      ext u v
      simp only [comap_adj, Equiv.coe_toEmbedding]
      have hu : e.symm u = finCycle (eAuto.symm 0 + 1) (Fin.revPerm u) := hrev u
      have hv : e.symm v = finCycle (eAuto.symm 0 + 1) (Fin.revPerm v) := hrev v
      rw [hu, hv]
    rw [heq]
    exact (hNC.comap_finCycle _).comap_revPerm

end CycleAutoNoncrossing

/-! ### Construction of `H_{n,3}` -/

section HThreeConstruction

/-- Layer parameter `k = ⌊(n + 2) / 4⌋` of `H_{n,3}`. -/
@[expose] def HThreeK (n : ℕ) : ℕ := (n + 2) / 4

lemma HThreeK_def (n : ℕ) : HThreeK n = (n + 2) / 4 := rfl

/-- End-path parameter `k' = n - 4k + 4 ∈ {2, 3, 4, 5}` of `H_{n,3}`. -/
@[expose] def HThreeK' (n : ℕ) : ℕ := n + 4 - 4 * HThreeK n

lemma HThreeK'_def (n : ℕ) : HThreeK' n = n + 4 - 4 * HThreeK n := rfl

/-- Outer-cycle index `2k + k' - 1` of vertex `c₁` (so `bᵢ` sits at `HThreeB0 n - i`). -/
@[expose] def HThreeB0 (n : ℕ) : ℕ := 2 * HThreeK n + HThreeK' n - 1

lemma HThreeB0_def (n : ℕ) : HThreeB0 n = 2 * HThreeK n + HThreeK' n - 1 := rfl

lemma three_le_HThreeK {n : ℕ} (hn : 10 ≤ n) : 3 ≤ HThreeK n := by
  rw [HThreeK_def]; omega

lemma HThreeK'_bounds {n : ℕ} (_hn : 10 ≤ n) : 2 ≤ HThreeK' n ∧ HThreeK' n ≤ 5 := by
  rw [HThreeK'_def, HThreeK_def]; omega

lemma HThree_n_eq {n : ℕ} (hn : 10 ≤ n) : 4 * HThreeK n - 4 + HThreeK' n = n := by
  rw [HThreeK'_def, HThreeK_def]; omega

lemma HThreeB0_eq {n : ℕ} (hn : 10 ≤ n) : HThreeB0 n = n + 3 - 2 * HThreeK n := by
  rw [HThreeB0_def, HThreeK'_def, HThreeK_def]; omega

lemma HThree_params {n : ℕ} (hn : 10 ≤ n) :
    3 ≤ HThreeK n ∧ 2 ≤ HThreeK' n ∧ HThreeK' n ≤ 5 ∧
      4 * HThreeK n - 4 + HThreeK' n = n ∧
      HThreeB0 n = 2 * HThreeK n + HThreeK' n - 1 :=
  ⟨three_le_HThreeK hn, (HThreeK'_bounds hn).1, (HThreeK'_bounds hn).2, HThree_n_eq hn, rfl⟩

/-- Vertex `a₀` of `H_{n,3}`. -/
@[expose] def HThree_a0 (n : ℕ) (hn : 10 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Vertex `aᵢ` (`1 ≤ i < k`) of `H_{n,3}`. -/
@[expose] def HThree_a (n : ℕ) (hn : 10 ≤ n) (i : ℕ) (_hi1 : 1 ≤ i) (hik : i < HThreeK n) :
    Fin n :=
  ⟨i, by have := HThree_n_eq hn; have := HThreeK'_bounds hn; omega⟩

/-- Vertex `x^j_k` (`1 ≤ j ≤ k'`) of `H_{n,3}`. -/
@[expose] def HThree_x (n : ℕ) (hn : 10 ≤ n) (j : ℕ) (_hj1 : 1 ≤ j) (hjk : j ≤ HThreeK' n) :
    Fin n :=
  ⟨HThreeK n - 1 + j, by have := HThree_n_eq hn; have := three_le_HThreeK hn; omega⟩

/-- Vertex `bᵢ` (`1 ≤ i < k`) of `H_{n,3}`. -/
@[expose] def HThree_b (n : ℕ) (hn : 10 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < HThreeK n) : Fin n :=
  ⟨HThreeB0 n - i, by
    have := HThree_n_eq hn; have := three_le_HThreeK hn; rw [HThreeB0_def]; omega⟩

/-- Vertex `b₁` of `H_{n,3}`. -/
@[expose] def HThree_b1 (n : ℕ) (hn : 10 ≤ n) : Fin n :=
  HThree_b n hn 1 le_rfl (by have := three_le_HThreeK hn; omega)

/-- Vertex `b₂` of `H_{n,3}`. -/
@[expose] def HThree_b2 (n : ℕ) (hn : 10 ≤ n) : Fin n :=
  HThree_b n hn 2 (by omega) (by have := three_le_HThreeK hn; omega)

/-- Vertex `cᵢ` (`1 ≤ i < k`) of `H_{n,3}`. -/
@[expose] def HThree_c (n : ℕ) (hn : 10 ≤ n) (i : ℕ) (_hi1 : 1 ≤ i) (hik : i < HThreeK n) :
    Fin n :=
  ⟨HThreeB0 n - 1 + i, by
    have := HThree_n_eq hn; have := three_le_HThreeK hn; rw [HThreeB0_def]; omega⟩

/-- Vertex `dᵢ` (`1 ≤ i < k - 1`) of `H_{n,3}`. -/
@[expose] def HThree_d (n : ℕ) (hn : 10 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (_hik : i + 1 < HThreeK n) :
    Fin n :=
  ⟨n - i, by omega⟩

/-- Directed chord predicate (`u < v`) for the `n - 3` triangulation chords of `H_{n,3}` in the
outer-cycle ordering. -/
@[expose] def HThreeChord (n u v : ℕ) : Prop :=
  (u = 0 ∧ v = HThreeB0 n - 1) ∨
  (u = 0 ∧ v = HThreeB0 n) ∨
  (1 ≤ u ∧ u < HThreeK n ∧ v = HThreeB0 n - u) ∨
  (1 ≤ u ∧ u + 1 < HThreeK n ∧ v = HThreeB0 n - 1 - u) ∨
  (u = HThreeK n - 1 ∧ v = HThreeK n + 1) ∨
  (HThreeK n + 1 ≤ u ∧ u < HThreeK n + HThreeK' n - 1 ∧ v = HThreeK n + HThreeK' n) ∨
  (HThreeB0 n ≤ u ∧ u < HThreeB0 n + HThreeK n - 2 ∧ v = n + HThreeB0 n - 1 - u) ∨
  (HThreeB0 n + 1 ≤ u ∧ u < HThreeB0 n + HThreeK n - 2 ∧ v = n + HThreeB0 n - u)

lemma HThreeChord_a0_b1 {n u v : ℕ} (hu : u = 0) (hv : v = HThreeB0 n - 1) :
    HThreeChord n u v :=
  Or.inl ⟨hu, hv⟩

lemma HThreeChord_a0_c1 {n u v : ℕ} (hu : u = 0) (hv : v = HThreeB0 n) :
    HThreeChord n u v :=
  Or.inr (Or.inl ⟨hu, hv⟩)

lemma HThreeChord_ab {n u v : ℕ} (h1 : 1 ≤ u) (h2 : u < HThreeK n) (hv : v = HThreeB0 n - u) :
    HThreeChord n u v :=
  Or.inr (Or.inr (Or.inl ⟨h1, h2, hv⟩))

lemma HThreeChord_ab_pred {n u v : ℕ} (h1 : 1 ≤ u) (h2 : u + 1 < HThreeK n)
    (hv : v = HThreeB0 n - 1 - u) : HThreeChord n u v :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hv⟩)))

lemma HThreeChord_ak_x2 {n u v : ℕ} (hu : u = HThreeK n - 1) (hv : v = HThreeK n + 1) :
    HThreeChord n u v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))

lemma HThreeChord_x_bk {n u v : ℕ} (h1 : HThreeK n + 1 ≤ u)
    (h2 : u < HThreeK n + HThreeK' n - 1) (hv : v = HThreeK n + HThreeK' n) :
    HThreeChord n u v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hv⟩)))))

lemma HThreeChord_cd {n u v : ℕ} (h1 : HThreeB0 n ≤ u)
    (h2 : u < HThreeB0 n + HThreeK n - 2) (hv : v = n + HThreeB0 n - 1 - u) :
    HThreeChord n u v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hv⟩))))))

lemma HThreeChord_cd_next {n u v : ℕ} (h1 : HThreeB0 n + 1 ≤ u)
    (h2 : u < HThreeB0 n + HThreeK n - 2) (hv : v = n + HThreeB0 n - u) :
    HThreeChord n u v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hv⟩))))))

lemma HThreeChord_lt {n u v : ℕ} (hn : 10 ≤ n) (h : HThreeChord n u v) : u < v := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> omega

/-- The maximal outerplanar graph $H_{n,3}$ (`n ≥ 10`), indexed along its outer Hamiltonian
cycle. -/
@[expose] def HThree (n : ℕ) (hn : 10 ≤ n) : SimpleGraph (Fin n) where
  Adj x y := (cycleGraph n).Adj x y ∨ HThreeChord n x.val y.val ∨ HThreeChord n y.val x.val
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h | h
    · exact (cycleGraph n).loopless.irrefl x h
    · exact lt_irrefl x.val (HThreeChord_lt hn h)
    · exact lt_irrefl x.val (HThreeChord_lt hn h)⟩

lemma HThree_adj_iff {n : ℕ} (hn : 10 ≤ n) {x y : Fin n} :
    (HThree n hn).Adj x y ↔
      (cycleGraph n).Adj x y ∨ HThreeChord n x.val y.val ∨ HThreeChord n y.val x.val :=
  Iff.rfl

lemma cycleGraph_le_HThree {n : ℕ} (hn : 10 ≤ n) : cycleGraph n ≤ HThree n hn :=
  fun _ _ h ↦ Or.inl h

lemma HThree_connected {n : ℕ} (hn : 10 ≤ n) : (HThree n hn).Connected :=
  (connected_cycleGraph (by omega : 1 ≤ n)).mono (cycleGraph_le_HThree hn)

private lemma cycleGraph_adj_of_val_eq_add_one {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (h : y.val = x.val + 1) : (cycleGraph n).Adj x y := by
  have : NeZero n := ⟨by omega⟩
  have hy : y = x + 1 := Fin.ext <| by
    rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt (by have := y.isLt; omega)]
    exact h
  rw [hy]
  exact TauCeti.cycleGraph_adj_add_one hn x

private lemma cycleGraph_adj_zero_last {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) + 1 := Fin.ext <| by
    rw [Fin.val_add, fin_val_one (by omega)]
    dsimp
    rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  rw [h0]
  exact (TauCeti.cycleGraph_adj_add_one hn _).symm

private lemma cycleGraph_adj_lt_iff {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hxy : x.val < y.val) :
    (cycleGraph n).Adj x y ↔ y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = n - 1) := by
  constructor
  · intro hadj
    by_contra hnot
    push Not at hnot
    exact isChordlessInterval_cycleGraph n x y (by omega)
      (fun ⟨h0, hl⟩ ↦ hnot.2 h0 (by omega)) hadj
  · rintro (h | ⟨hx, hy⟩)
    · exact cycleGraph_adj_of_val_eq_add_one hn h
    · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx
      have hy' : y = ⟨n - 1, by omega⟩ := Fin.ext hy
      rw [hx', hy']
      exact cycleGraph_adj_zero_last hn

lemma HThree_adj_lt_iff {n : ℕ} (hn : 10 ≤ n) {x y : Fin n} (hxy : x.val < y.val) :
    (HThree n hn).Adj x y ↔
      y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = n - 1) ∨ HThreeChord n x.val y.val := by
  rw [HThree_adj_iff, cycleGraph_adj_lt_iff (by omega) hxy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h | h) | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (HThreeChord_lt hn h) (by omega)
  · rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Every end-path vertex `x^j_k` with `j ≥ 2` is adjacent to `b_{k-1}`. -/
lemma HThree_adj_bk1_x {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n < u.val) (h2 : u.val < HThreeK n + HThreeK' n) :
    (HThree n hn).Adj ⟨HThreeK n + HThreeK' n, by
      obtain ⟨hk, _, _, hne, _⟩ := HThree_params hn; omega⟩ u := by
  obtain ⟨hk, hkp1, hkp2, hne, _⟩ := HThree_params hn
  by_cases hxl : u.val = HThreeK n + HThreeK' n - 1
  · exact ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))).symm
  · exact ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr
      (Or.inr (Or.inr (HThreeChord_x_bk (by omega) (by omega) rfl)))).symm

/-- `HThree n hn` has pairwise non-crossing edges in the outer-cycle ordering. -/
theorem hasNoncrossingEdges_HThree {n : ℕ} (hn : 10 ≤ n) :
    (HThree n hn).HasNoncrossingEdges := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [Fin.lt_def] at hij hjk hkl
  have hik' := (HThree_adj_lt_iff hn (by omega)).mp hik
  have hjl' := (HThree_adj_lt_iff hn (by omega)).mp hjl
  have hci : HThreeChord n i.val k.val := by
    rcases hik' with h | ⟨_, hk_last⟩ | h
    · omega
    · have := l.isLt; omega
    · exact h
  have hcj : HThreeChord n j.val l.val := by
    rcases hjl' with h | ⟨hj0, _⟩ | h
    · omega
    · omega
    · exact h
  rcases hci with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hcj with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ |
      ⟨h4, h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;> omega

/-- `HThree n hn` is outerplanar. -/
theorem isOuterplanar_HThree {n : ℕ} (hn : 10 ≤ n) : (HThree n hn).IsOuterplanar :=
  (hasNoncrossingEdges_HThree hn).isOuterplanar

/-- Every non-edge `(u, v)` (`u < v`) of `HThree n hn` is crossed by an existing edge of
`HThree n hn`. -/
private lemma exists_crossing_edge_HThree {n : ℕ} (hn : 10 ≤ n) {u v : Fin n} (huv : u < v)
    (hnad : ¬ (HThree n hn).Adj u v) :
    ∃ x y : Fin n, (HThree n hn).Adj x y ∧
      ((x < u ∧ u < y ∧ y < v) ∨ (u < x ∧ x < v ∧ v < y)) := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  rw [Fin.lt_def] at huv
  have hnot : ¬ (v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val = n - 1) ∨ HThreeChord n u.val v.val) :=
    fun h ↦ hnad ((HThree_adj_lt_iff hn huv).mpr h)
  have hmk : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) → a < b → HThreeChord n a b →
      ((a < u.val ∧ u.val < b ∧ b < v.val) ∨ (u.val < a ∧ a < v.val ∧ v.val < b)) →
      ∃ x y : Fin n, (HThree n hn).Adj x y ∧
        ((x < u ∧ u < y ∧ y < v) ∨ (u < x ∧ x < v ∧ v < y)) :=
    fun a b ha hb hab hc hcr ↦
      ⟨⟨a, ha⟩, ⟨b, hb⟩, (HThree_adj_lt_iff hn hab).mpr (Or.inr (Or.inr hc)), by
        simpa [Fin.lt_def] using hcr⟩
  by_cases hv_low : HThreeB0 n ≤ v.val
  · by_cases hu_mid : 0 < u.val ∧ u.val < HThreeB0 n - 1
    · exact hmk 0 (HThreeB0 n - 1) (by omega) (by omega) (by omega)
        (HThreeChord_a0_b1 rfl rfl) (Or.inl ⟨by omega, by omega, by omega⟩)
    · by_cases hu_b1 : u.val = HThreeB0 n - 1
      · exact hmk 0 (HThreeB0 n) (by omega) (by omega) (by omega)
          (HThreeChord_a0_c1 rfl rfl) (Or.inl ⟨by omega, by omega, by omega⟩)
      · by_cases hu0 : u.val = 0
        · have hv_ne_B0 : v.val ≠ HThreeB0 n := fun h ↦
            hnot (Or.inr (Or.inr (HThreeChord_a0_c1 hu0 h)))
          exact hmk (HThreeB0 n) (n - 1) (by omega) (by omega) (by omega)
            (HThreeChord_cd le_rfl (by omega) (by omega))
            (Or.inr ⟨by omega, by omega, by omega⟩)
        · have hu_B0 : HThreeB0 n ≤ u.val := by omega
          by_cases hv_c : v.val ≤ HThreeB0 n + HThreeK n - 2
          · exact hmk (u.val + 1) (n + HThreeB0 n - 1 - (u.val + 1))
              (by omega) (by omega) (by omega)
              (HThreeChord_cd (by omega) (by omega) rfl)
              (Or.inr ⟨by omega, by omega, by omega⟩)
          · by_cases hu_d : HThreeB0 n + HThreeK n - 1 ≤ u.val
            · exact hmk (n + HThreeB0 n - 1 - (u.val + 1)) (u.val + 1)
                (by omega) (by omega) (by omega)
                (HThreeChord_cd (by omega) (by omega) (by omega))
                (Or.inl ⟨by omega, by omega, by omega⟩)
            · by_cases hcmp : v.val < n + HThreeB0 n - 1 - u.val
              · exact hmk (u.val + 1) (n + HThreeB0 n - 1 - u.val)
                  (by omega) (by omega) (by omega)
                  (HThreeChord_cd_next (by omega) (by omega) (by omega))
                  (Or.inr ⟨by omega, by omega, by omega⟩)
              · have hgt : n + HThreeB0 n - u.val < v.val := by
                  by_contra hle
                  have hcase : v.val = n + HThreeB0 n - 1 - u.val ∨
                      v.val = n + HThreeB0 n - u.val := by omega
                  rcases hcase with h1 | h2
                  · by_cases hu_last : u.val = HThreeB0 n + HThreeK n - 2
                    · exact hnot (Or.inl (by omega))
                    · exact hnot (Or.inr (Or.inr (HThreeChord_cd hu_B0 (by omega) h1)))
                  · by_cases hu_first : u.val = HThreeB0 n
                    · omega
                    · by_cases hu_last : u.val = HThreeB0 n + HThreeK n - 2
                      · exact hnot (Or.inl (by omega))
                      · exact hnot (Or.inr (Or.inr
                          (HThreeChord_cd_next (by omega) (by omega) h2)))
                exact hmk (u.val - 1) (n + HThreeB0 n - u.val)
                  (by omega) (by omega) (by omega)
                  (HThreeChord_cd (by omega) (by omega) (by omega))
                  (Or.inl ⟨by omega, by omega, by omega⟩)
  · by_cases hu0 : u.val = 0
    · have hv_ne : v.val ≠ HThreeB0 n - 1 := fun h ↦
        hnot (Or.inr (Or.inr (HThreeChord_a0_b1 hu0 h)))
      exact hmk 1 (HThreeB0 n - 1) (by omega) (by omega) (by omega)
        (HThreeChord_ab le_rfl (by omega) (by omega))
        (Or.inr ⟨by omega, by omega, by omega⟩)
    · by_cases hv_a : v.val < HThreeK n
      · exact hmk (u.val + 1) (HThreeB0 n - (u.val + 1)) (by omega) (by omega) (by omega)
          (HThreeChord_ab (by omega) (by omega) rfl)
          (Or.inr ⟨by omega, by omega, by omega⟩)
      · by_cases hu_a : u.val < HThreeK n
        · by_cases hv_x : v.val < HThreeK n + HThreeK' n
          · by_cases hu_last : u.val = HThreeK n - 1
            · have hv_ne : v.val ≠ HThreeK n + 1 := fun h ↦
                hnot (Or.inr (Or.inr (HThreeChord_ak_x2 hu_last h)))
              exact hmk (HThreeK n + 1) (HThreeK n + HThreeK' n) (by omega) (by omega) (by omega)
                (HThreeChord_x_bk le_rfl (by omega) rfl)
                (Or.inr ⟨by omega, by omega, by omega⟩)
            · exact hmk (HThreeK n - 1) (HThreeK n + HThreeK' n) (by omega) (by omega) (by omega)
                (HThreeChord_ab (by omega) (by omega) (by omega))
                (Or.inr ⟨by omega, by omega, by omega⟩)
          · by_cases hcmp : v.val < HThreeB0 n - 1 - u.val
            · exact hmk (u.val + 1) (HThreeB0 n - (u.val + 1)) (by omega) (by omega) (by omega)
                (HThreeChord_ab (by omega) (by omega) rfl)
                (Or.inr ⟨by omega, by omega, by omega⟩)
            · have hgt : HThreeB0 n - u.val < v.val := by
                by_contra hle
                have hcase : v.val = HThreeB0 n - 1 - u.val ∨ v.val = HThreeB0 n - u.val := by omega
                rcases hcase with h1 | h2
                · by_cases hu_last : u.val = HThreeK n - 1
                  · omega
                  · exact hnot (Or.inr (Or.inr (HThreeChord_ab_pred (by omega) (by omega) h1)))
                · exact hnot (Or.inr (Or.inr (HThreeChord_ab (by omega) hu_a h2)))
              exact hmk (u.val - 1) (HThreeB0 n - u.val) (by omega) (by omega) (by omega)
                (HThreeChord_ab_pred (by omega) (by omega) (by omega))
                (Or.inl ⟨by omega, by omega, by omega⟩)
        · by_cases hv_x : v.val < HThreeK n + HThreeK' n
          · exact hmk (u.val + 1) (HThreeK n + HThreeK' n) (by omega) (by omega) (by omega)
              (HThreeChord_x_bk (by omega) (by omega) rfl)
              (Or.inr ⟨by omega, by omega, by omega⟩)
          · by_cases hu_x : u.val < HThreeK n + HThreeK' n
            · by_cases hu_x1 : u.val = HThreeK n
              · exact hmk (HThreeK n - 1) (HThreeK n + 1) (by omega) (by omega) (by omega)
                  (HThreeChord_ak_x2 rfl rfl) (Or.inl ⟨by omega, by omega, by omega⟩)
              · have hv_gt : HThreeK n + HThreeK' n < v.val := by
                  by_contra hle
                  have hv_eq : v.val = HThreeK n + HThreeK' n := by omega
                  by_cases hu_last : u.val = HThreeK n + HThreeK' n - 1
                  · exact hnot (Or.inl (by omega))
                  · exact hnot (Or.inr (Or.inr (HThreeChord_x_bk (by omega) (by omega) hv_eq)))
                exact hmk (HThreeK n - 1) (HThreeK n + HThreeK' n) (by omega) (by omega) (by omega)
                  (HThreeChord_ab (by omega) (by omega) (by omega))
                  (Or.inl ⟨by omega, by omega, by omega⟩)
            · exact hmk (HThreeB0 n - (u.val + 1)) (u.val + 1) (by omega) (by omega) (by omega)
                (HThreeChord_ab (by omega) (by omega) (by omega))
                (Or.inl ⟨by omega, by omega, by omega⟩)

/-- `HThree n hn` is a maximal outerplanar graph of order `n` for every `n ≥ 10`. -/
theorem isMaximalOuterplanar_HThree {n : ℕ} (hn : 10 ≤ n) :
    IsMaximalOuterplanar (HThree n hn) := by
  rw [isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge]
  refine ⟨isOuterplanar_HThree hn, fun u v huv hnad hsup ↦ ?_⟩
  wlog hlt : u < v generalizing u v
  · have hswap : SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin n))) =
        SimpleGraph.fromEdgeSet {s(v, u)} := by rw [Sym2.eq_swap]
    rw [hswap] at hsup
    exact this v u huv.symm (fun h ↦ hnad h.symm) hsup ((lt_or_gt_of_ne huv).resolve_left hlt)
  have hcyc_sup : cycleGraph n ≤ HThree n hn ⊔ SimpleGraph.fromEdgeSet {s(u, v)} :=
    (cycleGraph_le_HThree hn).trans le_sup_left
  have hNC_sup : (HThree n hn ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).HasNoncrossingEdges :=
    hasNoncrossingEdges_of_cycleGraph_le_of_isOuterplanar (by omega) hcyc_sup hsup
  obtain ⟨x, y, hxy, hcr⟩ := exists_crossing_edge_HThree hn hlt hnad
  have hxy' : (HThree n hn ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y := Or.inl hxy
  have huv' : (HThree n hn ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
    Or.inr ⟨Set.mem_singleton _, huv⟩
  rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hNC_sup.not_adj_of_lt h1 h2 h3 hxy' huv'
  · exact hNC_sup.not_adj_of_lt h1 h2 h3 huv' hxy'

end HThreeConstruction

/-! ### Metric Coordinates and Exact Transmission of `a₀` -/

section HThreeMetricBase

/-- Layer coordinate (distance from `a₀`) on `H_{n,3}`. -/
@[expose] def HThreeLayer (n : ℕ) (u : Fin n) : ℕ :=
  if u.val = 0 then 0
  else if u.val < HThreeK n then u.val
  else if u.val < HThreeK n + HThreeK' n then HThreeK n
  else if u.val < HThreeB0 n then HThreeB0 n - u.val
  else if u.val < HThreeB0 n + HThreeK n - 1 then u.val + 1 - HThreeB0 n
  else n - u.val

/-- First `1`-Lipschitz signed coordinate `U` on `H_{n,3}`. -/
@[expose] def HThreeU (n : ℕ) (u : Fin n) : ℤ :=
  if u.val = 0 then 0
  else if u.val < HThreeK n then (u.val : ℤ)
  else if u.val = HThreeK n then (HThreeK n : ℤ)
  else if u.val < HThreeK n + HThreeK' n then (HThreeK n : ℤ) - 1
  else if u.val < HThreeB0 n then (HThreeB0 n : ℤ) - (u.val : ℤ) - 1
  else if u.val < HThreeB0 n + HThreeK n - 1 then -((u.val : ℤ) + 1 - (HThreeB0 n : ℤ))
  else -((n : ℤ) - (u.val : ℤ))

/-- Second `1`-Lipschitz signed coordinate `W` on `H_{n,3}`. -/
@[expose] def HThreeW (n : ℕ) (u : Fin n) : ℤ :=
  if u.val = 0 then -1
  else if u.val < HThreeK n then (u.val : ℤ) - 1
  else if u.val < HThreeK n + HThreeK' n then (HThreeK n : ℤ) - 1
  else if u.val < HThreeB0 n then (HThreeB0 n : ℤ) - (u.val : ℤ) - 1
  else if u.val < HThreeB0 n + HThreeK n - 1 then -((u.val : ℤ) + 1 - (HThreeB0 n : ℤ))
  else -((n : ℤ) - (u.val : ℤ)) - 1

lemma HThreeU_zero {n : ℕ} {u : Fin n} (h0 : u.val = 0) : HThreeU n u = 0 := by
  dsimp [HThreeU]; simp [h0]

lemma HThreeW_zero {n : ℕ} {u : Fin n} (h0 : u.val = 0) : HThreeW n u = -1 := by
  dsimp [HThreeW]; simp [h0]

lemma HThreeU_a_val {n : ℕ} {u : Fin n} (h0 : 0 < u.val) (h1 : u.val < HThreeK n) :
    HThreeU n u = (u.val : ℤ) := by
  dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeW_a_val {n : ℕ} {u : Fin n} (h0 : 0 < u.val) (h1 : u.val < HThreeK n) :
    HThreeW n u = (u.val : ℤ) - 1 := by
  dsimp [HThreeW]; split_ifs <;> omega

lemma HThreeU_x1_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n} (h : u.val = HThreeK n) :
    HThreeU n u = (HThreeK n : ℤ) := by
  have hk := three_le_HThreeK hn; dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeW_x_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n ≤ u.val) (h2 : u.val < HThreeK n + HThreeK' n) :
    HThreeW n u = (HThreeK n : ℤ) - 1 := by
  have hk := three_le_HThreeK hn; dsimp [HThreeW]; split_ifs <;> omega

lemma HThreeU_x_gt_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n < u.val) (h2 : u.val < HThreeK n + HThreeK' n) :
    HThreeU n u = (HThreeK n : ℤ) - 1 := by
  have hk := three_le_HThreeK hn; dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeU_b_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n + HThreeK' n ≤ u.val) (h2 : u.val < HThreeB0 n) :
    HThreeU n u = (HThreeB0 n : ℤ) - (u.val : ℤ) - 1 := by
  obtain ⟨hk, hkp1, _, _, _⟩ := HThree_params hn; dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeW_b_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n + HThreeK' n ≤ u.val) (h2 : u.val < HThreeB0 n) :
    HThreeW n u = (HThreeB0 n : ℤ) - (u.val : ℤ) - 1 := by
  obtain ⟨hk, hkp1, _, _, _⟩ := HThree_params hn; dsimp [HThreeW]; split_ifs <;> omega

lemma HThreeU_c_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n ≤ u.val) (h2 : u.val < HThreeB0 n + HThreeK n - 1) :
    HThreeU n u = -((u.val : ℤ) + 1 - (HThreeB0 n : ℤ)) := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeW_c_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n ≤ u.val) (h2 : u.val < HThreeB0 n + HThreeK n - 1) :
    HThreeW n u = -((u.val : ℤ) + 1 - (HThreeB0 n : ℤ)) := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeW]; split_ifs <;> omega

lemma HThreeU_d_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n + HThreeK n - 1 ≤ u.val) :
    HThreeU n u = -((n : ℤ) - (u.val : ℤ)) := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeU]; split_ifs <;> omega

lemma HThreeW_d_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n + HThreeK n - 1 ≤ u.val) :
    HThreeW n u = -((n : ℤ) - (u.val : ℤ)) - 1 := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeW]; split_ifs <;> omega

lemma HThreeU_b1 {n : ℕ} (hn : 10 ≤ n) : HThreeU n (HThree_b1 n hn) = 0 := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn
  have hv : (HThree_b1 n hn).val = HThreeB0 n - 1 := rfl
  rw [HThreeU_b_val hn (by omega) (by omega), hv]; omega

lemma HThreeW_b1 {n : ℕ} (hn : 10 ≤ n) : HThreeW n (HThree_b1 n hn) = 0 := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn
  have hv : (HThree_b1 n hn).val = HThreeB0 n - 1 := rfl
  rw [HThreeW_b_val hn (by omega) (by omega), hv]; omega

lemma HThreeU_b2 {n : ℕ} (hn : 10 ≤ n) : HThreeU n (HThree_b2 n hn) = 1 := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn
  have hv : (HThree_b2 n hn).val = HThreeB0 n - 2 := rfl
  rw [HThreeU_b_val hn (by omega) (by omega), hv]; omega

lemma HThreeW_b2 {n : ℕ} (hn : 10 ≤ n) : HThreeW n (HThree_b2 n hn) = 1 := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn
  have hv : (HThree_b2 n hn).val = HThreeB0 n - 2 := rfl
  rw [HThreeW_b_val hn (by omega) (by omega), hv]; omega

lemma HThreeU_sub_HThreeW_eq_zero_or_one {n : ℕ} (hn : 10 ≤ n) (v : Fin n) :
    HThreeU n v - HThreeW n v = 0 ∨ HThreeU n v - HThreeW n v = 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  have hvlt := v.isLt
  dsimp [HThreeU, HThreeW]
  split_ifs <;> omega

lemma HThreeW_bounds {n : ℕ} (hn : 10 ≤ n) (v : Fin n) :
    -((HThreeK n : ℤ) - 1) ≤ HThreeW n v ∧ HThreeW n v ≤ (HThreeK n : ℤ) - 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  have hvlt := v.isLt
  dsimp [HThreeW]
  split_ifs <;> omega

lemma HThreeLayer_zero {n : ℕ} {u : Fin n} (h0 : u.val = 0) : HThreeLayer n u = 0 := by
  dsimp [HThreeLayer]; simp [h0]

lemma HThreeLayer_a_val {n : ℕ} {u : Fin n} (h0 : 0 < u.val) (h1 : u.val < HThreeK n) :
    HThreeLayer n u = u.val := by
  dsimp [HThreeLayer]; split_ifs <;> omega

lemma HThreeLayer_x_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n ≤ u.val) (h2 : u.val < HThreeK n + HThreeK' n) :
    HThreeLayer n u = HThreeK n := by
  have hk := three_le_HThreeK hn; dsimp [HThreeLayer]; split_ifs <;> omega

lemma HThreeLayer_b_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeK n + HThreeK' n ≤ u.val) (h2 : u.val < HThreeB0 n) :
    HThreeLayer n u = HThreeB0 n - u.val := by
  obtain ⟨hk, hkp1, _, _, _⟩ := HThree_params hn; dsimp [HThreeLayer]; split_ifs <;> omega

lemma HThreeLayer_c_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n ≤ u.val) (h2 : u.val < HThreeB0 n + HThreeK n - 1) :
    HThreeLayer n u = u.val + 1 - HThreeB0 n := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeLayer]; split_ifs <;> omega

lemma HThreeLayer_d_val {n : ℕ} (hn : 10 ≤ n) {u : Fin n}
    (h1 : HThreeB0 n + HThreeK n - 1 ≤ u.val) :
    HThreeLayer n u = n - u.val := by
  obtain ⟨hk, hkp1, _, _, hB0⟩ := HThree_params hn; dsimp [HThreeLayer]; split_ifs <;> omega

lemma int_lipschitz_dist_le {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hlip : ∀ {x y : V}, G.Adj x y → (f x - f y).natAbs ≤ 1)
    {u v : V} (hconn : G.Connected) :
    (f u - f v).natAbs ≤ G.dist u v := by
  obtain ⟨W, hW⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← hW]
  clear hW
  induction W with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.length_cons]
    have h1 := hlip hab
    omega

lemma nat_lipschitz_dist_le {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (hlip : ∀ {x y : V}, G.Adj x y → ((f x : ℤ) - (f y : ℤ)).natAbs ≤ 1)
    {u v : V} (hconn : G.Connected) :
    ((f u : ℤ) - (f v : ℤ)).natAbs ≤ G.dist u v :=
  int_lipschitz_dist_le (fun x ↦ (f x : ℤ)) hlip hconn

lemma HThree_adj_lip_of_lt {n : ℕ} (hn : 10 ≤ n) (f : Fin n → ℤ)
    (hf : ∀ {x y : Fin n}, x.val < y.val →
      (y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = n - 1) ∨ HThreeChord n x.val y.val) →
      (f x - f y).natAbs ≤ 1)
    {x y : Fin n} (hadj : (HThree n hn).Adj x y) : (f x - f y).natAbs ≤ 1 := by
  wlog hlt : x.val < y.val generalizing x y
  · have hne : x.val ≠ y.val := fun h ↦ hadj.ne (Fin.ext h)
    have h := this hadj.symm (by omega)
    omega
  exact hf hlt ((HThree_adj_lt_iff hn hlt).mp hadj)

lemma HThreeLayer_lip {n : ℕ} (hn : 10 ≤ n) {x y : Fin n} (hadj : (HThree n hn).Adj x y) :
    ((HThreeLayer n x : ℤ) - (HThreeLayer n y : ℤ)).natAbs ≤ 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  refine HThree_adj_lip_of_lt hn (fun u ↦ (HThreeLayer n u : ℤ)) (fun {x y} _ h ↦ ?_) hadj
  have hx := x.isLt; have hy := y.isLt
  rcases h with hstep | ⟨h0, hl⟩ | hc
  · by_cases hx0 : x.val = 0
    · rw [HThreeLayer_zero hx0, HThreeLayer_a_val (by omega) (by omega)]; omega
    · by_cases hxa : x.val + 1 < HThreeK n
      · rw [HThreeLayer_a_val (by omega) (by omega), HThreeLayer_a_val (by omega) (by omega)]; omega
      · by_cases hxal : x.val < HThreeK n
        · rw [HThreeLayer_a_val (by omega) hxal, HThreeLayer_x_val hn (by omega) (by omega)]; omega
        · by_cases hxx : x.val + 1 < HThreeK n + HThreeK' n
          · rw [HThreeLayer_x_val hn (by omega) (by omega),
              HThreeLayer_x_val hn (by omega) (by omega)]; omega
          · by_cases hxxl : x.val < HThreeK n + HThreeK' n
            · rw [HThreeLayer_x_val hn (by omega) hxxl,
                HThreeLayer_b_val hn (by omega) (by omega)]; omega
            · by_cases hxb : x.val + 1 < HThreeB0 n
              · rw [HThreeLayer_b_val hn (by omega) (by omega),
                  HThreeLayer_b_val hn (by omega) (by omega)]; omega
              · by_cases hxbl : x.val < HThreeB0 n
                · rw [HThreeLayer_b_val hn (by omega) hxbl,
                    HThreeLayer_c_val hn (by omega) (by omega)]; omega
                · by_cases hxc : x.val + 1 < HThreeB0 n + HThreeK n - 1
                  · rw [HThreeLayer_c_val hn (by omega) (by omega),
                      HThreeLayer_c_val hn (by omega) (by omega)]; omega
                  · by_cases hxcl : x.val < HThreeB0 n + HThreeK n - 1
                    · rw [HThreeLayer_c_val hn (by omega) hxcl,
                        HThreeLayer_d_val hn (by omega)]; omega
                    · rw [HThreeLayer_d_val hn (by omega), HThreeLayer_d_val hn (by omega)]; omega
  · rw [HThreeLayer_zero h0, HThreeLayer_d_val hn (by omega)]; omega
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [HThreeLayer_zero h1, HThreeLayer_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_zero h1, HThreeLayer_c_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_a_val (by omega) h2, HThreeLayer_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_a_val (by omega) (by omega),
        HThreeLayer_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_a_val (by omega) (by omega),
        HThreeLayer_x_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_x_val hn (by omega) (by omega),
        HThreeLayer_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeLayer_c_val hn h1 (by omega), HThreeLayer_d_val hn (by omega)]; omega
    · rw [HThreeLayer_c_val hn (by omega) (by omega), HThreeLayer_d_val hn (by omega)]; omega

lemma HThreeU_lip {n : ℕ} (hn : 10 ≤ n) {x y : Fin n} (hadj : (HThree n hn).Adj x y) :
    (HThreeU n x - HThreeU n y).natAbs ≤ 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  refine HThree_adj_lip_of_lt hn (HThreeU n) (fun {x y} _ h ↦ ?_) hadj
  have hx := x.isLt; have hy := y.isLt
  rcases h with hstep | ⟨h0, hl⟩ | hc
  · by_cases hx0 : x.val = 0
    · rw [HThreeU_zero hx0, HThreeU_a_val (by omega) (by omega)]; omega
    · by_cases hxa : x.val + 1 < HThreeK n
      · rw [HThreeU_a_val (by omega) (by omega), HThreeU_a_val (by omega) (by omega)]; omega
      · by_cases hxal : x.val < HThreeK n
        · rw [HThreeU_a_val (by omega) hxal, HThreeU_x1_val hn (by omega)]; omega
        · by_cases hxx1 : x.val = HThreeK n
          · rw [HThreeU_x1_val hn hxx1, HThreeU_x_gt_val hn (by omega) (by omega)]; omega
          · by_cases hxx : x.val + 1 < HThreeK n + HThreeK' n
            · rw [HThreeU_x_gt_val hn (by omega) (by omega),
                HThreeU_x_gt_val hn (by omega) (by omega)]; omega
            · by_cases hxxl : x.val < HThreeK n + HThreeK' n
              · rw [HThreeU_x_gt_val hn (by omega) hxxl,
                  HThreeU_b_val hn (by omega) (by omega)]; omega
              · by_cases hxb : x.val + 1 < HThreeB0 n
                · rw [HThreeU_b_val hn (by omega) (by omega),
                    HThreeU_b_val hn (by omega) (by omega)]; omega
                · by_cases hxbl : x.val < HThreeB0 n
                  · rw [HThreeU_b_val hn (by omega) hxbl,
                      HThreeU_c_val hn (by omega) (by omega)]; omega
                  · by_cases hxc : x.val + 1 < HThreeB0 n + HThreeK n - 1
                    · rw [HThreeU_c_val hn (by omega) (by omega),
                        HThreeU_c_val hn (by omega) (by omega)]; omega
                    · by_cases hxcl : x.val < HThreeB0 n + HThreeK n - 1
                      · rw [HThreeU_c_val hn (by omega) hxcl, HThreeU_d_val hn (by omega)]; omega
                      · rw [HThreeU_d_val hn (by omega), HThreeU_d_val hn (by omega)]; omega
  · rw [HThreeU_zero h0, HThreeU_d_val hn (by omega)]; omega
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [HThreeU_zero h1, HThreeU_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_zero h1, HThreeU_c_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_a_val (by omega) h2, HThreeU_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_a_val (by omega) (by omega), HThreeU_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_a_val (by omega) (by omega), HThreeU_x_gt_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_x_gt_val hn (by omega) (by omega), HThreeU_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeU_c_val hn h1 (by omega), HThreeU_d_val hn (by omega)]; omega
    · rw [HThreeU_c_val hn (by omega) (by omega), HThreeU_d_val hn (by omega)]; omega

lemma HThreeW_lip {n : ℕ} (hn : 10 ≤ n) {x y : Fin n} (hadj : (HThree n hn).Adj x y) :
    (HThreeW n x - HThreeW n y).natAbs ≤ 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  refine HThree_adj_lip_of_lt hn (HThreeW n) (fun {x y} _ h ↦ ?_) hadj
  have hx := x.isLt; have hy := y.isLt
  rcases h with hstep | ⟨h0, hl⟩ | hc
  · by_cases hx0 : x.val = 0
    · rw [HThreeW_zero hx0, HThreeW_a_val (by omega) (by omega)]; omega
    · by_cases hxa : x.val + 1 < HThreeK n
      · rw [HThreeW_a_val (by omega) (by omega), HThreeW_a_val (by omega) (by omega)]; omega
      · by_cases hxal : x.val < HThreeK n
        · rw [HThreeW_a_val (by omega) hxal, HThreeW_x_val hn (by omega) (by omega)]; omega
        · by_cases hxx : x.val + 1 < HThreeK n + HThreeK' n
          · rw [HThreeW_x_val hn (by omega) (by omega),
              HThreeW_x_val hn (by omega) (by omega)]; omega
          · by_cases hxxl : x.val < HThreeK n + HThreeK' n
            · rw [HThreeW_x_val hn (by omega) hxxl,
                HThreeW_b_val hn (by omega) (by omega)]; omega
            · by_cases hxb : x.val + 1 < HThreeB0 n
              · rw [HThreeW_b_val hn (by omega) (by omega),
                  HThreeW_b_val hn (by omega) (by omega)]; omega
              · by_cases hxbl : x.val < HThreeB0 n
                · rw [HThreeW_b_val hn (by omega) hxbl,
                    HThreeW_c_val hn (by omega) (by omega)]; omega
                · by_cases hxc : x.val + 1 < HThreeB0 n + HThreeK n - 1
                  · rw [HThreeW_c_val hn (by omega) (by omega),
                      HThreeW_c_val hn (by omega) (by omega)]; omega
                  · by_cases hxcl : x.val < HThreeB0 n + HThreeK n - 1
                    · rw [HThreeW_c_val hn (by omega) hxcl, HThreeW_d_val hn (by omega)]; omega
                    · rw [HThreeW_d_val hn (by omega), HThreeW_d_val hn (by omega)]; omega
  · rw [HThreeW_zero h0, HThreeW_d_val hn (by omega)]; omega
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [HThreeW_zero h1, HThreeW_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_zero h1, HThreeW_c_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_a_val (by omega) h2, HThreeW_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_a_val (by omega) (by omega), HThreeW_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_a_val (by omega) (by omega), HThreeW_x_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_x_val hn (by omega) (by omega), HThreeW_b_val hn (by omega) (by omega)]; omega
    · rw [HThreeW_c_val hn h1 (by omega), HThreeW_d_val hn (by omega)]; omega
    · rw [HThreeW_c_val hn (by omega) (by omega), HThreeW_d_val hn (by omega)]; omega

lemma dist_HThree_adj_step {n : ℕ} (hn : 10 ≤ n) {u v w : Fin n}
    (hvw : (HThree n hn).Adj v w) :
    (HThree n hn).dist u w ≤ (HThree n hn).dist u v + 1 := by
  have htri := (HThree_connected hn).dist_triangle (u := u) (v := v) (w := w)
  have h1 : (HThree n hn).dist v w = 1 := (HThree n hn).dist_eq_one_iff_adj.mpr hvw
  omega

/-- Exact distance from `a₀` in `H_{n,3}` equals `HThreeLayer n u`. -/
lemma dist_HThree_a0 {n : ℕ} (hn : 10 ≤ n) (u : Fin n) :
    (HThree n hn).dist (HThree_a0 n hn) u = HThreeLayer n u := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  have hlb : HThreeLayer n u ≤ (HThree n hn).dist (HThree_a0 n hn) u := by
    have h0 : HThreeLayer n (HThree_a0 n hn) = 0 := by simp [HThreeLayer, HThree_a0]
    have h := nat_lipschitz_dist_le (HThreeLayer n) (HThreeLayer_lip hn) (HThree_connected hn)
      (u := HThree_a0 n hn) (v := u)
    rw [h0] at h
    omega
  refine le_antisymm ?_ hlb
  have ha : ∀ i (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_a0 n hn) ⟨i, by omega⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro _; simp [HThree_a0]
    | succ i ih =>
      intro hi
      have hstep : (HThree n hn).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
        (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl rfl)
      have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
      have := ih (by omega)
      omega
  have hb : ∀ i (hi1 : 1 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_a0 n hn) ⟨HThreeB0 n - i, by omega⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro hi1; omega
    | succ i ih =>
      intro _ hi
      rcases i with _ | i
      · have hadj : (HThree n hn).Adj (HThree_a0 n hn) ⟨HThreeB0 n - 1, by omega⟩ :=
          (HThree_adj_lt_iff hn (by dsimp [HThree_a0]; omega)).mpr
            (Or.inr (Or.inr (HThreeChord_a0_b1 rfl rfl)))
        exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj).le
      · have hstep : (HThree n hn).Adj ⟨HThreeB0 n - (i + 1), by omega⟩
            ⟨HThreeB0 n - (i + 1 + 1), by omega⟩ :=
          ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))).symm
        have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have hc : ∀ i (hi1 : 1 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_a0 n hn) ⟨HThreeB0 n - 1 + i, by omega⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro hi1; omega
    | succ i ih =>
      intro _ hi
      rcases i with _ | i
      · have hadj : (HThree n hn).Adj (HThree_a0 n hn) ⟨HThreeB0 n, by omega⟩ :=
          (HThree_adj_lt_iff hn (by dsimp [HThree_a0]; omega)).mpr
            (Or.inr (Or.inr (HThreeChord_a0_c1 rfl rfl)))
        have heq : (⟨HThreeB0 n - 1 + 1, by omega⟩ : Fin n) = ⟨HThreeB0 n, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
        exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj).le
      · have hstep : (HThree n hn).Adj ⟨HThreeB0 n - 1 + (i + 1), by omega⟩
            ⟨HThreeB0 n - 1 + (i + 1 + 1), by omega⟩ :=
          (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))
        have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have hd : ∀ i (hi1 : 1 ≤ i) (hi : i + 1 < HThreeK n),
      (HThree n hn).dist (HThree_a0 n hn) ⟨n - i, by omega⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro hi1; omega
    | succ i ih =>
      intro _ hi
      rcases i with _ | i
      · have hadj : (HThree n hn).Adj (HThree_a0 n hn) ⟨n - 1, by omega⟩ :=
          (HThree_adj_lt_iff hn (by dsimp [HThree_a0]; omega)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj).le
      · have hstep : (HThree n hn).Adj ⟨n - (i + 1), by omega⟩ ⟨n - (i + 1 + 1), by omega⟩ :=
          ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))).symm
        have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have hult := u.isLt
  dsimp [HThreeLayer]
  split_ifs with h0 ha_lt hx_lt hb_lt hc_lt
  · have hu : u = HThree_a0 n hn := Fin.ext h0
    rw [hu, SimpleGraph.dist_self]
  · simpa using ha u.val ha_lt
  · by_cases hx1 : u.val = HThreeK n
    · have hstep : (HThree n hn).Adj ⟨HThreeK n - 1, by omega⟩ u :=
        (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))
      have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
      have := ha (HThreeK n - 1) (by omega)
      omega
    · have hstep := HThree_adj_bk1_x hn (u := u) (by omega) hx_lt
      have hb_last := hb (HThreeK n - 1) (by omega) (by omega)
      have heq : (⟨HThreeB0 n - (HThreeK n - 1), by omega⟩ : Fin n) =
          ⟨HThreeK n + HThreeK' n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hb_last
      have := dist_HThree_adj_step hn (u := HThree_a0 n hn) hstep
      omega
  · have h := hb (HThreeB0 n - u.val) (by omega) (by omega)
    have heq : (⟨HThreeB0 n - (HThreeB0 n - u.val), by omega⟩ : Fin n) = u :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at h
  · have h := hc (u.val + 1 - HThreeB0 n) (by omega) (by omega)
    have heq : (⟨HThreeB0 n - 1 + (u.val + 1 - HThreeB0 n), by omega⟩ : Fin n) = u :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at h
  · have h := hd (n - u.val) (by omega) (by omega)
    have heq : (⟨n - (n - u.val), by omega⟩ : Fin n) = u :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at h

/-- Split a sum over `Fin n` into the six vertex blocks of `H_{n,3}`:
`a₀`, `a₁..a_{k-1}`, `x¹..x^{k'}`, `b₁..b_{k-1}`, `c₁..c_{k-1}`, `d₁..d_{k-2}`. -/
lemma sum_fin_HThree {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 10 ≤ n) (f : Fin n → α) :
    ∑ u : Fin n, f u =
      f ⟨0, by omega⟩ +
      (∑ i : Fin (HThreeK n - 1), f ⟨i.val + 1, by
        obtain ⟨hk, _, _, hne, _⟩ := HThree_params hn; have := i.isLt; omega⟩) +
      (∑ j : Fin (HThreeK' n), f ⟨HThreeK n + j.val, by
        obtain ⟨hk, _, _, hne, _⟩ := HThree_params hn; have := j.isLt; omega⟩) +
      (∑ i : Fin (HThreeK n - 1), f ⟨HThreeB0 n - 1 - i.val, by
        obtain ⟨hk, _, _, hne, hB0⟩ := HThree_params hn; have := i.isLt; omega⟩) +
      (∑ i : Fin (HThreeK n - 1), f ⟨HThreeB0 n + i.val, by
        obtain ⟨hk, _, _, hne, hB0⟩ := HThree_params hn; have := i.isLt; omega⟩) +
      (∑ i : Fin (HThreeK n - 2), f ⟨n - 1 - i.val, by
        have := three_le_HThreeK hn; have := i.isLt; omega⟩) := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  let g : ℕ → α := fun m ↦ if hm : m < n then f ⟨m, hm⟩ else 0
  have hsum_g : ∑ u : Fin n, f u = ∑ m ∈ Finset.range n, g m := by
    rw [← Fin.sum_univ_eq_sum_range (n := n) g]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [g, u.isLt]
  rw [hsum_g]
  have hn_split : n =
      1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1) + (HThreeK n - 1) + (HThreeK n - 2) := by
    omega
  conv_lhs =>
    rw [hn_split, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
  · simp [g, show 0 < n by omega]
  · rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (1 + i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    simp only [g, show 1 + i.val < n by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g (1 + (HThreeK n - 1) + j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    simp only [g, show 1 + (HThreeK n - 1) + j.val < n by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← Finset.sum_range_reflect (fun i ↦ g (1 + (HThreeK n - 1) + HThreeK' n + i)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    simp only [g, show 1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1 - 1 - i.val) < n by omega,
      ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← Fin.sum_univ_eq_sum_range
      (fun i ↦ g (1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1) + i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    simp only [g, show 1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1) + i.val < n by omega,
      ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← Finset.sum_range_reflect
        (fun i ↦ g (1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1) + (HThreeK n - 1) + i)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    simp only [g, show 1 + (HThreeK n - 1) + HThreeK' n + (HThreeK n - 1) + (HThreeK n - 1) +
        (HThreeK n - 2 - 1 - i.val) < n by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)

lemma sum_range_succ_nat (m : ℕ) :
    ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hmul : 2 * (m * (m + 1) / 2 + (m + 1)) = 2 * ((m + 1) * (m + 2) / 2) := by
      rw [Nat.mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul

/-- Exact transmission of `a₀` in `H_{n,3}`: `σ(a₀, H_{n,3}) = 2k² - 3k + 1 + k'k`. -/
theorem distWeight_HThree_a0 {n : ℕ} (hn : 10 ≤ n) :
    (HThree n hn).distWeight (HThree_a0 n hn) =
      2 * HThreeK n ^ 2 - 3 * HThreeK n + 1 + HThreeK' n * HThreeK n := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  rw [SimpleGraph.distWeight_def]
  simp_rw [dist_HThree_a0 hn]
  rw [sum_fin_HThree hn (HThreeLayer n)]
  have h0 : HThreeLayer n ⟨0, by omega⟩ = 0 := HThreeLayer_zero rfl
  have ha : ∑ i : Fin (HThreeK n - 1), HThreeLayer n ⟨i.val + 1, by have := i.isLt; omega⟩ =
      ∑ i ∈ Finset.range (HThreeK n - 1), (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeLayer_a_val (by dsimp; omega) (by dsimp; omega)]
  have hx : ∑ j : Fin (HThreeK' n), HThreeLayer n ⟨HThreeK n + j.val, by have := j.isLt; omega⟩ =
      HThreeK' n * HThreeK n := by
    calc ∑ j : Fin (HThreeK' n), HThreeLayer n ⟨HThreeK n + j.val, by have := j.isLt; omega⟩
        = ∑ _j : Fin (HThreeK' n), HThreeK n :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hj := j.isLt
            rw [HThreeLayer_x_val hn (by dsimp; omega) (by dsimp; omega)]
      _ = HThreeK' n * HThreeK n := by simp
  have hb : ∑ i : Fin (HThreeK n - 1),
      HThreeLayer n ⟨HThreeB0 n - 1 - i.val, by have := i.isLt; omega⟩ =
      ∑ i ∈ Finset.range (HThreeK n - 1), (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeLayer_b_val hn (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  have hc : ∑ i : Fin (HThreeK n - 1),
      HThreeLayer n ⟨HThreeB0 n + i.val, by have := i.isLt; omega⟩ =
      ∑ i ∈ Finset.range (HThreeK n - 1), (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeLayer_c_val hn (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  have hd : ∑ i : Fin (HThreeK n - 2),
      HThreeLayer n ⟨n - 1 - i.val, by have := i.isLt; omega⟩ =
      ∑ i ∈ Finset.range (HThreeK n - 2), (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeLayer_d_val hn (by dsimp; omega)]; dsimp; omega
  rw [h0, ha, hx, hb, hc, hd, sum_range_succ_nat, sum_range_succ_nat]
  have hd1 : 2 ∣ (HThreeK n - 1) * (HThreeK n - 1 + 1) :=
    (Nat.even_mul_succ_self (HThreeK n - 1)).two_dvd
  have hd2 : 2 ∣ (HThreeK n - 2) * (HThreeK n - 2 + 1) :=
    (Nat.even_mul_succ_self (HThreeK n - 2)).two_dvd
  set k := HThreeK n
  set kp := HThreeK' n
  have h1 : 2 * ((k - 1) * (k - 1 + 1) / 2) = (k - 1) * k := by
    rw [Nat.mul_div_cancel' hd1, show k - 1 + 1 = k by omega]
  have h2 : 2 * ((k - 2) * (k - 2 + 1) / 2) = (k - 2) * (k - 1) := by
    rw [Nat.mul_div_cancel' hd2, show k - 2 + 1 = k - 1 by omega]
  have h2eq : 2 * (0 + (k - 1) * (k - 1 + 1) / 2 + kp * k + (k - 1) * (k - 1 + 1) / 2 +
      (k - 1) * (k - 1 + 1) / 2 + (k - 2) * (k - 2 + 1) / 2) =
      2 * (2 * k ^ 2 - 3 * k + 1 + kp * k) := by
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega,
      show 3 * k ≤ 2 * k ^ 2 by nlinarith] at h1 h2 ⊢
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by decide) h2eq

/-- Exact average distance from `a₀` in `H_{n,3}` (repaired formula: `(n + 3)/8`, not
`(n + 5)/8`). -/
theorem avgDist_HThree_a0 {n : ℕ} (hn : 10 ≤ n) :
    avgDist (HThree n hn) (HThree_a0 n hn) =
      ((n : ℝ) + 3) / 8 +
        (match n % 4 with | 0 => 11 | 1 => 8 | 2 => 11 | _ => 12 : ℝ) /
          (8 * ((n : ℝ) - 1)) := by
  rw [avgDist_def, Fintype.card_fin, distWeight_HThree_a0 hn]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk_eq : HThreeK n = (n + 2) / 4 := rfl
  have hkp_eq : HThreeK' n = n + 4 - 4 * HThreeK n := rfl
  have hk3 := three_le_HThreeK hn
  have hge : 3 * HThreeK n ≤ 2 * HThreeK n ^ 2 := by nlinarith
  have hcast_gen : ∀ m : ℕ,
      ((2 * HThreeK n ^ 2 - 3 * HThreeK n + 1 + m * HThreeK n : ℕ) : ℝ) =
        2 * (HThreeK n : ℝ) ^ 2 + ((m : ℝ) - 3) * (HThreeK n : ℝ) + 1 := fun m ↦ by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hge]; push_cast; ring
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · have hn_eq : n = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 4 := by omega
    rw [hr, hkp, hcast_gen 4]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n = 4 * HThreeK n + 1 := by omega
    have hkp : HThreeK' n = 5 := by omega
    rw [hr, hkp, hcast_gen 5]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) + 1 := by exact_mod_cast hn_eq
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n + 2 = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 2 := by omega
    rw [hr, hkp, hcast_gen 2]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) - 2 := by
      have hR : (n : ℝ) + 2 = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
      linarith
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n + 1 = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 3 := by omega
    rw [hr, hkp, hcast_gen 3]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) - 1 := by
      have hR : (n : ℝ) + 1 = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
      linarith
    field_simp [hden]; rw [hnR]; ring

end HThreeMetricBase

end Papers.arxiv_2508_10077
