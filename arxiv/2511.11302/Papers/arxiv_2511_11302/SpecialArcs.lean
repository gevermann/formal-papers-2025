module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.NicePartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Two Vertex-Disjoint Special Arcs

Formalizes Lemma 4.4 of *Ore-type condition for antidirected
Hamilton cycles in oriented graphs* (`arXiv:2511.11302`): if an `n`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3n + 2) / 4` admits a `(δ, K)`-nice partition `(A, B, C, D_part)` in the hierarchy
`0 < 1/n ≪ δ ≪ 1`, then `D` contains at least two vertex-disjoint special arcs for
`(A, B, C, D_part)`.

## Main declarations

- `Papers.arxiv_2511_11302.exists_disjoint_specialArcs`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4: `exists_disjoint_specialArcs`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2511_11302

/-! ### Section 1: Existence of Two Vertex-Disjoint Special Arcs (Lemma 4.4) -/

section SpecialArcs

private lemma disjoint_pair_of_ne {V : Type*} [DecidableEq V] {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset V) ({c, d} : Finset V) := by
  rw [disjoint_left]
  intro w hw1 hw2
  simp only [mem_insert, mem_singleton] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction

private lemma specialArc_structure_of_no_disjoint {V : Type*} [DecidableEq V]
    [Nonempty V] {D : Digraph V} (hD : D.IsOriented) (A B C D_part : Finset V)
    (hno : ∀ u₁ v₁ u₂ v₂ : V,
      IsSpecialArc D A B C D_part u₁ v₁ → IsSpecialArc D A B C D_part u₂ v₂ →
      Disjoint ({u₁, v₁} : Finset V) ({u₂, v₂} : Finset V) → False) :
    (∃ X : Finset V, #X ≤ 1 ∧
      ∀ u v : V, IsSpecialArc D A B C D_part u v → u ∈ X ∨ v ∈ X) ∨
    (∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (IsSpecialArc D A B C D_part x y ∨ IsSpecialArc D A B C D_part y x) ∧
      (IsSpecialArc D A B C D_part y z ∨ IsSpecialArc D A B C D_part z y) ∧
      (IsSpecialArc D A B C D_part x z ∨ IsSpecialArc D A B C D_part z x) ∧
      ∀ u v : V, IsSpecialArc D A B C D_part u v →
        u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V)) := by
  classical
  by_cases hsingle : ∃ x : V, ∀ u v : V, IsSpecialArc D A B C D_part u v → u = x ∨ v = x
  · obtain ⟨x, hx⟩ := hsingle
    exact Or.inl ⟨{x}, by simp, fun u v hsp ↦ by simpa using hx u v hsp⟩
  push Not at hsingle
  have hex0 : ∃ u v : V, IsSpecialArc D A B C D_part u v := by
    by_contra hemp; push Not at hemp
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨u, v, hsp, _⟩ := hsingle v₀
    exact hemp u v hsp
  obtain ⟨x, y, hxy_sp⟩ := hex0
  have hxy_ne : x ≠ y := fun h ↦ hD.isLoopless x (h ▸ hxy_sp.1)
  obtain ⟨u₂, v₂, h2_sp, h2_not_x⟩ := hsingle x
  have h2_hit_y : u₂ = y ∨ v₂ = y := by
    by_contra hny; push Not at hny
    exact hno x y u₂ v₂ hxy_sp h2_sp
      (disjoint_pair_of_ne (Ne.symm h2_not_x.1) (Ne.symm h2_not_x.2)
        (Ne.symm hny.1) (Ne.symm hny.2))
  have h2_ne : u₂ ≠ v₂ := fun h ↦ hD.isLoopless u₂ (h ▸ h2_sp.1)
  obtain ⟨z, hyz_sp, hxz_ne, hyz_ne⟩ :
      ∃ z : V, (IsSpecialArc D A B C D_part y z ∨ IsSpecialArc D A B C D_part z y) ∧
        x ≠ z ∧ y ≠ z := by
    rcases h2_hit_y with rfl | rfl
    · exact ⟨v₂, Or.inl h2_sp, Ne.symm h2_not_x.2, h2_ne⟩
    · exact ⟨u₂, Or.inr h2_sp, Ne.symm h2_not_x.1, h2_ne.symm⟩
  obtain ⟨u₃, v₃, h3_sp, h3_not_y⟩ := hsingle y
  have h3_hit_x : u₃ = x ∨ v₃ = x := by
    by_contra hnx; push Not at hnx
    exact hno x y u₃ v₃ hxy_sp h3_sp
      (disjoint_pair_of_ne (Ne.symm hnx.1) (Ne.symm hnx.2)
        (Ne.symm h3_not_y.1) (Ne.symm h3_not_y.2))
  have h3_hit_z : u₃ = z ∨ v₃ = z := by
    by_contra hnz; push Not at hnz
    rcases hyz_sp with hyz | hzy
    · exact hno y z u₃ v₃ hyz h3_sp
        (disjoint_pair_of_ne (Ne.symm h3_not_y.1) (Ne.symm h3_not_y.2)
          (Ne.symm hnz.1) (Ne.symm hnz.2))
    · exact hno z y u₃ v₃ hzy h3_sp
        (disjoint_pair_of_ne (Ne.symm hnz.1) (Ne.symm hnz.2)
          (Ne.symm h3_not_y.1) (Ne.symm h3_not_y.2))
  have hxz_sp : IsSpecialArc D A B C D_part x z ∨ IsSpecialArc D A B C D_part z x := by
    rcases h3_hit_x with rfl | rfl <;> rcases h3_hit_z with rfl | rfl
    · exact (hxz_ne rfl).elim
    · exact Or.inl h3_sp
    · exact Or.inr h3_sp
    · exact (hxz_ne rfl).elim
  refine Or.inr ⟨x, y, z, hxy_ne, hyz_ne, hxz_ne, Or.inl hxy_sp, hyz_sp, hxz_sp, fun u v huv ↦ ?_⟩
  have hit_xy : (u = x ∨ u = y) ∨ (v = x ∨ v = y) := by
    by_contra hno1; push Not at hno1
    exact hno x y u v hxy_sp huv
      (disjoint_pair_of_ne (Ne.symm hno1.1.1) (Ne.symm hno1.2.1)
        (Ne.symm hno1.1.2) (Ne.symm hno1.2.2))
  have hit_yz : (u = y ∨ u = z) ∨ (v = y ∨ v = z) := by
    by_contra hno1; push Not at hno1
    rcases hyz_sp with hyz | hzy
    · exact hno y z u v hyz huv
        (disjoint_pair_of_ne (Ne.symm hno1.1.1) (Ne.symm hno1.2.1)
          (Ne.symm hno1.1.2) (Ne.symm hno1.2.2))
    · exact hno z y u v hzy huv
        (disjoint_pair_of_ne (Ne.symm hno1.1.2) (Ne.symm hno1.2.2)
          (Ne.symm hno1.1.1) (Ne.symm hno1.2.1))
  have hit_xz : (u = x ∨ u = z) ∨ (v = x ∨ v = z) := by
    by_contra hno1; push Not at hno1
    rcases hxz_sp with hxz | hzx
    · exact hno x z u v hxz huv
        (disjoint_pair_of_ne (Ne.symm hno1.1.1) (Ne.symm hno1.2.1)
          (Ne.symm hno1.1.2) (Ne.symm hno1.2.2))
    · exact hno z x u v hzx huv
        (disjoint_pair_of_ne (Ne.symm hno1.1.2) (Ne.symm hno1.2.2)
          (Ne.symm hno1.1.1) (Ne.symm hno1.2.1))
  simp only [mem_insert, mem_singleton]
  refine ⟨?_, ?_⟩
  · by_contra hu
    have hux : u ≠ x := fun h ↦ hu (Or.inl h)
    have huy : u ≠ y := fun h ↦ hu (Or.inr (Or.inl h))
    have huz : u ≠ z := fun h ↦ hu (Or.inr (Or.inr h))
    exact (hit_xy.resolve_left (Or.rec hux huy)).elim
      (fun hvx ↦ (hit_yz.resolve_left (Or.rec huy huz)).elim
        (fun hvy ↦ hxy_ne (hvx.symm.trans hvy))
        (fun hvz ↦ hxz_ne (hvx.symm.trans hvz)))
      (fun hvy ↦ (hit_xz.resolve_left (Or.rec hux huz)).elim
        (fun hvx ↦ hxy_ne (hvx.symm.trans hvy))
        (fun hvz ↦ hyz_ne (hvy.symm.trans hvz)))
  · by_contra hv
    have hvx : v ≠ x := fun h ↦ hv (Or.inl h)
    have hvy : v ≠ y := fun h ↦ hv (Or.inr (Or.inl h))
    have hvz : v ≠ z := fun h ↦ hv (Or.inr (Or.inr h))
    exact (hit_xy.resolve_right (Or.rec hvx hvy)).elim
      (fun hux ↦ (hit_yz.resolve_right (Or.rec hvy hvz)).elim
        (fun huy ↦ hxy_ne (hux.symm.trans huy))
        (fun huz ↦ hxz_ne (hux.symm.trans huz)))
      (fun huy ↦ (hit_xz.resolve_right (Or.rec hvx hvz)).elim
        (fun hux ↦ hxy_ne (hux.symm.trans huy))
        (fun huz ↦ hyz_ne (huy.symm.trans huz)))

/-- **Two vertex-disjoint special arcs (Lemma 4.4)**:
given `K ≥ 0`, for sufficiently small `δ > 0` (`δ ≪ 1`) and sufficiently large `n`, any `n`-vertex
oriented graph `D` with `σ_{+-}(D) ≥ (3n + 2) / 4` and a `(δ, K)`-nice partition `(A, B, C, D_part)`
contains at least two vertex-disjoint special arcs. -/
theorem exists_disjoint_specialArcs {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ n₀ : ℕ, 10 ≤ n₀ ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
          D.IsOriented → n₀ ≤ Fintype.card V →
          (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
          ∀ {A B C D_part : Finset V},
            IsNicePartition D δ K A B C D_part →
            ∃ u₁ v₁ u₂ v₂ : V,
              IsSpecialArc D A B C D_part u₁ v₁ ∧
              IsSpecialArc D A B C D_part u₂ v₂ ∧
              Disjoint ({u₁, v₁} : Finset V) ({u₂, v₂} : Finset V) := by
  let δ₀ : ℝ := 1 / (16 * (K + 1))
  refine ⟨δ₀, by positivity, fun {δ} hδ0 hδδ₀ ↦ ?_⟩
  refine ⟨40, by omega, fun {V} _ _ D hD hn₀ hore {A B C D_part} hnice ↦ ?_⟩
  by_contra hno_ex; push Not at hno_ex
  have hP := hnice.part
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge40 : 40 ≤ Fintype.card V := hn₀
  have hn40 : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn_ge40
  have hKδ : K * δ ≤ 1 / 16 := by
    have hpos : (0 : ℝ) < K + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hδδ₀ hpos.le
    dsimp only [δ₀] at h1
    have heq : (K + 1) * (1 / (16 * (K + 1))) = 1 / 16 := by
      rw [one_div, mul_inv, mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one, one_div]
    nlinarith
  have hB_bounds := abs_le.mp hnice.card_B_close
  have hD_bounds := abs_le.mp hnice.card_D_close
  have hAC_bounds := abs_le.mp hnice.card_AC_close
  have hB_ge6 : 6 ≤ #B := by
    have h1 : (#B : ℝ) ≥ n / 4 - K * δ * n := by linarith [hB_bounds.1]
    have h2 : K * δ * n ≤ n / 16 := by
      have : K * δ * n = (K * δ) * n := by ring
      nlinarith [hn40]
    have h3 : (6 : ℝ) ≤ (#B : ℝ) := by nlinarith [hn40]
    exact Nat.cast_le.mp h3
  have hD_ge6 : 6 ≤ #D_part := by
    have h1 : (#D_part : ℝ) ≥ n / 4 - K * δ * n := by linarith [hD_bounds.1]
    have h2 : K * δ * n ≤ n / 16 := by
      have : K * δ * n = (K * δ) * n := by ring
      nlinarith [hn40]
    have h3 : (6 : ℝ) ≤ (#D_part : ℝ) := by nlinarith [hn40]
    exact Nat.cast_le.mp h3
  have hC_ge6 : 6 ≤ #C := by
    have h1 : (#A : ℝ) + (#C : ℝ) ≥ n / 2 - K * δ * n := by linarith [hAC_bounds.1]
    have hAC : (#A : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr hnice.card_A_le_C
    have h2 : K * δ * n ≤ n / 16 := by
      have : K * δ * n = (K * δ) * n := by ring
      nlinarith [hn40]
    have h3 : (6 : ℝ) ≤ (#C : ℝ) := by nlinarith [hn40]
    exact Nat.cast_le.mp h3
  have hore_nat : 3 * Fintype.card V + 2 ≤ 4 * oreSum D := by
    have h1 : (3 * (Fintype.card V : ℝ) + 2) ≤ 4 * (oreSum D : ℝ) := by linarith
    exact_mod_cast h1
  have htot_nat : #A + #B + #C + #D_part = Fintype.card V := hP.card_sum
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases specialArc_structure_of_no_disjoint hD A B C D_part hno_ex with
    ⟨X, hX_le1, hX_cover⟩ | ⟨x, y, z, hxy, hyz, hxz, hxy_sp, hyz_sp, hxz_sp, hT_cover⟩
  · -- Case 2: All special arcs are incident to `X` (`#X ≤ 1`)
    let A' := A \ X
    let B' := B \ X
    let C' := C \ X
    let D' := D_part \ X
    have hX_sub : X ⊆ A ∪ B ∪ C ∪ D_part := by rw [hP.union_eq]; exact subset_univ X
    have hcard_prime : #A' + #B' + #C' + #D' + #X = Fintype.card V := by
      have hsplit : #(A ∪ B ∪ C ∪ D_part) = #((A ∪ B ∪ C ∪ D_part) \ X) + #X :=
        (card_sdiff_add_card_eq_card hX_sub).symm
      have hsdiff_eq : (A ∪ B ∪ C ∪ D_part) \ X = A' ∪ B' ∪ C' ∪ D' := by
        ext v; simp only [A', B', C', D', mem_sdiff, mem_union]; tauto
      have hd1 : Disjoint A' B' :=
        disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_AB)
      have hd2 : Disjoint (A' ∪ B') C' :=
        disjoint_union_left.mpr
          ⟨disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_AC),
           disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_BC)⟩
      have hd3 : Disjoint (A' ∪ B' ∪ C') D' :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_AD),
           disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_BD)⟩,
          disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hP.disj_CD)⟩
      rw [hsdiff_eq, hP.union_eq, card_univ, card_union_of_disjoint hd3,
        card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hsplit
      exact hsplit.symm
    have hB'_ge5 : 5 ≤ #B' := by have := le_card_sdiff X B; dsimp [B']; omega
    have hC'_ge5 : 5 ≤ #C' := by have := le_card_sdiff X C; dsimp [C']; omega
    have hD'_ge5 : 5 ≤ #D' := by have := le_card_sdiff X D_part; dsimp [D']; omega
    have hno_sp_prime : ∀ u v : V, u ∉ X → v ∉ X →
        ¬ IsSpecialArc D A B C D_part u v := fun u v hu hv hsp ↦ by
      rcases hX_cover u v hsp with h | h <;> contradiction
    by_cases hA'_empty : A' = ∅
    · -- Subcase 2b: `A' = ∅`
      have hA'0 : #A' = 0 := card_eq_zero.mpr hA'_empty
      have hB'_le : 4 * #B' ≤ Fintype.card V - 2 := by
        obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := one_lt_card.mp (by omega : 1 < #B')
        have hb₁_notX : b₁ ∉ X := (mem_sdiff.mp hb₁).2
        have hb₂_notX : b₂ ∉ X := (mem_sdiff.mp hb₂).2
        have hb₁B : b₁ ∈ B := (mem_sdiff.mp hb₁).1
        have hb₂B : b₂ ∈ B := (mem_sdiff.mp hb₂).1
        have h12 : ¬ D.Adj b₁ b₂ := fun h ↦
          hno_sp_prime b₁ b₂ hb₁_notX hb₂_notX
            ⟨h, Or.inr ⟨mem_union_left _ hb₁B, mem_union_right _ hb₂B⟩⟩
        have h21 : ¬ D.Adj b₂ b₁ := fun h ↦
          hno_sp_prime b₂ b₁ hb₂_notX hb₁_notX
            ⟨h, Or.inr ⟨mem_union_left _ hb₂B, mem_union_right _ hb₁B⟩⟩
        have hdeg_b : ∀ b ∈ B', D.outDegree b + D.inDegree b ≤ Fintype.card V - #B' := by
          intro b hb
          have hb_notX : b ∉ X := (mem_sdiff.mp hb).2
          have hbB : b ∈ B := (mem_sdiff.mp hb).1
          have hdisj : Disjoint (outNeighborsIn D b univ) (inNeighborsIn D b univ) :=
            disjoint_left.mpr fun w h1 h2 ↦
              hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
          have hsub : outNeighborsIn D b univ ∪ inNeighborsIn D b univ ⊆ univ \ B' := by
            intro w hw
            rw [mem_sdiff]
            refine ⟨mem_univ w, fun hwB' ↦ ?_⟩
            rcases mem_union.mp hw with h1 | h2
            · exact hno_sp_prime b w hb_notX (mem_sdiff.mp hwB').2
                ⟨(mem_outNeighborsIn_iff.mp h1).2,
                 Or.inr ⟨mem_union_left _ hbB, mem_union_right _ (mem_sdiff.mp hwB').1⟩⟩
            · exact hno_sp_prime w b (mem_sdiff.mp hwB').2 hb_notX
                ⟨(mem_inNeighborsIn_iff.mp h2).2,
                 Or.inr ⟨mem_union_left _ (mem_sdiff.mp hwB').1, mem_union_right _ hbB⟩⟩
          rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
          have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
          rw [card_sdiff_of_subset (subset_univ B'), card_univ] at h1
          exact h1
        have ho1 := oreSum_le hb12 h12
        have ho2 := oreSum_le hb12.symm h21
        have hd1 := hdeg_b b₁ hb₁
        have hd2 := hdeg_b b₂ hb₂
        omega
      have hD'_le : 4 * #D' ≤ Fintype.card V - 2 := by
        obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := one_lt_card.mp (by omega : 1 < #D')
        have hd₁_notX : d₁ ∉ X := (mem_sdiff.mp hd₁).2
        have hd₂_notX : d₂ ∉ X := (mem_sdiff.mp hd₂).2
        have hd₁D : d₁ ∈ D_part := (mem_sdiff.mp hd₁).1
        have hd₂D : d₂ ∈ D_part := (mem_sdiff.mp hd₂).1
        have h12 : ¬ D.Adj d₁ d₂ := fun h ↦
          hno_sp_prime d₁ d₂ hd₁_notX hd₂_notX
            ⟨h, Or.inl ⟨mem_union_right _ hd₁D, mem_union_right _ hd₂D⟩⟩
        have h21 : ¬ D.Adj d₂ d₁ := fun h ↦
          hno_sp_prime d₂ d₁ hd₂_notX hd₁_notX
            ⟨h, Or.inl ⟨mem_union_right _ hd₂D, mem_union_right _ hd₁D⟩⟩
        have hdeg_d : ∀ d ∈ D', D.outDegree d + D.inDegree d ≤ Fintype.card V - #D' := by
          intro d hd
          have hd_notX : d ∉ X := (mem_sdiff.mp hd).2
          have hdD : d ∈ D_part := (mem_sdiff.mp hd).1
          have hdisj : Disjoint (outNeighborsIn D d univ) (inNeighborsIn D d univ) :=
            disjoint_left.mpr fun w h1 h2 ↦
              hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
          have hsub : outNeighborsIn D d univ ∪ inNeighborsIn D d univ ⊆ univ \ D' := by
            intro w hw
            rw [mem_sdiff]
            refine ⟨mem_univ w, fun hwD' ↦ ?_⟩
            rcases mem_union.mp hw with h1 | h2
            · exact hno_sp_prime d w hd_notX (mem_sdiff.mp hwD').2
                ⟨(mem_outNeighborsIn_iff.mp h1).2,
                 Or.inl ⟨mem_union_right _ hdD, mem_union_right _ (mem_sdiff.mp hwD').1⟩⟩
            · exact hno_sp_prime w d (mem_sdiff.mp hwD').2 hd_notX
                ⟨(mem_inNeighborsIn_iff.mp h2).2,
                 Or.inl ⟨mem_union_right _ (mem_sdiff.mp hwD').1, mem_union_right _ hdD⟩⟩
          rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
          have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
          rw [card_sdiff_of_subset (subset_univ D'), card_univ] at h1
          exact h1
        have ho1 := oreSum_le hd12 h12
        have ho2 := oreSum_le hd12.symm h21
        have hd1 := hdeg_d d₁ hd₁
        have hd2 := hdeg_d d₂ hd₂
        omega
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #B')
      obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #C')
      obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < #D')
      have hb_notX : b ∉ X := (mem_sdiff.mp hb).2
      have hc_notX : c ∉ X := (mem_sdiff.mp hc).2
      have hd_notX : d ∉ X := (mem_sdiff.mp hd).2
      have hbB : b ∈ B := (mem_sdiff.mp hb).1
      have hcC : c ∈ C := (mem_sdiff.mp hc).1
      have hdD : d ∈ D_part := (mem_sdiff.mp hd).1
      have hdc_not : ¬ D.Adj d c := fun h ↦
        hno_sp_prime d c hd_notX hc_notX ⟨h, Or.inl ⟨mem_union_right _ hdD, mem_union_left _ hcC⟩⟩
      have hcb_not : ¬ D.Adj c b := fun h ↦
        hno_sp_prime c b hc_notX hb_notX ⟨h, Or.inr ⟨mem_union_right _ hcC, mem_union_right _ hbB⟩⟩
      have hdc_ne : d ≠ c := fun h ↦ disjoint_left.mp hP.disj_CD hcC (h ▸ hdD)
      have hcb_ne : c ≠ b := fun h ↦ disjoint_left.mp hP.disj_BC hbB (h ▸ hcC)
      have ho1 := oreSum_le hdc_ne hdc_not
      have ho2 := oreSum_le hcb_ne hcb_not
      have hd_out_le : D.outDegree d ≤ #B' + #X := by
        have hsub : outNeighborsIn D d univ ⊆ B' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, hwX⟩)
            have hdw : D.Adj d w := (mem_outNeighborsIn_iff.mp hw).2
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · have : w ∈ A' := mem_sdiff.mpr ⟨hwA, hwX⟩
              rw [hA'_empty] at this; exact (notMem_empty _ this).elim
            · exact hwB
            · exact (hno_sp_prime d w hd_notX hwX
                ⟨hdw, Or.inl ⟨mem_union_right _ hdD, mem_union_left _ hwC⟩⟩).elim
            · exact (hno_sp_prime d w hd_notX hwX
                ⟨hdw, Or.inl ⟨mem_union_right _ hdD, mem_union_right _ hwD⟩⟩).elim
        rw [← outDegreeIn_univ, outDegreeIn_def]
        exact (card_le_card hsub).trans (card_union_le B' X)
      have hb_in_le : D.inDegree b ≤ #D' + #X := by
        have hsub : inNeighborsIn D b univ ⊆ D' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, hwX⟩)
            have hwb : D.Adj w b := (mem_inNeighborsIn_iff.mp hw).2
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · have : w ∈ A' := mem_sdiff.mpr ⟨hwA, hwX⟩
              rw [hA'_empty] at this; exact (notMem_empty _ this).elim
            · exact (hno_sp_prime w b hwX hb_notX
                ⟨hwb, Or.inr ⟨mem_union_left _ hwB, mem_union_right _ hbB⟩⟩).elim
            · exact (hno_sp_prime w b hwX hb_notX
                ⟨hwb, Or.inr ⟨mem_union_right _ hwC, mem_union_right _ hbB⟩⟩).elim
            · exact hwD
        rw [← inDegreeIn_univ, inDegreeIn_def]
        exact (card_le_card hsub).trans (card_union_le D' X)
      have hc_tot_le : D.outDegree c + D.inDegree c ≤ #B' + (#C' - 1) + #D' + #X := by
        have hdisj : Disjoint (outNeighborsIn D c univ) (inNeighborsIn D c univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D c univ ∪ inNeighborsIn D c univ ⊆
            B' ∪ C'.erase c ∪ D' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ ?_
            have hadj : D.Adj c w ∨ D.Adj w c := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
              · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
            have hwc_ne : w ≠ c := by
              rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · have : w ∈ A' := mem_sdiff.mpr ⟨hwA, hwX⟩
              rw [hA'_empty] at this; exact (notMem_empty _ this).elim
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hwB, hwX⟩))
            · exact mem_union_left _ (mem_union_right _
                (mem_erase.mpr ⟨hwc_ne, mem_sdiff.mpr ⟨hwC, hwX⟩⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwD, hwX⟩)
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(B' ∪ C'.erase c ∪ D' ∪ X) ≤ #B' + #(C'.erase c) + #D' + #X :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        rw [card_erase_of_mem hc] at h2
        omega
      omega
    · -- Subcase 2a: `A'.Nonempty`
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hA'_empty
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #B')
      obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #C')
      obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < #D')
      have ha_notX : a ∉ X := (mem_sdiff.mp ha).2
      have hb_notX : b ∉ X := (mem_sdiff.mp hb).2
      have hc_notX : c ∉ X := (mem_sdiff.mp hc).2
      have hd_notX : d ∉ X := (mem_sdiff.mp hd).2
      have haA : a ∈ A := (mem_sdiff.mp ha).1
      have hbB : b ∈ B := (mem_sdiff.mp hb).1
      have hcC : c ∈ C := (mem_sdiff.mp hc).1
      have hdD : d ∈ D_part := (mem_sdiff.mp hd).1
      have had_not : ¬ D.Adj a d := fun h ↦
        hno_sp_prime a d ha_notX hd_notX ⟨h, Or.inl ⟨mem_union_left _ haA, mem_union_right _ hdD⟩⟩
      have hdc_not : ¬ D.Adj d c := fun h ↦
        hno_sp_prime d c hd_notX hc_notX ⟨h, Or.inl ⟨mem_union_right _ hdD, mem_union_left _ hcC⟩⟩
      have hcb_not : ¬ D.Adj c b := fun h ↦
        hno_sp_prime c b hc_notX hb_notX ⟨h, Or.inr ⟨mem_union_right _ hcC, mem_union_right _ hbB⟩⟩
      have hba_not : ¬ D.Adj b a := fun h ↦
        hno_sp_prime b a hb_notX ha_notX ⟨h, Or.inr ⟨mem_union_left _ hbB, mem_union_left _ haA⟩⟩
      have had_ne : a ≠ d := fun h ↦ disjoint_left.mp hP.disj_AD haA (h ▸ hdD)
      have hdc_ne : d ≠ c := fun h ↦ disjoint_left.mp hP.disj_CD hcC (h ▸ hdD)
      have hcb_ne : c ≠ b := fun h ↦ disjoint_left.mp hP.disj_BC hbB (h ▸ hcC)
      have hba_ne : b ≠ a := fun h ↦ disjoint_left.mp hP.disj_AB haA (h ▸ hbB)
      have ho1 := oreSum_le had_ne had_not
      have ho2 := oreSum_le hdc_ne hdc_not
      have ho3 := oreSum_le hcb_ne hcb_not
      have ho4 := oreSum_le hba_ne hba_not
      have ha_tot : D.outDegree a + D.inDegree a ≤ (#A' - 1) + #B' + #D' + #X := by
        have hdisj : Disjoint (outNeighborsIn D a univ) (inNeighborsIn D a univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D a univ ∪ inNeighborsIn D a univ ⊆
            A'.erase a ∪ B' ∪ D' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ ?_
            have hadj : D.Adj a w ∨ D.Adj w a := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
              · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
            have hwa_ne : w ≠ a := by
              rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · exact mem_union_left _ (mem_union_left _
                (mem_erase.mpr ⟨hwa_ne, mem_sdiff.mpr ⟨hwA, hwX⟩⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hwB, hwX⟩))
            · exfalso
              rcases hadj with haw | hwa
              · exact hno_sp_prime a w ha_notX hwX
                  ⟨haw, Or.inl ⟨mem_union_left _ haA, mem_union_left _ hwC⟩⟩
              · exact hno_sp_prime w a hwX ha_notX
                  ⟨hwa, Or.inr ⟨mem_union_right _ hwC, mem_union_left _ haA⟩⟩
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwD, hwX⟩)
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(A'.erase a ∪ B' ∪ D' ∪ X) ≤ #(A'.erase a) + #B' + #D' + #X :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        rw [card_erase_of_mem ha] at h2
        omega
      have hb_tot : D.outDegree b + D.inDegree b ≤ #A' + #C' + #D' + #X := by
        have hdisj : Disjoint (outNeighborsIn D b univ) (inNeighborsIn D b univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D b univ ∪ inNeighborsIn D b univ ⊆ A' ∪ C' ∪ D' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ ?_
            have hadj : D.Adj b w ∨ D.Adj w b := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
              · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hwA, hwX⟩))
            · exfalso
              rcases hadj with hbw | hwb
              · exact hno_sp_prime b w hb_notX hwX
                  ⟨hbw, Or.inr ⟨mem_union_left _ hbB, mem_union_right _ hwB⟩⟩
              · exact hno_sp_prime w b hwX hb_notX
                  ⟨hwb, Or.inr ⟨mem_union_left _ hwB, mem_union_right _ hbB⟩⟩
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hwC, hwX⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwD, hwX⟩)
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(A' ∪ C' ∪ D' ∪ X) ≤ #A' + #C' + #D' + #X :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        omega
      have hc_tot : D.outDegree c + D.inDegree c ≤ #B' + (#C' - 1) + #D' + #X := by
        have hdisj : Disjoint (outNeighborsIn D c univ) (inNeighborsIn D c univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D c univ ∪ inNeighborsIn D c univ ⊆
            B' ∪ C'.erase c ∪ D' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ ?_
            have hadj : D.Adj c w ∨ D.Adj w c := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
              · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
            have hwc_ne : w ≠ c := by
              rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · exfalso
              rcases hadj with hcw | hwc
              · exact hno_sp_prime c w hc_notX hwX
                  ⟨hcw, Or.inr ⟨mem_union_right _ hcC, mem_union_left _ hwA⟩⟩
              · exact hno_sp_prime w c hwX hc_notX
                  ⟨hwc, Or.inl ⟨mem_union_left _ hwA, mem_union_left _ hcC⟩⟩
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hwB, hwX⟩))
            · exact mem_union_left _ (mem_union_right _
                (mem_erase.mpr ⟨hwc_ne, mem_sdiff.mpr ⟨hwC, hwX⟩⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwD, hwX⟩)
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(B' ∪ C'.erase c ∪ D' ∪ X) ≤ #B' + #(C'.erase c) + #D' + #X :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        rw [card_erase_of_mem hc] at h2
        omega
      have hd_tot : D.outDegree d + D.inDegree d ≤ #A' + #B' + #C' + #X := by
        have hdisj : Disjoint (outNeighborsIn D d univ) (inNeighborsIn D d univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D d univ ∪ inNeighborsIn D d univ ⊆ A' ∪ B' ∪ C' ∪ X := by
          intro w hw
          by_cases hwX : w ∈ X
          · exact mem_union_right _ hwX
          · refine mem_union_left _ ?_
            have hadj : D.Adj d w ∨ D.Adj w d := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
              · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
            rcases hP.mem_cases w with hwA | hwB | hwC | hwD
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hwA, hwX⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hwB, hwX⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwC, hwX⟩)
            · exfalso
              rcases hadj with hdw | hwd
              · exact hno_sp_prime d w hd_notX hwX
                  ⟨hdw, Or.inl ⟨mem_union_right _ hdD, mem_union_right _ hwD⟩⟩
              · exact hno_sp_prime w d hwX hd_notX
                  ⟨hwd, Or.inl ⟨mem_union_right _ hwD, mem_union_right _ hdD⟩⟩
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(A' ∪ B' ∪ C' ∪ X) ≤ #A' + #B' + #C' + #X :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        omega
      omega
  · -- Case 1: All special arcs lie inside `T := {x, y, z}` (`#T = 3`)
    let T : Finset V := {x, y, z}
    have hT_card : #T = 3 := by simp [T, hxy, hyz, hxz]
    have hno_sp_T : ∀ u v : V, (u ∉ T ∨ v ∉ T) → ¬ IsSpecialArc D A B C D_part u v := by
      intro u v huv hsp
      have h1 := hT_cover u v hsp
      dsimp [T] at huv; tauto
    have hB_le : 4 * #B ≤ Fintype.card V - 2 := by
      have hB_rem : 2 ≤ #(B \ T) := by have := le_card_sdiff T B; omega
      obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := one_lt_card.mp (by omega : 1 < #(B \ T))
      have hb₁_notT : b₁ ∉ T := (mem_sdiff.mp hb₁).2
      have hb₂_notT : b₂ ∉ T := (mem_sdiff.mp hb₂).2
      have hb₁B : b₁ ∈ B := (mem_sdiff.mp hb₁).1
      have hb₂B : b₂ ∈ B := (mem_sdiff.mp hb₂).1
      have h12 : ¬ D.Adj b₁ b₂ := fun h ↦
        hno_sp_T b₁ b₂ (Or.inl hb₁_notT)
          ⟨h, Or.inr ⟨mem_union_left _ hb₁B, mem_union_right _ hb₂B⟩⟩
      have h21 : ¬ D.Adj b₂ b₁ := fun h ↦
        hno_sp_T b₂ b₁ (Or.inl hb₂_notT)
          ⟨h, Or.inr ⟨mem_union_left _ hb₂B, mem_union_right _ hb₁B⟩⟩
      have hdeg_b : ∀ b ∈ B \ T, D.outDegree b + D.inDegree b ≤ Fintype.card V - #B := by
        intro b hb
        have hb_notT : b ∉ T := (mem_sdiff.mp hb).2
        have hbB : b ∈ B := (mem_sdiff.mp hb).1
        have hdisj : Disjoint (outNeighborsIn D b univ) (inNeighborsIn D b univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D b univ ∪ inNeighborsIn D b univ ⊆ univ \ B := by
          intro w hw
          rw [mem_sdiff]
          refine ⟨mem_univ w, fun hwB ↦ ?_⟩
          rcases mem_union.mp hw with h1 | h2
          · exact hno_sp_T b w (Or.inl hb_notT)
              ⟨(mem_outNeighborsIn_iff.mp h1).2,
               Or.inr ⟨mem_union_left _ hbB, mem_union_right _ hwB⟩⟩
          · exact hno_sp_T w b (Or.inr hb_notT)
              ⟨(mem_inNeighborsIn_iff.mp h2).2,
               Or.inr ⟨mem_union_left _ hwB, mem_union_right _ hbB⟩⟩
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        rw [card_sdiff_of_subset (subset_univ B), card_univ] at h1
        exact h1
      have ho1 := oreSum_le hb12 h12
      have ho2 := oreSum_le hb12.symm h21
      have hd1 := hdeg_b b₁ hb₁
      have hd2 := hdeg_b b₂ hb₂
      omega
    have hD_le : 4 * #D_part ≤ Fintype.card V - 2 := by
      have hD_rem : 2 ≤ #(D_part \ T) := by have := le_card_sdiff T D_part; omega
      obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := one_lt_card.mp (by omega : 1 < #(D_part \ T))
      have hd₁_notT : d₁ ∉ T := (mem_sdiff.mp hd₁).2
      have hd₂_notT : d₂ ∉ T := (mem_sdiff.mp hd₂).2
      have hd₁D : d₁ ∈ D_part := (mem_sdiff.mp hd₁).1
      have hd₂D : d₂ ∈ D_part := (mem_sdiff.mp hd₂).1
      have h12 : ¬ D.Adj d₁ d₂ := fun h ↦
        hno_sp_T d₁ d₂ (Or.inl hd₁_notT)
          ⟨h, Or.inl ⟨mem_union_right _ hd₁D, mem_union_right _ hd₂D⟩⟩
      have h21 : ¬ D.Adj d₂ d₁ := fun h ↦
        hno_sp_T d₂ d₁ (Or.inl hd₂_notT)
          ⟨h, Or.inl ⟨mem_union_right _ hd₂D, mem_union_right _ hd₁D⟩⟩
      have hdeg_d : ∀ d ∈ D_part \ T, D.outDegree d + D.inDegree d ≤ Fintype.card V - #D_part := by
        intro d hd
        have hd_notT : d ∉ T := (mem_sdiff.mp hd).2
        have hdD : d ∈ D_part := (mem_sdiff.mp hd).1
        have hdisj : Disjoint (outNeighborsIn D d univ) (inNeighborsIn D d univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D d univ ∪ inNeighborsIn D d univ ⊆ univ \ D_part := by
          intro w hw
          rw [mem_sdiff]
          refine ⟨mem_univ w, fun hwD ↦ ?_⟩
          rcases mem_union.mp hw with h1 | h2
          · exact hno_sp_T d w (Or.inl hd_notT)
              ⟨(mem_outNeighborsIn_iff.mp h1).2,
               Or.inl ⟨mem_union_right _ hdD, mem_union_right _ hwD⟩⟩
          · exact hno_sp_T w d (Or.inr hd_notT)
              ⟨(mem_inNeighborsIn_iff.mp h2).2,
               Or.inl ⟨mem_union_right _ hwD, mem_union_right _ hdD⟩⟩
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        rw [card_sdiff_of_subset (subset_univ D_part), card_univ] at h1
        exact h1
      have ho1 := oreSum_le hd12 h12
      have ho2 := oreSum_le hd12.symm h21
      have hd1 := hdeg_d d₁ hd₁
      have hd2 := hdeg_d d₂ hd₂
      omega
    have hB_rem1 : 0 < #(B \ T) := by have := le_card_sdiff T B; omega
    have hC_rem1 : 0 < #(C \ T) := by have := le_card_sdiff T C; omega
    have hD_rem1 : 0 < #(D_part \ T) := by have := le_card_sdiff T D_part; omega
    obtain ⟨b, hb⟩ := card_pos.mp hB_rem1
    obtain ⟨c, hc⟩ := card_pos.mp hC_rem1
    obtain ⟨d, hd⟩ := card_pos.mp hD_rem1
    have hb_notT : b ∉ T := (mem_sdiff.mp hb).2
    have hc_notT : c ∉ T := (mem_sdiff.mp hc).2
    have hd_notT : d ∉ T := (mem_sdiff.mp hd).2
    have hbB : b ∈ B := (mem_sdiff.mp hb).1
    have hcC : c ∈ C := (mem_sdiff.mp hc).1
    have hdD : d ∈ D_part := (mem_sdiff.mp hd).1
    by_cases hA_empty : A = ∅
    · -- Subcase 1b: `A = ∅`
      have hA0 : #A = 0 := card_eq_zero.mpr hA_empty
      have hdc_not : ¬ D.Adj d c := fun h ↦
        hno_sp_T d c (Or.inl hd_notT) ⟨h, Or.inl ⟨mem_union_right _ hdD, mem_union_left _ hcC⟩⟩
      have hcb_not : ¬ D.Adj c b := fun h ↦
        hno_sp_T c b (Or.inl hc_notT) ⟨h, Or.inr ⟨mem_union_right _ hcC, mem_union_right _ hbB⟩⟩
      have hdc_ne : d ≠ c := fun h ↦ disjoint_left.mp hP.disj_CD hcC (h ▸ hdD)
      have hcb_ne : c ≠ b := fun h ↦ disjoint_left.mp hP.disj_BC hbB (h ▸ hcC)
      have ho1 := oreSum_le hdc_ne hdc_not
      have ho2 := oreSum_le hcb_ne hcb_not
      have hd_out_le : D.outDegree d ≤ #B := by
        have hsub : outNeighborsIn D d univ ⊆ B := by
          intro w hw
          have hdw : D.Adj d w := (mem_outNeighborsIn_iff.mp hw).2
          rcases hP.mem_cases w with hwA | hwB | hwC | hwD
          · rw [hA_empty] at hwA; exact (notMem_empty _ hwA).elim
          · exact hwB
          · exact (hno_sp_T d w (Or.inl hd_notT)
              ⟨hdw, Or.inl ⟨mem_union_right _ hdD, mem_union_left _ hwC⟩⟩).elim
          · exact (hno_sp_T d w (Or.inl hd_notT)
              ⟨hdw, Or.inl ⟨mem_union_right _ hdD, mem_union_right _ hwD⟩⟩).elim
        rw [← outDegreeIn_univ, outDegreeIn_def]
        exact card_le_card hsub
      have hb_in_le : D.inDegree b ≤ #D_part := by
        have hsub : inNeighborsIn D b univ ⊆ D_part := by
          intro w hw
          have hwb : D.Adj w b := (mem_inNeighborsIn_iff.mp hw).2
          rcases hP.mem_cases w with hwA | hwB | hwC | hwD
          · rw [hA_empty] at hwA; exact (notMem_empty _ hwA).elim
          · exact (hno_sp_T w b (Or.inr hb_notT)
              ⟨hwb, Or.inr ⟨mem_union_left _ hwB, mem_union_right _ hbB⟩⟩).elim
          · exact (hno_sp_T w b (Or.inr hb_notT)
              ⟨hwb, Or.inr ⟨mem_union_right _ hwC, mem_union_right _ hbB⟩⟩).elim
          · exact hwD
        rw [← inDegreeIn_univ, inDegreeIn_def]
        exact card_le_card hsub
      have hc_tot_le : D.outDegree c + D.inDegree c ≤ #B + (#C - 1) + #D_part := by
        have hdisj : Disjoint (outNeighborsIn D c univ) (inNeighborsIn D c univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D c univ ∪ inNeighborsIn D c univ ⊆
            B ∪ C.erase c ∪ D_part := by
          intro w hw
          have hadj : D.Adj c w ∨ D.Adj w c := by
            rcases mem_union.mp hw with h1 | h2
            · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
            · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
          have hwc_ne : w ≠ c := by
            rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
          rcases hP.mem_cases w with hwA | hwB | hwC | hwD
          · rw [hA_empty] at hwA; exact (notMem_empty _ hwA).elim
          · exact mem_union_left _ (mem_union_left _ hwB)
          · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hwc_ne, hwC⟩))
          · exact mem_union_right _ hwD
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(B ∪ C.erase c ∪ D_part) ≤ #B + #(C.erase c) + #D_part :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        rw [card_erase_of_mem hcC] at h2
        omega
      omega
    · -- Subcase 1a: `A.Nonempty`
      obtain ⟨a, haA⟩ := nonempty_iff_ne_empty.mpr hA_empty
      have hac_not : ¬ D.Adj a c := fun h ↦
        hno_sp_T a c (Or.inr hc_notT) ⟨h, Or.inl ⟨mem_union_left _ haA, mem_union_left _ hcC⟩⟩
      have hca_not : ¬ D.Adj c a := fun h ↦
        hno_sp_T c a (Or.inl hc_notT) ⟨h, Or.inr ⟨mem_union_right _ hcC, mem_union_left _ haA⟩⟩
      have hac_ne : a ≠ c := fun h ↦ disjoint_left.mp hP.disj_AC haA (h ▸ hcC)
      have ho1 := oreSum_le hac_ne hac_not
      have ho2 := oreSum_le hac_ne.symm hca_not
      have hTC_le1 : #(T ∩ C) ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := one_lt_card.mp (by omega : 1 < #(T ∩ C))
        have hc₁C : c₁ ∈ C := (mem_inter.mp hc₁).2
        have hc₂C : c₂ ∈ C := (mem_inter.mp hc₂).2
        have hsp_pair : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
            IsSpecialArc D A B C D_part p q ∨ IsSpecialArc D A B C D_part q p := by
          intro p hp q hq hpq
          simp only [T, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact (hpq rfl).elim
          · exact hxy_sp
          · exact hxz_sp
          · exact hxy_sp.symm
          · exact (hpq rfl).elim
          · exact hyz_sp
          · exact hxz_sp.symm
          · exact hyz_sp.symm
          · exact (hpq rfl).elim
        rcases hsp_pair c₁ (mem_inter.mp hc₁).1 c₂ (mem_inter.mp hc₂).1 hc12 with hsp | hsp
        · rcases hsp.2 with ⟨hc₁_AD, _⟩ | ⟨_, hc₂_AB⟩
          · rcases mem_union.mp hc₁_AD with h1 | h1
            · exact disjoint_left.mp hP.disj_AC h1 hc₁C
            · exact disjoint_left.mp hP.disj_CD hc₁C h1
          · rcases mem_union.mp hc₂_AB with h2 | h2
            · exact disjoint_left.mp hP.disj_AC h2 hc₂C
            · exact disjoint_left.mp hP.disj_BC h2 hc₂C
        · rcases hsp.2 with ⟨hc₂_AD, _⟩ | ⟨_, hc₁_AB⟩
          · rcases mem_union.mp hc₂_AD with h2 | h2
            · exact disjoint_left.mp hP.disj_AC h2 hc₂C
            · exact disjoint_left.mp hP.disj_CD hc₂C h2
          · rcases mem_union.mp hc₁_AB with h1 | h1
            · exact disjoint_left.mp hP.disj_AC h1 hc₁C
            · exact disjoint_left.mp hP.disj_BC h1 hc₁C
      have ha_tot_le : D.outDegree a + D.inDegree a ≤ (#A - 1) + #B + #D_part + 1 := by
        have hdisj : Disjoint (outNeighborsIn D a univ) (inNeighborsIn D a univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D a univ ∪ inNeighborsIn D a univ ⊆
            A.erase a ∪ B ∪ D_part ∪ (T ∩ C) := by
          intro w hw
          have hadj : D.Adj a w ∨ D.Adj w a := by
            rcases mem_union.mp hw with h1 | h2
            · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
            · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
          have hwa_ne : w ≠ a := by
            rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
          rcases hP.mem_cases w with hwA | hwB | hwC | hwD
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_erase.mpr ⟨hwa_ne, hwA⟩)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hwB))
          · refine mem_union_right _ (mem_inter.mpr ⟨?_, hwC⟩)
            rcases hadj with haw | hwa
            · exact (hT_cover a w ⟨haw, Or.inl ⟨mem_union_left _ haA, mem_union_left _ hwC⟩⟩).2
            · exact (hT_cover w a ⟨hwa, Or.inr ⟨mem_union_right _ hwC, mem_union_left _ haA⟩⟩).1
          · exact mem_union_left _ (mem_union_right _ hwD)
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(A.erase a ∪ B ∪ D_part ∪ (T ∩ C)) ≤
            #(A.erase a) + #B + #D_part + #(T ∩ C) :=
          (card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
        rw [card_erase_of_mem haA] at h2
        omega
      have hc_tot_le : D.outDegree c + D.inDegree c ≤ #B + (#C - 1) + #D_part := by
        have hdisj : Disjoint (outNeighborsIn D c univ) (inNeighborsIn D c univ) :=
          disjoint_left.mpr fun w h1 h2 ↦
            hD (mem_outNeighborsIn_iff.mp h1).2 (mem_inNeighborsIn_iff.mp h2).2
        have hsub : outNeighborsIn D c univ ∪ inNeighborsIn D c univ ⊆
            B ∪ C.erase c ∪ D_part := by
          intro w hw
          have hadj : D.Adj c w ∨ D.Adj w c := by
            rcases mem_union.mp hw with h1 | h2
            · exact Or.inl (mem_outNeighborsIn_iff.mp h1).2
            · exact Or.inr (mem_inNeighborsIn_iff.mp h2).2
          have hwc_ne : w ≠ c := by
            rintro rfl; rcases hadj with h | h <;> exact hD.isLoopless w h
          rcases hP.mem_cases w with hwA | hwB | hwC | hwD
          · exfalso
            rcases hadj with hcw | hwc
            · exact hno_sp_T c w (Or.inl hc_notT)
                ⟨hcw, Or.inr ⟨mem_union_right _ hcC, mem_union_left _ hwA⟩⟩
            · exact hno_sp_T w c (Or.inr hc_notT)
                ⟨hwc, Or.inl ⟨mem_union_left _ hwA, mem_union_left _ hcC⟩⟩
          · exact mem_union_left _ (mem_union_left _ hwB)
          · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hwc_ne, hwC⟩))
          · exact mem_union_right _ hwD
        rw [← outDegreeIn_univ, ← inDegreeIn_univ, outDegreeIn_def, inDegreeIn_def]
        have h1 := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have h2 : #(B ∪ C.erase c ∪ D_part) ≤ #B + #(C.erase c) + #D_part :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        rw [card_erase_of_mem hcC] at h2
        omega
      omega

end SpecialArcs


end Papers.arxiv_2511_11302
