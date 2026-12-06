module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs
public import Papers.arxiv_2511_11302.PathAssemblyHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.BadVertices
import Papers.arxiv_2511_11302.PathAssemblyCase1
import Papers.arxiv_2511_11302.PathAssemblyCase2
import Papers.arxiv_2511_11302.Prep
import Papers.arxiv_2511_11302.ProperPaths

/-!
# Antidirected Absorbing Path `P` Covering `A ∪ V(P₁) ∪ V(P₂) ∪ Bad` (Lemma 4.6)

Formalizes Lemma 4.6 of *Ore-type condition for antidirected Hamilton
cycles in oriented graphs* (`arXiv:2511.11302`):

1. **Monotonicity of goodness and proper paths**:
   `IsGoodVertex.mono`, `IsBadVertex.anti`, `IsDProperPath.mono`.
2. **Absorbing path assembly (`exists_antidirected_absorbing_path_at_delta`,
   `exists_antidirected_absorbing_path`)**:
   combines `exists_badVertices_bound_of_nicePartition_le`, `exists_long_bipartite_path_BD`,
   `exists_path_PC_covering_BC`, and `exists_path_PA_case1` / `exists_path_PA_case2` via
   `joinViaOutNeighbor` to construct an even-length alternating path `P` in `D.reverse` satisfying
   `(L1)`–`(L4)`.

## Main declarations

- `Papers.arxiv_2511_11302.IsGoodVertex.mono`
- `Papers.arxiv_2511_11302.IsBadVertex.anti`
- `Papers.arxiv_2511_11302.IsDProperPath.mono`
- `Papers.arxiv_2511_11302.exists_antidirected_absorbing_path_at_delta`
- `Papers.arxiv_2511_11302.exists_antidirected_absorbing_path`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (Lemma 4.6, lines 635–831):
    `exists_antidirected_absorbing_path_at_delta`, `exists_antidirected_absorbing_path`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section Monotonicity

/-- `IsGoodVertex` is monotone in the error parameter `δ`. -/
theorem IsGoodVertex.mono {V : Type*} [Fintype V] {D : Digraph V} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {A B C D_part : Finset V} {v : V} (hv : IsGoodVertex D δ₁ A B C D_part v) :
    IsGoodVertex D δ₂ A B C D_part v := by
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hmul : δ₁ * (Fintype.card V : ℝ) ≤ δ₂ * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hδ hn
  obtain ⟨hA, hB, hC, hD⟩ := hv
  refine ⟨fun hvA ↦ ?_, fun hvB ↦ ?_, fun hvC ↦ ?_, fun hvD ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hA hvA
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hB hvB
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC hvC
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hD hvD
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `IsBadVertex` is antitone in the error parameter `δ`. -/
theorem IsBadVertex.anti {V : Type*} [Fintype V] {D : Digraph V} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {A B C D_part : Finset V} {v : V} (hv : IsBadVertex D δ₂ A B C D_part v) :
    IsBadVertex D δ₁ A B C D_part v :=
  fun hg ↦ hv (hg.mono hδ)

/-- `IsDProperPath` is monotone in `δ`. -/
theorem IsDProperPath.mono {V : Type*} [Fintype V] {D : Digraph V} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {A B C D_part : Finset V} {k : ℕ} {P : Fin (k + 1) → V}
    (hP : IsDProperPath D δ₁ A B C D_part k P) :
    IsDProperPath D δ₂ A B C D_part k P where
  injective := hP.injective
  one_le_k := hP.one_le_k
  order_le_ten := hP.order_le_ten
  step_adj := hP.step_adj
  last_forward := hP.last_forward
  start_good := ⟨hP.start_good.1, hP.start_good.2.mono hδ⟩
  end_good := ⟨hP.end_good.1, hP.end_good.2.mono hδ⟩

end Monotonicity

section AbsorbingPathHelpers

private lemma degree_in_univ_eq_sum4 {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {A₀ B₀ C₀ D₀ : Finset V} (hpart : IsPartition4 A₀ B₀ C₀ D₀) (v : V) :
    D.outDegree v = outDegreeIn D v A₀ + outDegreeIn D v B₀ +
      outDegreeIn D v C₀ + outDegreeIn D v D₀ ∧
    D.inDegree v = inDegreeIn D v A₀ + inDegreeIn D v B₀ +
      inDegreeIn D v C₀ + inDegreeIn D v D₀ := by
  have hdAB_C : Disjoint (A₀ ∪ B₀) C₀ := disjoint_union_left.mpr ⟨hpart.disj_AC, hpart.disj_BC⟩
  have hdABC_D : Disjoint (A₀ ∪ B₀ ∪ C₀) D₀ :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hpart.disj_AD, hpart.disj_BD⟩,
      hpart.disj_CD⟩
  refine ⟨?_, ?_⟩
  · rw [← outDegreeIn_univ, ← hpart.union_eq, outDegreeIn_union_of_disjoint D v hdABC_D,
      outDegreeIn_union_of_disjoint D v hdAB_C, outDegreeIn_union_of_disjoint D v hpart.disj_AB]
  · rw [← inDegreeIn_univ, ← hpart.union_eq, inDegreeIn_union_of_disjoint D v hdABC_D,
      inDegreeIn_union_of_disjoint D v hdAB_C, inDegreeIn_union_of_disjoint D v hpart.disj_AB]

private lemma altPath_reverse_even_endpoints_sink {V : Type*} {D : Digraph V}
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) {P : Fin (k + 1) → V}
    (hP : IsAltPath D.reverse k P) :
    D.Adj (P 1) (P 0) ∧ D.Adj (P ⟨k - 1, by omega⟩) (P (Fin.last k)) := by
  refine ⟨?_, ?_⟩
  · have hstep := hP.step_adj ⟨0, by omega⟩
    have hev : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [hev, ↓reduceIte, Digraph.reverse_adj] at hstep
    have hs : (⟨0, by omega⟩ : Fin k).succ = (1 : Fin (k + 1)) := by
      ext
      simp only [Fin.succ_mk, zero_add, Fin.coe_ofNat_eq_mod]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hc : (⟨0, by omega⟩ : Fin k).castSucc = 0 := Fin.ext rfl
    rwa [hc, hs] at hstep
  · have hodd : ¬ Even (k - 1) := by
      rcases hk with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      rintro ⟨r, hr⟩; omega
    have hstep := hP.step_adj ⟨k - 1, by omega⟩
    simp only [hodd, ↓reduceIte, Digraph.reverse_adj] at hstep
    have hc : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := by ext; simp
    have hs : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; simp; omega
    rwa [hc, hs] at hstep

end AbsorbingPathHelpers

section AbsorbingPathMain

/-- **Antidirected absorbing path at a prescribed error parameter `δ` (Lemma 4.6)**: given `c₀ ≥
0`, `K ≥ 0`, and `0 < δ ≤ 1 / 100000`, for sufficiently
small `ε > 0` and sufficiently large `n`, any `n`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n`, any `(ε, K)`-nice partition `(A₀, B₀, C₀, D₀)`, and any two
vertex-disjoint `D`-proper paths `P₁, P₂` with respect to `δ`, there exists an even-length
alternating path `P` in `D.reverse` satisfying `(L1)`–`(L4)`. -/
theorem exists_antidirected_absorbing_path_at_delta {c₀ K δ : ℝ}
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 100000) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, 300000 ≤ n₀ ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
          D.IsOriented → n₀ ≤ Fintype.card V →
          (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) →
          ∀ {A₀ B₀ C₀ D₀ : Finset V},
            IsNicePartition D ε K A₀ B₀ C₀ D₀ →
            ∀ {k₁ k₂ : ℕ} {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V},
              IsDProperPath D δ A₀ B₀ C₀ D₀ k₁ P₁ →
              IsDProperPath D δ A₀ B₀ C₀ D₀ k₂ P₂ →
              Disjoint (univ.image P₁) (univ.image P₂) →
              ∃ (k : ℕ) (P : Fin (k + 1) → V),
                Even k ∧ 2 ≤ k ∧ IsAltPath D.reverse k P ∧
                A₀ ∪ univ.image P₁ ∪ univ.image P₂ ⊆ univ.image P ∧
                (∀ v : V, IsBadVertex D δ A₀ B₀ C₀ D₀ v → v ∈ univ.image P) ∧
                P 0 ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P 0) ∧
                P (Fin.last k) ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P (Fin.last k)) ∧
                D.Adj (P 1) (P 0) ∧
                D.Adj (P ⟨k - 1, by omega⟩) (P (Fin.last k)) ∧
                (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
                  (Fintype.card V : ℝ) / 300 < (#(C₀ \ univ.image P) : ℝ) ∧
                (#(C₀ ∩ univ.image P) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨ε_bad, hε_bad_pos, hbad_fn⟩ :=
    exists_badVertices_bound_of_nicePartition_le hc₀ hK hδ_pos
  let ε_c : ℝ := 1 / (1000 * (c₀ + 1))
  let ε_K : ℝ := 1 / (20000 * (K + 1))
  let ε₀ : ℝ := min ε_bad (min ε_c (min ε_K δ))
  refine ⟨ε₀, lt_min hε_bad_pos (lt_min (by dsimp [ε_c]; positivity)
    (lt_min (by dsimp [ε_K]; positivity) hδ_pos)), fun {ε} hε0 hεε₀ ↦ ?_⟩
  have hε_le_bad : ε ≤ ε_bad := hεε₀.trans (min_le_left _ _)
  have hε_le_c : ε ≤ ε_c := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_K : ε ≤ ε_K :=
    hεε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_δ : ε ≤ δ :=
    hεε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc₀ε : c₀ * ε ≤ 1 / 1000 := by
    have h1 : ε * (1000 * (c₀ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε_le_c
    nlinarith only [h1, hc₀, hε0]
  have hKε_20k : K * ε ≤ 1 / 20000 := by
    have h1 : ε * (20000 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε_le_K
    nlinarith only [h1, hK, hε0]
  have hKε_100 : K * ε ≤ 1 / 100 := hKε_20k.trans (by norm_num)
  have hc₀ε_100 : c₀ * ε ≤ 1 / 100 := hc₀ε.trans (by norm_num)
  obtain ⟨δ_bad, _, hδ_bad_le, n_bad, _, hbad_prop⟩ := hbad_fn hε0 hε_le_bad
  let n₀ : ℕ := max 300000 (max n_bad (Nat.ceil (36 / δ) + 1))
  refine ⟨n₀, le_max_left _ _, fun {V} _ _ D hD hn₀ hore {A₀ B₀ C₀ D₀} hN {k₁ k₂ P₁ P₂}
      hP₁ hP₂ hdisj12 ↦ ?_⟩
  have hn_300k : 300000 ≤ Fintype.card V := (le_max_left _ _).trans hn₀
  have hn_200k : 200000 ≤ Fintype.card V := by omega
  have hn_bad : n_bad ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn₀
  have hn_ceil36 : Nat.ceil (36 / δ) + 1 ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn₀
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have h36_le_δn : 36 ≤ δ * n := by
    have h1 : 36 / δ ≤ (Nat.ceil (36 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (36 / δ) : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast (by omega : Nat.ceil (36 / δ) ≤ Fintype.card V)
    exact ((div_le_iff₀ hδ_pos).mp (h1.trans h2)).trans_eq (mul_comm n δ)
  let Bad₀ : Finset V := univ.filter (fun v ↦ IsBadVertex D δ A₀ B₀ C₀ D₀ v)
  have hBad₀_eq : ∀ v, v ∈ Bad₀ ↔ IsBadVertex D δ A₀ B₀ C₀ D₀ v := fun v ↦ by simp [Bad₀]
  have hBad₀_card : (#Bad₀ : ℝ) ≤ δ * n := by
    have hsub : Bad₀ ⊆ univ.filter (fun v ↦ IsBadVertex D δ_bad A₀ B₀ C₀ D₀ v) := by
      intro v hv
      simp only [Bad₀, mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.anti hδ_bad_le
    have h1 : (#Bad₀ : ℝ) ≤
        (#(univ.filter (fun v ↦ IsBadVertex D δ_bad A₀ B₀ C₀ D₀ v)) : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    have h2 := hbad_prop D hD hn_bad hore hN
    have h3 : δ_bad * n ≤ δ * n := mul_le_mul_of_nonneg_right hδ_bad_le hn_pos.le
    rw [hn_eq] at h2
    linarith
  have hδ₁_le_10k : δ ≤ 1 / 10000 := hδ_le.trans (by norm_num)
  obtain ⟨Pstar, hn_Pstar, hPstar_ub, hPstar, hPstar0, hPstar_last, hPstar_BD₀,
      hPstar_good, hPstar_disj⟩ :=
    exists_long_bipartite_path_BD hN hKε_100 hδ_pos hδ₁_le_10k hn_200k hBad₀_eq hBad₀_card
      hP₁.order_le_ten hP₂.order_le_ten
  let m : ℕ := Fintype.card V / 500 + 1
  let VP : Finset V := univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar
  have hVP_card : (#VP : ℝ) ≤ n / 230 := by
    have h1 : #VP ≤ #(univ.image P₁) + #(univ.image P₂) + #(univ.image Pstar) := by
      have hu1 := card_union_le (univ.image P₁ ∪ univ.image P₂) (univ.image Pstar)
      have hu2 := card_union_le (univ.image P₁) (univ.image P₂)
      dsimp only [VP]
      omega
    have hc1 : #(univ.image P₁) ≤ 10 :=
      (card_image_le).trans (by rw [card_univ, Fintype.card_fin]; exact hP₁.order_le_ten)
    have hc2 : #(univ.image P₂) ≤ 10 :=
      (card_image_le).trans (by rw [card_univ, Fintype.card_fin]; exact hP₂.order_le_ten)
    have hcs : #(univ.image Pstar) ≤ Fintype.card V / 240 := by
      calc #(univ.image Pstar) ≤ #(univ : Finset (Fin (2 * m + 1))) := card_image_le
        _ = 2 * m + 1 := card_fin _
        _ ≤ Fintype.card V / 240 := hPstar_ub
    have hnat : #VP ≤ Fintype.card V / 240 + 20 := by omega
    have hr1 : (#VP : ℝ) ≤ (Fintype.card V / 240 : ℕ) + 20 := by exact_mod_cast hnat
    have hdiv : ((Fintype.card V / 240 : ℕ) : ℝ) ≤ n / 240 := by
      rw [le_div_iff₀ (by norm_num), ← hn_eq]
      exact_mod_cast Nat.div_mul_le_self (Fintype.card V) 240
    have hn_r : (300000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_300k
    linarith
  let ℬ_A : Finset V := (Bad₀ \ VP).filter (fun v ↦
    n / 50 < (outDegreeIn D v A₀ : ℝ) ∨
    n / 50 < (inDegreeIn D v A₀ : ℝ) ∨
    n / 50 < (inDegreeIn D v D₀ : ℝ))
  let ℬ_C : Finset V := (Bad₀ \ VP) \ ℬ_A
  have hℬ_union : ℬ_A ∪ ℬ_C = Bad₀ \ VP := by
    ext v; simp only [ℬ_A, ℬ_C, mem_union, mem_sdiff, mem_filter]; tauto
  have hℬA_sub : ℬ_A ⊆ univ \ VP := fun v hv ↦
    mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp (filter_subset _ _ hv)).2⟩
  have hℬC_sub : ℬ_C ⊆ univ \ VP := fun v hv ↦
    mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp (mem_sdiff.mp hv).1).2⟩
  have hℬ_disj : Disjoint ℬ_A ℬ_C := disjoint_sdiff_self_right
  have hℬ_card : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ δ * n := by
    rw [hℬ_union]
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hBad₀_card
  have hℬA_spec : ∀ v ∈ ℬ_A,
      n / 50 < (outDegreeIn D v A₀ : ℝ) ∨
      n / 50 < (inDegreeIn D v A₀ : ℝ) ∨
      n / 50 < (inDegreeIn D v D₀ : ℝ) := fun v hv ↦ (mem_filter.mp hv).2
  have hmin_semideg : (166 / 1000 : ℝ) * n ≤ (D.minSemidegree : ℝ) := by
    refine minSemidegree_ge_of_oreSum hD ?_
    have hore_r : (n + 3 * (166 / 1000 : ℝ) * n) / 2 ≤ (3 / 4 - c₀ * ε) * n := by
      have hcn : c₀ * ε * n ≤ (1 / 1000) * n := mul_le_mul_of_nonneg_right hc₀ε hn_pos.le
      linarith
    exact hore_r.trans hore
  have hℬC_spec : ∀ v ∈ ℬ_C,
      n / 200 < (inDegreeIn D v C₀ : ℝ) ∨
      n / 200 < (outDegreeIn D v C₀ : ℝ) ∨
      n / 200 < (outDegreeIn D v D₀ : ℝ) := by
    intro v hv
    by_contra hnot
    push Not at hnot
    have hv_not_BA : v ∉ ℬ_A := (mem_sdiff.mp hv).2
    have hv_Bad : v ∈ Bad₀ \ VP := (mem_sdiff.mp hv).1
    have hnot_A : ¬ (n / 50 < (outDegreeIn D v A₀ : ℝ) ∨
        n / 50 < (inDegreeIn D v A₀ : ℝ) ∨
        n / 50 < (inDegreeIn D v D₀ : ℝ)) :=
      fun h ↦ hv_not_BA (mem_filter.mpr ⟨hv_Bad, h⟩)
    push Not at hnot_A
    obtain ⟨hout_sum, hin_sum⟩ := degree_in_univ_eq_sum4 D hN.part v
    have hout_min : (166 / 1000 : ℝ) * n ≤ (D.outDegree v : ℝ) :=
      hmin_semideg.trans (Nat.cast_le.mpr (D.minSemidegree_le_outDegree v))
    have hin_min : (166 / 1000 : ℝ) * n ≤ (D.inDegree v : ℝ) :=
      hmin_semideg.trans (Nat.cast_le.mpr (D.minSemidegree_le_inDegree v))
    have hout_sum_r : (D.outDegree v : ℝ) = (outDegreeIn D v A₀ : ℝ) +
        (outDegreeIn D v B₀ : ℝ) + (outDegreeIn D v C₀ : ℝ) + (outDegreeIn D v D₀ : ℝ) := by
      exact_mod_cast hout_sum
    have hin_sum_r : (D.inDegree v : ℝ) = (inDegreeIn D v A₀ : ℝ) +
        (inDegreeIn D v B₀ : ℝ) + (inDegreeIn D v C₀ : ℝ) + (inDegreeIn D v D₀ : ℝ) := by
      exact_mod_cast hin_sum
    have hB_deg : (outDegreeIn D v B₀ : ℝ) + (inDegreeIn D v B₀ : ℝ) ≤ (#B₀ : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD v B₀
    have hB₀_ub : (#B₀ : ℝ) ≤ n / 4 + K * ε * n := by
      have h := (abs_le.mp hN.card_B_close).2
      rw [hn_eq] at h
      linarith
    have hKn : K * ε * n ≤ (1 / 20000) * n := mul_le_mul_of_nonneg_right hKε_20k hn_pos.le
    linarith
  let A : Finset V := A₀ \ Bad₀
  let B : Finset V := B₀ \ Bad₀
  let C : Finset V := C₀ \ Bad₀
  let D_clean : Finset V := D₀ \ Bad₀
  have hgood_clean : ∀ v ∈ A ∪ B ∪ C ∪ D_clean, IsGoodVertex D δ A₀ B₀ C₀ D₀ v := by
    intro v hv
    have hv_not : v ∉ Bad₀ := by
      simp only [A, B, C, D_clean, mem_union, mem_sdiff] at hv
      tauto
    by_contra hbad
    exact hv_not ((hBad₀_eq v).mpr hbad)
  let ctx : CleanedPartition D c₀ K ε δ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP :=
    { hc₀ := hc₀
      hK := hK
      hε0 := hε0
      hδ₁_pos := hδ_pos
      hδ₁_le := hδ₁_le_10k
      hKε := hKε_100
      hc₀ε := hc₀ε_100
      hD := hD
      hn_big := hn_200k
      hore := hore
      hN := hN
      hVP_card := hVP_card
      hℬA_sub := hℬA_sub
      hℬC_sub := hℬC_sub
      hℬ_disj := hℬ_disj
      hℬ_card := hℬ_card
      hℬA_spec := hℬA_spec
      hℬC_spec := hℬC_spec
      hrm_exists := ⟨Bad₀, fun v hv ↦ (mem_sdiff.mp (hℬ_union ▸ hv)).1, hBad₀_card,
        rfl, rfl, rfl, rfl⟩
      hgood_clean := hgood_clean }
  obtain ⟨k_C, P_C, hk_C_ev, hk_C_2, hk_C_ub, hP_C, hPC_0, hPC_last,
      hℬC_cov, hPC_sub, hPC_disj⟩ := exists_path_PC_covering_BC ctx
  have hP₁_alt : IsAltPath D k₁ P₁ ∧ Odd k₁ ∧ 1 ≤ k₁ ∧ k₁ + 1 ≤ 10 ∧
      P₁ 0 ∈ D_clean ∧ P₁ (Fin.last k₁) ∈ D_clean := by
    obtain ⟨ha, ho⟩ := IsAltPath.of_isDProperPath hD hP₁
    refine ⟨ha, ho, hP₁.one_le_k, hP₁.order_le_ten, ?_, ?_⟩
    · exact mem_sdiff.mpr ⟨hP₁.start_good.1, fun hb ↦ ((hBad₀_eq _).mp hb) hP₁.start_good.2⟩
    · exact mem_sdiff.mpr ⟨hP₁.end_good.1, fun hb ↦ ((hBad₀_eq _).mp hb) hP₁.end_good.2⟩
  have hP₂_alt : IsAltPath D k₂ P₂ ∧ Odd k₂ ∧ 1 ≤ k₂ ∧ k₂ + 1 ≤ 10 ∧
      P₂ 0 ∈ D_clean ∧ P₂ (Fin.last k₂) ∈ D_clean := by
    obtain ⟨ha, ho⟩ := IsAltPath.of_isDProperPath hD hP₂
    refine ⟨ha, ho, hP₂.one_le_k, hP₂.order_le_ten, ?_, ?_⟩
    · exact mem_sdiff.mpr ⟨hP₂.start_good.1, fun hb ↦ ((hBad₀_eq _).mp hb) hP₂.start_good.2⟩
    · exact mem_sdiff.mpr ⟨hP₂.end_good.1, fun hb ↦ ((hBad₀_eq _).mp hb) hP₂.end_good.2⟩
  have hPstar_alt : IsAltPath D (2 * m) Pstar ∧ Even (2 * m) ∧ 2 ≤ 2 * m ∧
      Pstar 0 ∈ D_clean ∧ Pstar (Fin.last (2 * m)) ∈ D_clean := by
    refine ⟨hPstar, ⟨m, two_mul m⟩, by dsimp [m]; omega, ?_, ?_⟩
    · exact mem_sdiff.mpr ⟨hPstar0, fun hb ↦
        ((hBad₀_eq _).mp hb) (hPstar_good _ (mem_image_of_mem _ (mem_univ _)))⟩
    · exact mem_sdiff.mpr ⟨hPstar_last, fun hb ↦
        ((hBad₀_eq _).mp hb) (hPstar_good _ (mem_image_of_mem _ (mem_univ _)))⟩
  have hPstar_BD : univ.image Pstar ⊆ B ∪ D_clean := by
    intro v hv
    have hnot : v ∉ Bad₀ := fun hb ↦ ((hBad₀_eq v).mp hb) (hPstar_good v hv)
    rcases mem_union.mp (hPstar_BD₀ hv) with hB | hD_mem
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hB, hnot⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hD_mem, hnot⟩)
  have hP_disj1s : Disjoint (univ.image P₁) (univ.image Pstar) :=
    (disjoint_of_subset_right subset_union_left hPstar_disj).symm
  have hP_disj2s : Disjoint (univ.image P₂) (univ.image Pstar) :=
    (disjoint_of_subset_right subset_union_right hPstar_disj).symm
  have hPC_pack : IsAltPath D.reverse k_C P_C ∧ Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A) :=
    ⟨hP_C, hk_C_ev, hk_C_2, hk_C_ub, hPC_disj⟩
  obtain ⟨k_A, P_A, hk_A_ev, hk_A_2, hP_A, hPA_0, hPA_last, hPA_cov, hPA_sub, hPA_disj_PC,
      hPA_BD_card⟩ :
      ∃ (k_A : ℕ) (P_A : Fin (k_A + 1) → V),
        Even k_A ∧ 2 ≤ k_A ∧ IsAltPath D.reverse k_A P_A ∧
        P_A 0 = P₁ (Fin.last k₁) ∧ P_A (Fin.last k_A) = P₂ (Fin.last k₂) ∧
        VP ∪ ℬ_A ∪ A ⊆ univ.image P_A ∧
        univ.image P_A ⊆ VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean ∧
        Disjoint (univ.image P_A) (univ.image P_C) ∧
        #(univ.image Pstar) + #A ≤ #(univ.image P_A ∩ (B ∪ D_clean)) + 4 * #ℬ_A + 38 := by
    by_cases hA₀ : (#A₀ : ℝ) ≤ n / 50
    · obtain ⟨k_A, P_A, hk1, hk2, h1, h2, h3, h4, h5, h6, h7⟩ :=
        exists_path_PA_case1 ctx hA₀ hP₁_alt hP₂_alt hPstar_alt hPstar_BD rfl
          hdisj12 hP_disj1s hP_disj2s hPC_pack
      exact ⟨k_A, P_A, hk1, hk2, h1, h2, h3, h4, h5, h6, by omega⟩
    · push Not at hA₀
      exact exists_path_PA_case2 ctx hA₀ hP₁_alt hP₂_alt hPstar_alt hPstar_BD rfl
        hdisj12 hP_disj1s hP_disj2s hPC_pack
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ctx.part_clean
  have hℬ_disj_clean := ctx.disj_ℬ_clean
  have hPA_C_sub : univ.image P_A ∩ C₀ ⊆ univ.image P₁ ∪ univ.image P₂ ∪ ℬ_A := by
    intro v hv
    rw [mem_inter] at hv
    have hp := hPA_sub hv.1
    simp only [mem_union] at hp
    rcases hp with (((hVP | hℬ) | hA) | hB) | hD_mem
    · simp only [VP, mem_union] at hVP
      rcases hVP with (h1 | h2) | hs
      · exact mem_union_left _ (mem_union_left _ h1)
      · exact mem_union_left _ (mem_union_right _ h2)
      · exfalso
        rcases mem_union.mp (hPstar_BD₀ hs) with hB₀ | hD₀
        · exact disjoint_left.mp hN.part.disj_BC hB₀ hv.2
        · exact disjoint_left.mp hN.part.disj_CD hv.2 hD₀
    · exact mem_union_right _ hℬ
    · exact False.elim (disjoint_left.mp hN.part.disj_AC (ctx.mem_A₀ hA) hv.2)
    · exact False.elim (disjoint_left.mp hN.part.disj_BC (ctx.mem_B₀ hB) hv.2)
    · exact False.elim (disjoint_left.mp hN.part.disj_CD hv.2 (ctx.mem_D₀ hD_mem))
  have hℬ_sum : #ℬ_A + #ℬ_C ≤ #Bad₀ := by
    have h1 : #ℬ_A + #ℬ_C = #(ℬ_A ∪ ℬ_C) := (card_union_of_disjoint hℬ_disj).symm
    rw [h1, hℬ_union]
    exact card_le_card sdiff_subset
  have hP₁_card : #(univ.image P₁) ≤ 10 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₁.order_le_ten)
  have hP₂_card : #(univ.image P₂) ≤ 10 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₂.order_le_ten)
  have hPC_card : #(univ.image P_C) ≤ 4 * #ℬ_C + 15 := by
    rw [card_image_of_injective univ hP_C.injective, card_univ, Fintype.card_fin]
    omega
  have hUsed_C_card : #((univ.image P_C ∪ univ.image P_A) ∩ C) ≤ 4 * #ℬ_C + #ℬ_A + 35 := by
    have hsub : (univ.image P_C ∪ univ.image P_A) ∩ C ⊆
        univ.image P_C ∪ (univ.image P₁ ∪ univ.image P₂ ∪ ℬ_A) := by
      intro v hv
      rw [mem_inter] at hv
      rcases mem_union.mp hv.1 with hC | hA
      · exact mem_union_left _ hC
      · exact mem_union_right _ (hPA_C_sub (mem_inter.mpr ⟨hA, ctx.mem_C₀ hv.2⟩))
    have hu1 := (card_le_card hsub).trans (card_union_le _ _)
    have hu2 := card_union_le (univ.image P₁ ∪ univ.image P₂) ℬ_A
    have hu3 := card_union_le (univ.image P₁) (univ.image P₂)
    omega
  have hc_ne : ((inNeighborsIn D (P_C (Fin.last k_C)) C ∩ inNeighborsIn D (P_A 0) C) \
      (univ.image P_C ∪ univ.image P_A)).Nonempty := by
    rw [← card_pos]
    let S := inNeighborsIn D (P_C (Fin.last k_C)) C ∩ inNeighborsIn D (P_A 0) C
    have hsdiff : S \ (univ.image P_C ∪ univ.image P_A) =
        S \ ((univ.image P_C ∪ univ.image P_A) ∩ C) := by
      ext v
      simp only [S, mem_sdiff, mem_inter, mem_inNeighborsIn_iff]
      tauto
    rw [hsdiff]
    have h1 : (#S : ℝ) ≤ (#(S \ ((univ.image P_C ∪ univ.image P_A) ∩ C)) : ℝ) +
        (#((univ.image P_C ∪ univ.image P_A) ∩ C) : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hPA_0_D : P_A 0 ∈ D_clean := hPA_0 ▸ hP₁_alt.2.2.2.2.2
    have hcomm := ctx.commonIn_CD hPC_last hPA_0_D
    have hC_lb := ctx.card_C_lb
    have hδ_le' : δ * n ≤ (1 / 100000) * n := mul_le_mul_of_nonneg_right hδ_le hn_pos.le
    have hℬ_sum_r : (#ℬ_A : ℝ) + (#ℬ_C : ℝ) ≤ δ * n := by
      exact_mod_cast (Nat.cast_le (α := ℝ).mpr hℬ_sum).trans (by
        rw [← hn_eq] at hBad₀_card ⊢; exact_mod_cast hBad₀_card)
    have hUC_r : (#((univ.image P_C ∪ univ.image P_A) ∩ C) : ℝ) ≤
        4 * (#ℬ_C : ℝ) + (#ℬ_A : ℝ) + 35 := by exact_mod_cast hUsed_C_card
    have hn_r : (300000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_300k
    rw [hn_eq] at hcomm hC_lb
    exact Nat.cast_pos (α := ℝ).mp (by change 0 < (#(S \ _) : ℝ); linarith)
  obtain ⟨c_join, hc_join⟩ := hc_ne
  rw [mem_sdiff, mem_union, not_or, mem_inter, mem_inNeighborsIn_iff,
    mem_inNeighborsIn_iff] at hc_join
  obtain ⟨⟨⟨hc_C, hc_PC⟩, ⟨_, hc_PA⟩⟩, hc_not_PC, hc_not_PA⟩ := hc_join
  let P := joinViaOutNeighbor P_C P_A c_join
  let k : ℕ := (k_C + 1) + k_A + 1
  have hk_ev : Even k := by
    obtain ⟨a, ha⟩ := hk_C_ev
    obtain ⟨b, hb⟩ := hk_A_ev
    exact ⟨a + b + 1, by dsimp [k]; omega⟩
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hP : IsAltPath D.reverse k P :=
    hP_C.joinVia hk_C_ev hP_A hPA_disj_PC.symm hc_not_PC hc_not_PA
      (by simpa [Digraph.reverse_adj] using hc_PC)
      (by simpa [Digraph.reverse_adj] using hc_PA)
  have hP_img : univ.image P = insert c_join (univ.image P_C) ∪ univ.image P_A :=
    image_joinViaOutNeighbor P_C P_A c_join
  have hBad₀_cov : Bad₀ ⊆ univ.image P := by
    intro v hv
    rw [hP_img]
    by_cases hvp : v ∈ VP
    · exact mem_union_right _ (hPA_cov (mem_union_left _ (mem_union_left _ hvp)))
    · have hv_mem : v ∈ ℬ_A ∪ ℬ_C := by
        rw [hℬ_union]; exact mem_sdiff.mpr ⟨hv, hvp⟩
      rcases mem_union.mp hv_mem with hvA | hvC
      · exact mem_union_right _ (hPA_cov (mem_union_left _ (mem_union_right _ hvA)))
      · exact mem_union_left _ (mem_insert_of_mem (hℬC_cov hvC))
  have hP_0_good : P 0 ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P 0) := by
    have h0 : P 0 ∈ D_clean := by simpa [P] using hPC_0
    exact ⟨ctx.mem_D₀ h0, ctx.hgood_clean (P 0) (mem_union_right _ h0)⟩
  have hP_last_good : P (Fin.last k) ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P (Fin.last k)) := by
    have hl : P (Fin.last k) ∈ D_clean := by
      have : P (Fin.last k) = P_A (Fin.last k_A) := joinViaOutNeighbor_last P_C P_A c_join
      rw [this, hPA_last]
      exact hP₂_alt.2.2.2.2.2
    exact ⟨ctx.mem_D₀ hl, ctx.hgood_clean (P (Fin.last k)) (mem_union_right _ hl)⟩
  obtain ⟨hsink0, hsinklast⟩ := altPath_reverse_even_endpoints_sink hk_ev hk2 hP
  have hC_inter_ub : (#(C₀ ∩ univ.image P) : ℝ) ≤ 5 * δ * n := by
    have hsub : C₀ ∩ univ.image P ⊆
        insert c_join (univ.image P_C ∪ (univ.image P₁ ∪ univ.image P₂ ∪ ℬ_A)) := by
      intro v hv
      rw [mem_inter, hP_img] at hv
      rcases mem_union.mp hv.2 with hv1 | hv2
      · rcases mem_insert.mp hv1 with rfl | hvPC
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ hvPC)
      · exact mem_insert_of_mem (mem_union_right _ (hPA_C_sub (mem_inter.mpr ⟨hv2, hv.1⟩)))
    have h1 : #(C₀ ∩ univ.image P) ≤ 4 * #ℬ_C + #ℬ_A + 36 := by
      have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
      have hc2 := card_union_le (univ.image P_C) (univ.image P₁ ∪ univ.image P₂ ∪ ℬ_A)
      have hc3 := card_union_le (univ.image P₁ ∪ univ.image P₂) ℬ_A
      have hc4 := card_union_le (univ.image P₁) (univ.image P₂)
      omega
    have h1r : (#(C₀ ∩ univ.image P) : ℝ) ≤ 4 * (#ℬ_C : ℝ) + (#ℬ_A : ℝ) + 36 := by
      exact_mod_cast h1
    have hℬ_sum_r : (#ℬ_A : ℝ) + (#ℬ_C : ℝ) ≤ δ * n := by
      exact_mod_cast (Nat.cast_le (α := ℝ).mpr hℬ_sum).trans (by
        rw [← hn_eq] at hBad₀_card ⊢; exact_mod_cast hBad₀_card)
    linarith [h36_le_δn, show (0 : ℝ) ≤ (#ℬ_C : ℝ) by positivity,
      show (0 : ℝ) ≤ (#ℬ_A : ℝ) by positivity]
  have hL3 : (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) + n / 300 <
      (#(C₀ \ univ.image P) : ℝ) := by
    have hBD_sub : #(B₀ \ univ.image P) + #(D₀ \ univ.image P) ≤
        #B₀ + #D₀ - #(univ.image P_A ∩ (B ∪ D_clean)) := by
      have hB_sub : B₀ \ univ.image P ⊆ B \ univ.image P_A := fun v hv ↦ by
        rw [mem_sdiff] at hv ⊢
        refine ⟨mem_sdiff.mpr ⟨hv.1, fun hb ↦ hv.2 (hBad₀_cov hb)⟩, fun hp ↦ hv.2 ?_⟩
        rw [hP_img]; exact mem_union_right _ hp
      have hD_sub : D₀ \ univ.image P ⊆ D_clean \ univ.image P_A := fun v hv ↦ by
        rw [mem_sdiff] at hv ⊢
        refine ⟨mem_sdiff.mpr ⟨hv.1, fun hb ↦ hv.2 (hBad₀_cov hb)⟩, fun hp ↦ hv.2 ?_⟩
        rw [hP_img]; exact mem_union_right _ hp
      have hdisj_rem : Disjoint (B \ univ.image P_A) (D_clean \ univ.image P_A) :=
        hBD.mono sdiff_subset sdiff_subset
      have hunion_eq : (B \ univ.image P_A) ∪ (D_clean \ univ.image P_A) =
          (B ∪ D_clean) \ (univ.image P_A ∩ (B ∪ D_clean)) := by
        ext v
        simp only [mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hB, hn⟩ | ⟨hD', hn⟩)
          · exact ⟨Or.inl hB, fun ⟨hp, _⟩ ↦ hn hp⟩
          · exact ⟨Or.inr hD', fun ⟨hp, _⟩ ↦ hn hp⟩
        · rintro ⟨hB | hD', hn⟩
          · exact Or.inl ⟨hB, fun hp ↦ hn ⟨hp, Or.inl hB⟩⟩
          · exact Or.inr ⟨hD', fun hp ↦ hn ⟨hp, Or.inr hD'⟩⟩
      have hsub_inter : univ.image P_A ∩ (B ∪ D_clean) ⊆ B ∪ D_clean := inter_subset_right
      have hc_diff : #((B ∪ D_clean) \ (univ.image P_A ∩ (B ∪ D_clean))) +
          #(univ.image P_A ∩ (B ∪ D_clean)) = #(B ∪ D_clean) :=
        card_sdiff_add_card_eq_card hsub_inter
      have hc_BD : #(B ∪ D_clean) = #B + #D_clean := card_union_of_disjoint hBD
      have hc_B : #B ≤ #B₀ := card_le_card sdiff_subset
      have hc_D : #D_clean ≤ #D₀ := card_le_card sdiff_subset
      have hc1 := card_le_card hB_sub
      have hc2 := card_le_card hD_sub
      have hc3 := card_union_of_disjoint hdisj_rem
      rw [hunion_eq] at hc3
      omega
    have hBD_r : (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) ≤
        (#B₀ : ℝ) + (#D₀ : ℝ) - (#(univ.image Pstar) : ℝ) - (#A : ℝ) +
          4 * (#ℬ_A : ℝ) + 38 := by
      have h1 : #(B₀ \ univ.image P) + #(D₀ \ univ.image P) + #(univ.image Pstar) + #A ≤
          #B₀ + #D₀ + 4 * #ℬ_A + 38 := by
        have hle : #(univ.image P_A ∩ (B ∪ D_clean)) ≤ #B₀ + #D₀ := by
          calc #(univ.image P_A ∩ (B ∪ D_clean)) ≤ #(B ∪ D_clean) := card_le_card inter_subset_right
            _ = #B + #D_clean := card_union_of_disjoint hBD
            _ ≤ #B₀ + #D₀ := Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)
        omega
      have h1r : (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
          (#(univ.image Pstar) : ℝ) + (#A : ℝ) ≤
          (#B₀ : ℝ) + (#D₀ : ℝ) + 4 * (#ℬ_A : ℝ) + 38 := by exact_mod_cast h1
      linarith
    have hB₀_ub := (abs_le.mp hN.card_B_close).2
    have hD₀_ub := (abs_le.mp hN.card_D_close).2
    have hAC₀_lb := (abs_le.mp hN.card_AC_close).1
    have hA₀_le : (#A₀ : ℝ) ≤ (#A : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s := A₀) (t := Bad₀)
    have hC₀_split : (#(C₀ \ univ.image P) : ℝ) + (#(C₀ ∩ univ.image P) : ℝ) = (#C₀ : ℝ) := by
      exact_mod_cast card_sdiff_add_card_inter C₀ (univ.image P)
    have hPstar_lb : n ≤ 250 * (#(univ.image Pstar) : ℝ) := by
      rw [card_image_of_injective univ hPstar.injective, card_univ, Fintype.card_fin]
      dsimp only [n, m]
      exact_mod_cast hn_Pstar
    have hℬA_le_δn : (#ℬ_A : ℝ) ≤ δ * n :=
      (Nat.cast_le.mpr (card_le_card subset_union_left)).trans hℬ_card
    have hKn : K * ε * n ≤ (1 / 20000) * n := mul_le_mul_of_nonneg_right hKε_20k hn_pos.le
    have hδn : δ * n ≤ (1 / 100000) * n := mul_le_mul_of_nonneg_right hδ_le hn_pos.le
    have hn_r : (300000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_300k
    rw [hn_eq] at hB₀_ub hD₀_ub hAC₀_lb
    linarith
  refine ⟨k, P, hk_ev, hk2, hP, ?_, fun v hv ↦ hBad₀_cov ((hBad₀_eq v).mpr hv),
    hP_0_good.1, hP_0_good.2, hP_last_good.1, hP_last_good.2, hsink0, hsinklast, hL3,
    hC_inter_ub.trans (by linarith [mul_nonneg hδ_pos.le hn_pos.le])⟩
  intro v hv
  rw [hP_img]
  simp only [mem_union] at hv
  rcases hv with (hvA | hv1) | hv2
  · by_cases hvb : v ∈ Bad₀
    · exact hP_img ▸ hBad₀_cov hvb
    · exact mem_union_right _ (hPA_cov (mem_union_right _ (mem_sdiff.mpr ⟨hvA, hvb⟩)))
  · exact mem_union_right _ (hPA_cov (mem_union_left _ (mem_union_left _
      (by simp only [VP, mem_union]; exact Or.inl (Or.inl hv1)))))
  · exact mem_union_right _ (hPA_cov (mem_union_left _ (mem_union_left _
      (by simp only [VP, mem_union]; exact Or.inl (Or.inr hv2)))))

/-- **Antidirected absorbing path (Lemma 4.6)**: given `c₀ ≥ 0` and `K ≥ 0`,
for sufficiently small `ε > 0`, there exist `δ` with `ε ≤ δ ≤ 1 / 100000` and `n₀ ≥ 300000` such
that any `n ≥ n₀`-vertex oriented graph `D` with `σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n`, any
`(ε, K)`-nice partition `(A₀, B₀, C₀, D₀)`, and any two vertex-disjoint `D`-proper paths `P₁, P₂`
with respect to `δ`, admit an even-length alternating path `P` in `D.reverse` satisfying
`(L1)`–`(L4)`. -/
theorem exists_antidirected_absorbing_path {c₀ K : ℝ} (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ δ : ℝ, ε ≤ δ ∧ δ ≤ 1 / 100000 ∧
        ∃ n₀ : ℕ, 300000 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V →
            (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) →
            ∀ {A₀ B₀ C₀ D₀ : Finset V},
              IsNicePartition D ε K A₀ B₀ C₀ D₀ →
              ∀ {k₁ k₂ : ℕ} {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V},
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₁ P₁ →
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₂ P₂ →
                Disjoint (univ.image P₁) (univ.image P₂) →
                ∃ (k : ℕ) (P : Fin (k + 1) → V),
                  Even k ∧ 2 ≤ k ∧ IsAltPath D.reverse k P ∧
                  A₀ ∪ univ.image P₁ ∪ univ.image P₂ ⊆ univ.image P ∧
                  (∀ v : V, IsBadVertex D δ A₀ B₀ C₀ D₀ v → v ∈ univ.image P) ∧
                  P 0 ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P 0) ∧
                  P (Fin.last k) ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ (P (Fin.last k)) ∧
                  D.Adj (P 1) (P 0) ∧
                  D.Adj (P ⟨k - 1, by omega⟩) (P (Fin.last k)) ∧
                  (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
                    (Fintype.card V : ℝ) / 300 < (#(C₀ \ univ.image P) : ℝ) ∧
                  (#(C₀ ∩ univ.image P) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ) := by
  obtain ⟨ε₁, hε₁, hfn⟩ := exists_antidirected_absorbing_path_at_delta hc₀ hK
    (by norm_num : (0 : ℝ) < 1 / 100000) le_rfl
  refine ⟨min ε₁ (1 / 100000), lt_min hε₁ (by norm_num), fun {ε} hε0 hε ↦ ?_⟩
  obtain ⟨n₀, hn₀, hmain⟩ := hfn hε0 (hε.trans (min_le_left _ _))
  exact ⟨1 / 100000, hε.trans (min_le_right _ _), le_rfl, n₀, hn₀, hmain⟩

end AbsorbingPathMain

end Papers.arxiv_2511_11302
