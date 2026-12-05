module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.Elementary
import Papers.arxiv_2504_05861.HalfspaceSpanners
import Papers.arxiv_2504_05861.PolyPartitionCells

/-!
# Section 2.3: 3-Hop Spanners for Semi-Algebraic Graphs (`thm:3hop`)

This module proves **Theorem 2.4** (`thm:3hop`, `main.tex:401-456`): for constant dimension `D ≥ 1`,
constant arity `ℓ`, constant semi-algebraic description complexity `(s, Δ)`, and any `ε > 0`, every
`ℓ`-variate Boolean semi-algebraic bipartite graph `G_Φ[U, V]` on `|U| = |V| = n` vertices admits a
3-hop spanner with `O(n ^ ((3 * D - 2) / (2 * D - 1) + ε))` edges.

## Main definitions

* `semialgBipartiteGraph`: the bipartite graph `G_Φ[U, V]` defined by an `ℓ`-variate Boolean
  formula `Φ` applied to point-in-set membership predicates `[p_t(u) ∈ S_t(v)]`.

## Main results

* `exists_threeHopSpanner_semialg_asym`: asymmetric `(M, N)` 3-hop spanner bound
  `O(M ^ ((2D - 2)/(2D - 1) + ε/2) * N ^ (D/(2D - 1) + ε/2))` for `1 ≤ M, N`, `N ≤ M^2`,
  `M ≤ N^D`.
* `thm_3hop`: **Theorem 2.4** (`thm:3hop`, `main.tex:401-410`).
-/

namespace Papers.arxiv_2504_05861

public section

open SimpleGraph

/-- The `ℓ`-variate semi-algebraic bipartite graph `G_Φ[Fin m, Fin n]` (`main.tex:407`): an edge
connects `u : Fin m` and `v : Fin n` iff `Φ ([P 0 u ∈ S 0 v], ..., [P (ℓ-1) u ∈ S (ℓ-1) v])`. -/
@[expose] noncomputable def semialgBipartiteGraph {D ℓ m n : ℕ}
    (P : Fin ℓ → Fin m → (Fin D → ℝ))
    (S : Fin ℓ → Fin n → Set (Fin D → ℝ))
    (Φ : (Fin ℓ → Bool) → Bool) : SimpleGraph (Fin m ⊕ Fin n) := by
  classical
  exact bipartiteGraph fun u v ↦ Φ (fun t ↦ decide (P t u ∈ S t v)) = true

/-- Helper: choosing a branching parameter `r ≥ 2` such that `K * r ^ (-δ) ≤ 1 / 2` for any
positive `K` and `δ`. -/
lemma exists_r_pow_neg_le_half {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ r : ℕ, 2 ≤ r ∧ K * (r : ℝ) ^ (-δ) ≤ 1 / 2 := by
  let B : ℝ := (2 * K) ^ (1 / δ)
  let r : ℕ := max 2 (Nat.ceil B + 1)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ge : B ≤ (r : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : Nat.ceil B ≤ r := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact h1.trans (by exact_mod_cast h2)
  have hpow : 2 * K ≤ (r : ℝ) ^ δ := by
    calc 2 * K = (2 * K) ^ ((1 / δ) * δ) := by
          rw [one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ = B ^ δ := Real.rpow_mul (by positivity) _ _
      _ ≤ (r : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hr_ge hδ.le
  refine ⟨r, hr2, ?_⟩
  rw [Real.rpow_neg hr_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hr_pos δ)]
  linarith

/-- Lift a 3-hop spanner from an induced subproblem `(U₀, V₀)` (`U₀ ⊆ Fin m`, `V₀ ⊆ Fin n`) into
a subgraph of `G` on `Fin m ⊕ Fin n`. -/
private lemma lift_threeHop_semialg_piece {m n : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)}
    (U₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    {H₀ : SimpleGraph (Fin U₀.card ⊕ Fin V₀.card)}
    (eU : Fin U₀.card ≃ U₀) (eV : Fin V₀.card ≃ V₀)
    (hG_eq : ∀ (a : Fin U₀.card) (b : Fin V₀.card),
      H₀.Adj (Sum.inl a) (Sum.inr b) → G.Adj (Sum.inl (eU a).1) (Sum.inr (eV b).1))
    (hH₀_bip : ∀ x y, H₀.Adj x y →
      (∃ a b, x = Sum.inl a ∧ y = Sum.inr b) ∨ (∃ a b, x = Sum.inr b ∧ y = Sum.inl a))
    (hH₀_cov : ∀ (a : Fin U₀.card) (b : Fin V₀.card),
      G.Adj (Sum.inl (eU a).1) (Sum.inr (eV b).1) →
      ∃ p : H₀.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 3) :
    ∃ H : SimpleGraph (Fin m ⊕ Fin n),
      H ≤ G ∧
      H.edgeSet.ncard ≤ H₀.edgeSet.ncard ∧
      ∀ u ∈ U₀, ∀ v ∈ V₀, G.Adj (Sum.inl u) (Sum.inr v) →
        (∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3) ∧
        (∃ p : H.Walk (Sum.inr v) (Sum.inl u), p.length ≤ 3) := by
  classical
  let ι : Fin U₀.card ⊕ Fin V₀.card ↪ Fin m ⊕ Fin n :=
    ⟨Sum.map (fun a ↦ (eU a).1) (fun b ↦ (eV b).1),
      Sum.map_injective.mpr
        ⟨fun a₁ a₂ h ↦ eU.injective (Subtype.ext h),
         fun b₁ b₂ h ↦ eV.injective (Subtype.ext h)⟩⟩
  let H : SimpleGraph (Fin m ⊕ Fin n) := H₀.map ι
  have hHG : H ≤ G := by
    intro x y hxy
    obtain ⟨_, x₀, y₀, hxy₀, rfl, rfl⟩ := hxy
    rcases hH₀_bip x₀ y₀ hxy₀ with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · exact hG_eq a b hxy₀
    · exact (hG_eq a b hxy₀.symm).symm
  have hcard : H.edgeSet.ncard ≤ H₀.edgeSet.ncard := by
    have himg : H.edgeSet = Sym2.map ι '' H₀.edgeSet := SimpleGraph.edgeSet_map ι H₀
    rw [himg]
    exact Set.ncard_image_le (Set.toFinite _)
  refine ⟨H, hHG, hcard, fun u hu v hv huv ↦ ?_⟩
  let a : Fin U₀.card := eU.symm ⟨u, hu⟩
  let b : Fin V₀.card := eV.symm ⟨v, hv⟩
  have ha : (eU a).1 = u := by simp [a]
  have hb : (eV b).1 = v := by simp [b]
  have huv' : G.Adj (Sum.inl (eU a).1) (Sum.inr (eV b).1) := by rwa [ha, hb]
  obtain ⟨p, hp⟩ := hH₀_cov a b huv'
  let fHom : H₀ →g H := SimpleGraph.Embedding.toHom (SimpleGraph.Embedding.map ι H₀)
  let q : H.Walk (Sum.inl (eU a).1) (Sum.inr (eV b).1) := p.map fHom
  have hq_len : q.length ≤ 3 := by
    change (p.map fHom).length ≤ 3
    rw [Walk.length_map]
    exact hp
  rw [← ha, ← hb]
  exact ⟨⟨q, hq_len⟩, ⟨q.reverse, by rw [Walk.length_reverse]; exact hq_len⟩⟩

/-- Easy `lem_easy_3hop` fallback for `semialgBipartiteGraph`: always admits a 3-hop spanner with
at most `2 * m^2 + n` edges. -/
private lemma easy_semialg_3hop {D ℓ m n : ℕ}
    (P : Fin ℓ → Fin m → (Fin D → ℝ))
    (S : Fin ℓ → Fin n → Set (Fin D → ℝ))
    (Φ : (Fin ℓ → Bool) → Bool) :
    ∃ H : SimpleGraph (Fin m ⊕ Fin n),
      IsHopSpanner (semialgBipartiteGraph P S Φ) 3 H ∧
      H.edgeSet.ncard ≤ 2 * m ^ 2 + n := by
  have hV : ∀ v₁ v₂ : Fin n, ¬ (semialgBipartiteGraph P S Φ).Adj (Sum.inr v₁) (Sum.inr v₂) :=
    fun _ _ h ↦ h
  obtain ⟨H, hspan, hcard⟩ := lem_easy_3hop (semialgBipartiteGraph P S Φ) hV
  exact ⟨H, hspan, by simpa only [Fintype.card_fin] using hcard⟩

/-- Asymmetric **Theorem 2.4** (`thm:3hop`, `main.tex:412-456`): for `D ≥ 1`, complexity `(s, Δ)`,
arity `ℓ`, and `ε > 0`, there exists `C > 0` such that for all `m n : ℕ` and reals `M N` with
`1 ≤ M`, `1 ≤ N`, `N ≤ M^2`, `M ≤ N^D`, `m ≤ M`, `n ≤ N`, every `ℓ`-variate semi-algebraic
bipartite graph `G_Φ[Fin m, Fin n]` admits a 3-hop spanner with at most
`C * M ^ ((2D - 2)/(2D - 1) + ε/2) * N ^ (D/(2D - 1) + ε/2)` edges. -/
theorem exists_threeHopSpanner_semialg_asym (D s Δ ℓ : ℕ) (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ) (M N : ℝ),
        1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ D → (m : ℝ) ≤ M → (n : ℝ) ≤ N →
        ∀ (P : Fin ℓ → Fin m → (Fin D → ℝ))
          (S : Fin ℓ → Fin n → Set (Fin D → ℝ))
          (Φ : (Fin ℓ → Bool) → Bool),
          (∀ t v, HasBoundedDescriptionComplexity s Δ (S t v)) →
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            IsHopSpanner (semialgBipartiteGraph P S Φ) 3 H ∧
            (H.edgeSet.ncard : ℝ) ≤
              C * M ^ ((2 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) + ε / 2) *
                N ^ ((D : ℝ) / (2 * (D : ℝ) - 1) + ε / 2) := by
  classical
  let α : ℝ := (2 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) + ε / 2
  let β : ℝ := (D : ℝ) / (2 * (D : ℝ) - 1) + ε / 2
  obtain ⟨hα_pos, hβ_pos, _, hN_le_pow, hM_le_pow, hr_pow_id⟩ :=
    halfspace_exponent_identities hD hε
  obtain ⟨C_q, C_cross, hC_q_pos, hC_cross_pos, hpart⟩ :=
    exists_semialg_finite_partition D s Δ hD
  induction ℓ with
  | zero =>
    -- Base case `ℓ = 0`: `Φ` is constant, so `G` is either empty (`0` edges) or a biclique
    -- (`≤ m + n ≤ M + N ≤ 2 * M^α * N^β` edges)!
    refine ⟨2, by norm_num, fun m n M N hM1 hN1 hNM2 hMND hmM hnN P S Φ _ ↦ ?_⟩
    have hMN_pow : M + N ≤ 2 * (M ^ α * N ^ β) := by
      linarith [hM_le_pow M N hM1 hN1 hMND, hN_le_pow M N hM1 hN1 hNM2]
    by_cases hΦ : Φ Fin.elim0 = true
    · have hG_eq :
          semialgBipartiteGraph P S Φ = bipartiteGraph (fun (_ : Fin m) (_ : Fin n) ↦ True) := by
        ext x y
        rcases x with u | v <;> rcases y with u' | v' <;>
          simp [semialgBipartiteGraph, Subsingleton.elim _ Fin.elim0, hΦ]
      obtain ⟨H, hHspan, hHcard⟩ := exists_threeHopSpanner_biclique (U := Fin m) (V := Fin n)
      rw [← hG_eq] at hHspan
      refine ⟨H, hHspan, ?_⟩
      have hR : (H.edgeSet.ncard : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr hHcard
      calc (H.edgeSet.ncard : ℝ) ≤ M + N := by linarith
        _ ≤ 2 * (M ^ α * N ^ β) := hMN_pow
        _ = 2 * M ^ α * N ^ β := by ring
    · have hG_eq : semialgBipartiteGraph P S Φ = ⊥ := by
        ext x y
        rcases x with u | v <;> rcases y with u' | v' <;>
          simp [semialgBipartiteGraph, Subsingleton.elim _ Fin.elim0, hΦ]
      refine ⟨⊥, by rw [hG_eq]; exact isHopSpanner_bot 3, ?_⟩
      simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      have hM_pos : 0 < M := by linarith
      have hN_pos : 0 < N := by linarith
      positivity
  | succ ℓ ihℓ =>
    obtain ⟨C_prev, hC_prev_pos, hprev⟩ := ihℓ
    -- Branching factor `K0 := C_q + 2 * C_cross` so total recursive calls `≤ K0 * r^D`.
    let K0 : ℝ := C_q + 2 * C_cross
    have hK0_pos : 0 < K0 := by positivity
    let δ_exp : ℝ := ((D : ℝ) + 1) * ε / 2
    have hδ_pos : 0 < δ_exp := by positivity
    obtain ⟨r, hr2, hr_contract⟩ := exists_r_pow_neg_le_half hK0_pos hδ_pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrD_ge2 : 2 ≤ r ^ D := by
      calc 2 ≤ r := hr2
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ D := Nat.pow_le_pow_right (by omega) hD
    -- Choose `C` large enough to absorb: (1) small-`M`/`N` base cases, (2) `2 * C_q * r^D` calls
    -- to `ihℓ`, and (3) `K0 * r^D` easy-fallback calls when `N' > M'^2`.
    let B_base : ℝ := 2 * ((2 * (r : ℝ)) ^ D) ^ 2 + 2 * (r : ℝ) + 2 * ((r : ℝ) ^ D) ^ 2 + 1
    let C : ℝ := max (max B_base (4 * C_q * (r : ℝ) ^ D * C_prev))
      (6 * K0 * (r : ℝ) ^ D)
    have hC_pos : 0 < C := by positivity
    have hC_ge_base : B_base ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC_ge_prev : 2 * C_q * (r : ℝ) ^ D * C_prev ≤ C / 2 := by
      have : 4 * C_q * (r : ℝ) ^ D * C_prev ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hC_ge_easy : 3 * K0 * (r : ℝ) ^ D ≤ C / 2 := by
      have : 6 * K0 * (r : ℝ) ^ D ≤ C := le_max_right _ _
      linarith
    -- Strong induction on `Nat.floor N`!
    have hind : ∀ (t : ℕ) (m n : ℕ) (M N : ℝ),
        Nat.floor N = t →
        1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ D → (m : ℝ) ≤ M → (n : ℝ) ≤ N →
        ∀ (P : Fin (ℓ + 1) → Fin m → (Fin D → ℝ))
          (S : Fin (ℓ + 1) → Fin n → Set (Fin D → ℝ))
          (Φ : (Fin (ℓ + 1) → Bool) → Bool),
          (∀ j v, HasBoundedDescriptionComplexity s Δ (S j v)) →
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            IsHopSpanner (semialgBipartiteGraph P S Φ) 3 H ∧
            (H.edgeSet.ncard : ℝ) ≤ C * M ^ α * N ^ β := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro m n M N hfloor hM1 hN1 hNM2 hMND hmM hnN P S Φ hS
        have hM_pos : 0 < M := by linarith
        have hN_pos : 0 < N := by linarith
        have hMN_ge1 : 1 ≤ M ^ α * N ^ β :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hα_pos.le)
            (Real.one_le_rpow hN1 hβ_pos.le)
        -- Base case 1: `N < 2 * r` (so `M ≤ (2 * r) ^ D`).
        by_cases hNsmall : N < 2 * (r : ℝ)
        · obtain ⟨H, hHspan, hHcard⟩ := easy_semialg_3hop P S Φ
          refine ⟨H, hHspan, ?_⟩
          have hM_le : M ≤ (2 * (r : ℝ)) ^ D :=
            hMND.trans (pow_le_pow_left₀ hN_pos.le hNsmall.le D)
          have hcardR : (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) ^ 2 + (n : ℝ) := by
            have := (Nat.cast_le (α := ℝ)).mpr hHcard; push_cast at this; exact this
          have hm2 : (m : ℝ) ^ 2 ≤ ((2 * (r : ℝ)) ^ D) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) (hmM.trans hM_le) 2
          have hle_B : (H.edgeSet.ncard : ℝ) ≤ B_base := by
            dsimp only [B_base]; nlinarith [hnN, hNsmall]
          calc (H.edgeSet.ncard : ℝ) ≤ C := hle_B.trans hC_ge_base
            _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_right hC_pos.le hMN_ge1
            _ = C * M ^ α * N ^ β := by ring
        push Not at hNsmall
        -- Base case 2: `M < r ^ D` (easy bound gives `2 * r^(2D) + N ≤ C * M^α N^β`).
        by_cases hMsmall : M < (r : ℝ) ^ D
        · obtain ⟨H, hHspan, hHcard⟩ := easy_semialg_3hop P S Φ
          refine ⟨H, hHspan, ?_⟩
          have hcardR : (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) ^ 2 + (n : ℝ) := by
            have := (Nat.cast_le (α := ℝ)).mpr hHcard; push_cast at this; exact this
          have hm2 : (m : ℝ) ^ 2 ≤ ((r : ℝ) ^ D) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) (hmM.trans hMsmall.le) 2
          have hNpow := hN_le_pow M N hM1 hN1 hNM2
          have hB1 : 2 * ((r : ℝ) ^ D) ^ 2 + 1 ≤ B_base := by
            dsimp only [B_base]
            have : 0 ≤ 2 * ((2 * (r : ℝ)) ^ D) ^ 2 + 2 * (r : ℝ) := by positivity
            linarith
          calc (H.edgeSet.ncard : ℝ)
              ≤ 2 * ((r : ℝ) ^ D) ^ 2 + N := by linarith
            _ ≤ 2 * ((r : ℝ) ^ D) ^ 2 * (M ^ α * N ^ β) + 1 * (M ^ α * N ^ β) := by
                have := le_mul_of_one_le_right (show 0 ≤ 2 * ((r : ℝ) ^ D) ^ 2 by positivity)
                  hMN_ge1
                linarith
            _ = (2 * ((r : ℝ) ^ D) ^ 2 + 1) * (M ^ α * N ^ β) := by ring
            _ ≤ C * (M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right (hB1.trans hC_ge_base) (by positivity)
            _ = C * M ^ α * N ^ β := by ring
        push Not at hMsmall
        -- Main recursive step: `N ≥ 2 * r` and `M ≥ r ^ D`!
        let M' : ℝ := M / (r : ℝ) ^ D
        let N' : ℝ := N / (r : ℝ)
        have hM'1 : 1 ≤ M' := (one_le_div (by positivity)).mpr hMsmall
        have hN'2 : 2 ≤ N' := (le_div_iff₀ hr_pos).mpr (by linarith)
        have hN'1 : 1 ≤ N' := by linarith
        have hM'ND : M' ≤ N' ^ D := by
          dsimp only [M', N']
          rw [div_pow]
          exact div_le_div_of_nonneg_right hMND (by positivity)
        have hfloor_lt : Nat.floor N' < t := by
          rw [← hfloor]
          have h1 : N' + 1 ≤ N := by
            have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            have hN'ge2 : 2 ≤ N / (r : ℝ) := hN'2
            have : N = N' * (r : ℝ) := (div_mul_cancel₀ N hr_pos.ne').symm
            nlinarith
          have hfl : Nat.floor N' + 1 ≤ Nat.floor N := by
            rw [← Nat.floor_add_one (by linarith : 0 ≤ N')]
            exact Nat.floor_mono h1
          omega
        -- Apply `exists_semialg_finite_partition` on coordinate `0` (`P 0`, `S 0`), `k = r ^ D`.
        obtain ⟨q, partOf, hq_le, hpart_sz, hsplit_le⟩ :=
          hpart m n (r ^ D) hrD_ge2 (P 0) (S 0) (hS 0)
        let Ucell (c : Fin q) : Finset (Fin m) := Finset.univ.filter fun u ↦ partOf u = c
        let Vcross (c : Fin q) : Finset (Fin n) :=
          Finset.univ.filter fun v ↦ SplitsPart (P 0) (S 0 v) (Ucell c)
        let Vin (c : Fin q) : Finset (Fin n) :=
          Finset.univ.filter fun v ↦ ∀ u ∈ Ucell c, P 0 u ∈ S 0 v
        let Vout (c : Fin q) : Finset (Fin n) :=
          Finset.univ.filter fun v ↦ ∀ u ∈ Ucell c, P 0 u ∉ S 0 v
        have hUcell_le : ∀ c : Fin q, ((Ucell c).card : ℝ) ≤ M' := by
          intro c
          have hnat : (Ucell c).card ≤ max 1 (m / r ^ D) := hpart_sz c
          have hdivR : ((m / r ^ D : ℕ) : ℝ) ≤ M' := by
            dsimp only [M']
            rw [le_div_iff₀ (by positivity)]
            have h1 : (m / r ^ D) * r ^ D ≤ m := Nat.div_mul_le_self m (r ^ D)
            have h2 : (((m / r ^ D) * r ^ D : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
            push_cast at h2
            linarith
          have hmaxR : ((max 1 (m / r ^ D) : ℕ) : ℝ) ≤ M' := by
            rw [Nat.cast_max, Nat.cast_one]
            exact max_le hM'1 hdivR
          exact (Nat.cast_le.mpr hnat).trans hmaxR
        -- Chunk each `Vcross c` into chunks of size `≤ B_V := Nat.floor N' ≥ 2`.
        let B_V : ℕ := Nat.floor N'
        have hBV_ge2 : 2 ≤ B_V := Nat.le_floor hN'2
        have hBV_le : (B_V : ℝ) ≤ N' := Nat.floor_le (by linarith)
        have hBV_ge_half : N' / 2 ≤ (B_V : ℝ) := by
          have h1 : N' - 1 < (B_V : ℝ) := Nat.sub_one_lt_floor N'
          linarith
        have hchunks_ex : ∀ c : Fin q, ∃ chunks : List (Finset (Fin n)),
            (∀ W ∈ chunks, W ⊆ Vcross c ∧ W.card ≤ B_V) ∧
            (∀ v ∈ Vcross c, ∃ W ∈ chunks, v ∈ W) ∧
            chunks.length ≤ (Vcross c).card / B_V + 1 :=
          fun c ↦ exists_finset_chunks (Vcross c) (by omega)
        choose chunksOf hch_sub hch_cov hch_len using hchunks_ex
        -- Bound the total number of recursive `(ℓ + 1)`-level chunks across all `c : Fin q`!
        have hsum_Vcross : ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) ≤
            (n : ℝ) * (C_cross * ((r : ℝ) ^ D) ^ ((1 : ℝ) - 1 / (D : ℝ))) := by
          have hdouble : (∑ c : Fin q, (Vcross c).card) =
              ∑ v : Fin n, ({c : Fin q | SplitsPart (P 0) (S 0 v) (Ucell c)}).ncard := by
            have h1 : ∀ v : Fin n, ({c : Fin q | SplitsPart (P 0) (S 0 v) (Ucell c)}).ncard =
                (Finset.univ.filter fun c : Fin q ↦ SplitsPart (P 0) (S 0 v) (Ucell c)).card := by
              intro v
              have hs : {c : Fin q | SplitsPart (P 0) (S 0 v) (Ucell c)} =
                  ((Finset.univ.filter fun c : Fin q ↦
                    SplitsPart (P 0) (S 0 v) (Ucell c)) : Set (Fin q)) := by
                ext c; simp
              rw [hs, Set.ncard_coe_finset]
            simp_rw [h1, Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp only [Vcross]
            rw [Finset.card_filter]
          rw [hdouble]
          push_cast
          calc (∑ v : Fin n,
                (({c : Fin q | SplitsPart (P 0) (S 0 v) (Ucell c)}).ncard : ℝ))
              ≤ ∑ _v : Fin n, C_cross * (((r ^ D : ℕ) : ℝ)) ^ ((1 : ℝ) - 1 / (D : ℝ)) :=
                Finset.sum_le_sum fun v _ ↦ hsplit_le v
            _ = (n : ℝ) * (C_cross * ((r : ℝ) ^ D) ^ ((1 : ℝ) - 1 / (D : ℝ))) := by
                simp [Nat.cast_pow]
        have hpow_rD : ((r : ℝ) ^ D) ^ ((1 : ℝ) - 1 / (D : ℝ)) = (r : ℝ) ^ (D - 1) := by
          rw [← Real.rpow_natCast (r : ℝ) D, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast]
          congr 1
          have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          rw [Nat.cast_sub hD, Nat.cast_one]
          field_simp [hDne]
        have htot_chunks_le :
            ((∑ c : Fin q, (chunksOf c).length : ℕ) : ℝ) ≤ K0 * (r : ℝ) ^ D := by
          have hnat : (∑ c : Fin q, (chunksOf c).length) ≤
              ∑ c : Fin q, ((Vcross c).card / B_V + 1) :=
            Finset.sum_le_sum fun c _ ↦ hch_len c
          have hdiv_sum : ∀ c : Fin q,
              (((Vcross c).card / B_V : ℕ) : ℝ) ≤ ((Vcross c).card : ℝ) / (B_V : ℝ) := fun c ↦ by
            rw [le_div_iff₀ (by exact_mod_cast (show 0 < B_V by omega))]
            exact_mod_cast Nat.div_mul_le_self (Vcross c).card B_V
          have h1 : ((∑ c : Fin q, (chunksOf c).length : ℕ) : ℝ) ≤
              (q : ℝ) + ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) / (B_V : ℝ) := by
            calc ((∑ c : Fin q, (chunksOf c).length : ℕ) : ℝ)
                ≤ ((∑ c : Fin q, ((Vcross c).card / B_V + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
              _ = ∑ c : Fin q, ((((Vcross c).card / B_V : ℕ) : ℝ) + 1) := by
                  push_cast; rfl
              _ ≤ ∑ c : Fin q, (((Vcross c).card : ℝ) / (B_V : ℝ) + 1) :=
                  Finset.sum_le_sum fun c _ ↦ add_le_add (hdiv_sum c) le_rfl
              _ = (∑ c : Fin q, ((Vcross c).card : ℝ)) / (B_V : ℝ) + (q : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
              _ = (q : ℝ) + ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) / (B_V : ℝ) := by
                  push_cast; ring
          have hqR : (q : ℝ) ≤ C_q * (r : ℝ) ^ D := by
            simpa [Nat.cast_pow] using hq_le
          have h2 : ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) / (B_V : ℝ) ≤
              2 * C_cross * (r : ℝ) ^ D := by
            have hBV_pos : (0 : ℝ) < (B_V : ℝ) := by exact_mod_cast (show 0 < B_V by omega)
            have h3 : ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) / (B_V : ℝ) ≤
                (N * (C_cross * (r : ℝ) ^ (D - 1))) / (N' / 2) := by
              rw [hpow_rD] at hsum_Vcross
              have hnum : ((∑ c : Fin q, (Vcross c).card : ℕ) : ℝ) ≤
                  N * (C_cross * (r : ℝ) ^ (D - 1)) :=
                hsum_Vcross.trans (mul_le_mul_of_nonneg_right hnN (by positivity))
              exact div_le_div₀ (by positivity) hnum (by positivity) hBV_ge_half
            have h4 : (N * (C_cross * (r : ℝ) ^ (D - 1))) / (N' / 2) =
                2 * C_cross * (r : ℝ) ^ D := by
              have hrD_eq : (r : ℝ) ^ (D - 1) * (r : ℝ) = (r : ℝ) ^ D := by
                rw [← pow_succ, Nat.sub_add_cancel hD]
              dsimp only [N']
              rw [← hrD_eq]
              field_simp [hN_pos.ne', hr_pos.ne']
            linarith
          dsimp only [K0]; linarith
        -- Build the `(ℓ + 1)`-level recursive spanners for every `(c, W ∈ chunksOf c)`!
        let G := semialgBipartiteGraph P S Φ
        let subCost : ℝ := if N' ≤ M' ^ 2 then C * M' ^ α * N' ^ β else 3 * N'
        have hsubCost_nn : 0 ≤ subCost := by dsimp only [subCost]; split_ifs <;> positivity
        have hrec_piece : ∀ (c : Fin q) (W : Finset (Fin n)), W ∈ chunksOf c →
            ∃ H : SimpleGraph (Fin m ⊕ Fin n),
              H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ subCost ∧
              ∀ u ∈ Ucell c, ∀ v ∈ W, G.Adj (Sum.inl u) (Sum.inr v) →
                (∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3) ∧
                (∃ p : H.Walk (Sum.inr v) (Sum.inl u), p.length ≤ 3) := by
          intro c W hW
          let eU : Fin (Ucell c).card ≃ Ucell c := (Ucell c).equivFin.symm
          let eW : Fin W.card ≃ W := W.equivFin.symm
          let P' : Fin (ℓ + 1) → Fin (Ucell c).card → (Fin D → ℝ) := fun j a ↦ P j (eU a).1
          let S' : Fin (ℓ + 1) → Fin W.card → Set (Fin D → ℝ) := fun j b ↦ S j (eW b).1
          have hH0_ex : ∃ H₀ : SimpleGraph (Fin (Ucell c).card ⊕ Fin W.card),
              IsHopSpanner (semialgBipartiteGraph P' S' Φ) 3 H₀ ∧
              (H₀.edgeSet.ncard : ℝ) ≤ subCost := by
            dsimp only [subCost]
            split_ifs with hcond
            · exact iht (Nat.floor N') hfloor_lt (Ucell c).card W.card M' N' rfl hM'1 hN'1
                hcond hM'ND (hUcell_le c)
                ((Nat.cast_le.mpr (hch_sub c W hW).2).trans hBV_le)
                P' S' Φ (fun j b ↦ hS j (eW b).1)
            · push Not at hcond
              obtain ⟨H₀, h0span, h0card⟩ := easy_semialg_3hop P' S' Φ
              refine ⟨H₀, h0span, ?_⟩
              have h0R : (H₀.edgeSet.ncard : ℝ) ≤
                  2 * ((Ucell c).card : ℝ) ^ 2 + (W.card : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr h0card; push_cast at this; exact this
              have hU2 : ((Ucell c).card : ℝ) ^ 2 ≤ M' ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hUcell_le c) 2
              have hW_le : (W.card : ℝ) ≤ N' :=
                (Nat.cast_le.mpr (hch_sub c W hW).2).trans hBV_le
              linarith
          obtain ⟨H₀, h0span, h0card⟩ := hH0_ex
          obtain ⟨H, hHG, hHcard, hHcov⟩ := lift_threeHop_semialg_piece (G := G) (Ucell c) W eU eW
            (fun a b hab ↦ h0span.1 hab)
            (fun x y hxy ↦ by
              have hG₀ := h0span.1 hxy
              rcases x with a | b <;> rcases y with a' | b'
              · exact hG₀.elim
              · exact Or.inl ⟨a, b', rfl, rfl⟩
              · exact Or.inr ⟨a', b, rfl, rfl⟩
              · exact hG₀.elim)
            (fun a b hab ↦ (isHopSpanner_iff_walk.mp h0span).2 _ _ hab)
          exact ⟨H, hHG, (Nat.cast_le.mpr hHcard).trans h0card, hHcov⟩
        -- Build the `ℓ`-level spanners for `(Ucell c, Vin c)` and `(Ucell c, Vout c)`!
        have hprev_piece : ∀ (c : Fin q) (bVal : Bool),
            let Vside := if bVal then Vin c else Vout c
            ∃ H : SimpleGraph (Fin m ⊕ Fin n),
              H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ C_prev * M ^ α * N ^ β ∧
              ∀ u ∈ Ucell c, ∀ v ∈ Vside, G.Adj (Sum.inl u) (Sum.inr v) →
                (∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3) ∧
                (∃ p : H.Walk (Sum.inr v) (Sum.inl u), p.length ≤ 3) := by
          intro c bVal Vside
          let eU : Fin (Ucell c).card ≃ Ucell c := (Ucell c).equivFin.symm
          let eV : Fin Vside.card ≃ Vside := Vside.equivFin.symm
          let P' : Fin ℓ → Fin (Ucell c).card → (Fin D → ℝ) := fun j a ↦ P j.succ (eU a).1
          let S' : Fin ℓ → Fin Vside.card → Set (Fin D → ℝ) := fun j b ↦ S j.succ (eV b).1
          let Φ' : (Fin ℓ → Bool) → Bool := fun vec ↦ Φ (Fin.cons bVal vec)
          have hagree : ∀ (a : Fin (Ucell c).card) (b : Fin Vside.card),
              (semialgBipartiteGraph P' S' Φ').Adj (Sum.inl a) (Sum.inr b) ↔
                G.Adj (Sum.inl (eU a).1) (Sum.inr (eV b).1) := by
            intro a b
            have hdec : decide (P 0 (eU a).1 ∈ S 0 (eV b).1) = bVal := by
              cases bVal
              · have hv : (eV b).1 ∈ Vout c := (eV b).2
                have hnot : P 0 (eU a).1 ∉ S 0 (eV b).1 :=
                  (Finset.mem_filter.mp hv).2 (eU a).1 (eU a).2
                simp [hnot]
              · have hv : (eV b).1 ∈ Vin c := (eV b).2
                have hmem : P 0 (eU a).1 ∈ S 0 (eV b).1 :=
                  (Finset.mem_filter.mp hv).2 (eU a).1 (eU a).2
                simp [hmem]
            have hvec : Fin.cons bVal (fun j : Fin ℓ ↦ decide (P' j a ∈ S' j b)) =
                fun j : Fin (ℓ + 1) ↦ decide (P j (eU a).1 ∈ S j (eV b).1) := by
              funext j; cases j using Fin.cases with
              | zero => exact hdec.symm
              | succ j' => rfl
            simp [semialgBipartiteGraph, G, Φ', hvec]
          have hU_leM : ((Ucell c).card : ℝ) ≤ M :=
            (Nat.cast_le.mpr
              ((Finset.card_le_univ (Ucell c)).trans_eq (Fintype.card_fin m))).trans hmM
          have hV_leN : (Vside.card : ℝ) ≤ N :=
            (Nat.cast_le.mpr
              ((Finset.card_le_univ Vside).trans_eq (Fintype.card_fin n))).trans hnN
          obtain ⟨H₀, h0span, h0card⟩ := hprev (Ucell c).card Vside.card M N hM1 hN1 hNM2 hMND
            hU_leM hV_leN P' S' Φ' (fun j b ↦ hS j.succ (eV b).1)
          obtain ⟨H, hHG, hHcard, hHcov⟩ := lift_threeHop_semialg_piece (G := G) (Ucell c) Vside
            eU eV
            (fun a b hab ↦ (hagree a b).mp (h0span.1 hab))
            (fun x y hxy ↦ by
              have hG₀ := h0span.1 hxy
              rcases x with a | b <;> rcases y with a' | b'
              · exact hG₀.elim
              · exact Or.inl ⟨a, b', rfl, rfl⟩
              · exact Or.inr ⟨a', b, rfl, rfl⟩
              · exact hG₀.elim)
            (fun a b hab ↦ (isHopSpanner_iff_walk.mp h0span).2 _ _ ((hagree a b).mpr hab))
          exact ⟨H, hHG, (Nat.cast_le.mpr hHcard).trans h0card, hHcov⟩
        -- Collect all `(ℓ + 1)`-level pieces and all `ℓ`-level pieces into two lists!
        let recList : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (Finset.univ : Finset (Fin q)).toList.flatMap fun c ↦
            (chunksOf c).attach.map fun ⟨W, hW⟩ ↦ Classical.choose (hrec_piece c W hW)
        let prevList : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (Finset.univ : Finset (Fin q)).toList.flatMap fun c ↦
            [Classical.choose (hprev_piece c true), Classical.choose (hprev_piece c false)]
        let allList := recList ++ prevList
        obtain ⟨Htot, hHtot_span, hHtot_card⟩ := isHopSpanner_list_sup (G := G) (k := 3) allList
          (fun H hH ↦ by
            rcases List.mem_append.mp hH with hr | hp
            · obtain ⟨c, _, hHc⟩ := List.mem_flatMap.mp hr
              obtain ⟨⟨W, hW⟩, _, rfl⟩ := List.mem_map.mp hHc
              exact (Classical.choose_spec (hrec_piece c W hW)).1
            · obtain ⟨c, _, hHc⟩ := List.mem_flatMap.mp hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hHc
              rcases hHc with rfl | rfl
              · exact (Classical.choose_spec (hprev_piece c true)).1
              · exact (Classical.choose_spec (hprev_piece c false)).1)
          (fun x y hxy ↦ by
            have hcover_uv : ∀ (u : Fin m) (v : Fin n), G.Adj (Sum.inl u) (Sum.inr v) →
                ∃ H ∈ allList,
                  (∃ p : H.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3) ∧
                  (∃ p : H.Walk (Sum.inr v) (Sum.inl u), p.length ≤ 3) := by
              intro u v huv
              let c := partOf u
              have huC : u ∈ Ucell c := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
              by_cases hsp : SplitsPart (P 0) (S 0 v) (Ucell c)
              · have hvC : v ∈ Vcross c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsp⟩
                obtain ⟨W, hW, hvW⟩ := hch_cov c v hvC
                refine ⟨Classical.choose (hrec_piece c W hW),
                  List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr
                    (Finset.mem_univ c), List.mem_map.mpr ⟨⟨W, hW⟩, List.mem_attach _ _, rfl⟩⟩),
                  (Classical.choose_spec (hrec_piece c W hW)).2.2 u huC v hvW huv⟩
              · by_cases hmem : P 0 u ∈ S 0 v
                · have hvIn : v ∈ Vin c := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ v, fun u' hu' ↦ by
                      by_contra hnot; exact hsp ⟨⟨u, huC, hmem⟩, ⟨u', hu', hnot⟩⟩⟩
                  refine ⟨Classical.choose (hprev_piece c true),
                    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr
                      (Finset.mem_univ c), by simp⟩),
                    (Classical.choose_spec (hprev_piece c true)).2.2 u huC v hvIn huv⟩
                · have hvOut : v ∈ Vout c :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun u' hu' hmem' ↦
                      hsp ⟨⟨u', hu', hmem'⟩, ⟨u, huC, hmem⟩⟩⟩
                  refine ⟨Classical.choose (hprev_piece c false),
                    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr
                      (Finset.mem_univ c), by simp⟩),
                    (Classical.choose_spec (hprev_piece c false)).2.2 u huC v hvOut huv⟩
            rcases x with u | v <;> rcases y with u' | v'
            · exact hxy.elim
            · obtain ⟨H, hH, h1, _⟩ := hcover_uv u v' hxy
              exact ⟨H, hH, h1⟩
            · obtain ⟨H, hH, _, h2⟩ := hcover_uv u' v hxy.symm
              exact ⟨H, hH, h2⟩
            · exact hxy.elim)
        refine ⟨Htot, hHtot_span, ?_⟩
        -- Sum edge counts of `recList` and `prevList`!
        have hlist_bd : ∀ (L : List (SimpleGraph (Fin m ⊕ Fin n))) (B : ℝ),
            (∀ H ∈ L, (H.edgeSet.ncard : ℝ) ≤ B) →
            ((L.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤ (L.length : ℝ) * B := by
          intro L B hLB
          induction L with
          | nil => simp
          | cons A rest ihL =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
            have hA := hLB A List.mem_cons_self
            have hrest := ihL fun H hH ↦ hLB H (List.mem_cons_of_mem A hH)
            linarith
        have hrec_len : recList.length = ∑ c : Fin q, (chunksOf c).length := by
          dsimp only [recList]
          rw [List.length_flatMap]
          simp only [List.length_map, List.length_attach]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        have hprev_len : prevList.length = 2 * q := by
          dsimp only [prevList]
          rw [List.length_flatMap]
          simp only [List.length_cons, List.length_nil]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          change (∑ _c : Fin q, 2) = 2 * q
          simp [mul_comm]
        have hrec_sum : ((recList.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
            (K0 * (r : ℝ) ^ D) * subCost := by
          have h1 := hlist_bd recList subCost fun H hH ↦ by
            obtain ⟨c, _, hHc⟩ := List.mem_flatMap.mp hH
            obtain ⟨⟨W, hW⟩, _, rfl⟩ := List.mem_map.mp hHc
            exact (Classical.choose_spec (hrec_piece c W hW)).2.1
          rw [hrec_len] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right htot_chunks_le hsubCost_nn)
        have hrec_half : (K0 * (r : ℝ) ^ D) * subCost ≤ (C / 2) * (M ^ α * N ^ β) := by
          dsimp only [subCost]
          split_ifs with hcond
          · have hpow_ratio : M' ^ α * N' ^ β =
                ((r : ℝ) ^ D) ^ (-α) * (r : ℝ) ^ (-β) * (M ^ α * N ^ β) := by
              dsimp only [M', N']
              rw [Real.div_rpow hM_pos.le (by positivity), Real.div_rpow hN_pos.le hr_pos.le,
                Real.rpow_neg (by positivity), Real.rpow_neg hr_pos.le]
              ring
            have hfac : (K0 * (r : ℝ) ^ D) * (((r : ℝ) ^ D) ^ (-α) * (r : ℝ) ^ (-β)) ≤ 1 / 2 := by
              rw [hr_pow_id (r : ℝ) hr_pos, ← Real.rpow_natCast (r : ℝ) D, mul_assoc,
                ← Real.rpow_add hr_pos]
              have hexp : (D : ℝ) + (-((D : ℝ) + 1) * ε / 2 - (D : ℝ)) = -δ_exp := by
                dsimp only [δ_exp]; ring
              rw [hexp]
              exact hr_contract
            calc (K0 * (r : ℝ) ^ D) * (C * M' ^ α * N' ^ β)
                = C * ((K0 * (r : ℝ) ^ D) * (((r : ℝ) ^ D) ^ (-α) * (r : ℝ) ^ (-β))) *
                    (M ^ α * N ^ β) := by
                  rw [mul_assoc C, hpow_ratio]; ring
              _ ≤ C * (1 / 2) * (M ^ α * N ^ β) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC_pos.le)
                    (by positivity)
              _ = (C / 2) * (M ^ α * N ^ β) := by ring
          · have hN'le : N' ≤ N := div_le_self hN_pos.le (by exact_mod_cast (show 1 ≤ r by omega))
            calc (K0 * (r : ℝ) ^ D) * (3 * N')
                = (3 * K0 * (r : ℝ) ^ D) * N' := by ring
              _ ≤ (3 * K0 * (r : ℝ) ^ D) * N := mul_le_mul_of_nonneg_left hN'le (by positivity)
              _ ≤ (C / 2) * (M ^ α * N ^ β) :=
                  mul_le_mul hC_ge_easy (hN_le_pow M N hM1 hN1 hNM2) hN_pos.le (by positivity)
        have hprev_sum : ((prevList.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
            (C / 2) * (M ^ α * N ^ β) := by
          have h1 := hlist_bd prevList (C_prev * M ^ α * N ^ β) fun H hH ↦ by
            obtain ⟨c, _, hHc⟩ := List.mem_flatMap.mp hH
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hHc
            rcases hHc with rfl | rfl
            · exact (Classical.choose_spec (hprev_piece c true)).2.1
            · exact (Classical.choose_spec (hprev_piece c false)).2.1
          rw [hprev_len, Nat.cast_mul, Nat.cast_ofNat] at h1
          have hqR : (q : ℝ) ≤ C_q * (r : ℝ) ^ D := by simpa [Nat.cast_pow] using hq_le
          calc ((prevList.map fun H ↦ H.edgeSet.ncard).sum : ℝ)
              ≤ (2 * (q : ℝ)) * (C_prev * M ^ α * N ^ β) := h1
            _ ≤ (2 * (C_q * (r : ℝ) ^ D)) * (C_prev * M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (2 * C_q * (r : ℝ) ^ D * C_prev) * (M ^ α * N ^ β) := by ring
            _ ≤ (C / 2) * (M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right hC_ge_prev (by positivity)
        have htot_R : (Htot.edgeSet.ncard : ℝ) ≤
            ((recList.map fun H ↦ H.edgeSet.ncard).sum : ℝ) +
            ((prevList.map fun H ↦ H.edgeSet.ncard).sum : ℝ) := by
          have hnat : Htot.edgeSet.ncard ≤
              (recList.map fun H ↦ H.edgeSet.ncard).sum +
              (prevList.map fun H ↦ H.edgeSet.ncard).sum := by
            simpa [allList, List.map_append, List.sum_append] using hHtot_card
          have hR := (Nat.cast_le (α := ℝ)).mpr hnat
          simpa only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def] using hR
        calc (Htot.edgeSet.ncard : ℝ)
            ≤ (C / 2) * (M ^ α * N ^ β) + (C / 2) * (M ^ α * N ^ β) := by
              linarith [hrec_sum.trans hrec_half, hprev_sum]
          _ = C * M ^ α * N ^ β := by ring
    exact ⟨C, hC_pos, fun m n M N hM1 hN1 hNM2 hMND hmM hnN P S Φ hS ↦
      hind (Nat.floor N) m n M N rfl hM1 hN1 hNM2 hMND hmM hnN P S Φ hS⟩

/-- **Theorem 2.4** (`thm:3hop`, `main.tex:401-410`): for every constant dimension `D ≥ 1`,
arity `ℓ`, description complexity `(s, Δ)`, and `ε > 0`, there exists `C > 0` such that for any
`n : ℕ`, points `P : Fin ℓ → Fin n → ℝ^D`, semi-algebraic sets `S : Fin ℓ → Fin n → Set ℝ^D` of
complexity `(s, Δ)`, and Boolean formula `Φ : (Fin ℓ → Bool) → Bool`, the bipartite semi-algebraic
graph `G_Φ[Fin n, Fin n]` admits a 3-hop spanner with at most
`C * n ^ ((3 * D - 2) / (2 * D - 1) + ε)` edges. -/
theorem thm_3hop (D s Δ ℓ : ℕ) (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : Fin ℓ → Fin n → (Fin D → ℝ))
        (S : Fin ℓ → Fin n → Set (Fin D → ℝ))
        (Φ : (Fin ℓ → Bool) → Bool),
        (∀ t v, HasBoundedDescriptionComplexity s Δ (S t v)) →
        ∃ H : SimpleGraph (Fin n ⊕ Fin n),
          IsHopSpanner (semialgBipartiteGraph P S Φ) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤
            C * (n : ℝ) ^ ((3 * (D : ℝ) - 2) / (2 * (D : ℝ) - 1) + ε) := by
  obtain ⟨C, hC, hasym⟩ := exists_threeHopSpanner_semialg_asym D s Δ ℓ hD hε
  refine ⟨C, hC, fun n P S Φ hS ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⊥, ?_, by simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]; positivity⟩
    rw [isHopSpanner_iff_walk]
    exact ⟨bot_le, fun x _ _ ↦ by rcases x with i | j <;> exact Fin.elim0 ‹_›⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnD : (n : ℝ) ≤ (n : ℝ) ^ D := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ D := pow_le_pow_right₀ hn1 hD
    obtain ⟨H, hHspan, hHcard⟩ :=
      hasym n n (n : ℝ) (n : ℝ) hn1 hn1 hn2 hnD le_rfl le_rfl P S Φ hS
    have hadd := (halfspace_exponent_identities hD hε).2.2.1
    rw [mul_assoc, ← Real.rpow_add (by positivity), hadd] at hHcard
    exact ⟨H, hHspan, hHcard⟩

end

end Papers.arxiv_2504_05861
