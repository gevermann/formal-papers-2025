module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.CompleteLagrangian
public import Papers.arxiv_2507_17666.CompleteReduction
public import Papers.arxiv_2507_17666.UndirectedReduction
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Lagrangian and Edge-Density Theorems (`arXiv:2507.17666`)

Combines Sections 1–4 of Veronica Phan's *A simple proof that the edge density of Fon-der-Flaass
`(3,4)`-graph is `≥ (7/16)(1 - o(1))`* (`arXiv:2507.17666`) to establish:

1. **Theorem ** (`bfLagrangian_le`): for every simple graph `G` on a finite vertex
   type `V` and every nonnegative weight assignment `w : V → ℝ` with `∑ x, w x = 1`,
   `bfLagrangian G w ≤ 3 / 32`.
2. **Theorem ** (`cfLagrangian_le`): for every oriented digraph `Γ` on `V` and
   probability weights `w : V → ℝ`, `cfLagrangian Γ w ≤ 3 / 32`.
3. **Theorem ** (`complFdfHypergraph_edgeDensity_le`,
   `exists_tendsto_zero_complFdfHypergraph_edgeDensity_le`,
   `eventually_complFdfHypergraph_edgeDensity_le`): assigning uniform weights `1 / |V|` yields
   `(complFdfHypergraph Γ).edgeDensity ≤ (9 / 16) * (1 + o(1))` (with explicit quantitative error
   `cfDensityError |V| = (3 * |V| - 2) / ((|V| - 1) * (|V| - 2))` for `|V| ≥ 3`).
4. **Title / Abstract Theorem for `F(Γ)`** (`fdfHypergraph_edgeDensity_ge`,
   `exists_tendsto_zero_fdfHypergraph_edgeDensity_ge`,
   `isThreeFourGraph_and_eventually_edgeDensity_ge_fdfHypergraph`): every Fon-der-Flaass `3`-graph
   `fdfHypergraph Γ` of an oriented `directedC4`-free digraph `Γ` is a `(3, 4)`-graph whose edge
   density is at least `(7 / 16) * (1 - o(1))`.
5. **Non-vacuity witness** (`fdfHypergraph_fin4_nonvacuous_witness`): concrete oriented
   `directedC4`-free digraph on `Fin 4` realizing `IsThreeFourGraph` with both `fdfHypergraph Γ`
   and `complFdfHypergraph Γ` nonempty and satisfying all density bounds.

## Main declarations

- `bfLagrangian_le`
- `cfLagrangian_le`
- `cfDensityError`, `cfDensityError_def`, `cfDensityError_nonneg`, `tendsto_cfDensityError`
- `card_edges_complFdfHypergraph_le_of_isOriented`, `card_edges_complFdfHypergraph_le`,
  `complFdfHypergraph_edgeDensity_le`, `exists_tendsto_zero_complFdfHypergraph_edgeDensity_le`,
  `eventually_complFdfHypergraph_edgeDensity_le`
- `fdfDensityError`, `fdfDensityError_def`, `fdfDensityError_nonneg`, `tendsto_fdfDensityError`,
  `fdfHypergraph_edgeDensity_ge`, `exists_tendsto_zero_fdfHypergraph_edgeDensity_ge`,
  `isThreeFourGraph_and_eventually_edgeDensity_ge_fdfHypergraph`
- `fdfHypergraph_fin4_nonvacuous_witness`

## Source correspondence

`main.tex`:
- Abstract & Section 1 (`F(Γ)` is a `(3,4)`-graph of density `≥ (7 / 16)(1 - o(1))`):
  `fdfHypergraph_edgeDensity_ge`, `exists_tendsto_zero_fdfHypergraph_edgeDensity_ge`,
  `isThreeFourGraph_and_eventually_edgeDensity_ge_fdfHypergraph`.
- Section 1 (, , uniform specialization `x = 1 / |V|`):
  `cfLagrangian_le`, `complFdfHypergraph_edgeDensity_le`,
  `exists_tendsto_zero_complFdfHypergraph_edgeDensity_le`,
  `eventually_complFdfHypergraph_edgeDensity_le`.
- Section 2: `bfLagrangian_le`.

## Formalization Notes

None for the theorem statements formalized in this module; see `Papers.arxiv_2507_17666.Errata`
and `Papers/arxiv_2507_17666/README.md` (`## Formalization Notes`) for two intermediate
proof-step repairs in Section 3.
-/

public section

open Finset Filter

namespace Papers.arxiv_2507_17666

section MainTheorems

variable {V : Type*}

/-- **Theorem ** (`arXiv:2507.17666`, Section 2): for any simple graph `G` on a
finite vertex type `V` and any nonnegative vertex weights `w : V → ℝ` summing to `1`,
`bfLagrangian G w ≤ 3 / 32`. -/
theorem bfLagrangian_le [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    bfLagrangian G w ≤ 3 / 32 := by
  obtain ⟨m, w', _, hw'_nonneg, hw'_sum, hle⟩ :=
    exists_top_fin_bfLagrangian_ge G hw_nonneg hw_sum
  exact hle.trans (bfLagrangian_top_fin_le hw'_nonneg hw'_sum)

/-- **Theorem ** (`arXiv:2507.17666`, Section 1): for any oriented digraph `Γ` on a
finite vertex type `V` and any nonnegative vertex weights `w : V → ℝ` summing to `1`,
`cfLagrangian Γ w ≤ 3 / 32`. -/
theorem cfLagrangian_le [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented) {w : V → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    cfLagrangian Γ w ≤ 3 / 32 :=
  (cfLagrangian_le_bfLagrangian hΓ hw_nonneg hw_sum).trans
    (bfLagrangian_le _ hw_nonneg hw_sum)

/-- Explicit asymptotic error term `(3n - 2) / ((n - 1)(n - 2))` (for `n ≥ 3`, `0` otherwise)
satisfying `n ^ 2 / ((n - 1)(n - 2)) = 1 + cfDensityError n`. -/
noncomputable def cfDensityError (n : ℕ) : ℝ :=
  if 3 ≤ n then (3 * (n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) else 0

/-- Definitional unfolding of `cfDensityError`. -/
lemma cfDensityError_def (n : ℕ) :
    cfDensityError n =
      if 3 ≤ n then (3 * (n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) else 0 := by
  rfl

/-- `cfDensityError n` is nonnegative for all `n : ℕ`. -/
lemma cfDensityError_nonneg (n : ℕ) : 0 ≤ cfDensityError n := by
  rw [cfDensityError_def]
  split_ifs with hn
  · have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : 0 ≤ 3 * (n : ℝ) - 2 := by linarith
    have hden : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    exact div_nonneg hnum hden.le
  · exact le_rfl

/-- The error term `cfDensityError n` tends to `0` as `n → ∞`. -/
theorem tendsto_cfDensityError : Tendsto cfDensityError atTop (nhds 0) := by
  have hlim1 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ) - 2 / ((n : ℝ) ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) ^ 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using h1.sub h2
  have hlim2 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ)) * (1 - (2 : ℝ) / (n : ℝ)))
      atTop (nhds 1) := by
    have hd1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hd2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd1
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd2
    simpa using h1.mul h2
  have hratio :
      Tendsto (fun n : ℕ ↦ ((3 : ℝ) / (n : ℝ) - 2 / ((n : ℝ) ^ 2)) /
          ((1 - (1 : ℝ) / (n : ℝ)) * (1 - (2 : ℝ) / (n : ℝ))))
        atTop (nhds 0) := by
    have hd := hlim1.div hlim2 one_ne_zero
    rwa [zero_div] at hd
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [cfDensityError_def]
  simp only [hn, ↓reduceIte]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1, hn2]

/-- Edge-count bound `#CF(Γ) ≤ (3 / 32) * |V|^3` for any oriented digraph `Γ`, obtained by
applying Theorem  to the uniform weight `w(x) = 1 / |V|`. -/
theorem card_edges_complFdfHypergraph_le_of_isOriented [Fintype V] {Γ : Digraph V}
    (hΓ : Γ.IsOriented) :
    (#(complFdfHypergraph Γ).edges : ℝ) ≤ ((3 : ℝ) / 32) * (Fintype.card V : ℝ) ^ 3 := by
  classical
  by_cases h0 : Fintype.card V = 0
  · have hcard0 := (complFdfHypergraph Γ).card_edges_le
    rw [h0] at hcard0 ⊢
    have he0 : #(complFdfHypergraph Γ).edges = 0 := by simpa using hcard0
    simp [he0]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    let w : V → ℝ := fun _ ↦ (1 : ℝ) / (Fintype.card V : ℝ)
    have hw_nonneg : ∀ x : V, 0 ≤ w x := fun _ ↦ by positivity
    have hw_sum : ∑ x : V, w x = 1 := by
      simp [w, mul_inv_cancel₀ hpos.ne']
    have hL := cfLagrangian_le hΓ hw_nonneg hw_sum
    have hprod :
        ∑ e ∈ (complFdfHypergraph Γ).edges, ∏ v ∈ e, w v =
          (#(complFdfHypergraph Γ).edges : ℝ) / (Fintype.card V : ℝ) ^ 3 := by
      have hterm : ∀ e ∈ (complFdfHypergraph Γ).edges,
          (∏ v ∈ e, w v) = (1 : ℝ) / (Fintype.card V : ℝ) ^ 3 := fun e he ↦ by
        rw [prod_const, (complFdfHypergraph Γ).edge_card e he]
        simp only [one_div, inv_pow]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      ring
    have harc :
        0 ≤ ((1 : ℝ) / 2) * ∑ x : V, ∑ y : V, if Γ.Adj x y then (w x) ^ 2 * w y else 0 :=
      mul_nonneg (by norm_num) <| sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ by
        split_ifs
        · exact mul_nonneg (sq_nonneg _) (hw_nonneg y)
        · exact le_rfl
    have hle_div :
        (#(complFdfHypergraph Γ).edges : ℝ) / (Fintype.card V : ℝ) ^ 3 ≤ 3 / 32 := by
      rw [cfLagrangian_eq_sum, TauCeti.UniformHypergraph.lagrangianPoly_def] at hL
      rw [hprod] at hL
      linarith
    have hpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 := pow_pos hpos 3
    exact (div_le_iff₀ hpow_pos).mp hle_div

/-- Edge-count bound `#CF(D) ≤ (3 / 32) * |V|^3` for any digraph `D` on a finite vertex type `V`
(without assuming orientation), proved by selecting an orientation contained in `D`. -/
theorem card_edges_complFdfHypergraph_le [Fintype V] (D : Digraph V) :
    (#(complFdfHypergraph D).edges : ℝ) ≤ ((3 : ℝ) / 32) * (Fintype.card V : ℝ) ^ 3 := by
  let Γ : Digraph V :=
    ⟨fun x y ↦ x ≠ y ∧ ((D.Adj x y ∧ ¬ D.Adj y x) ∨ (D.Adj x y ∧ D.Adj y x ∧ WellOrderingRel x y))⟩
  have hΓ : Γ.IsOriented := by
    rintro x y ⟨_, hxy⟩ ⟨_, hyx⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, _, hwo1⟩
    · rcases hyx with ⟨h3, _⟩ | ⟨h3, _, _⟩ <;> exact h2 h3
    · rcases hyx with ⟨_, h4⟩ | ⟨_, _, hwo2⟩
      · exact h4 h1
      · exact asymm_of WellOrderingRel hwo1 hwo2
  have hsub_adj : ∀ x y : V, Γ.Adj x y → D.Adj x y := fun x y ⟨_, h⟩ ↦
    h.elim And.left And.left
  have hsimple : Γ.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine and_congr_right fun hne ↦ ⟨fun h ↦ h.elim (fun hxy ↦ .inl (hsub_adj x y hxy))
      (fun hyx ↦ .inr (hsub_adj y x hyx)), fun h ↦ ?_⟩
    rcases h with hxy | hyx
    · by_cases hyx : D.Adj y x
      · rcases trichotomous_of WellOrderingRel x y with hwo | rfl | hwo
        · exact .inl ⟨hne, .inr ⟨hxy, hyx, hwo⟩⟩
        · exact absurd rfl hne
        · exact .inr ⟨hne.symm, .inr ⟨hyx, hxy, hwo⟩⟩
      · exact .inl ⟨hne, .inl ⟨hxy, hyx⟩⟩
    · by_cases hxy : D.Adj x y
      · rcases trichotomous_of WellOrderingRel x y with hwo | rfl | hwo
        · exact .inl ⟨hne, .inr ⟨hxy, hyx, hwo⟩⟩
        · exact absurd rfl hne
        · exact .inr ⟨hne.symm, .inr ⟨hyx, hxy, hwo⟩⟩
      · exact .inr ⟨hne.symm, .inl ⟨hyx, hxy⟩⟩
  have hsub_edges : (complFdfHypergraph D).edges ⊆ (complFdfHypergraph Γ).edges := by
    classical
    intro e he
    rw [Digraph.mem_complFdfHypergraph_edges_iff] at he ⊢
    refine ⟨he.1, hsimple.symm ▸ he.2.1, fun x hx y hy z hz hxy hyz hxz hadj ↦
      he.2.2 x hx y hy z hz hxy hyz hxz ⟨hsub_adj x y hadj.1, hsub_adj x z hadj.2⟩⟩
  have hle : (#(complFdfHypergraph D).edges : ℝ) ≤ (#(complFdfHypergraph Γ).edges : ℝ) := by
    exact_mod_cast card_le_card hsub_edges
  exact hle.trans (card_edges_complFdfHypergraph_le_of_isOriented hΓ)

private lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h1 : (3 : ℕ).factorial * n.choose 3 = n.descFactorial 3 :=
    (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  rw [show (3 : ℕ).factorial = 6 by decide] at h1
  rw [h1, show (3 : ℕ) = 1 + 1 + 1 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one]
  ring

private lemma choose_three_pos_real (n : ℕ) (hn : 3 ≤ n) : (0 : ℝ) < (n.choose 3 : ℝ) := by
  exact_mod_cast Nat.choose_pos hn

private lemma nine_div_sixteen_mul_one_add_cfDensityError {n : ℕ} (hn : 3 ≤ n) :
    ((3 : ℝ) / 32) * (n : ℝ) ^ 3 / (n.choose 3 : ℝ) =
      ((9 : ℝ) / 16) * (1 + cfDensityError n) := by
  rw [cfDensityError_def]
  simp only [hn, ↓reduceIte]
  have h6 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hnat := six_mul_choose_three n
    have hcast : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ n by omega)]
        norm_num
      have hn' := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hn'
      rw [h1, h2] at hn'
      exact hn'
    linarith
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [h6]
  field_simp [hn1, hn2]
  ring

/-- Quantitative finite-order bound for **Theorem ** (`arXiv:2507.17666`, Section 1):
for any finite vertex type `V` and any digraph `D : Digraph V`, the edge density of `CF(D)` is at
most `(9 / 16) * (1 + cfDensityError |V|)`. -/
theorem complFdfHypergraph_edgeDensity_le [Fintype V] (D : Digraph V) :
    ((complFdfHypergraph D).edgeDensity : ℝ) ≤
      ((9 : ℝ) / 16) * (1 + cfDensityError (Fintype.card V)) := by
  by_cases hn : 3 ≤ Fintype.card V
  · rw [TauCeti.UniformHypergraph.edgeDensity_def]
    push_cast
    calc (#(complFdfHypergraph D).edges : ℝ) / ((Fintype.card V).choose 3 : ℝ)
        ≤ (((3 : ℝ) / 32) * (Fintype.card V : ℝ) ^ 3) / ((Fintype.card V).choose 3 : ℝ) :=
          div_le_div_of_nonneg_right (card_edges_complFdfHypergraph_le D)
            (choose_three_pos_real _ hn).le
      _ = ((9 : ℝ) / 16) * (1 + cfDensityError (Fintype.card V)) :=
          nine_div_sixteen_mul_one_add_cfDensityError hn
  · have h0 : (complFdfHypergraph D).edgeDensity = 0 :=
      (complFdfHypergraph D).edgeDensity_eq_zero_of_card_lt (lt_of_not_ge hn)
    rw [h0, Rat.cast_zero]
    exact mul_nonneg (by norm_num) (by linarith [cfDensityError_nonneg (Fintype.card V)])

/-- **Theorem ** (asymptotic `(9 / 16)(1 + o(1))` formulation): there exists
`c : ℕ → ℝ` with `c n → 0` as `n → ∞` such that for every finite vertex type `V` and every digraph
`Γ : Digraph V`, `(complFdfHypergraph Γ).edgeDensity ≤ (9 / 16) * (1 + c |V|)`. -/
theorem exists_tendsto_zero_complFdfHypergraph_edgeDensity_le :
    ∃ c : ℕ → ℝ, Tendsto c atTop (nhds 0) ∧
      ∀ {V : Type*} [Fintype V] (Γ : Digraph V),
        ((complFdfHypergraph Γ).edgeDensity : ℝ) ≤ ((9 : ℝ) / 16) * (1 + c (Fintype.card V)) :=
  ⟨cfDensityError, tendsto_cfDensityError, fun Γ ↦ complFdfHypergraph_edgeDensity_le Γ⟩

/-- `ε`-`N` asymptotic version of **Theorem **: for every `ε > 0`, for all
sufficiently large finite vertex types `V` and every digraph `Γ : Digraph V`,
`(complFdfHypergraph Γ).edgeDensity ≤ (9 / 16) * (1 + ε)`. -/
theorem eventually_complFdfHypergraph_edgeDensity_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V → ∀ (Γ : Digraph V),
      ((complFdfHypergraph Γ).edgeDensity : ℝ) ≤ ((9 : ℝ) / 16) * (1 + ε) := by
  have hlim : ∀ᶠ n in atTop, cfDensityError n ≤ ε :=
    tendsto_cfDensityError.eventually (Iic_mem_nhds hε)
  rw [eventually_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim
  refine ⟨N, fun {V} _ hV Γ ↦ (complFdfHypergraph_edgeDensity_le Γ).trans ?_⟩
  have hle : 1 + cfDensityError (Fintype.card V) ≤ 1 + ε := by linarith [hN _ hV]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- Explicit asymptotic error term for `F(Γ)`: `(9 / 7) * cfDensityError n` for `n ≥ 3`, and `1`
for `n < 3`. -/
noncomputable def fdfDensityError (n : ℕ) : ℝ :=
  if 3 ≤ n then ((9 : ℝ) / 7) * cfDensityError n else 1

/-- Definitional unfolding of `fdfDensityError`. -/
lemma fdfDensityError_def (n : ℕ) :
    fdfDensityError n = if 3 ≤ n then ((9 : ℝ) / 7) * cfDensityError n else 1 := by
  rfl

/-- `fdfDensityError n` is nonnegative for all `n : ℕ`. -/
lemma fdfDensityError_nonneg (n : ℕ) : 0 ≤ fdfDensityError n := by
  rw [fdfDensityError_def]
  split_ifs
  · exact mul_nonneg (by norm_num) (cfDensityError_nonneg n)
  · exact zero_le_one

/-- The error term `fdfDensityError n` tends to `0` as `n → ∞`. -/
theorem tendsto_fdfDensityError : Tendsto fdfDensityError atTop (nhds 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ ((9 : ℝ) / 7) * cfDensityError n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ((9 : ℝ) / 7))).mul tendsto_cfDensityError
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [fdfDensityError_def]
  simp only [hn, ↓reduceIte]

/-- Quantitative finite-order lower bound on the edge density of the Fon-der-Flaass `3`-graph
`F(Γ)`: for any finite vertex type `V` and digraph `Γ : Digraph V`,
`(7 / 16) * (1 - fdfDensityError |V|) ≤ (fdfHypergraph Γ).edgeDensity`. -/
theorem fdfHypergraph_edgeDensity_ge [Fintype V] (Γ : Digraph V) :
    ((7 : ℝ) / 16) * (1 - fdfDensityError (Fintype.card V)) ≤
      ((fdfHypergraph Γ).edgeDensity : ℝ) := by
  by_cases hn : 3 ≤ Fintype.card V
  · have hsum_edges := card_edges_fdfHypergraph_add_complFdfHypergraph Γ
    have hch_pos : (0 : ℝ) < ((Fintype.card V).choose 3 : ℝ) := choose_three_pos_real _ hn
    have hsum_dens :
        ((fdfHypergraph Γ).edgeDensity : ℝ) + ((complFdfHypergraph Γ).edgeDensity : ℝ) = 1 := by
      rw [TauCeti.UniformHypergraph.edgeDensity_def, TauCeti.UniformHypergraph.edgeDensity_def]
      push_cast
      have hcast : (#(fdfHypergraph Γ).edges : ℝ) + (#(complFdfHypergraph Γ).edges : ℝ) =
          ((Fintype.card V).choose 3 : ℝ) := by
        exact_mod_cast hsum_edges
      rw [← add_div, hcast, div_self hch_pos.ne']
    have hcf := complFdfHypergraph_edgeDensity_le Γ
    rw [fdfDensityError_def]
    simp only [hn, ↓reduceIte]
    linarith
  · rw [fdfDensityError_def]
    simp only [hn, ↓reduceIte]
    have h0 : 0 ≤ (fdfHypergraph Γ).edgeDensity := (fdfHypergraph Γ).edgeDensity_nonneg
    have h0' : (0 : ℝ) ≤ ((fdfHypergraph Γ).edgeDensity : ℝ) := by exact_mod_cast h0
    linarith

/-- **Headline `(7 / 16)(1 - o(1))` density lower bound** for `F(Γ)` (`arXiv:2507.17666`,
Title & Abstract): there exists `c : ℕ → ℝ` with `c n → 0` as `n → ∞` such that every finite
digraph `Γ` satisfies `(7 / 16) * (1 - c |V|) ≤ (fdfHypergraph Γ).edgeDensity`. -/
theorem exists_tendsto_zero_fdfHypergraph_edgeDensity_ge :
    ∃ c : ℕ → ℝ, Tendsto c atTop (nhds 0) ∧
      ∀ {V : Type*} [Fintype V] (Γ : Digraph V),
        ((7 : ℝ) / 16) * (1 - c (Fintype.card V)) ≤ ((fdfHypergraph Γ).edgeDensity : ℝ) :=
  ⟨fdfDensityError, tendsto_fdfDensityError, fun Γ ↦ fdfHypergraph_edgeDensity_ge Γ⟩

/-- **Combined Fon-der-Flaass `(3, 4)`-graph theorem** (`arXiv:2507.17666`, Abstract & Section 1):
for any `ε > 0`, there exists `N : ℕ` such that for every oriented `directedC4`-free digraph `Γ`
on a finite vertex type `V`, `fdfHypergraph Γ` is a `(3, 4)`-graph, and whenever `N ≤ |V|`, its
edge density is at least `(7 / 16) * (1 - ε)`. -/
theorem isThreeFourGraph_and_eventually_edgeDensity_ge_fdfHypergraph {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {Γ : Digraph V},
      Γ.IsOriented → IsEmpty (directedC4.Embedding Γ) →
        IsThreeFourGraph (fdfHypergraph Γ) ∧
          (N ≤ Fintype.card V →
            ((7 : ℝ) / 16) * (1 - ε) ≤ ((fdfHypergraph Γ).edgeDensity : ℝ)) := by
  have hlim : ∀ᶠ n in atTop, fdfDensityError n ≤ ε :=
    tendsto_fdfDensityError.eventually (Iic_mem_nhds hε)
  rw [eventually_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim
  refine ⟨N, fun {V} _ {Γ} hΓ hC4 ↦ ⟨isThreeFourGraph_fdfHypergraph hΓ hC4, fun hV ↦ ?_⟩⟩
  refine le_trans ?_ (fdfHypergraph_edgeDensity_ge Γ)
  have hle : 1 - ε ≤ 1 - fdfDensityError (Fintype.card V) := by linarith [hN _ hV]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- **Combined Fon-der-Flaass `(3, 4)`-graph `1 - o(1)` theorem** (`arXiv:2507.17666`,
Title & Abstract): there exists `c : ℕ → ℝ` tending to `0` as `n → ∞` such that for every
oriented `directedC4`-free digraph `Γ` on a finite vertex type `V`, `fdfHypergraph Γ` is a
`(3, 4)`-graph and `(7 / 16) * (1 - c |V|) ≤ (fdfHypergraph Γ).edgeDensity`. -/
theorem isThreeFourGraph_and_exists_tendsto_zero_fdfHypergraph_edgeDensity_ge :
    ∃ c : ℕ → ℝ, Tendsto c atTop (nhds 0) ∧
      ∀ {V : Type*} [Fintype V] {Γ : Digraph V},
        Γ.IsOriented → IsEmpty (directedC4.Embedding Γ) →
          IsThreeFourGraph (fdfHypergraph Γ) ∧
            ((7 : ℝ) / 16) * (1 - c (Fintype.card V)) ≤ ((fdfHypergraph Γ).edgeDensity : ℝ) :=
  ⟨fdfDensityError, tendsto_fdfDensityError, fun hΓ hC4 ↦
    ⟨isThreeFourGraph_fdfHypergraph hΓ hC4, fdfHypergraph_edgeDensity_ge _⟩⟩

/-- Non-vacuous witness on `Fin 4`: the oriented graph `0 → 1 → 2 → 0` (with isolated vertex `3`)
is `directedC4`-free, induces a `(3, 4)`-graph `fdfHypergraph Γ` with both `F(Γ)` and `CF(Γ)`
nonempty (`#F(Γ) = 3`, `#CF(Γ) = 1`), and satisfies the finite-order bounds
`complFdfHypergraph_edgeDensity_le` and `fdfHypergraph_edgeDensity_ge`. -/
theorem fdfHypergraph_fin4_nonvacuous_witness :
    let Γ : Digraph (Fin 4) :=
      ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩
    Γ.IsOriented ∧ IsEmpty (directedC4.Embedding Γ) ∧ IsThreeFourGraph (fdfHypergraph Γ) ∧
      #(fdfHypergraph Γ).edges = 3 ∧ #(complFdfHypergraph Γ).edges = 1 ∧
      ((complFdfHypergraph Γ).edgeDensity : ℝ) ≤
        ((9 : ℝ) / 16) * (1 + cfDensityError (Fintype.card (Fin 4))) ∧
      ((7 : ℝ) / 16) * (1 - fdfDensityError (Fintype.card (Fin 4))) ≤
        ((fdfHypergraph Γ).edgeDensity : ℝ) := by
  intro Γ
  obtain ⟨hΓ, hC4, h34, hf_card, hcf_card, _⟩ :=
    Digraph.exists_fdfHypergraph_isThreeFourGraph_witness
  exact ⟨hΓ, hC4, h34, hf_card, hcf_card,
    complFdfHypergraph_edgeDensity_le Γ, fdfHypergraph_edgeDensity_ge Γ⟩

end MainTheorems

end Papers.arxiv_2507_17666
