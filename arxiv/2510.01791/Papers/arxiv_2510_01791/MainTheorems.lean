module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubian, Marthe Bonamy, Romain
   Bourneuf, Oscar Fontaine, Lucas Picasarri-Arrieta, "On cuts of small chromatic number in
   sparse graphs", arXiv:2510.01791, https://arxiv.org/abs/2510.01791v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01791.IntroBounds
public import Papers.arxiv_2510_01791.ChainConstruction
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Asymptotics of $\ell_k$, Clique-Separator Graphs, and Disproof of the General Cut Conjecture

This module completes the formalization of `arXiv:2510.01791v1` (`arXiv:2510.01791`) under
standard Lean axioms, assembling the chain-of-cliques construction and introductory bounds to
prove the main asymptotic, extremal, and structural theorems on cuts of small chromatic number and
degeneracy in sparse finite graphs:

1. **Genuine separator existence on `chainGraph`**:
   For `1 ≤ α` and `3 ≤ β`, the middle layer `chainLayer α β ⟨1, _⟩` disconnects layer `0` from
   layer `2` in `chainGraph α β H` (`isSeparator_chainLayer_one`), yielding arbitrarily large
   graphs on `Fin n` that simultaneously admit separators, have average degree `< (1 + ε) * k`,
   and force a `k`-clique inside every separator
   (`exists_large_graph_with_separator_and_clique_separator`).
2. **Upper bound $\ell_k \le (1 + \varepsilon)\frac{k}{2}$ and quantitative parameter asymptotics**:
   We establish `thm_main`, `exists_nat_ell_le_one_add_mul_half`, and the explicit
   $\Delta = \Theta(\frac{1}{\varepsilon}\ln\frac{1}{\varepsilon})$,
   $k_0 = \Theta(\frac{1}{\varepsilon^2}\ln\frac{1}{\varepsilon})$ bound
   `remark_quantitative_ell_bound`.
3. **Sharp asymptotic equivalence $\ell_k \sim \frac{k}{2}$**:
   Combining `(k : ℝ) / 2 ≤ ell k` with `thm_main` yields `tendsto_ell_div_half`, `thm_main2`,
   and `ell_sub_half_isLittleO`.
4. **Arbitrarily large sparse graphs whose separators all contain $k$-cliques**:
   We define the infimum average-degree threshold `cliqueSeparatorThreshold k`, prove
   `k ≤ cliqueSeparatorThreshold k ≤ 2 * k` and `cliqueSeparatorThreshold ~[atTop] id`, and derive
   both the uniform sequence formulation `thm_clique_separator` and the eventual
   $(1 + \varepsilon)k$ formulation `thm_clique_separator_eventually`.
5. **Disproof of `BoldCutConjecture`, $(k - 2)$-degenerate cuts, and intended-domain witness**:
   We prove `eventually_ell_lt_self`, `eventually_exists_counterexample_boldCutConjecture`,
   `not_boldCutConjecture`, the low-degeneracy characterizations (`0`-degenerate iff stable,
   `1`-degenerate iff forest), `hasSmallChromaticCut_of_separator_isSubgraphDegenerate`,
   `eventually_exists_counterexample_degenerate_cut`, and `intended_domain_nonvacuity`.

## Source correspondence (`main.tex`)

- `main.tex:276–287` (non-vacuity of separator claim): `isSeparator_chainLayer_one`,
  `exists_large_graph_with_separator_and_clique_separator`
- `main.tex:209–214, 260–302`: `thm_main`,
  `exists_nat_ell_le_one_add_mul_half`
- `main.tex:304–306` (Remark): `remark_quantitative_ell_bound`
- `main.tex:218, 224–226`: `tendsto_ell_div_half`, `thm_main2`,
  `ell_sub_half_isLittleO`
- `main.tex:230–232`: `cliqueSeparatorThreshold`,
  `self_le_cliqueSeparatorThreshold`, `cliqueSeparatorThreshold_le_two_mul`,
  `cliqueSeparatorThreshold_isEquivalent`, `thm_clique_separator`,
  `thm_clique_separator_eventually`
- `main.tex:207, 234–242, 310` (`\label{conj:bold}` and degeneracy corollary):
  `eventually_ell_lt_self`, `eventually_exists_counterexample_boldCutConjecture`,
  `not_boldCutConjecture`, `isSubgraphDegenerate_zero_iff_isIndepSet_univ`,
  `isSubgraphDegenerate_one_iff_forest`,
  `hasSmallChromaticCut_of_separator_isSubgraphDegenerate`,
  `eventually_exists_counterexample_degenerate_cut`, `intended_domain_nonvacuity`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01791

open Asymptotics

/-! ### 1. Non-Trivial Separator Existence on `chainGraph` -/

private lemma fst_eq_zero_of_walk_compl_chainLayer_one {α β : ℕ} (hβ : 3 ≤ β)
    {H : SimpleGraph (Fin α ⊕ Fin α)}
    {p q : ((chainLayer α β ⟨1, by omega⟩)ᶜ : Set (Fin β × Fin α))}
    (w : ((chainGraph α β H).induce (chainLayer α β ⟨1, by omega⟩)ᶜ).Walk p q)
    (hp : p.1.1.val = 0) : q.1.1.val = 0 := by
  induction w with
  | nil => exact hp
  | @cons u v r hadj w ih =>
    apply ih
    have hadj' : (chainGraph α β H).Adj u.1 v.1 := hadj
    have hv_ne : v.1.1.val ≠ 1 := by
      intro hv1
      apply v.2
      rw [mem_chainLayer_iff]
      exact Fin.ext hv1
    rw [chainGraph_adj] at hadj'
    rcases hadj' with ⟨h1, _⟩ | ⟨h12, _⟩ | ⟨h21, _⟩
    · exact (congrArg Fin.val h1).symm.trans hp
    · omega
    · omega

/-- For `1 ≤ α` and `3 ≤ β`, the second layer `chainLayer α β ⟨1, _⟩` is a separator of
`chainGraph α β H`, separating layer `0` from layer `2` because `chainGraph` only joins vertices
within the same layer or in consecutive layers. -/
theorem isSeparator_chainLayer_one {α β : ℕ} (hα : 1 ≤ α) (hβ : 3 ≤ β)
    (H : SimpleGraph (Fin α ⊕ Fin α)) :
    (chainGraph α β H).IsSeparator (chainLayer α β ⟨1, by omega⟩) := by
  rw [SimpleGraph.isSeparator_iff_exists_not_reachable]
  let X : Set (Fin β × Fin α) := chainLayer α β ⟨1, by omega⟩
  let u₀ : (Xᶜ : Set (Fin β × Fin α)) :=
    ⟨(⟨0, by omega⟩, ⟨0, hα⟩), by simp [X, mem_chainLayer_iff]⟩
  let u₂ : (Xᶜ : Set (Fin β × Fin α)) :=
    ⟨(⟨2, by omega⟩, ⟨0, hα⟩), by simp [X, mem_chainLayer_iff]⟩
  refine ⟨u₀, u₂, ?_⟩
  rintro ⟨w⟩
  have h02 : u₂.1.1.val = 0 := fst_eq_zero_of_walk_compl_chainLayer_one hβ w rfl
  simp [u₂] at h02

/-- Strengthened arbitrarily large chain-of-cliques witness: under the quantitative parameter
bounds on `(ε, Δ, k)`, for every `N : ℕ` there exists `n ≥ N` and a simple graph `G` on `Fin n`
that genuinely admits a separator, has average degree strictly less than `(1 + ε) * k`, and
satisfies that every separator `X` of `G` contains a `k`-clique and induces a subgraph of
chromatic number at least `k`. -/
theorem exists_large_graph_with_separator_and_clique_separator {ε : ℝ} {Δ k : ℕ}
    (hε : 0 < ε) (hΔ : 27 ≤ Δ)
    (hΔε : 1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ))
    (hk : 1 ≤ k) (hkΔ : 2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ))
    (hklog : (Δ : ℝ) / Real.log Δ ≤ (1 + ε / 2) * (k : ℝ)) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧
        (∃ X : Set (Fin n), G.IsSeparator X) ∧
        G.averageDegree < (1 + ε) * (k : ℝ) ∧
        ∀ X : Set (Fin n), G.IsSeparator X →
          (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K) ∧
            (k : ℕ∞) ≤ (G.induce X).chromaticNumber := by
  let α : ℕ := Nat.ceil ((1 + ε / 2) * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_pos : 0 < (1 + ε / 2) * (k : ℝ) := by positivity
  have hα_ge : (1 + ε / 2) * (k : ℝ) ≤ (α : ℝ) := Nat.le_ceil _
  have hα_one : 1 ≤ α := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hα_log : (Δ : ℝ) / Real.log Δ ≤ (α : ℝ) := hklog.trans hα_ge
  obtain ⟨H, instH, hH_bip, hH_deg, hH_no_bihole⟩ := thm_assw_bihole hΔ hα_log
  have hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α := by
    intro A' B' s hbiHole
    by_contra hge
    exact hH_no_bihole s (le_of_not_gt hge) (SimpleGraph.hasBiHole_iff.mpr ⟨A', B', hbiHole⟩)
  have hk_clique : (k : ℝ) ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)) := by
    have hpos1 : 0 < 1 + ε / 2 := by linarith
    have hpos_inv : 0 ≤ 1 / (1 + ε / 2) := by positivity
    have hα_nonneg : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg α
    calc
      (k : ℝ) = ((1 + ε / 2) * (k : ℝ)) * (1 / (1 + ε / 2)) := by field_simp
      _ ≤ (α : ℝ) * (1 / (1 + ε / 2)) := mul_le_mul_of_nonneg_right hα_ge hpos_inv
      _ ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)) := mul_le_mul_of_nonneg_left hΔε hα_nonneg
  let β : ℕ := max 3 (N + 1)
  have hβ_three : 3 ≤ β := le_max_left 3 (N + 1)
  have hβ_one : 1 ≤ β := by omega
  let n : ℕ := β * α
  have hN_le : N ≤ n := by
    calc
      N ≤ N + 1 := Nat.le_succ N
      _ ≤ β := le_max_right 3 (N + 1)
      _ = β * 1 := (Nat.mul_one β).symm
      _ ≤ β * α := Nat.mul_le_mul_left β hα_one
  let e : Fin β × Fin α ≃ Fin n := finProdFinEquiv
  let G₀ : SimpleGraph (Fin β × Fin α) := chainGraph α β H
  let G : SimpleGraph (Fin n) := G₀.comap e.symm
  let instG : DecidableRel G.Adj := fun u v ↦
    decidable_of_iff (G₀.Adj (e.symm u) (e.symm v)) SimpleGraph.comap_adj.symm
  let iso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {p q} ↦ by simp [G, SimpleGraph.comap_adj] }
  have hex_sep : ∃ X : Set (Fin n), G.IsSeparator X :=
    ⟨iso '' chainLayer α β ⟨1, by omega⟩,
      iso.isSeparator_iff.mpr (isSeparator_chainLayer_one hα_one hβ_three H)⟩
  have havg : G.averageDegree < (1 + ε) * (k : ℝ) := by
    have havg_eq : G.averageDegree = G₀.averageDegree := iso.symm.averageDegree_eq
    have havg₀ := claim_chainGraph_averageDegree_lt hε hk hβ_one rfl hkΔ hH_bip hH_deg
    linarith
  have hsep_all : ∀ X : Set (Fin n), G.IsSeparator X →
      (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K) ∧
        (k : ℕ∞) ≤ (G.induce X).chromaticNumber := by
    intro X hsepX
    let Y : Set (Fin β × Fin α) := e ⁻¹' X
    have himg : (iso '' Y : Set (Fin n)) = X := e.image_preimage X
    have hsepY : G₀.IsSeparator Y := by
      rw [← iso.isSeparator_iff, himg]
      exact hsepX
    obtain ⟨K₀, hK₀Y, hK₀⟩ := chainGraph_separator_contains_clique hbi hk_clique hsepY
    let K : Finset (Fin n) := K₀.map e.toEmbedding
    have hKX : (K : Set (Fin n)) ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      exact hK₀Y hp
    have hK_clique : G.IsNClique k K := by
      rw [SimpleGraph.isNClique_iff] at hK₀ ⊢
      refine ⟨?_, by simp [K, hK₀.2]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hxy (congrArg e h)
      exact iso.map_rel_iff.mpr (hK₀.1 hp hq hpq)
    have hchi : (k : ℕ∞) ≤ (G.induce X).chromaticNumber := by
      rw [SimpleGraph.isNClique_iff] at hK_clique
      let f : (⊤ : SimpleGraph K) →g G.induce X :=
        { toFun := fun x ↦ ⟨x.1, hKX x.2⟩
          map_rel' := fun {x y} hxy ↦ hK_clique.1 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy) }
      have hmono := SimpleGraph.chromaticNumber_mono_of_hom f
      rwa [SimpleGraph.chromaticNumber_top, Fintype.card_coe, hK_clique.2] at hmono
    exact ⟨⟨K, hKX, hK_clique⟩, hchi⟩
  exact ⟨n, G, instG, hN_le, hex_sep, havg, hsep_all⟩

/-! ### 2. Asymptotic Upper Bound on $\ell_k$ and Quantitative Parameter Dependence -/

private lemma ell_le_of_assw_parameters {ε : ℝ} {Δ k : ℕ}
    (hε : 0 < ε) (hΔ : 27 ≤ Δ)
    (hΔε : 1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ))
    (hk : 1 ≤ k) (hkΔ : 2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ))
    (hklog : (Δ : ℝ) / Real.log Δ ≤ (1 + ε / 2) * (k : ℝ)) :
    ell k ≤ (1 + ε) * ((k : ℝ) / 2) := by
  refine ell_le_of_forall_exists_counterexample fun N ↦ ?_
  obtain ⟨n, G, instG, hN, havg, _, hnocut⟩ :=
    exists_large_graph_clique_separator_of_ge hε hΔ hΔε hk hkΔ hklog N
  exact ⟨n, G, instG, hN, by linarith, hnocut⟩

/-- Explicit threshold version of the main upper bound: for every `ε > 0`, there exists `K₀ : ℕ`
such that `ell k ≤ (1 + ε) * (k / 2)` holds for all `k ≥ K₀`. -/
theorem exists_nat_ell_le_one_add_mul_half {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ell k ≤ (1 + ε) * ((k : ℝ) / 2) := by
  obtain ⟨Δ, K₀, hΔ, hΔε, hK₀⟩ := exists_assw_parameters hε
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hkΔ, hklog⟩ := hK₀ k hk
  exact ell_le_of_assw_parameters hε hΔ hΔε hk1 hkΔ hklog

/-- For every `ε > 0` and all sufficiently large integers `k`, `ell k ≤ (1 + ε) * (k / 2)`. -/
theorem thm_main {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ell k ≤ (1 + ε) * ((k : ℝ) / 2) :=
  Filter.eventually_atTop.mpr (exists_nat_ell_le_one_add_mul_half hε)

/-- Quantitative parameter dependence in the proof of the upper bound on `ell k`: there exist
universal positive constants `c₁, C₁, c₂, C₂ > 0` such that for every `0 < ε ≤ 1 / 2`, one can
choose `Δ = Θ((1 / ε) * ln (1 / ε))` and `k₀ = Θ((1 / ε²) * ln (1 / ε))` with
`ell k ≤ (1 + ε) * (k / 2)` for all `k ≥ k₀`. -/
theorem remark_quantitative_ell_bound :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Δ k₀ : ℕ,
          c₁ * ((1 / ε) * Real.log (1 / ε)) ≤ (Δ : ℝ) ∧
          (Δ : ℝ) ≤ C₁ * ((1 / ε) * Real.log (1 / ε)) ∧
          c₂ * ((1 / ε ^ 2) * Real.log (1 / ε)) ≤ (k₀ : ℝ) ∧
          (k₀ : ℝ) ≤ C₂ * ((1 / ε ^ 2) * Real.log (1 / ε)) ∧
          ∀ k ≥ k₀, ell k ≤ (1 + ε) * ((k : ℝ) / 2) := by
  obtain ⟨c₁, C₁, c₂, C₂, hc₁, hC₁, hc₂, hC₂, hquant⟩ := exists_quantitative_assw_parameters
  refine ⟨c₁, C₁, c₂, C₂, hc₁, hC₁, hc₂, hC₂, fun ε hε hε_half ↦ ?_⟩
  obtain ⟨Δ, k₀, hΔ_lo, hΔ_hi, hk₀_lo, hk₀_hi, hΔ_27, hΔε, hk₀⟩ := hquant ε hε hε_half
  refine ⟨Δ, k₀, hΔ_lo, hΔ_hi, hk₀_lo, hk₀_hi, fun k hk ↦ ?_⟩
  obtain ⟨hkΔ, hklog⟩ := hk₀ k hk
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hΔ_real : (27 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_27
    simp only [Nat.cast_zero, mul_zero] at hkΔ
    linarith
  exact ell_le_of_assw_parameters hε hΔ_27 hΔε hk1 hkΔ hklog

/-! ### 3. Asymptotic Sandwich and $\ell_k \sim \frac{k}{2}$ -/

/-- The ratio `ell k / (k / 2)` tends to `1` as `k → ∞`. -/
theorem tendsto_ell_div_half :
    Filter.Tendsto (fun k : ℕ ↦ ell k / ((k : ℝ) / 2)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [thm_main (half_pos hε), Filter.eventually_ge_atTop 1] with k h_hi hk1
  have hpos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have h_lo : 1 ≤ ell k / ((k : ℝ) / 2) := (le_div_iff₀ hpos).mpr (by linarith [half_le_ell k])
  have h_up : ell k / ((k : ℝ) / 2) ≤ 1 + ε / 2 := (div_le_iff₀ hpos).mpr h_hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Main asymptotic equivalence: `ell k ~ k / 2` as `k → ∞`. -/
theorem thm_main2 : ell ~[Filter.atTop] fun k : ℕ ↦ (k : ℝ) / 2 :=
  isEquivalent_of_tendsto_one tendsto_ell_div_half

/-- Little-`o` form of the asymptotic sandwich `k / 2 ≤ ell k ≤ (1 + o(1)) * (k / 2)`:
`ell k - k / 2 = o(k / 2)` as `k → ∞`. -/
theorem ell_sub_half_isLittleO :
    (fun k : ℕ ↦ ell k - (k : ℝ) / 2) =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ) / 2 :=
  thm_main2.isLittleO

/-! ### 4. Arbitrarily Large Sparse Graphs Whose Separators All Contain $k$-Cliques -/

/-- Infimum of non-negative real numbers `d` for which arbitrarily large finite simple graphs on
`Fin n` exist with average degree at most `d`, at least one separator, and a `k`-clique inside
every separator. -/
noncomputable def cliqueSeparatorThreshold (k : ℕ) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    N ≤ n ∧ G.averageDegree ≤ d ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
      ∀ X : Set (Fin n), G.IsSeparator X →
        ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K}

/-- Definitional expansion of `cliqueSeparatorThreshold`. -/
theorem cliqueSeparatorThreshold_def (k : ℕ) :
    cliqueSeparatorThreshold k =
      sInf {d : ℝ | 0 ≤ d ∧ ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ G.averageDegree ≤ d ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ∀ X : Set (Fin n), G.IsSeparator X →
            ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K} := by
  rfl

private lemma bddBelow_cliqueSeparatorSet (k : ℕ) :
    BddBelow {d : ℝ | 0 ≤ d ∧ ∀ N : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ G.averageDegree ≤ d ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ∀ X : Set (Fin n), G.IsSeparator X →
            ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K} :=
  ⟨0, fun _ hd ↦ hd.1⟩

private lemma two_mul_mem_cliqueSeparatorSet (k : ℕ) :
    (2 * (k : ℝ)) ∈ {d : ℝ | 0 ≤ d ∧ ∀ N : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ G.averageDegree ≤ d ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ∀ X : Set (Fin n), G.IsSeparator X →
            ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K} := by
  refine ⟨by positivity, fun N ↦ ?_⟩
  let n : ℕ := max N (k + 2)
  have hN : N ≤ n := le_max_left N (k + 2)
  have hkn2 : k + 2 ≤ n := le_max_right N (k + 2)
  have hkn : k ≤ n := by omega
  have hsub2 : 2 ≤ n - k := by omega
  refine ⟨n, figGraph k n hkn, inferInstance, hN, ?_, ?_,
    fun X hsep ↦ (figGraph_separator_contains_clique hkn hsep).1⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [SimpleGraph.averageDegree_def, Fintype.card_fin, div_le_iff₀ hn_pos,
      card_edgeFinset_figGraph hkn]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
    linarith
  · refine ⟨(figGraphIso k n hkn) '' Set.range Sum.inl, ?_⟩
    exact (figGraphIso k n hkn).isSeparator_iff.mpr
      (SimpleGraph.isSeparator_range_inl_cliqueJoinIndep hsub2)

/-- For every `k : ℕ`, `cliqueSeparatorThreshold k ≤ 2 * k`, witnessed by
`figGraph k (max N (k + 2))`. -/
theorem cliqueSeparatorThreshold_le_two_mul (k : ℕ) :
    cliqueSeparatorThreshold k ≤ 2 * (k : ℝ) := by
  rw [cliqueSeparatorThreshold_def]
  exact csInf_le (bddBelow_cliqueSeparatorSet k) (two_mul_mem_cliqueSeparatorSet k)

/-- For every `k : ℕ`, `(k : ℝ) ≤ cliqueSeparatorThreshold k` because any graph of order at least
`k + 1` and average degree strictly less than `k` has a vertex neighborhood separator of size at
most `k - 1`, which cannot contain a `k`-clique. -/
theorem self_le_cliqueSeparatorThreshold (k : ℕ) :
    (k : ℝ) ≤ cliqueSeparatorThreshold k := by
  rw [cliqueSeparatorThreshold_def]
  refine le_csInf ⟨2 * (k : ℝ), two_mul_mem_cliqueSeparatorSet k⟩ fun d hd ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hd.1
  · by_contra! hlt
    obtain ⟨n, G, instG, hn, havg, _, hcliq⟩ := hd.2 (k + 1)
    let _ : DecidableRel G.Adj := instG
    classical
    have hcard : k + 1 ≤ Fintype.card (Fin n) := by simpa using hn
    obtain ⟨v, hdeg, hsep, _⟩ :=
      exists_neighborhood_separator_of_averageDegree_lt hk hcard (havg.trans_lt hlt)
    obtain ⟨K, hKsub, hKcliq⟩ := hcliq (G.neighborSet v) hsep
    have hKfin : K ⊆ G.neighborFinset v := fun x hx ↦
      (G.mem_neighborFinset v x).mpr (hKsub hx)
    have hcardK : k ≤ G.degree v := by
      calc
        k = K.card := hKcliq.2.symm
        _ ≤ (G.neighborFinset v).card := Finset.card_le_card hKfin
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    omega

@[simp, grind =]
theorem cliqueSeparatorThreshold_zero : cliqueSeparatorThreshold 0 = 0 :=
  le_antisymm (by simpa using cliqueSeparatorThreshold_le_two_mul 0)
    (by simpa using self_le_cliqueSeparatorThreshold 0)

/-- Eventual `(1 + ε) * k` clique-separator theorem: for every `ε > 0`, for all sufficiently large
`k` and every `N : ℕ`, there exists an `n`-vertex simple graph on `Fin n` (`N ≤ n`) with average
degree `< (1 + ε) * k`, at least one separator, and a `k`-clique in every separator. -/
theorem thm_clique_separator_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ G.averageDegree < (1 + ε) * (k : ℝ) ∧
          (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ∀ X : Set (Fin n), G.IsSeparator X →
            ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K := by
  obtain ⟨Δ, K₀, hΔ, hΔε, hK₀⟩ := exists_assw_parameters hε
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk N ↦ ?_⟩
  obtain ⟨hk1, hkΔ, hklog⟩ := hK₀ k hk
  obtain ⟨n, G, instG, hN, hex_sep, havg, hsep_all⟩ :=
    exists_large_graph_with_separator_and_clique_separator hε hΔ hΔε hk1 hkΔ hklog N
  exact ⟨n, G, instG, hN, havg, hex_sep, fun X hX ↦ (hsep_all X hX).1⟩

private lemma eventually_cliqueSeparatorThreshold_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, cliqueSeparatorThreshold k ≤ (1 + ε) * (k : ℝ) := by
  filter_upwards [thm_clique_separator_eventually hε] with k hk
  rw [cliqueSeparatorThreshold_def]
  refine csInf_le (bddBelow_cliqueSeparatorSet k) ⟨by positivity, fun N ↦ ?_⟩
  obtain ⟨n, G, instG, hN, havg, hex_sep, hcliq⟩ := hk N
  exact ⟨n, G, instG, hN, havg.le, hex_sep, hcliq⟩

private lemma tendsto_cliqueSeparatorThreshold_div :
    Filter.Tendsto (fun k : ℕ ↦ cliqueSeparatorThreshold k / (k : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_cliqueSeparatorThreshold_le (half_pos hε),
    Filter.eventually_ge_atTop 1] with k h_hi hk1
  have hpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h_lo : 1 ≤ cliqueSeparatorThreshold k / (k : ℝ) :=
    (le_div_iff₀ hpos).mpr (by linarith [self_le_cliqueSeparatorThreshold k])
  have h_up : cliqueSeparatorThreshold k / (k : ℝ) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hpos).mpr h_hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The extremal clique-separator average-degree threshold satisfies
`cliqueSeparatorThreshold k ~ k` as `k → ∞`. -/
theorem cliqueSeparatorThreshold_isEquivalent :
    cliqueSeparatorThreshold ~[Filter.atTop] fun k : ℕ ↦ (k : ℝ) :=
  isEquivalent_of_tendsto_one tendsto_cliqueSeparatorThreshold_div

/-- There exists an average-degree bound `d : ℕ → ℝ` with `d k ~ k` as `k → ∞` such that for every
`k : ℕ` and every `N : ℕ`, there exists an `n`-vertex simple graph `G` on `Fin n` (`N ≤ n`) of
average degree at most `d k` admitting at least one separator and having a `k`-clique inside every
separator. -/
theorem thm_clique_separator :
    ∃ d : ℕ → ℝ, d ~[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ∀ (k N : ℕ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ G.averageDegree ≤ d k ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ∀ X : Set (Fin n), G.IsSeparator X →
            ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K := by
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else cliqueSeparatorThreshold k + 1 / (k : ℝ)
  refine ⟨d, ?_, ?_⟩
  · refine isEquivalent_of_tendsto_one ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hdiv := Metric.tendsto_nhds.mp tendsto_cliqueSeparatorThreshold_div (ε / 2) (half_pos hε)
    filter_upwards [hdiv, Filter.eventually_ge_atTop (max M 1)] with k hk_div hkM
    have hk1 : 1 ≤ k := (le_max_right M 1).trans hkM
    have hk_ne : k ≠ 0 := by omega
    have hk_gt : 2 / ε < (k : ℝ) :=
      hM.trans_le (Nat.cast_le.mpr ((le_max_left M 1).trans hkM))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hinv_lt : 1 / ((k : ℝ) * (k : ℝ)) < ε / 2 := by
      have h1k : 1 / (k : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hk_pos]
        have h2 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
        linarith
      have hkk : (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
        have hk_one_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      exact (one_div_le_one_div_of_le hk_pos hkk).trans_lt h1k
    have hd_eq : d k / (k : ℝ) =
        cliqueSeparatorThreshold k / (k : ℝ) + 1 / ((k : ℝ) * (k : ℝ)) := by
      simp only [d, hk_ne, ↓reduceIte]
      ring
    rw [Real.dist_eq, abs_lt] at hk_div ⊢
    change -ε < d k / (k : ℝ) - 1 ∧ d k / (k : ℝ) - 1 < ε
    rw [hd_eq]
    have hinv_pos : 0 < 1 / ((k : ℝ) * (k : ℝ)) := by positivity
    constructor <;> linarith
  · intro k N
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨n, G, instG, hN, havg, hex_sep, hcliq⟩ := (two_mul_mem_cliqueSeparatorSet 0).2 N
      exact ⟨n, G, instG, hN, by simpa [d] using havg, hex_sep, hcliq⟩
    · have hk_ne : k ≠ 0 := by omega
      have hlt : cliqueSeparatorThreshold k < d k := by
        simp only [d, hk_ne, ↓reduceIte]
        have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        linarith
      have hex_mem : ∃ d' ∈ {d' : ℝ | 0 ≤ d' ∧ ∀ N : ℕ,
          ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
            N ≤ n ∧ G.averageDegree ≤ d' ∧ (∃ X : Set (Fin n), G.IsSeparator X) ∧
              ∀ X : Set (Fin n), G.IsSeparator X →
                ∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K},
          d' < d k := by
        by_contra! hall
        have hle : d k ≤ cliqueSeparatorThreshold k := by
          rw [cliqueSeparatorThreshold_def]
          exact le_csInf ⟨2 * (k : ℝ), two_mul_mem_cliqueSeparatorSet k⟩ hall
        linarith
      obtain ⟨d', hd', hd'lt⟩ := hex_mem
      obtain ⟨n, G, instG, hN, havg, hex_sep, hcliq⟩ := hd'.2 N
      exact ⟨n, G, instG, hN, havg.trans hd'lt.le, hex_sep, hcliq⟩

/-! ### 5. Disproof of `BoldCutConjecture` and $(k - 2)$-Degenerate Cut Corollary -/

/-- For all sufficiently large integers `k`, `ell k < k`. -/
theorem eventually_ell_lt_self : ∀ᶠ k : ℕ in Filter.atTop, ell k < (k : ℝ) := by
  filter_upwards [thm_main (by norm_num : (0 : ℝ) < 1 / 2), Filter.eventually_ge_atTop 1]
    with k h_hi hk1
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  linarith

private lemma card_edgeFinset_lt_bold_bound_of_averageDegree_lt {k n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hk : 1 ≤ k) (hn : 2 * (k + 1) ≤ n)
    (havg : G.averageDegree < (3 / 2 : ℝ) * (k : ℝ)) :
    (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hn_one : 1 ≤ n := by omega
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_one
  have heq := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  rw [Fintype.card_fin] at heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_one
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_real : 2 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : G.averageDegree * (n : ℝ) < (3 / 2 : ℝ) * (k : ℝ) * (n : ℝ) :=
    mul_lt_mul_of_pos_right havg hn_pos
  nlinarith

/-- For all sufficiently large `k` and every `N : ℕ`, there exists an `n`-vertex graph `G` on
`Fin n` with `N ≤ n`, `k ≤ n`, strictly fewer than `k * n - k * (k + 1) / 2` edges, and no cut of
chromatic number strictly less than `k`. -/
theorem eventually_exists_counterexample_boldCutConjecture :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ k ≤ n ∧
          (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 ∧
          ¬ G.HasSmallChromaticCut k := by
  obtain ⟨Δ, K₀, hΔ, hΔε, hK₀⟩ := exists_assw_parameters (by norm_num : (0 : ℝ) < 1 / 2)
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk N ↦ ?_⟩
  obtain ⟨hk1, hkΔ, hklog⟩ := hK₀ k hk
  obtain ⟨n, G, instG, hN_max, havg, _, hnocut⟩ :=
    exists_large_graph_clique_separator_of_ge (by norm_num : (0 : ℝ) < 1 / 2) hΔ hΔε hk1 hkΔ hklog
      (max N (2 * (k + 1)))
  let _ : DecidableRel G.Adj := instG
  have hN : N ≤ n := (le_max_left N (2 * (k + 1))).trans hN_max
  have hn2k : 2 * (k + 1) ≤ n := (le_max_right N (2 * (k + 1))).trans hN_max
  have hkn : k ≤ n := by omega
  have havg' : G.averageDegree < (3 / 2 : ℝ) * (k : ℝ) := by linarith
  exact ⟨n, G, instG, hN, hkn,
    card_edgeFinset_lt_bold_bound_of_averageDegree_lt hk1 hn2k havg', hnocut⟩

/-- Unconditional disproof of `BoldCutConjecture`. -/
theorem not_boldCutConjecture : ¬ BoldCutConjecture := by
  intro h
  obtain ⟨k, hk⟩ := eventually_ell_lt_self.exists
  exact hk.ne (ell_eq_of_boldCutConjecture h k)

/-- A simple graph is `0`-subgraph-degenerate if and only if its entire vertex set is independent
(i.e. the graph is stable / edgeless). -/
theorem isSubgraphDegenerate_zero_iff_isIndepSet_univ {V : Type*} {G : SimpleGraph V} :
    G.IsSubgraphDegenerate 0 ↔ G.IsIndepSet Set.univ := by
  rw [SimpleGraph.isSubgraphDegenerate_zero_iff_eq_bot, SimpleGraph.isIndepSet_iff]
  constructor
  · rintro rfl u _ v _ _
    simp
  · intro hindep
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact hindep (Set.mem_univ u) (Set.mem_univ v) hadj.ne hadj

/-- A simple graph is `1`-subgraph-degenerate if and only if it is a forest (`IsAcyclic`). -/
theorem isSubgraphDegenerate_one_iff_forest {V : Type*} {G : SimpleGraph V} :
    G.IsSubgraphDegenerate 1 ↔ G.IsAcyclic :=
  SimpleGraph.isSubgraphDegenerate_one_iff_isAcyclic

/-- At `k = 2`, admitting a separator that induces a `0`-degenerate subgraph is equivalent to
`HasSmallChromaticCut 2` (admitting a stable cut). -/
theorem hasSmallChromaticCut_two_iff_separator_isSubgraphDegenerate_zero {V : Type*}
    {G : SimpleGraph V} :
    G.HasSmallChromaticCut 2 ↔
      ∃ X : Set V, G.IsSeparator X ∧ (G.induce X).IsSubgraphDegenerate 0 := by
  rw [SimpleGraph.hasSmallChromaticCut_two_iff]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [isSubgraphDegenerate_zero_iff_isIndepSet_univ, SimpleGraph.isIndepSet_iff,
    SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u _ v _ huv
    exact h u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  · intro h u hu v hv huv
    have hne : (⟨u, hu⟩ : X) ≠ ⟨v, hv⟩ := fun hEq ↦ huv (congrArg Subtype.val hEq)
    exact h (Set.mem_univ ⟨u, hu⟩) (Set.mem_univ ⟨v, hv⟩) hne

/-- Since the chromatic number of any finite graph is at most its degeneracy plus one, for `2 ≤ k`
any separator `X` whose induced subgraph `G.induce X` is `(k - 2)`-subgraph-degenerate has
chromatic number at most `k - 1 < k`, witnessing `G.HasSmallChromaticCut k`. -/
theorem hasSmallChromaticCut_of_separator_isSubgraphDegenerate {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Set V} (hsep : G.IsSeparator X)
    (hdeg : (G.induce X).IsSubgraphDegenerate (k - 2)) :
    G.HasSmallChromaticCut k := by
  have hchi_le := SimpleGraph.chromaticNumber_le_degeneracy_add_one (G.induce X)
  have hdeg_le : (G.induce X).degeneracy ≤ k - 2 := hdeg.degeneracy_le
  have hlt_nat : (G.induce X).degeneracy + 1 < k := by omega
  have hlt_enat : (((G.induce X).degeneracy + 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by
    exact_mod_cast hlt_nat
  have hcast : ((G.induce X).degeneracy : ℕ∞) + 1 = (((G.induce X).degeneracy + 1 : ℕ) : ℕ∞) := by
    push_cast; rfl
  exact SimpleGraph.hasSmallChromaticCut_iff.mpr
    ⟨X, hsep, hchi_le.trans_lt (hcast ▸ hlt_enat)⟩

/-- Ruling out the `(k - 2)`-degenerate strengthening of `BoldCutConjecture`: for all sufficiently
large `k`, `2 ≤ k` and for every `N : ℕ` there exists an `n`-vertex simple graph `G` on `Fin n`
with `N ≤ n`, `k ≤ n`, strictly fewer than `k * n - k * (k + 1) / 2` edges, at least one separator,
and no separator inducing a `(k - 2)`-subgraph-degenerate graph. -/
theorem eventually_exists_counterexample_degenerate_cut :
    ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ k ∧ ∀ N : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ k ≤ n ∧
          (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 ∧
          (∃ X : Set (Fin n), G.IsSeparator X) ∧
          ¬ ∃ X : Set (Fin n), G.IsSeparator X ∧ (G.induce X).IsSubgraphDegenerate (k - 2) := by
  obtain ⟨Δ, K₀, hΔ, hΔε, hK₀⟩ := exists_assw_parameters (by norm_num : (0 : ℝ) < 1 / 2)
  refine Filter.eventually_atTop.mpr ⟨max K₀ 2, fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := (le_max_left K₀ 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K₀ 2).trans hk
  obtain ⟨hk1, hkΔ, hklog⟩ := hK₀ k hkK₀
  refine ⟨hk2, fun N ↦ ?_⟩
  obtain ⟨n, G, instG, hN_max, hex_sep, havg, hsep_all⟩ :=
    exists_large_graph_with_separator_and_clique_separator (by norm_num : (0 : ℝ) < 1 / 2)
      hΔ hΔε hk1 hkΔ hklog (max N (2 * (k + 1)))
  let _ : DecidableRel G.Adj := instG
  have hN : N ≤ n := (le_max_left N (2 * (k + 1))).trans hN_max
  have hn2k : 2 * (k + 1) ≤ n := (le_max_right N (2 * (k + 1))).trans hN_max
  have hkn : k ≤ n := by omega
  have havg' : G.averageDegree < (3 / 2 : ℝ) * (k : ℝ) := by linarith
  refine ⟨n, G, instG, hN, hkn,
    card_edgeFinset_lt_bold_bound_of_averageDegree_lt hk1 hn2k havg', hex_sep, ?_⟩
  rintro ⟨X, hsepX, hdegX⟩
  have hcut := hasSmallChromaticCut_of_separator_isSubgraphDegenerate hk2 hsepX hdegX
  obtain ⟨Y, hsepY, hchiY⟩ := SimpleGraph.hasSmallChromaticCut_iff.mp hcut
  exact (hsep_all Y hsepY).2.not_gt hchiY

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness: there exist integers `k ≥ 3` and `n ≥ 100` (`k ≤ n`) and a
simple graph `G` on `Fin n` such that `ell k < k`, `G.averageDegree < (3 / 2) * k`,
`|E(G)| < k * n - k * (k + 1) / 2`, `G` genuinely admits at least one separator, and every
separator `X` of `G` contains a `k`-clique and fails to induce a `(k - 2)`-subgraph-degenerate
graph. -/
theorem intended_domain_nonvacuity :
    ∃ (k n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      3 ≤ k ∧ 100 ≤ n ∧ k ≤ n ∧ ell k < (k : ℝ) ∧
        G.averageDegree < (3 / 2 : ℝ) * (k : ℝ) ∧
        (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 ∧
        (∃ X : Set (Fin n), G.IsSeparator X) ∧
        ∀ X : Set (Fin n), G.IsSeparator X →
          (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K) ∧
            ¬ (G.induce X).IsSubgraphDegenerate (k - 2) := by
  obtain ⟨Δ, K₀, hΔ, hΔε, hK₀⟩ := exists_assw_parameters (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp eventually_ell_lt_self
  let k : ℕ := max (max K₀ K₁) 3
  have hk3 : 3 ≤ k := le_max_right (max K₀ K₁) 3
  have hk2 : 2 ≤ k := by omega
  have hkK₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans (le_max_left _ 3)
  have hkK₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans (le_max_left _ 3)
  have hell_lt : ell k < (k : ℝ) := hK₁ k hkK₁
  obtain ⟨hk1, hkΔ, hklog⟩ := hK₀ k hkK₀
  obtain ⟨n, G, instG, hN_max, hex_sep, havg, hsep_all⟩ :=
    exists_large_graph_with_separator_and_clique_separator (by norm_num : (0 : ℝ) < 1 / 2)
      hΔ hΔε hk1 hkΔ hklog (max 100 (2 * (k + 1)))
  let _ : DecidableRel G.Adj := instG
  have hn100 : 100 ≤ n := (le_max_left 100 (2 * (k + 1))).trans hN_max
  have hn2k : 2 * (k + 1) ≤ n := (le_max_right 100 (2 * (k + 1))).trans hN_max
  have hkn : k ≤ n := by omega
  have havg' : G.averageDegree < (3 / 2 : ℝ) * (k : ℝ) := by linarith
  refine ⟨k, n, G, instG, hk3, hn100, hkn, hell_lt, havg',
    card_edgeFinset_lt_bold_bound_of_averageDegree_lt hk1 hn2k havg', hex_sep, ?_⟩
  intro X hsepX
  refine ⟨(hsep_all X hsepX).1, fun hdegX ↦ ?_⟩
  have hcut := hasSmallChromaticCut_of_separator_isSubgraphDegenerate hk2 hsepX hdegX
  obtain ⟨Y, hsepY, hchiY⟩ := SimpleGraph.hasSmallChromaticCut_iff.mp hcut
  exact (hsep_all Y hsepY).2.not_gt hchiY

end Papers.arxiv_2510_01791
