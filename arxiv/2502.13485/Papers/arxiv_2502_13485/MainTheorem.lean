module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2502_13485.CodegreeTuran

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2502_13485.AlgebraicGraph
import Papers.arxiv_2502_13485.HrHypergraph
import Papers.arxiv_2502_13485.MainConstruction
import Papers.arxiv_2502_13485.ZycleBounds

/-!
# Accumulation Points of Codegree Turán Densities

This module combines the inductive hypergraph family `gGraph k r l` (`G_ℓ^r`), the partitioned
algebraic hypergraphs `hrFpHypergraph k r p η n hr` (`H^r_{𝔽_p}(η, n)`), and the zycle upper
bound `lem_zyclesupper` to establish the main results of `arXiv:2502.13485`:

1. **Zero as an accumulation point** (`thm_zero`, `accPt_zero`): for every `k ≥ 3`, `0` is an
   accumulation point from above of `codegreeDensitySet k` (`Γ^{(k)}`).
2. **Main theorem** (`thm_main`, `accPt_thm_main`): for every `k ≥ 3` and every `r ≥ 1`, the
   Turán fraction `(r - 1) / r` is an accumulation point from above of `codegreeDensitySet k`
   (`Γ^{(k)}`), yielding infinitely many distinct accumulation points of `Γ^{(k)}`
   (`infinitely_many_accPts_codegreeDensitySet`).
3. **Non-vacuity and consistency checks** (`exists_strictly_between_main`,
   `accPt_zero_of_thm_main`): explicitly exhibits strictly separated densities above
   `(r - 1) / r` and verifies that `r = 1` recovers `accPt_zero`.

## Main declarations

- `Papers.arxiv_2502_13485.thm_zero`, `Papers.arxiv_2502_13485.accPt_zero`
- `Papers.arxiv_2502_13485.thm_main`, `Papers.arxiv_2502_13485.accPt_thm_main`
- `Papers.arxiv_2502_13485.infinitely_many_accPts_codegreeDensitySet`
- `Papers.arxiv_2502_13485.exists_strictly_between_main`
- `Papers.arxiv_2502_13485.accPt_zero_of_thm_main`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03):

- Section 1 (`\label{thm:zero}`, lines 629–631): `thm_zero`, `accPt_zero`.
- Section 1 (`\label{thm:main}`, lines 634–637) and Remark on accumulation from above (line 641):
  `thm_main`, `accPt_thm_main`, `infinitely_many_accPts_codegreeDensitySet`.
- Section 3 (lines 715–729): deduction of Theorem~\ref{thm:main} from Properties (1) and (2)
  together with the minimum codegree bound on `H^r_{𝔽_p}(η, n)`.

## Formalization Notes

None directly in this module; the derivation of `minCodegree_hrFpHypergraph_ge` relies on the
sharp lower bound `n / p - (k - 2)` proved in `Papers.arxiv_2502_13485.AlgebraicGraph` rather
than the literal equality `n / p` stated in `\label{lem:Fpprop}` (`main.tex:698-700`).
-/

public section

namespace Papers.arxiv_2502_13485

open Filter Topology TauCeti TauCeti.UniformHypergraph

private lemma accPt_principal_of_above {S : Set ℝ} {a : ℝ}
    (h : ∀ {ε : ℝ}, 0 < ε → ∃ x ∈ S, a < x ∧ x ≤ a + ε) :
    AccPt a (𝓟 S) := by
  rw [accPt_iff_frequently, frequently_nhds_iff]
  intro U haU hUopen
  rcases Metric.mem_nhds_iff.mp (hUopen.mem_nhds haU) with ⟨ε, hε, hball⟩
  obtain ⟨x, hxS, hax, hxle⟩ := h (half_pos hε)
  refine ⟨x, hball ?_, hax.ne', hxS⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
  linarith

/-! ### Zero as an accumulation point (`thm:zero`) -/

/-- **Piga–Schülke theorem**: for every `k ≥ 3` and `ε > 0`, there exists
`x ∈ codegreeDensitySet k` with `0 < x < ε`. -/
theorem thm_zero {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ codegreeDensitySet k, 0 < x ∧ x < ε := by
  obtain ⟨l, hl2, hl_dens⟩ :=
    lem_zyclesupper hk (d := min (ε / 2) 1) (lt_min (half_pos hε) zero_lt_one) (min_le_right _ _)
  refine ⟨singleCodegreeTuranDensity (zycle k l),
    mem_codegreeDensitySet_of_fintype (zycle k l),
    singleCodegreeTuranDensity_zycle_pos hk hl2, ?_⟩
  have hle : singleCodegreeTuranDensity (zycle k l) ≤ ε / 2 :=
    hl_dens.trans (min_le_left _ _)
  linarith

/-- Topological formulation of `thm_zero`: for every `k ≥ 3`, `0` is an accumulation point of
`codegreeDensitySet k` (`Γ^{(k)}`). -/
theorem accPt_zero {k : ℕ} (hk : 3 ≤ k) : AccPt (0 : ℝ) (𝓟 (codegreeDensitySet k)) :=
  accPt_principal_of_above fun hε ↦ by
    obtain ⟨x, hxS, hx0, hxε⟩ := thm_zero hk hε
    exact ⟨x, hxS, hx0, by linarith⟩

/-! ### Infinitely many accumulation points from above (`thm:main`) -/

/-- **Main theorem (from above)**: for every `k ≥ 3`, `r ≥ 1`, and `ε > 0`,
there exists `x ∈ codegreeDensitySet k` satisfying `(r - 1) / r < x ≤ (r - 1) / r + ε`. -/
theorem thm_main {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ codegreeDensitySet k,
      ((r : ℝ) - 1) / (r : ℝ) < x ∧ x ≤ ((r : ℝ) - 1) / (r : ℝ) + ε := by
  obtain ⟨l, hl2, hl_dens⟩ := gGraph_density_le hk hr hε
  have hupper : singleCodegreeTuranDensity (gGraph k r l) ≤ ((r : ℝ) - 1) / (r : ℝ) + ε := by
    have h1l : singleCodegreeTuranDensity (gGraph k r (1 * l)) ≤ ((r : ℝ) - 1) / (r : ℝ) + ε :=
      hl_dens 1 le_rfl
    rwa [one_mul] at h1l
  obtain ⟨p₀, hp₀⟩ := gGraph_not_embeds_hrFp hk hr hl2
  obtain ⟨p, hpm, hp_prime⟩ := Nat.exists_infinite_primes (max p₀ (k + 1))
  have hp₀p : p₀ ≤ p := (le_max_left _ _).trans hpm
  have hkp : k < p := by
    have hk1p : k + 1 ≤ p := (le_max_right _ _).trans hpm
    omega
  let η : ℝ := 1 / (4 * (r : ℝ) * (p : ℝ))
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hη_pos : 0 < η := by positivity
  have hlower : ((r : ℝ) - 1) / (r : ℝ) + η / (r : ℝ) ≤
      singleCodegreeTuranDensity (gGraph k r l) := by
    rw [singleCodegreeTuranDensity_def]
    refine le_codegreeTuranDensity_of_frequently_ge (by omega) fun N ↦ ?_
    let s : ℕ := max k N
    let n : ℕ := 4 * r ^ 2 * p ^ 2 * s
    have hcoeff_pos : 1 ≤ 4 * r ^ 2 * p ^ 2 := by
      have : 0 < 4 * r ^ 2 * p ^ 2 := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hr 2))
        (pow_pos hp_prime.pos 2)
      omega
    have hn_ge_N : N ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact (le_max_right k N).trans (Nat.le_mul_of_pos_left s hcoeff_pos)
    obtain ⟨_, hdvd, hmin⟩ :=
      minCodegree_hrFpHypergraph_ge (k := k) (r := r) (p := p) (s := s) hk hr hp_prime hkp
        (le_max_left k N)
    have hnot_emb : ¬ (gGraph k r l).Embeds (hrFpHypergraph k r p η n hr) :=
      hp₀ p hp_prime hp₀p η n hη_pos hdvd
    have hfree : (hrFpHypergraph k r p η n hr).IsFree (singletonFamily (gGraph k r l)) :=
      isFree_singletonFamily_iff.mpr hnot_emb
    refine ⟨Fin n, inferInstance, inferInstance, hrFpHypergraph k r p η n hr, hn_ge_N, hfree, ?_⟩
    simpa only [Fintype.card_fin] using hmin
  have hlt : ((r : ℝ) - 1) / (r : ℝ) < singleCodegreeTuranDensity (gGraph k r l) := by
    have hηr_pos : 0 < η / (r : ℝ) := div_pos hη_pos hr_posR
    linarith
  exact ⟨singleCodegreeTuranDensity (gGraph k r l),
    mem_codegreeDensitySet_of_fintype (gGraph k r l), hlt, hupper⟩

/-- Topological formulation of `thm_main`: for every `k ≥ 3` and `r ≥ 1`, `(r - 1) / r` is an
accumulation point of `codegreeDensitySet k` (`Γ^{(k)}`). -/
theorem accPt_thm_main {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) :
    AccPt (((r : ℝ) - 1) / (r : ℝ)) (𝓟 (codegreeDensitySet k)) :=
  accPt_principal_of_above fun hε ↦ thm_main hk hr hε

/-- For every `k ≥ 3`, the set of accumulation points of `codegreeDensitySet k` (`Γ^{(k)}`) is
infinite. -/
theorem infinitely_many_accPts_codegreeDensitySet {k : ℕ} (hk : 3 ≤ k) :
    Set.Infinite {a : ℝ | AccPt a (𝓟 (codegreeDensitySet k))} := by
  let f : ℕ → ℝ := fun r ↦ ((r + 1 : ℕ) - 1 : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hfinj : Function.Injective f := fun r₁ r₂ hEq ↦ by
    dsimp only [f] at hEq
    have hr1 : (r₁ : ℝ) + 1 ≠ 0 := by positivity
    have hr2 : (r₂ : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hEq
    have hmul : ((r₁ : ℝ) + 1 - 1) * ((r₂ : ℝ) + 1) = ((r₂ : ℝ) + 1 - 1) * ((r₁ : ℝ) + 1) :=
      (div_eq_div_iff hr1 hr2).mp hEq
    have hreal : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
    exact_mod_cast hreal
  refine Set.infinite_range_of_injective hfinj |>.mono ?_
  rintro a ⟨r, rfl⟩
  exact accPt_thm_main hk (by omega : 1 ≤ r + 1)

/-! ### Non-vacuity and base-case cross-checks -/

/-- Non-vacuity witness for `thm_main`: for every `k ≥ 3` and `r ≥ 1`, there exist two strictly
ordered elements `x < y` of `codegreeDensitySet k` strictly above `(r - 1) / r`. -/
theorem exists_strictly_between_main {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) :
    ∃ x ∈ codegreeDensitySet k, ∃ y ∈ codegreeDensitySet k,
      ((r : ℝ) - 1) / (r : ℝ) < x ∧ x < y := by
  obtain ⟨y, hyS, hay, _⟩ := thm_main hk hr zero_lt_one
  obtain ⟨x, hxS, hax, hxle⟩ := thm_main hk hr (half_pos (sub_pos.mpr hay))
  exact ⟨x, hxS, y, hyS, hax, by linarith⟩

/-- Cross-check: specializing `accPt_thm_main` to `r = 1` recovers `accPt_zero`. -/
theorem accPt_zero_of_thm_main {k : ℕ} (hk : 3 ≤ k) :
    AccPt (0 : ℝ) (𝓟 (codegreeDensitySet k)) := by
  simpa using accPt_thm_main hk (r := 1) le_rfl

end Papers.arxiv_2502_13485
