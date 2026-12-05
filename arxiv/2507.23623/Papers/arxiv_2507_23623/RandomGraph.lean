module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Simona Boyadzhiyska, Matías
   Pavez-Signé, "Ramsey numbers for 1-degenerate 3-graphs", arXiv:2507.23623,
   https://arxiv.org/abs/2507.23623. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

/-!
# Existence of Sparse Ramsey Graphs via `G(N, p)`

This module formalizes the probabilistic graph existence lemma from Section 2 of Allen,
Boyadzhiyska, and Pavez-Signé (`arXiv:2507.23623`): for all sufficiently large `n`, there exists
a graph on `⌊n^{3/2} / (10^6 log n)⌋` vertices whose maximum degree is at most `3 n / (2 * 10^3)`,
which contains no clique on `10` vertices, and which contains no independent set of size at least
`√n / 50`.

## Main declarations

- `Papers.arxiv_2507_23623.exists_sparse_ramsey_graph`: asymptotic existence of a sparse graph on
  `⌊n^{3/2} / (10^6 log n)⌋` vertices avoiding `K_{10}` and independent sets of size `≥ √n / 50`
  with maximum degree at most `3 n / (2 * 10^3)`, proved under standard Lean axioms via union
  bounds and multiplicative Chernoff concentration on `SimpleGraph.binomialRandom`.
-/

@[expose] public section

namespace Papers.arxiv_2507_23623

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

section Helpers

private noncomputable def subsetClique {V : Type*} (s : Finset V) : SimpleGraph V :=
  (⊤ : SimpleGraph s).map (Function.Embedding.subtype (· ∈ s))

private lemma subsetClique_edgeSet_ncard {V : Type*} (s : Finset V) :
    (subsetClique s).edgeSet.ncard = s.card.choose 2 := by
  classical
  rw [subsetClique, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ (Function.Embedding.subtype _).sym2Map.injective,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma subsetClique_le_iff {V : Type*} (s : Finset V) (G : SimpleGraph V) :
    subsetClique s ≤ G ↔ G.IsClique (s : Set V) := by
  rw [subsetClique, SimpleGraph.map_le_iff_le_comap]
  constructor
  · intro h u hu v hv huv
    exact @h ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.coe_ne_coe.mp huv)
  · intro h a b hab
    exact h a.2 b.2 (Subtype.coe_ne_coe.mpr hab)

private lemma disjoint_subsetClique_iff {V : Type*} (s : Finset V) (G : SimpleGraph V) :
    Disjoint (subsetClique s) G ↔ G.IsIndepSet (s : Set V) := by
  rw [SimpleGraph.disjoint_left]
  constructor
  · intro h u hu v hv huv hadj
    have h' : (subsetClique s).Adj u v :=
      ⟨huv, ⟨u, hu⟩, ⟨v, hv⟩, Subtype.coe_ne_coe.mp huv, rfl, rfl⟩
    exact @h u v h' hadj
  · rintro h u v ⟨_, a, b, hab, rfl, rfl⟩ hadj
    exact h a.2 b.2 (Subtype.coe_ne_coe.mpr hab) hadj

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

private lemma log_le_rpow_div {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / r := by
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr]
  linarith

private noncomputable def numVerts (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊

private noncomputable def rawProb (n : ℕ) : ℝ :=
  800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n

private noncomputable def edgeProb (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (rawProb n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma edgeProb_coe_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, (edgeProb n : ℝ) = rawProb n := by
  filter_upwards [Filter.eventually_ge_atTop (6400 ^ 4)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hraw_nn : 0 ≤ rawProb n := by
    unfold rawProb
    positivity
  have hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    log_le_rpow_div hn_pos (by norm_num)
  have h6400 : (6400 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (6400 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (6400 : ℝ) = ((6400 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hraw_le : rawProb n ≤ 1 := by
    unfold rawProb
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) =
        ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    have hinv : ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ (6400 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h6400
    calc 800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
        ≤ 800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) := by
          gcongr
      _ = 3200 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 3200 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by rw [hrpow]
      _ ≤ 3200 * (6400 : ℝ)⁻¹ := by gcongr
      _ ≤ 1 := by norm_num
  simp [edgeProb, min_eq_right hraw_le, max_eq_right hraw_nn]

private lemma numVerts_bounds_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      10 ≤ numVerts n ∧
      (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) ≤ (numVerts n : ℝ) ∧
      (numVerts n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) ∧
      (numVerts n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 8)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4le : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4le)
  have hlog_pos : 0 < Real.log n := by linarith
  have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := log_le_rpow_div hn_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have h54_ge : (4 * 10 ^ 7 : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
    have hn_ge : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : (4 * 10 ^ 7 : ℝ) ≤ (10 ^ 8 : ℝ) ^ (5 / 4 : ℝ) := by
      have : (10 ^ 8 : ℝ) ^ (5 / 4 : ℝ) = ((10 ^ 2 : ℝ) ^ (4 : ℝ)) ^ (5 / 4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hnum.trans (Real.rpow_le_rpow (by positivity) hn_ge (by norm_num))
  have hx_ge10 : (10 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc 10 * (10 ^ 6 * Real.log n)
        ≤ 10 * (10 ^ 6 * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = (4 * 10 ^ 7) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := h32.symm
  have hN_ge10 : 10 ≤ numVerts n := Nat.le_floor hx_ge10
  have hN_le : (numVerts n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) :=
    Nat.floor_le (by positivity)
  have hN_gt : (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) - 1 < (numVerts n : ℝ) :=
    Nat.sub_one_lt_floor _
  have hN_lo : (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) ≤ (numVerts n : ℝ) := by
    set x : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)
    have hhalf : x / 2 ≤ x - 1 := by linarith [hx_ge10]
    have heq : (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) = x / 2 := by
      simp only [x]; ring
    linarith
  have hN_le_rpow : (numVerts n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc (numVerts n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) := hN_le
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) / 1 := by
          gcongr; nlinarith
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := div_one _
  exact ⟨hN_ge10, hN_lo, hN_le, hN_le_rpow⟩

private def degWith {V : Type*} [Fintype V] (G : SimpleGraph V)
    (inst : DecidableRel G.Adj) (v : V) : ℕ :=
  @SimpleGraph.degree V G v (@Subtype.fintype V _ (fun a ↦ inst v a) _)

private lemma degWith_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (inst : DecidableRel G.Adj) (v : V) :
    degWith G inst v ≤ @SimpleGraph.maxDegree V G _ inst :=
  @SimpleGraph.degree_le_maxDegree V G _ inst v

private lemma badMaxDegree_prob_lt :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin (numVerts n), edgeProb n)).real
        {G : SimpleGraph (Fin (numVerts n)) |
          ∃ (inst : DecidableRel G.Adj) (v : Fin (numVerts n)),
            3 * (n : ℝ) / (2 * 10 ^ 3) < (degWith G inst v : ℝ)} < 1 / 3 := by
  classical
  filter_upwards [edgeProb_coe_eventually, numVerts_bounds_eventually,
    Filter.eventually_ge_atTop (3 * 420000 ^ 3 + 1)] with n hp hN hn
  rcases hN with ⟨hN10, hN_lo, hN_le, hN_le_rpow⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h4le : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hlog_pos : 0 < Real.log n := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4le)
  have : Nonempty (Fin (numVerts n)) := Fin.pos_iff_nonempty.mp (by omega)
  set N : ℕ := numVerts n
  set p : unitInterval := edgeProb n
  set μ : ℝ := ((Fintype.card (Fin N) - 1 : ℕ) : ℝ) * (p : ℝ)
  have hrpow_id : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hμ_le : μ ≤ (n : ℝ) / 1250 := by
    have hcard_le : ((Fintype.card (Fin N) - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      simp only [Fintype.card_fin]
      exact_mod_cast Nat.sub_le N 1
    calc μ ≤ (N : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hcard_le p.2.1
      _ ≤ ((n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)) *
            (800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) := by
          rw [hp]; exact mul_le_mul_of_nonneg_right hN_le (by unfold rawProb; positivity)
      _ = (800 / 10 ^ 6) * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          field_simp [hlog_pos.ne']
      _ = (n : ℝ) / 1250 := by rw [hrpow_id]; ring
  have hμ_ge : (n : ℝ) / 5000 ≤ μ := by
    have hcard_ge : (N : ℝ) / 2 ≤ ((Fintype.card (Fin N) - 1 : ℕ) : ℝ) := by
      simp only [Fintype.card_fin]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    calc (n : ℝ) / 5000
        = (800 / (4 * 10 ^ 6)) * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [hrpow_id]; ring
      _ = (((n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n)) / 2) *
            (800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) := by
            field_simp [hlog_pos.ne']; ring
      _ ≤ ((N : ℝ) / 2) * (p : ℝ) := by
            rw [hp]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ μ := mul_le_mul_of_nonneg_right hcard_ge p.2.1
  have hsub :
      {G : SimpleGraph (Fin N) |
        ∃ (inst : DecidableRel G.Adj) (v : Fin N),
          3 * (n : ℝ) / (2 * 10 ^ 3) < (degWith G inst v : ℝ)} ⊆
      {G : SimpleGraph (Fin N) | (1 + (1 / 2 : ℝ)) * μ ≤ (G.maxDegree : ℝ)} := by
    rintro G ⟨inst, v, hv⟩
    have hdeg1 : (degWith G inst v : ℝ) ≤ (@SimpleGraph.maxDegree _ G _ inst : ℝ) :=
      Nat.cast_le.mpr (degWith_le_maxDegree G inst v)
    have hinst : (@SimpleGraph.maxDegree _ G _ inst : ℝ) =
        (@SimpleGraph.maxDegree _ G _ (fun a b ↦ Classical.propDecidable (G.Adj a b)) : ℝ) :=
      congrArg (fun d : DecidableRel G.Adj ↦ (@SimpleGraph.maxDegree _ G _ d : ℝ))
        (Subsingleton.elim inst _)
    have hdeg : (degWith G inst v : ℝ) ≤
        (@SimpleGraph.maxDegree _ G _ (fun a b ↦ Classical.propDecidable (G.Adj a b)) : ℝ) :=
      hdeg1.trans_eq hinst
    simp only [Set.mem_ofPred_eq]
    exact calc (1 + (1 / 2 : ℝ)) * μ
        ≤ (1 + (1 / 2 : ℝ)) * ((n : ℝ) / 1250) := by linarith
      _ ≤ 3 * (n : ℝ) / (2 * 10 ^ 3) := by linarith
      _ ≤ (degWith G inst v : ℝ) := hv.le
      _ ≤ (@SimpleGraph.maxDegree _ G _
            (fun a b ↦ Classical.propDecidable (G.Adj a b)) : ℝ) := hdeg
  have hchernoff :
      (G(Fin N, p)).real {G : SimpleGraph (Fin N) | (1 + (1 / 2 : ℝ)) * μ ≤ (G.maxDegree : ℝ)} ≤
        (N : ℝ) * Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / (2 + 2 * (1 / 2 : ℝ) / 3)) := by
    simpa [μ, Fintype.card_fin] using
      SimpleGraph.binomialRandom_real_maxDegree_ge_le_exp (V := Fin N) p (δ := 1 / 2) (by norm_num)
  have hexp_arg : -μ * (1 / 2 : ℝ) ^ 2 / (2 + 2 * (1 / 2 : ℝ) / 3) ≤ -((n : ℝ) / 140000) := by
    norm_num
    linarith
  have hexp_bound : Real.exp (-((n : ℝ) / 140000)) ≤ (420000 / (n : ℝ)) ^ 3 := by
    set t : ℝ := (n : ℝ) / 140000 / 3
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hinv : (Real.exp t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos ht_le
    calc Real.exp (-((n : ℝ) / 140000))
        = (Real.exp (-t)) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; simp [t]; ring
      _ = ((Real.exp t)⁻¹) ^ 3 := by rw [Real.exp_neg]
      _ ≤ (t⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      _ = (420000 / (n : ℝ)) ^ 3 := by simp [t, inv_div]; ring
  have hN_le_sq : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_cast
    exact hN_le_rpow.trans (hrpow_le.trans_eq h2)
  calc (G(Fin N, p)).real
        {G : SimpleGraph (Fin N) |
          ∃ (inst : DecidableRel G.Adj) (v : Fin N),
            3 * (n : ℝ) / (2 * 10 ^ 3) < (degWith G inst v : ℝ)}
      ≤ (G(Fin N, p)).real {G : SimpleGraph (Fin N) | (1 + (1 / 2 : ℝ)) * μ ≤ (G.maxDegree : ℝ)} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (N : ℝ) * Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / (2 + 2 * (1 / 2 : ℝ) / 3)) := hchernoff
    _ ≤ (n : ℝ) ^ 2 * (420000 / (n : ℝ)) ^ 3 :=
        mul_le_mul hN_le_sq ((Real.exp_le_exp.mpr hexp_arg).trans hexp_bound)
          (Real.exp_pos _).le (by positivity)
    _ = 420000 ^ 3 / (n : ℝ) := by field_simp [hn_pos.ne']
    _ < 1 / 3 := by
        rw [div_lt_div_iff₀ hn_pos (by norm_num)]
        have hn_gt : (3 * 420000 ^ 3 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 3 * 420000 ^ 3 < n)
        linarith

private lemma badClique_prob_lt :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin (numVerts n), edgeProb n)).real
        {G : SimpleGraph (Fin (numVerts n)) |
          ∃ s : Finset (Fin (numVerts n)), G.IsNClique 10 s} < 1 / 3 := by
  filter_upwards [edgeProb_coe_eventually, numVerts_bounds_eventually,
    Filter.eventually_ge_atTop (3 * 8000 ^ 45 + 1)] with n hp hN hn
  rcases hN with ⟨_, _, _, hN_le_rpow⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set N : ℕ := numVerts n
  set p : unitInterval := edgeProb n
  have hlog_le : Real.log n ≤ 10 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h := log_le_rpow_div hn_pos (by norm_num : (0 : ℝ) < 1 / 10)
    linarith
  have hp_le : (p : ℝ) ≤ 8000 * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
    rw [hp]; unfold rawProb
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 10 : ℝ) =
        (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc 800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
        ≤ 800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (10 * (n : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ = 8000 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = 8000 * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by rw [hrpow]
  have hsub :
      {G : SimpleGraph (Fin N) | ∃ s : Finset (Fin N), G.IsNClique 10 s} ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 10,
        {G : SimpleGraph (Fin N) | subsetClique s ≤ G} := by
    rintro G ⟨s, hs⟩
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.2⟩) ?_
    exact (subsetClique_le_iff s G).mpr hs.1
  have hunion :
      (G(Fin N, p)).real
        {G : SimpleGraph (Fin N) | ∃ s : Finset (Fin N), G.IsNClique 10 s} ≤
      (N.choose 10 : ℝ) * (p : ℝ) ^ 45 := by
    calc _ ≤ (G(Fin N, p)).real
              (⋃ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 10,
                {G : SimpleGraph (Fin N) | subsetClique s ≤ G}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 10,
            (G(Fin N, p)).real {G : SimpleGraph (Fin N) | subsetClique s ≤ G} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _s ∈ (Finset.univ : Finset (Fin N)).powersetCard 10, (p : ℝ) ^ 45 := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [SimpleGraph.binomialRandom_real_le p (Set.toFinite _), subsetClique_edgeSet_ncard,
            (Finset.mem_powersetCard.mp hs).2, show (10 : ℕ).choose 2 = 45 by decide]
      _ = (N.choose 10 : ℝ) * (p : ℝ) ^ 45 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hchoose : (N.choose 10 : ℝ) ≤ (n : ℝ) ^ (15 : ℝ) := by
    calc (N.choose 10 : ℝ) ≤ (N : ℝ) ^ 10 := by exact_mod_cast Nat.choose_le_pow N 10
      _ ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_rpow 10
      _ = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (10 : ℝ) := (Real.rpow_natCast _ 10).symm
      _ = (n : ℝ) ^ (15 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
  have hp45 : (p : ℝ) ^ 45 ≤ 8000 ^ 45 * (n : ℝ) ^ (-(18 : ℝ)) := by
    calc (p : ℝ) ^ 45 ≤ (8000 * (n : ℝ) ^ (-(2 / 5 : ℝ))) ^ 45 :=
          pow_le_pow_left₀ p.2.1 hp_le 45
      _ = 8000 ^ 45 * (((n : ℝ) ^ (-(2 / 5 : ℝ))) ^ (45 : ℕ)) := by rw [mul_pow]
      _ = 8000 ^ 45 * (((n : ℝ) ^ (-(2 / 5 : ℝ))) ^ ((45 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = 8000 ^ 45 * (n : ℝ) ^ (-(18 : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
  have hrpow_neg3 : (n : ℝ) ^ (15 : ℝ) * (n : ℝ) ^ (-(18 : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
    calc (n : ℝ) ^ (15 : ℝ) * (n : ℝ) ^ (-(18 : ℝ))
        = (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      _ = ((n : ℝ) ^ ((3 : ℕ) : ℝ))⁻¹ := by rw [Real.rpow_neg hn_pos.le]; norm_num
      _ = ((n : ℝ) ^ 3)⁻¹ := by rw [Real.rpow_natCast]
  calc (G(Fin N, p)).real
        {G : SimpleGraph (Fin N) | ∃ s : Finset (Fin N), G.IsNClique 10 s}
      ≤ (N.choose 10 : ℝ) * (p : ℝ) ^ 45 := hunion
    _ ≤ (n : ℝ) ^ (15 : ℝ) * (8000 ^ 45 * (n : ℝ) ^ (-(18 : ℝ))) :=
        mul_le_mul hchoose hp45 (pow_nonneg p.2.1 45) (by positivity)
    _ = 8000 ^ 45 * ((n : ℝ) ^ (15 : ℝ) * (n : ℝ) ^ (-(18 : ℝ))) := by ring
    _ = 8000 ^ 45 / (n : ℝ) ^ 3 := by rw [hrpow_neg3, div_eq_mul_inv]
    _ < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hn_gt : (3 * 8000 ^ 45 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 3 * 8000 ^ 45 < n)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
          calc (n : ℝ) = (n : ℝ) * 1 * 1 := by ring
            _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
            _ = (n : ℝ) ^ 3 := by ring
        linarith

private lemma badIndep_prob_lt :
    ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin (numVerts n), edgeProb n)).real
        {G : SimpleGraph (Fin (numVerts n)) |
          ∃ s : Finset (Fin (numVerts n)),
            G.IsIndepSet (s : Set _) ∧ ¬ ((s.card : ℝ) < Real.sqrt n / 50)} < 1 / 3 := by
  filter_upwards [edgeProb_coe_eventually, numVerts_bounds_eventually,
    Filter.eventually_ge_atTop 90000] with n hp hN hn
  rcases hN with ⟨hN10, _, _, hN_le_rpow⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4le : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4le)
  have hsqrt_ge : (300 : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (90000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  set N : ℕ := numVerts n
  set p : unitInterval := edgeProb n
  set a : ℕ := ⌈Real.sqrt n / 50⌉₊
  have ha_ge : Real.sqrt n / 50 ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < Real.sqrt n / 50 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha_le : (a : ℝ) ≤ 7 / 300 * Real.sqrt n := by linarith
  have ha_ge2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  have ha1_ge : Real.sqrt n / 60 ≤ ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    linarith
  have hchoose_ge : (n : ℝ) / 6000 ≤ (a.choose 2 : ℝ) := by
    have hct : (a.choose 2 : ℝ) * 2 = (a : ℝ) * ((a - 1 : ℕ) : ℝ) := by
      have hnat : a.choose 2 * 2 = a * (a - 1) := by
        rw [Nat.choose_two_right]
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]
          have heq : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
          rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
          ring
        · rw [hk]
          have heq : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
            have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
            rw [hsub1]
            ring
          rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
          ring
      exact_mod_cast hnat
    have hmul : (Real.sqrt n / 50) * (Real.sqrt n / 60) ≤ (a : ℝ) * ((a - 1 : ℕ) : ℝ) :=
      mul_le_mul ha_ge ha1_ge (by positivity) (by positivity)
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hp_choose_ge : (2 / 15 : ℝ) * Real.sqrt n * Real.log n ≤ (p : ℝ) * (a.choose 2 : ℝ) := by
    rw [hp]; unfold rawProb
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = Real.sqrt n := by
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        _ = Real.sqrt n := (Real.sqrt_eq_rpow _).symm
    calc (2 / 15 : ℝ) * Real.sqrt n * Real.log n
        = (800 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) * Real.log n) / 6000 := by
            rw [hrpow]; ring
      _ = (800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) * ((n : ℝ) / 6000) := by ring
      _ ≤ (800 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n) * (a.choose 2 : ℝ) := by gcongr
  have hlogN_le : Real.log (N : ℝ) ≤ (3 / 2 : ℝ) * Real.log n := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ (3 / 2 : ℝ)) := Real.log_le_log hN_pos hN_le_rpow
      _ = (3 / 2 : ℝ) * Real.log n := Real.log_rpow hn_pos _
  have ha_logN_le : (a : ℝ) * Real.log (N : ℝ) ≤ (7 / 200 : ℝ) * Real.sqrt n * Real.log n := by
    calc (a : ℝ) * Real.log (N : ℝ)
        ≤ (7 / 300 * Real.sqrt n) * ((3 / 2 : ℝ) * Real.log n) :=
          mul_le_mul ha_le hlogN_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
            (by positivity)
      _ = (7 / 200 : ℝ) * Real.sqrt n * Real.log n := by ring
  have hexp_arg :
      (a : ℝ) * Real.log (N : ℝ) - (p : ℝ) * (a.choose 2 : ℝ) ≤
        -((1 / 12 : ℝ) * Real.sqrt n * Real.log n) := by
    have hsl : 0 ≤ Real.sqrt n * Real.log n := mul_nonneg hsqrt_pos.le (by linarith)
    nlinarith
  have hsub :
      {G : SimpleGraph (Fin N) |
        ∃ s : Finset (Fin N), G.IsIndepSet (s : Set _) ∧ ¬ ((s.card : ℝ) < Real.sqrt n / 50)} ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
        {G : SimpleGraph (Fin N) | Disjoint (subsetClique s) G} := by
    rintro G ⟨s, hs, hcard⟩
    have ha_le_s : a ≤ s.card := Nat.ceil_le.mpr (not_lt.mp hcard)
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq ha_le_s
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htcard⟩) ?_
    exact (disjoint_subsetClique_iff t G).mpr (hs.mono (Finset.coe_subset.mpr hts))
  have hunion :
      (G(Fin N, p)).real
        {G : SimpleGraph (Fin N) |
          ∃ s : Finset (Fin N),
            G.IsIndepSet (s : Set _) ∧ ¬ ((s.card : ℝ) < Real.sqrt n / 50)} ≤
      (N.choose a : ℝ) * (1 - (p : ℝ)) ^ (a.choose 2) := by
    calc _ ≤ (G(Fin N, p)).real
              (⋃ s ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
                {G : SimpleGraph (Fin N) | Disjoint (subsetClique s) G}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
            (G(Fin N, p)).real {G : SimpleGraph (Fin N) | Disjoint (subsetClique s) G} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _s ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
            (1 - (p : ℝ)) ^ (a.choose 2) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite _),
            subsetClique_edgeSet_ncard, (Finset.mem_powersetCard.mp hs).2]
      _ = (N.choose a : ℝ) * (1 - (p : ℝ)) ^ (a.choose 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hN_pow : (N.choose a : ℝ) ≤ Real.exp ((a : ℝ) * Real.log (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc (N.choose a : ℝ) ≤ (N : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow N a
      _ = (Real.exp (Real.log (N : ℝ))) ^ a := by rw [Real.exp_log hN_pos]
      _ = Real.exp ((a : ℝ) * Real.log (N : ℝ)) := by rw [← Real.exp_nat_mul]
  have h1mp_pow : (1 - (p : ℝ)) ^ (a.choose 2) ≤ Real.exp (-((p : ℝ) * (a.choose 2 : ℝ))) := by
    have h1 : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
    calc (1 - (p : ℝ)) ^ (a.choose 2)
        ≤ (Real.exp (-(p : ℝ))) ^ (a.choose 2) := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) h1 _
      _ = Real.exp (-((p : ℝ) * (a.choose 2 : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
  set u : ℝ := (1 / 12 : ℝ) * Real.sqrt n * Real.log n
  have hu_ge : (25 : ℝ) ≤ u := by
    simp only [u]; nlinarith
  have hexp_u : Real.exp (-u) < 1 / 3 := by
    have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      _ ≤ u⁻¹ := inv_anti₀ (by linarith) hu_le
      _ ≤ 25⁻¹ := inv_anti₀ (by norm_num) hu_ge
      _ < 1 / 3 := by norm_num
  calc (G(Fin N, p)).real
        {G : SimpleGraph (Fin N) |
          ∃ s : Finset (Fin N),
            G.IsIndepSet (s : Set _) ∧ ¬ ((s.card : ℝ) < Real.sqrt n / 50)}
      ≤ (N.choose a : ℝ) * (1 - (p : ℝ)) ^ (a.choose 2) := hunion
    _ ≤ Real.exp ((a : ℝ) * Real.log (N : ℝ)) * Real.exp (-((p : ℝ) * (a.choose 2 : ℝ))) :=
        mul_le_mul hN_pow h1mp_pow (pow_nonneg (sub_nonneg.mpr p.2.2) _) (Real.exp_pos _).le
    _ = Real.exp ((a : ℝ) * Real.log (N : ℝ) - (p : ℝ) * (a.choose 2 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr hexp_arg
    _ < 1 / 3 := hexp_u

end Helpers

/-- Existence of a sparse graph on `⌊n^{3/2} / (10^6 log n)⌋` vertices with maximum degree at most
`3 n / (2 * 10^3)`, no `10`-clique, and no independent set of size at least `√n / 50` for all
sufficiently large `n`. -/
theorem exists_sparse_ramsey_graph :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊),
        (∀ [DecidableRel G.Adj] (v : Fin ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊),
          (G.degree v : ℝ) ≤ 3 * (n : ℝ) / (2 * 10 ^ 3)) ∧
        (∀ s : Finset (Fin ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊),
          ¬ G.IsNClique 10 s) ∧
        (∀ s : Finset (Fin ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊),
          G.IsIndepSet (s : Set _) → (s.card : ℝ) < Real.sqrt n / 50) := by
  classical
  filter_upwards [badMaxDegree_prob_lt, badClique_prob_lt, badIndep_prob_lt] with n hdeg hclq hind
  set N : ℕ := numVerts n
  set p : unitInterval := edgeProb n
  let B₁ : Set (SimpleGraph (Fin N)) :=
    {G | ∃ (inst : DecidableRel G.Adj) (v : Fin N),
      3 * (n : ℝ) / (2 * 10 ^ 3) < (degWith G inst v : ℝ)}
  let B₂ : Set (SimpleGraph (Fin N)) :=
    {G | ∃ s : Finset (Fin N), G.IsNClique 10 s}
  let B₃ : Set (SimpleGraph (Fin N)) :=
    {G | ∃ s : Finset (Fin N), G.IsIndepSet (s : Set _) ∧ ¬ ((s.card : ℝ) < Real.sqrt n / 50)}
  have hB₁ : (G(Fin N, p)).real B₁ < 1 / 3 := hdeg
  have hB₂ : (G(Fin N, p)).real B₂ < 1 / 3 := hclq
  have hB₃ : (G(Fin N, p)).real B₃ < 1 / 3 := hind
  have hunion_lt : (G(Fin N, p)).real (B₁ ∪ B₂ ∪ B₃) < 1 := by
    have h123 :
        (G(Fin N, p)).real (B₁ ∪ B₂ ∪ B₃) ≤
          (G(Fin N, p)).real B₁ + (G(Fin N, p)).real B₂ + (G(Fin N, p)).real B₃ := by
      linarith [measureReal_union_le (μ := G(Fin N, p)) (B₁ ∪ B₂) B₃,
        measureReal_union_le (μ := G(Fin N, p)) B₁ B₂]
    linarith
  have hne : B₁ ∪ B₂ ∪ B₃ ≠ Set.univ := by
    intro huniv
    rw [huniv, probReal_univ] at hunion_lt
    exact lt_irrefl _ hunion_lt
  have hex : ∃ G, G ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_of_forall h)
  obtain ⟨G, hG⟩ := hex
  have hG₁ : G ∉ B₁ := fun h ↦ hG (Or.inl (Or.inl h))
  have hG₂ : G ∉ B₂ := fun h ↦ hG (Or.inl (Or.inr h))
  have hG₃ : G ∉ B₃ := fun h ↦ hG (Or.inr h)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro inst v
    exact not_lt.mp fun hv ↦ hG₁ ⟨inst, v, hv⟩
  · intro s hs
    exact hG₂ ⟨s, hs⟩
  · intro s hs
    by_contra hlt
    exact hG₃ ⟨s, hs, hlt⟩

end Papers.arxiv_2507_23623
