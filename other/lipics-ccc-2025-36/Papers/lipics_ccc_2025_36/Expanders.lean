/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.lipics_ccc_2025_36.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — Bipartite Expanders

Formalizes the probabilistic bipartite expander constructions of Section 4 (Lemmas 25 and 26)
from *Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC
2025, `doi:10.4230/LIPIcs.CCC.2025.36`), together with an explicit constant-degree bipartite
expander construction derived from `Cslib.RotationMap.arithmeticExpander` for Theorem 10, strictly
under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2025_36.lemma_25_constant_degree_expander`: Lemma 25 — uniform random
  constant-degree `(m, n, 6, ⌊n / (100 C)⌋, 3)`-bipartite expanders exist for all `m ≤ C n` and
  succeed with probability tending to `1` as `n → ∞`.
* `Papers.lipics_ccc_2025_36.lemma_26_log_degree_expander`: Lemma 26 — uniform random
  logarithmic-degree `(m, n, d, ⌊n / (d e³)⌋, d / 2)`-expanders with `d = 2 max 3 ⌈3 ln m⌉`
  succeed with probability `≥ 1 - 6 / m⁵` for all `2 ≤ m` and `n ≤ m`.
* `Papers.lipics_ccc_2025_36.explicitBipartiteExpander`: explicit constant-degree
  `(k, k - 1, D₀, k / 24, 2)`-bipartite expander with right degree `≤ 2 D₀` from
  `Cslib.RotationMap.arithmeticExpander`.
-/

public section

namespace Papers.lipics_ccc_2025_36

/-! ### 1. Random Bipartite Graph Counting and Binomial Bounds -/

private lemma choose_le_exp_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    refine (Finset.single_le_sum (fun i _ ↦ ?_) hmem).trans hsum
    positivity
  have h3 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr h1
  have h4 : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h3
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hk_pos.ne']
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by rw [h4]
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Cardinality of the finite space of `BipartiteAdjGraph m n d`. -/
private def bipartiteAdjEquiv (m n d : ℕ) :
    BipartiteAdjGraph m n d ≃ (Fin m → Fin d → Fin n) where
  toFun G := G.nbr
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_bipartiteAdjGraph (m n d : ℕ) :
    Fintype.card (Fin m → Fin d → Fin n) = n ^ (d * m) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- Number of adjacency maps `f : Fin m → Fin d → Fin n` sending all neighbours of `S` into `T`. -/
private lemma card_nbr_subset {m n d : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin m → Fin d → Fin n ↦
      (⟨f⟩ : BipartiteAdjGraph m n d).neighborhood S ⊆ T).card =
      T.card ^ (d * S.card) * n ^ (d * (m - S.card)) := by
  classical
  let A := (p : Fin m) → Fin d → {h : Fin n // p ∈ S → h ∈ T}
  let e : {f : Fin m → Fin d → Fin n //
      (⟨f⟩ : BipartiteAdjGraph m n d).neighborhood S ⊆ T} ≃ A :=
    { toFun := fun ⟨f, hf⟩ p i ↦ ⟨f p i, fun hp ↦ hf (by
        rw [BipartiteAdjGraph.mem_neighborhood]
        exact ⟨p, hp, i, rfl⟩)⟩
      invFun := fun g ↦ ⟨fun p i ↦ (g p i).val, fun h hh ↦ by
        rw [BipartiteAdjGraph.mem_neighborhood] at hh
        obtain ⟨p, hp, i, rfl⟩ := hh
        exact (g p i).property hp⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin m ↦ p ∈ S)]
  have h1 : ∏ p ∈ Finset.univ.filter (· ∈ S),
      Fintype.card (Fin d → {h : Fin n // p ∈ S → h ∈ T}) = T.card ^ (d * S.card) := by
    have hfl : Finset.univ.filter (· ∈ S) = S := by ext p; simp
    rw [hfl]
    calc ∏ p ∈ S, Fintype.card (Fin d → {h : Fin n // p ∈ S → h ∈ T})
        = ∏ _p ∈ S, T.card ^ d := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [Fintype.card_fun, Fintype.card_fin]
          congr 1
          have : Fintype.card {h : Fin n // p ∈ S → h ∈ T} = Fintype.card {h : Fin n // h ∈ T} :=
            Fintype.card_congr ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh hp⟩, fun ⟨h, hh⟩ ↦ ⟨h, fun _ ↦ hh⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [this, Fintype.card_coe]
      _ = (T.card ^ d) ^ S.card := Finset.prod_const _
      _ = T.card ^ (d * S.card) := (pow_mul _ _ _).symm
  have h2 : ∏ p ∈ Finset.univ.filter (· ∉ S),
      Fintype.card (Fin d → {h : Fin n // p ∈ S → h ∈ T}) = n ^ (d * (m - S.card)) := by
    have hfl : Finset.univ.filter (· ∉ S) = Sᶜ := by ext p; simp
    rw [hfl]
    calc ∏ p ∈ Sᶜ, Fintype.card (Fin d → {h : Fin n // p ∈ S → h ∈ T})
        = ∏ _p ∈ Sᶜ, n ^ d := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hnp : p ∉ S := Finset.mem_compl.mp hp
          rw [Fintype.card_fun, Fintype.card_fin]
          congr 1
          have : Fintype.card {h : Fin n // p ∈ S → h ∈ T} = Fintype.card (Fin n) :=
            Fintype.card_congr ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun h' ↦ absurd h' hnp⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [this, Fintype.card_fin]
      _ = (n ^ d) ^ Sᶜ.card := Finset.prod_const _
      _ = n ^ (d * (m - S.card)) := by rw [← pow_mul, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

/-- Core union bound on the fraction of uniform random graphs `Fin m → Fin (2 * h) → Fin n`
failing to be `(m, n, 2 * h, r, h)`-bipartite expanders. -/
private lemma prob_not_expander_le {m n h r : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hrn : h * r ≤ n) :
    (Nat.card {f : Fin m → Fin (2 * h) → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n (2 * h)).IsExpander r (h : ℝ)} : ℝ) /
      ((n : ℝ) ^ (2 * h * m)) ≤
    ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
      (Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let Bad := Finset.univ.filter fun f : Fin m → Fin (2 * h) → Fin n ↦
    ¬ (⟨f⟩ : BipartiteAdjGraph m n (2 * h)).IsExpander r (h : ℝ)
  have hBad_sub : Bad ⊆
      ((Finset.range (r + 1)).filter (1 ≤ ·)).biUnion fun s ↦
        ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S ↦
          ((Finset.univ : Finset (Fin n)).powersetCard (h * s - 1)).biUnion fun T ↦
            Finset.univ.filter fun f : Fin m → Fin (2 * h) → Fin n ↦
              (⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S ⊆ T := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2
    obtain ⟨S, hSr, hSlt⟩ := BipartiteAdjGraph.not_isExpander_iff.mp hnot
    have hSpos : 1 ≤ S.card := by
      by_contra h0
      have hSc : S.card = 0 := by omega
      rw [hSc, Nat.cast_zero, mul_zero] at hSlt
      have : (0 : ℝ) ≤ (((⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hNlt : ((⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S).card ≤ h * S.card - 1 := by
      have hnat : ((⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S).card < h * S.card := by
        exact_mod_cast (by simpa [Nat.cast_mul] using hSlt :
          (((⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S).card : ℝ) <
            ((h * S.card : ℕ) : ℝ))
      omega
    have ht_le_n : h * S.card - 1 ≤ n := by
      have : h * S.card ≤ h * r := Nat.mul_le_mul_left h hSr
      omega
    obtain ⟨T, hNT, hTcard⟩ := Finset.exists_superset_card_eq
      hNlt (by rw [Fintype.card_fin]; exact ht_le_n)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ]
    exact ⟨S.card, ⟨Nat.lt_succ_of_le hSr, hSpos⟩, S, rfl, T, hTcard, hNT⟩
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
        (m.choose s : ℝ) * (n.choose (h * s - 1) : ℝ) *
          (((h * s - 1 : ℕ) : ℝ) ^ (2 * h * s) * (n : ℝ) ^ (2 * h * (m - s))) := by
    have hnat : Bad.card ≤
        ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
          m.choose s * (n.choose (h * s - 1) *
            ((h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s)))) := by
      refine (Finset.card_le_card hBad_sub).trans ?_
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      have hS_step : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          (((Finset.univ : Finset (Fin n)).powersetCard (h * s - 1)).biUnion fun T ↦
            Finset.univ.filter fun f : Fin m → Fin (2 * h) → Fin n ↦
              (⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S ⊆ T).card ≤
          n.choose (h * s - 1) *
            ((h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s))) := by
        intro S hS
        have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
        refine Finset.card_biUnion_le.trans ?_
        have hT_eq : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (h * s - 1),
            (Finset.univ.filter fun f : Fin m → Fin (2 * h) → Fin n ↦
              (⟨f⟩ : BipartiteAdjGraph m n (2 * h)).neighborhood S ⊆ T).card =
            (h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s)) := by
          intro T hT
          rw [card_nbr_subset, (Finset.mem_powersetCard.mp hT).2, hSc]
        rw [Finset.sum_congr rfl hT_eq, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_fin, smul_eq_mul]
      calc ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, _
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              (n.choose (h * s - 1) *
                ((h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s)))) :=
            Finset.sum_le_sum hS_step
        _ = m.choose s * (n.choose (h * s - 1) *
              ((h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s)))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
    have hcast : (Bad.card : ℝ) ≤
        ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
          ((m.choose s * (n.choose (h * s - 1) *
            ((h * s - 1) ^ (2 * h * s) * n ^ (2 * h * (m - s)))) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    refine hcast.trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
    push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  refine hcard_le.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_filter.mp hs).2
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
  by_cases hsm : m < s
  · have hc0 : m.choose s = 0 := Nat.choose_eq_zero_of_lt hsm
    rw [hc0, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  have hsm' : s ≤ m := not_lt.mp hsm
  have hsplit_n : (n : ℝ) ^ (2 * h * m) = (n : ℝ) ^ (2 * h * (m - s)) * (n : ℝ) ^ (2 * h * s) := by
    rw [← pow_add]
    congr 1
    have : 2 * h * (m - s) + 2 * h * s = 2 * h * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hsm']
    exact this.symm
  rw [hsplit_n]
  -- Cancel `(n : ℝ) ^ (2 * h * (m - s))` and compare the `s`-th term.
  set t : ℕ := h * s - 1
  have hterm : (m.choose s : ℝ) * (n.choose t : ℝ) * (((t : ℝ) / (n : ℝ)) ^ (2 * h * s)) ≤
      (Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s := by
    by_cases ht0 : t = 0
    · rw [ht0, Nat.cast_zero, zero_div, zero_pow (by nlinarith : 2 * h * s ≠ 0), mul_zero]
      positivity
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have ht_le_hs : (t : ℝ) ≤ (h : ℝ) * (s : ℝ) := by
      have : t ≤ h * s := Nat.sub_le _ _
      exact_mod_cast this
    have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by
      have : t ≤ n := (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left h hsr).trans hrn)
      exact_mod_cast this
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hcm : (m.choose s : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := choose_le_exp_pow hs1
    have hcn : (n.choose t : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t := choose_le_exp_pow ht1
    have h2hs : 2 * h * s = 2 * (h * s) := by ring
    have hpow_split : ((t : ℝ) / (n : ℝ)) ^ (2 * h * s) =
        ((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t) := by
      rw [← pow_add]
      congr 1
      have : t ≤ 2 * h * s := by rw [h2hs]; dsimp [t]; omega
      omega
    have hexp_t : (Real.exp 1) ^ t ≤ (Real.exp 1) ^ (h * s) :=
      pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Nat.sub_le _ _)
    have htn_le1 : (t : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr ht_le_n
    have hrem_ge : h * s ≤ 2 * h * s - t := by rw [h2hs]; dsimp [t]; omega
    have htn_pow : ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t) ≤
        ((h : ℝ) * (s : ℝ) / (n : ℝ)) ^ (h * s) := by
      calc ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t)
          ≤ ((t : ℝ) / (n : ℝ)) ^ (h * s) :=
            pow_le_pow_of_le_one (by positivity) htn_le1 hrem_ge
        _ ≤ ((h : ℝ) * (s : ℝ) / (n : ℝ)) ^ (h * s) :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht_le_hs hn_pos.le) _
    have hcancel : (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t =
        (Real.exp 1) ^ t := by
      rw [← mul_pow]
      congr 1
      field_simp [ht_pos.ne', hn_pos.ne']
    calc (m.choose s : ℝ) * (n.choose t : ℝ) * (((t : ℝ) / (n : ℝ)) ^ (2 * h * s))
        ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t *
            (((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t)) := by
          rw [← hpow_split]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hcm hcn (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            ((Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
            ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t) := by ring
      _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ t *
            ((t : ℝ) / (n : ℝ)) ^ (2 * h * s - t) := by rw [hcancel]
      _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ (h * s) *
            ((h : ℝ) * (s : ℝ) / (n : ℝ)) ^ (h * s) := by gcongr
      _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            ((Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s := by
          rw [mul_assoc, ← mul_pow, pow_mul]
          congr 2; ring
      _ = (Real.exp 1 * (m : ℝ) / (s : ℝ) *
            (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s := (mul_pow _ _ _).symm
  have hmul := mul_le_mul_of_nonneg_right hterm
    (by positivity : 0 ≤ (n : ℝ) ^ (2 * h * (m - s)) * (n : ℝ) ^ (2 * h * s))
  calc (m.choose s : ℝ) * (n.choose t : ℝ) *
        ((t : ℝ) ^ (2 * h * s) * (n : ℝ) ^ (2 * h * (m - s)))
      = (m.choose s : ℝ) * (n.choose t : ℝ) * (((t : ℝ) / (n : ℝ)) ^ (2 * h * s)) *
          ((n : ℝ) ^ (2 * h * (m - s)) * (n : ℝ) ^ (2 * h * s)) := by
        rw [div_pow]; field_simp [hn_pos.ne']
    _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s *
        ((n : ℝ) ^ (2 * h * (m - s)) * (n : ℝ) ^ (2 * h * s)) := hmul

private lemma geom_sum_le_twice {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (r : ℕ) :
    ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·), a ^ s ≤ 2 * a := by
  have h0 : (Finset.range 1).filter (1 ≤ ·) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  have hbound : ∀ k : ℕ,
      ∑ s ∈ (Finset.range (k + 1)).filter (1 ≤ ·), a ^ s ≤ 2 * a - 2 * a ^ (k + 1) := by
    intro k
    induction k with
    | zero => rw [zero_add, h0, Finset.sum_empty, pow_one]; linarith
    | succ k ihk =>
      have hflt : (Finset.range (k + 2)).filter (1 ≤ ·) =
          insert (k + 1) ((Finset.range (k + 1)).filter (1 ≤ ·)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      rw [hflt, Finset.sum_insert (by simp)]
      have hpow : 2 * a ^ (k + 2) ≤ a ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg ha0 (k + 1)]
      have hidx : k + 1 + 1 = k + 2 := rfl
      rw [hidx]
      linarith
  have ha_pow : 0 ≤ a ^ (r + 1) := pow_nonneg ha0 _
  linarith [hbound r]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_one_lt_d9
  linarith

/-! ### 2. Lemma 25 (Constant-Degree Expander) and Lemma 26 (Log-Degree Expander) -/

/-- **Lemma 25**: For any ratio bound `C ≥ 1` and any `m, n ∈ ℕ` with `1 ≤ n` and `m ≤ C * n`,
with `d = 6` and `r = n / (100 * C)`, a uniformly random `BipartiteAdjGraph m n 6` fails to be an
`(m, n, 6, r, 3)`-bipartite expander with probability at most
`min (1 / 2) (4500 * C / n + 2 * (1 / 6) ^ (Nat.sqrt n))` (tending to `0` as `n → ∞`).
In particular, an `(m, n, 6, n / (100 * C), 3)`-bipartite expander exists for all `m ≤ C * n`. -/
theorem lemma_25_constant_degree_expander {C m n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n)
    (hm : m ≤ C * n) :
    let r : ℕ := n / (100 * C)
    ((Nat.card {f : Fin m → Fin 6 → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) /
      ((n : ℝ) ^ (6 * m)) ≤ 1 / 2) ∧
    ((Nat.card {f : Fin m → Fin 6 → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) /
      ((n : ℝ) ^ (6 * m)) ≤
      4500 * (C : ℝ) / (n : ℝ) + 2 * (1 / 6 : ℝ) ^ (Nat.sqrt n)) ∧
    ∃ G : BipartiteAdjGraph m n 6, G.IsExpander r 3 := by
  classical
  intro r
  have hrn : 3 * r ≤ n := by
    have h1 : 100 * C * r ≤ n := Nat.mul_div_le n (100 * C)
    nlinarith
  have hprob := prob_not_expander_le (m := m) (n := n) (h := 3) (r := r) hn (by omega) hrn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have he3 : Real.exp 1 ≤ 3 := exp_one_lt_three.le
  have hm_real : (m : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hm
  have hbase_bound : ∀ s : ℕ, 1 ≤ s →
      Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 ≤
      2187 * (C : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have h1 : Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 =
        (Real.exp 1) ^ 4 * 27 * ((m : ℝ) / (n : ℝ)) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
      field_simp [hs_pos.ne', hn_pos.ne']; ring
    rw [h1]
    have hmn : (m : ℝ) / (n : ℝ) ≤ (C : ℝ) := (div_le_iff₀ hn_pos).mpr hm_real
    have he4 : (Real.exp 1) ^ 4 ≤ 81 := by
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) he3 4
        _ = 81 := by norm_num
    have hcoeff : (Real.exp 1) ^ 4 * 27 * ((m : ℝ) / (n : ℝ)) ≤ 2187 * (C : ℝ) := by
      have : (Real.exp 1) ^ 4 * 27 * ((m : ℝ) / (n : ℝ)) ≤ 81 * 27 * (C : ℝ) := by gcongr
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hbase_sixth : ∀ s : ℕ, 1 ≤ s → s ≤ r →
      Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 ≤ 1 / 4 := by
    intro s hs hsr
    refine (hbase_bound s hs).trans ?_
    have hsn : (s : ℝ) / (n : ℝ) ≤ 1 / (100 * (C : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
      have h1 : 100 * C * s ≤ n := (Nat.mul_le_mul_left _ hsr).trans (Nat.mul_div_le n (100 * C))
      have h1r : (100 : ℝ) * (C : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    calc 2187 * (C : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2
        ≤ 2187 * (C : ℝ) * (1 / (100 * (C : ℝ))) ^ 2 := by gcongr
      _ = 2187 / (10000 * (C : ℝ)) := by field_simp [hC_pos.ne']; ring
      _ ≤ 2187 / (10000 * 1) := by gcongr; exact_mod_cast hC
      _ ≤ 1 / 4 := by norm_num
  have hhalf : (Nat.card {f : Fin m → Fin 6 → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) /
      ((n : ℝ) ^ (6 * m)) ≤ 1 / 2 := by
    refine (by simpa using hprob :
      (Nat.card {f : Fin m → Fin 6 → Fin n //
          ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) / ((n : ℝ) ^ (6 * m)) ≤ _).trans ?_
    calc ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
            (Real.exp 1 * (m : ℝ) / (s : ℝ) *
              (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3) ^ s
        ≤ ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·), (1 / 4 : ℝ) ^ s := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs1 : 1 ≤ s := (Finset.mem_filter.mp hs).2
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
          exact pow_le_pow_left₀ (by positivity) (hbase_sixth s hs1 hsr) s
      _ ≤ 2 * (1 / 4 : ℝ) := geom_sum_le_twice (by norm_num) (by norm_num) r
      _ = 1 / 2 := by norm_num
  have hwhp : (Nat.card {f : Fin m → Fin 6 → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) /
      ((n : ℝ) ^ (6 * m)) ≤
      4500 * (C : ℝ) / (n : ℝ) + 2 * (1 / 6 : ℝ) ^ (Nat.sqrt n) := by
    by_cases hsmall : 4500 * (C : ℝ) / (n : ℝ) ≥ 1 / 2
    · have : (0 : ℝ) ≤ 2 * (1 / 6 : ℝ) ^ (Nat.sqrt n) := by positivity
      linarith
    push Not at hsmall
    have he4_tight : (Real.exp 1) ^ 4 * 27 ≤ 1500 := by
      have he28 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc (Real.exp 1) ^ 4 * 27 ≤ (272 / 100 : ℝ) ^ 4 * 27 := by gcongr
        _ ≤ 1500 := by norm_num
    have hbase_tight : ∀ s : ℕ, 1 ≤ s →
        Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 ≤
        1500 * (C : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
      intro s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have h1 : Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 =
          (Real.exp 1) ^ 4 * 27 * ((m : ℝ) / (n : ℝ)) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
        field_simp [hs_pos.ne', hn_pos.ne']; ring
      rw [h1]
      have hmn : (m : ℝ) / (n : ℝ) ≤ (C : ℝ) := (div_le_iff₀ hn_pos).mpr hm_real
      have hcoeff : (Real.exp 1) ^ 4 * 27 * ((m : ℝ) / (n : ℝ)) ≤ 1500 * (C : ℝ) :=
        mul_le_mul he4_tight hmn (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hbase_6 : ∀ s : ℕ, 1 ≤ s → s ≤ r →
        Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3 ≤ 1 / 6 := by
      intro s hs hsr
      refine (hbase_tight s hs).trans ?_
      have hsn : (s : ℝ) / (n : ℝ) ≤ 1 / (100 * (C : ℝ)) := by
        rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
        have h1 : 100 * C * s ≤ n := (Nat.mul_le_mul_left _ hsr).trans (Nat.mul_div_le n (100 * C))
        have h1r : (100 : ℝ) * (C : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      calc 1500 * (C : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2
          ≤ 1500 * (C : ℝ) * (1 / (100 * (C : ℝ))) ^ 2 := by gcongr
        _ = 1500 / (10000 * (C : ℝ)) := by field_simp [hC_pos.ne']; ring
        _ ≤ 1500 / (10000 * 1) := by gcongr; exact_mod_cast hC
        _ ≤ 1 / 6 := by norm_num
    refine (by simpa using hprob :
      (Nat.card {f : Fin m → Fin 6 → Fin n //
          ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3} : ℝ) / ((n : ℝ) ^ (6 * m)) ≤ _).trans ?_
    let S_all := (Finset.range (r + 1)).filter (1 ≤ ·)
    let k₀ := Nat.sqrt n
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun s ↦ s ≤ k₀)]
    have hlow : ∑ s ∈ S_all.filter (· ≤ k₀),
        (Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3) ^ s ≤
        4500 * (C : ℝ) / (n : ℝ) := by
      have ha1 : 1500 * (C : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        have hCn : 0 ≤ (C : ℝ) / (n : ℝ) := by positivity
        have h1 : 4500 * ((C : ℝ) / (n : ℝ)) < 1 / 2 := by simpa [mul_div_assoc] using hsmall
        have h2 : 1500 * ((C : ℝ) / (n : ℝ)) ≤ 1 / 2 := by linarith
        simpa [mul_div_assoc] using h2
      calc ∑ s ∈ S_all.filter (· ≤ k₀),
              (Real.exp 1 * (m : ℝ) / (s : ℝ) *
                (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3) ^ s
          ≤ ∑ s ∈ S_all.filter (· ≤ k₀), (1500 * (C : ℝ) / (n : ℝ)) ^ s := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hs1 : 1 ≤ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
            have hsk : s ≤ k₀ := (Finset.mem_filter.mp hs).2
            have hs2_le_n : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
              have hnat : s * s ≤ n := (Nat.mul_le_mul hsk hsk).trans (Nat.sqrt_le n)
              have hr' : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
              linarith [sq (s : ℝ)]
            refine pow_le_pow_left₀ (by positivity) ((hbase_tight s hs1).trans ?_) s
            rw [div_pow]
            calc 1500 * (C : ℝ) * ((s : ℝ) ^ 2 / (n : ℝ) ^ 2)
                ≤ 1500 * (C : ℝ) * ((n : ℝ) / (n : ℝ) ^ 2) := by gcongr
              _ = 1500 * (C : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ ∑ s ∈ S_all, (1500 * (C : ℝ) / (n : ℝ)) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ ≤ 2 * (1500 * (C : ℝ) / (n : ℝ)) := geom_sum_le_twice (by positivity) ha1 r
        _ ≤ 4500 * (C : ℝ) / (n : ℝ) := by
            have hCn : 0 ≤ (C : ℝ) / (n : ℝ) := by positivity
            rw [mul_div_assoc, mul_div_assoc]
            linarith
    have hhigh : ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀),
        (Real.exp 1 * (m : ℝ) / (s : ℝ) *
          (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3) ^ s ≤
        2 * (1 / 6 : ℝ) ^ k₀ := by
      calc ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀),
              (Real.exp 1 * (m : ℝ) / (s : ℝ) *
                (Real.exp 1 * (3 : ℝ) * (s : ℝ) / (n : ℝ)) ^ 3) ^ s
          ≤ ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀), (1 / 6 : ℝ) ^ s := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hsS := (Finset.mem_filter.mp hs).1
            have hs1 : 1 ≤ s := (Finset.mem_filter.mp hsS).2
            have hsr : s ≤ r :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
            exact pow_le_pow_left₀ (by positivity) (hbase_6 s hs1 hsr) s
        _ ≤ (1 / 6 : ℝ) ^ k₀ * ∑ j ∈ (Finset.range (r + 1)).filter (1 ≤ ·), (1 / 6 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            have hinj : ∀ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀),
                s - k₀ ∈ (Finset.range (r + 1)).filter (1 ≤ ·) := by
              intro s hs
              have hsS := (Finset.mem_filter.mp hs).1
              have hgt : k₀ < s := not_le.mp (Finset.mem_filter.mp hs).2
              have hsr : s ≤ r :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
            have hre : ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀), (1 / 6 : ℝ) ^ s =
                ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀),
                  (1 / 6 : ℝ) ^ k₀ * (1 / 6 : ℝ) ^ (s - k₀) := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hgt : k₀ < s := not_le.mp (Finset.mem_filter.mp hs).2
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            have himg : ∑ j ∈ (S_all.filter (fun s ↦ ¬ s ≤ k₀)).image (· - k₀),
                (1 / 6 : ℝ) ^ k₀ * (1 / 6 : ℝ) ^ j =
                ∑ s ∈ S_all.filter (fun s ↦ ¬ s ≤ k₀),
                  (1 / 6 : ℝ) ^ k₀ * (1 / 6 : ℝ) ^ (s - k₀) := by
              rw [Finset.sum_image]
              intro s₁ h1 s₂ h2 hEq
              dsimp only at hEq
              have hgt1 : k₀ < s₁ := not_le.mp (Finset.mem_filter.mp h1).2
              have hgt2 : k₀ < s₂ := not_le.mp (Finset.mem_filter.mp h2).2
              omega
            rw [hre, ← himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj; exact hinj s hs)
              (fun _ _ _ ↦ by positivity)
        _ ≤ (1 / 6 : ℝ) ^ k₀ * (2 * (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_twice (by norm_num) (by norm_num) r)
              (by positivity)
        _ ≤ 2 * (1 / 6 : ℝ) ^ k₀ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) k₀]
    linarith
  refine ⟨hhalf, hwhp, ?_⟩
  -- Existence follows immediately from `hhalf < 1`.
  have hlt : ((Finset.univ.filter fun f : Fin m → Fin 6 → Fin n ↦
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3).card : ℝ) <
      ((n : ℝ) ^ (6 * m)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hhalf
    have h1 : ((Finset.univ.filter fun f : Fin m → Fin 6 → Fin n ↦
          ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3).card : ℝ) ≤
        (1 / 2 : ℝ) * ((n : ℝ) ^ (6 * m)) := (div_le_iff₀ (by positivity)).mp hhalf
    have hpow : (0 : ℝ) < (n : ℝ) ^ (6 * m) := by positivity
    linarith
  have hlt_nat : (Finset.univ.filter fun f : Fin m → Fin 6 → Fin n ↦
        ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3).card <
      (Finset.univ : Finset (Fin m → Fin 6 → Fin n)).card := by
    rw [Finset.card_univ, card_bipartiteAdjGraph]
    exact_mod_cast hlt
  have hne : (Finset.univ \ Finset.univ.filter fun f : Fin m → Fin 6 → Fin n ↦
      ¬ (⟨f⟩ : BipartiteAdjGraph m n 6).IsExpander r 3).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    omega
  obtain ⟨f, hf⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hf).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  exact ⟨⟨f⟩, hnot⟩

/-- **Lemma 26**: For any `2 ≤ m` and `1 ≤ n ≤ m`, let `h = max 3 ⌈3 ln m⌉`, `d = 2 * h`, and
`r = ⌊n / (d * e³)⌋`. Then a uniformly random `BipartiteAdjGraph m n d` fails to be an
`(m, n, d, r, d / 2)`-bipartite expander with probability at most `6 / m⁵` (which is `< 1 / 5` and
tends to `0` as `m → ∞`). In particular, such an expander exists for all `2 ≤ m` and `1 ≤ n ≤ m`. -/
theorem lemma_26_log_degree_expander {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    let h : ℕ := max 3 (Nat.ceil (3 * Real.log (m : ℝ)))
    let d : ℕ := 2 * h
    let r : ℕ := Nat.floor ((n : ℝ) / ((d : ℝ) * Real.exp 3))
    ((Nat.card {f : Fin m → Fin d → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n d).IsExpander r ((d : ℝ) / 2)} : ℝ) /
      ((n : ℝ) ^ (d * m)) ≤ 6 / (m : ℝ) ^ 5) ∧
    ∃ G : BipartiteAdjGraph m n d, G.IsExpander r ((d : ℝ) / 2) := by
  classical
  intro h d r
  have hh3 : 3 ≤ h := le_max_left _ _
  have hh1 : 1 ≤ h := by omega
  have hd_half : ((d : ℝ) / 2) = (h : ℝ) := by dsimp only [d]; push_cast; ring
  have hexp3_ge : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hr_real : (r : ℝ) ≤ (n : ℝ) / ((d : ℝ) * Real.exp 3) :=
    Nat.floor_le (by positivity)
  have hrn : h * r ≤ n := by
    have hrn_r : (h : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
      have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
      have h1 : (r : ℝ) * ((d : ℝ) * Real.exp 3) ≤ (n : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hr_real
      have h2 : (h : ℝ) * (r : ℝ) ≤ (r : ℝ) * ((d : ℝ) * Real.exp 3) := by
        rw [hd_eq]
        have hhr : (0 : ℝ) ≤ (h : ℝ) * (r : ℝ) := by positivity
        nlinarith [hexp3_ge]
      linarith
    exact_mod_cast hrn_r
  have hprob := prob_not_expander_le (m := m) (n := n) (h := h) (r := r) hn hh1 hrn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbase_le : ∀ s : ℕ, 1 ≤ s → s ≤ r →
      Real.exp 1 * (m : ℝ) / (s : ℝ) *
        (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h ≤ 3 / (m : ℝ) ^ 5 := by
    intro s hs hsr
    have hinner : Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ) ≤ Real.exp (-2) := by
      have hs_le : (s : ℝ) ≤ (n : ℝ) / ((2 * (h : ℝ)) * Real.exp 3) := by
        have hsr' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
        have hd_eq : (d : ℝ) = 2 * (h : ℝ) := by dsimp only [d]; push_cast; ring
        rw [← hd_eq]
        exact hsr'.trans hr_real
      have hmul : (s : ℝ) * (2 * (h : ℝ) * Real.exp 3) ≤ (n : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hs_le
      have hmul2 : Real.exp 1 * (h : ℝ) * (s : ℝ) ≤ Real.exp (-2) * (n : ℝ) := by
        have hexp_eq : Real.exp (-2) * Real.exp 3 = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        calc Real.exp 1 * (h : ℝ) * (s : ℝ)
            = Real.exp (-2) * ((s : ℝ) * ((h : ℝ) * Real.exp 3)) := by
              rw [← hexp_eq]; ring
          _ ≤ Real.exp (-2) * ((s : ℝ) * (2 * (h : ℝ) * Real.exp 3)) := by
              gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) h, Real.exp_pos 3]
          _ ≤ Real.exp (-2) * (n : ℝ) := by gcongr
      exact (div_le_iff₀ hn_pos).mpr hmul2
    have hpow : (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h ≤ (m : ℝ) ^ (-6 : ℝ) := by
      calc (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h
          ≤ (Real.exp (-2)) ^ h := pow_le_pow_left₀ (by positivity) hinner h
        _ = Real.exp (-(2 * (h : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-6 * Real.log (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h3log : 3 * Real.log (m : ℝ) ≤ (h : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
            linarith
        _ = (m : ℝ) ^ (-6 : ℝ) := by
            rw [Real.rpow_def_of_pos hm_pos]; congr 1; ring
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpref : Real.exp 1 * (m : ℝ) / (s : ℝ) ≤ 3 * (m : ℝ) := by
      calc Real.exp 1 * (m : ℝ) / (s : ℝ)
          ≤ Real.exp 1 * (m : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hs1
        _ = Real.exp 1 * (m : ℝ) := div_one _
        _ ≤ 3 * (m : ℝ) := mul_le_mul_of_nonneg_right exp_one_lt_three.le hm_pos.le
    calc Real.exp 1 * (m : ℝ) / (s : ℝ) *
            (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h
        ≤ (3 * (m : ℝ)) * (m : ℝ) ^ (-6 : ℝ) :=
          mul_le_mul hpref hpow (by positivity) (by positivity)
      _ = 3 * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-6 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 3 * (m : ℝ) ^ (-5 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      _ = 3 / (m : ℝ) ^ 5 := by
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
            Real.rpow_natCast, div_eq_mul_inv]
  have h3m5 : 3 / (m : ℝ) ^ 5 ≤ 1 / 2 := by
    have hm5 : (32 : ℝ) ≤ (m : ℝ) ^ 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 5
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbound : (Nat.card {f : Fin m → Fin d → Fin n //
        ¬ (⟨f⟩ : BipartiteAdjGraph m n d).IsExpander r ((d : ℝ) / 2)} : ℝ) /
      ((n : ℝ) ^ (d * m)) ≤ 6 / (m : ℝ) ^ 5 := by
    rw [hd_half]
    refine hprob.trans ?_
    calc ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·),
            (Real.exp 1 * (m : ℝ) / (s : ℝ) *
              (Real.exp 1 * (h : ℝ) * (s : ℝ) / (n : ℝ)) ^ h) ^ s
        ≤ ∑ s ∈ (Finset.range (r + 1)).filter (1 ≤ ·), (3 / (m : ℝ) ^ 5) ^ s := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs1 : 1 ≤ s := (Finset.mem_filter.mp hs).2
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
          exact pow_le_pow_left₀ (by positivity) (hbase_le s hs1 hsr) s
      _ ≤ 2 * (3 / (m : ℝ) ^ 5) := geom_sum_le_twice (by positivity) h3m5 r
      _ = 6 / (m : ℝ) ^ 5 := by ring
  refine ⟨hbound, ?_⟩
  have hlt1 : 6 / (m : ℝ) ^ 5 < 1 := by
    have hm5 : (32 : ℝ) ≤ (m : ℝ) ^ 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 5
    rw [div_lt_one (by positivity)]; linarith
  have hlt : ((Finset.univ.filter fun f : Fin m → Fin d → Fin n ↦
        ¬ (⟨f⟩ : BipartiteAdjGraph m n d).IsExpander r ((d : ℝ) / 2)).card : ℝ) <
      ((n : ℝ) ^ (d * m)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (d * m))).mp hbound
    have h2 : 6 / (m : ℝ) ^ 5 * (n : ℝ) ^ (d * m) < 1 * (n : ℝ) ^ (d * m) :=
      mul_lt_mul_of_pos_right hlt1 (by positivity)
    linarith
  have hlt_nat : (Finset.univ.filter fun f : Fin m → Fin d → Fin n ↦
        ¬ (⟨f⟩ : BipartiteAdjGraph m n d).IsExpander r ((d : ℝ) / 2)).card <
      (Finset.univ : Finset (Fin m → Fin d → Fin n)).card := by
    rw [Finset.card_univ, card_bipartiteAdjGraph]
    exact_mod_cast hlt
  have hne : (Finset.univ \ Finset.univ.filter fun f : Fin m → Fin d → Fin n ↦
      ¬ (⟨f⟩ : BipartiteAdjGraph m n d).IsExpander r ((d : ℝ) / 2)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    omega
  obtain ⟨f, hf⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hf).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  exact ⟨⟨f⟩, hnot⟩

/-! ### 3. Explicit Constant-Degree Bipartite Expander (for Theorem 10) -/

/-- Universal power `T₀` making `(arithmeticExpander k).pow T₀` have spectral expansion `≤ 1/8`. -/
@[expose] noncomputable def explicitExpanderPower : ℕ :=
  (exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 8)
    (show 1 - 9 / (400 * (257 : ℝ) ^ 16) < 1 by norm_num)).choose

private lemma explicitExpanderPower_spec :
    (1 - 9 / (400 * (257 : ℝ) ^ 16)) ^ explicitExpanderPower < 1 / 8 :=
  (exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 8)
    (show 1 - 9 / (400 * (257 : ℝ) ^ 16) < 1 by norm_num)).choose_spec

/-- Label type of the powered arithmetic expander (fixed finite type, independent of `k`). -/
abbrev ExplicitExpanderLabel : Type :=
  Fin explicitExpanderPower → Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Degree `D₀ = |ExplicitExpanderLabel|` of the explicit constant-degree expander. -/
@[expose] noncomputable def explicitExpanderDeg : ℕ := Fintype.card ExplicitExpanderLabel

/-- The degree `D₀` of the explicit expander is strictly positive. -/
theorem explicitExpanderDeg_pos : 0 < explicitExpanderDeg := by
  dsimp only [explicitExpanderDeg]
  rw [Fintype.card_pi]
  refine Finset.prod_pos fun _ _ ↦ ?_
  have : Fintype.card (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact Cslib.RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  omega

/-- Explicit constant-degree bipartite graph on `Fin k` left vertices and `Fin (k - 1)` right
vertices obtained by taking `T₀`-step walks in `Cslib.RotationMap.arithmeticExpander k` and
merging right vertex `k - 1` into `0`. -/
@[expose] noncomputable def explicitBipartiteExpander (k : ℕ) (hk : 2 ≤ k) :
    BipartiteAdjGraph k (k - 1) explicitExpanderDeg where
  nbr p i :=
    let R := (Cslib.RotationMap.arithmeticExpander k).pow explicitExpanderPower
    let lbl := (Fintype.equivFin ExplicitExpanderLabel).symm i
    let v : Fin k := (R.rot (p, lbl)).1
    if hv : v.val < k - 1 then ⟨v.val, hv⟩ else ⟨0, by omega⟩

/-- Numeric value of the `ℓ`-th neighbour of `p` in `explicitBipartiteExpander k hk`. -/
theorem explicitBipartiteExpander_nbr_val {k : ℕ} (hk : 2 ≤ k) (p : Fin k)
    (ℓ : ExplicitExpanderLabel) :
    ((explicitBipartiteExpander k hk).nbr p (Fintype.equivFin ExplicitExpanderLabel ℓ)).val =
      let v := (((Cslib.RotationMap.arithmeticExpander k).pow explicitExpanderPower).rot
        (p, ℓ)).1.val
      if v < k - 1 then v else 0 := by
  simp only [explicitBipartiteExpander, Equiv.symm_apply_apply]
  split_ifs <;> rfl

/-- The explicit constant-degree expander is a `(k, k - 1, D₀, k / 24, 2)`-bipartite expander with
every right vertex having right degree at most `2 * D₀`. -/
theorem explicitBipartiteExpander_spec {k : ℕ} (hk : 2 ≤ k) :
    (explicitBipartiteExpander k hk).IsExpander (k / 24) 2 ∧
    (∀ h : Fin (k - 1),
      (Finset.univ.filter fun p : Fin k ↦
        ∃ i : Fin explicitExpanderDeg, (explicitBipartiteExpander k hk).nbr p i = h).card ≤
      2 * explicitExpanderDeg) := by
  classical
  let R := (Cslib.RotationMap.arithmeticExpander k).pow explicitExpanderPower
  let eL := Fintype.equivFin ExplicitExpanderLabel
  let proj : Fin k → Fin (k - 1) :=
    fun v ↦ if hv : v.val < k - 1 then ⟨v.val, hv⟩ else ⟨0, by omega⟩
  have hspec : R.spectralExpansion ≤ 1 / 8 := by
    have h1 := Cslib.RotationMap.spectralExpansion_pow_le
      (Cslib.RotationMap.arithmeticExpander k) explicitExpanderPower
    have h2 := Cslib.RotationMap.spectralExpansion_arithmeticExpander_le k
    have hnn := (Cslib.RotationMap.arithmeticExpander k).spectralExpansion_nonneg
    calc R.spectralExpansion
        ≤ (Cslib.RotationMap.arithmeticExpander k).spectralExpansion ^ explicitExpanderPower := h1
      _ ≤ (1 - 9 / (400 * (257 : ℝ) ^ 16)) ^ explicitExpanderPower :=
          pow_le_pow_left₀ hnn h2 explicitExpanderPower
      _ ≤ 1 / 8 := explicitExpanderPower_spec.le
  have hDpos : 0 < explicitExpanderDeg := explicitExpanderDeg_pos
  constructor
  · -- Vertex expansion `e = 2` on sets `S` of size `≤ k / 24`.
    intro S hSk
    by_cases hS0 : S = ∅
    · subst hS0; simp
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    -- Neighbourhood `T ⊆ Fin k` before projection.
    let T : Finset (Fin k) := S.biUnion fun p ↦ Finset.univ.image fun ℓ : ExplicitExpanderLabel ↦
      (R.rot (p, ℓ)).1
    have hT_proj : (explicitBipartiteExpander k hk).neighborhood S = T.image proj := by
      ext h
      simp only [BipartiteAdjGraph.mem_neighborhood, explicitBipartiteExpander, Finset.mem_image,
        T, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, i, rfl⟩
        exact ⟨(R.rot (p, eL.symm i)).1, ⟨p, hp, eL.symm i, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨p, hp, ℓ, rfl⟩, rfl⟩
        exact ⟨p, hp, eL ℓ, by simp [proj, eL, R]⟩
    -- All `D₀ * |S|` darts leaving `S` land in `T`.
    have hinter_eq : (R.interedges S T).card = explicitExpanderDeg * S.card := by
      have hEq : R.interedges S T = S ×ˢ Finset.univ := by
        ext ⟨p, ℓ⟩
        simp only [Cslib.RotationMap.mem_interedges, Finset.mem_product, Finset.mem_univ,
          and_true, and_iff_left_iff_imp]
        intro hp
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
      rw [hEq, Finset.card_product, Finset.card_univ, mul_comm]
      rfl
    -- Apply Expander Mixing Lemma to `(S, T)` to prove `3 * |S| ≤ |T|`.
    have hT_ge_3S : 3 * S.card ≤ T.card := by
      by_contra hlt
      push Not at hlt
      have hmix := R.abs_card_interedges_sub_le_mul_sqrt S T
      have hle := (abs_le.mp hmix).2
      rw [hinter_eq] at hle
      have hD_r : (0 : ℝ) < (explicitExpanderDeg : ℝ) := by exact_mod_cast hDpos
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hT_r : (T.card : ℝ) < 3 * (S.card : ℝ) := by exact_mod_cast hlt
      have hS_r : (S.card : ℝ) ≤ (k : ℝ) / 24 := by
        have : 24 * S.card ≤ k := (Nat.mul_le_mul_left 24 hSk).trans (Nat.mul_div_le k 24)
        have hr : (24 : ℝ) * (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
      have hterm1 : (explicitExpanderDeg : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (k : ℝ) ≤
          (1 / 8 : ℝ) * (explicitExpanderDeg : ℝ) * (S.card : ℝ) := by
        rw [div_le_iff₀ hk_r]
        have hTk : (T.card : ℝ) ≤ (k : ℝ) / 8 := by linarith
        nlinarith [mul_nonneg hD_r.le hS_pos.le]
      have hsqrt : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ 2 * (S.card : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hterm2 : R.spectralExpansion * (explicitExpanderDeg : ℝ) *
            Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
          (1 / 4 : ℝ) * (explicitExpanderDeg : ℝ) * (S.card : ℝ) := by
        calc R.spectralExpansion * (explicitExpanderDeg : ℝ) *
              Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
            ≤ (1 / 8 : ℝ) * (explicitExpanderDeg : ℝ) * (2 * (S.card : ℝ)) := by
              gcongr
          _ = (1 / 4 : ℝ) * (explicitExpanderDeg : ℝ) * (S.card : ℝ) := by ring
      have hcard_D : (Fintype.card ExplicitExpanderLabel : ℝ) = (explicitExpanderDeg : ℝ) := rfl
      have hcard_k : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
      rw [hcard_D, hcard_k] at hle
      have hcast : ((explicitExpanderDeg * S.card : ℕ) : ℝ) =
          (explicitExpanderDeg : ℝ) * (S.card : ℝ) := by push_cast; ring
      rw [hcast] at hle
      nlinarith
    -- Projecting `Fin k → Fin (k - 1)` loses at most 1 element (`k - 1` colliding with `0`).
    have himg_ge : T.card - 1 ≤ (T.image proj).card := by
      let lastV : Fin k := ⟨k - 1, by omega⟩
      have hinj : Set.InjOn proj ((T.erase lastV : Finset (Fin k)) : Set (Fin k)) := by
        intro v₁ h1 v₂ h2 hEq
        have h1ne : v₁ ≠ lastV := (Finset.mem_erase.mp h1).1
        have h2ne : v₂ ≠ lastV := (Finset.mem_erase.mp h2).1
        have h1lt : v₁.val < k - 1 := by
          have := v₁.isLt; have : v₁.val ≠ k - 1 := fun h ↦ h1ne (Fin.ext h); omega
        have h2lt : v₂.val < k - 1 := by
          have := v₂.isLt; have : v₂.val ≠ k - 1 := fun h ↦ h2ne (Fin.ext h); omega
        simp only [proj, h1lt, h2lt, ↓reduceDIte, Fin.mk.injEq] at hEq
        exact Fin.ext hEq
      have h1 : (T.erase lastV).card ≤ (T.image proj).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
      have h2 : T.card - 1 ≤ (T.erase lastV).card := by
        by_cases hm : lastV ∈ T
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      exact h2.trans h1
    rw [hT_proj]
    have hnat : 2 * S.card ≤ (T.image proj).card := by omega
    exact_mod_cast hnat
  · -- Right degree bound: every `h : Fin (k - 1)` has at most 2 preimages in `Fin k`, each with
    -- at most `D₀` incoming darts (since `R.rot` is an involution!).
    intro h
    let pre : Finset (Fin k) := Finset.univ.filter fun v ↦ proj v = h
    have hpre_card : pre.card ≤ 2 := by
      have hsub : pre ⊆ {⟨h.val, by have := h.isLt; omega⟩, ⟨k - 1, by omega⟩} := by
        intro v hv
        have hEq : proj v = h := (Finset.mem_filter.mp hv).2
        by_cases hlt : v.val < k - 1
        · simp only [proj, hlt, ↓reduceDIte] at hEq
          rw [Finset.mem_insert]
          have hvEq : v.val = h.val := congrArg Fin.val hEq
          left; exact Fin.ext hvEq
        · rw [Finset.mem_insert, Finset.mem_singleton]
          right; exact Fin.ext (by dsimp; have := v.isLt; omega)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
    have hsub_p : (Finset.univ.filter fun p : Fin k ↦
          ∃ i : Fin explicitExpanderDeg, (explicitBipartiteExpander k hk).nbr p i = h) ⊆
        pre.biUnion fun v ↦ Finset.univ.image fun ℓ : ExplicitExpanderLabel ↦ (R.rot (v, ℓ)).1 := by
      intro p hp
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp).2
      let ℓ := eL.symm i
      let v := (R.rot (p, ℓ)).1
      let ℓ' := (R.rot (p, ℓ)).2
      have hv_pre : v ∈ pre := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hinv : (R.rot (v, ℓ')).1 = p := by
        have := R.rot_involutive (p, ℓ)
        exact congrArg Prod.fst this
      exact Finset.mem_biUnion.mpr ⟨v, hv_pre, Finset.mem_image.mpr ⟨ℓ', Finset.mem_univ _, hinv⟩⟩
    calc (Finset.univ.filter fun p : Fin k ↦
            ∃ i : Fin explicitExpanderDeg, (explicitBipartiteExpander k hk).nbr p i = h).card
        ≤ (pre.biUnion fun v ↦ Finset.univ.image fun ℓ : ExplicitExpanderLabel ↦ (R.rot (v,
          ℓ)).1).card :=
          Finset.card_le_card hsub_p
      _ ≤ ∑ v ∈ pre, (Finset.univ.image fun ℓ : ExplicitExpanderLabel ↦ (R.rot (v, ℓ)).1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ pre, explicitExpanderDeg :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp [explicitExpanderDeg])
      _ = pre.card * explicitExpanderDeg := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * explicitExpanderDeg := Nat.mul_le_mul_right _ hpre_card

end Papers.lipics_ccc_2025_36
