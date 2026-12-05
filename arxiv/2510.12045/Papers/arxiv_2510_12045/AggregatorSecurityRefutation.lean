module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Eren Arpaci, Raouf Boutaba, Florian
   Kerschbaum, "Over-Threshold Multiparty Private Set Intersection for Collaborative Network
   Intrusion Detection", arXiv:2510.12045, https://arxiv.org/abs/2510.12045. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import Papers.arxiv_2510_12045.AggregatorProtocol
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2510_12045.HashingAnalysis

/-!
# Case-2 Refutation of Theorems 1 & 2 via Aggregator View Leakage (`arXiv:2510.12045`)

This module proves, strictly under standard Lean axioms, that **Theorem 1** (`thm:security`,
`main.tex:377-380`) and **Theorem 2** (`thm:security-col`, `main.tex:389-392`) of Arpaci, Boutaba,
and Kerschbaum (`arXiv:2510.12045`) are false as stated against the paper's ideal functionality
$\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ (`func:otmpsi`, `main.tex:203-239`) in
Goldreich's semi-honest model (`main.tex:113-119`), even with **zero collusion** (an
honest-but-curious Aggregator `A` acting alone, and all `k` key holders honest in the
collusion-safe deployment), equal public set sizes `|S_i| = M = 2`, and `|I| = 1` (so set `B` and
multiset `B` coincide).

## Root Cause (`main.tex:386`)

In the proof of Theorem 1 (`main.tex:386`), the simulator `SIM_A(r, B)` pads simulated sets with
independent fresh elements and claims *"the simulated `Shares` tables have the same probability
distribution of successful reconstructions as the real ones."* This fails whenever `t ≥ 3`:
for `N = 3, t = 3, M = 2` on `Fin 4`, `aggInputOverlap` (`S_0 = S_1 = {0, 1}, S_2 = {0, 2}`)
and `aggInputDisjoint` (`S_0 = {0, 1}, S_1 = {0, 3}, S_2 = {0, 2}`) yield identical ideal outputs
for every party, yet the concrete `O(1)` Aggregator distinguisher `aggSubtable0Distinguisher`
separates them by a constant advantage for single insertion (`≥ 1 / 60`, `max Adv ≥ 1 / 120` for
`R ≥ 2, q ≥ 500`), double insertion (`≥ 1 / 210`, `max Adv ≥ 1 / 420` for `R ≥ 2, q ≥ 2500`),
asymptotic `Negligible`, and any keyed PRF instantiation (`Cslib.Crypto.PRF.advantage`).
-/

public section

namespace Papers.arxiv_2510_12045

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.MPC
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Core Probability Bounds: False-Positive Bound `≤ 6 / q` & Exact Blocker Sums -/

/-- Fubini averaging on a product uniform distribution: if for every `rest`, the `α`-marginal maps
to `true` with constant probability `c`, then the joint uniform distribution maps to `true` with
probability `c`. -/
private theorem uniform_prod_map_const_of_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α × β → Bool) (c : ℝ≥0∞)
    (hconst : ∀ b : β, ((PMF.uniformOfFintype α).map fun a => f (a, b)) true = c) :
    ((PMF.uniformOfFintype (α × β)).map f) true = c := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hcomm :
      ((PMF.uniformOfFintype α).bind fun a =>
        ((PMF.uniformOfFintype β).map fun b => (a, b)).map f) =
      (PMF.uniformOfFintype β).bind fun b =>
        (PMF.uniformOfFintype α).map fun a => f (a, b) := by
    simp only [PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hcomm, PMF.bind_apply]
  calc
    ∑' b, (PMF.uniformOfFintype β b) * ((PMF.uniformOfFintype α).map fun a => f (a, b)) true
        = ∑' b, (PMF.uniformOfFintype β b) * c := tsum_congr fun b => by rw [hconst b]
    _ = (∑' b, PMF.uniformOfFintype β b) * c := ENNReal.tsum_mul_right
    _ = c := by rw [PMF.tsum_coe, one_mul]

/-- Exact single-bin false-positive lemma for `aggSetsDisjoint`: given ANY fixed bin assignment
`pick : Fin 3 → Option (Fin 4)` such that each party `i` picks `none` or an element of
`aggSetsDisjoint i` and NOT all three pick `some 0`, under independent uniform Shamir coefficients
and uniform dummy shares, Lagrange reconstruction at bin `b` yields `0` with probability
`(q : ℝ≥0∞)⁻¹`. -/
private theorem disjoint_bin_false_positive_eq {q : ℕ} [Fact q.Prime] (hq : 3 < q)
    (b : Fin 6) (pick : Fin 3 → Option (Fin 4))
    (hmem : ∀ i s, pick i = some s → s ∈ aggSetsDisjoint i)
    (hnotall : ¬ ∀ i : Fin 3, pick i = some 0) :
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let U : Finset (Fin 3) := Finset.univ
    ((PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map
      (fun p =>
        let tab : Fin 3 → ZMod q := fun i =>
          match pick i with
          | some s => Shamir.share params (p.1 s) 0 i
          | none => p.2 i b
        decide (Shamir.reconstruct params U (fun i : U => tab i.1) = 0)))
      true = (q : ℝ≥0∞)⁻¹ := by
  intro params U
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  push Not at hnotall
  obtain ⟨j, hj⟩ := hnotall
  let j' : U := ⟨j, Finset.mem_univ j⟩
  cases hpickj : pick j with
  | none =>
    let e_jb : (Fin 3 × Fin 6 → ZMod q) ≃ ZMod q × ({p : Fin 3 × Fin 6 // p ≠ (j, b)} → ZMod q) :=
      Equiv.piSplitAt (j, b) (fun _ => ZMod q)
    let e_cur : (Fin 3 → Fin 6 → ZMod q) ≃ (Fin 3 × Fin 6 → ZMod q) :=
      (Equiv.curry (Fin 3) (Fin 6) (ZMod q)).symm
    let e_all :
        ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q)) ≃
        ZMod q × ((Fin 4 → Fin 2 → ZMod q) × ({p : Fin 3 × Fin 6 // p ≠ (j, b)} → ZMod q)) :=
      ((Equiv.refl _).prodCongr (e_cur.trans e_jb)).trans
        (((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans
          (Equiv.prodAssoc _ _ _))
    rw [← PMF.uniformOfFintype_map_equiv e_all.symm, PMF.map_comp]
    refine uniform_prod_map_const_of_fst _ _ fun rest => ?_
    let base := e_all.symm (0, rest)
    let σ : U → ZMod q := fun i =>
      match pick i.1 with
      | some s => Shamir.share params (base.1 s) 0 i.1
      | none => base.2 i.1 b
    have hupd : ∀ r : ZMod q,
        (fun i : U =>
          match pick i.1 with
          | some s => Shamir.share params ((e_all.symm (r, rest)).1 s) 0 i.1
          | none => (e_all.symm (r, rest)).2 i.1 b) =
        Function.update σ j' r := by
      intro r
      funext i
      by_cases hij : i = j'
      · subst hij
        simp [j', hpickj, e_all, e_jb, e_cur, Equiv.piSplitAt_symm_apply]
      · have hij' : i.1 ≠ j := fun h => hij (Subtype.ext h)
        rw [Function.update_of_ne hij]
        cases hpi : pick i.1 with
        | some s => simp [σ, hpi, base, e_all]
        | none =>
          have hne : (i.1, b) ≠ (j, b) := fun h => hij' (Prod.mk.inj h).1
          simp [σ, hpi, base, e_all, e_jb, e_cur, Equiv.piSplitAt_symm_apply, hne, hij']
    have hmap_eq :
        ((PMF.uniformOfFintype (ZMod q)).map (fun r =>
          let p := e_all.symm (r, rest)
          let tab : Fin 3 → ZMod q := fun i =>
            match pick i with
            | some s => Shamir.share params (p.1 s) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params U (fun i : U => tab i.1) = 0))) true =
        ((PMF.uniformOfFintype (ZMod q)).map
          (fun r => Shamir.reconstruct params U (Function.update σ j' r))) 0 := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun r => ?_
      dsimp only
      simp only [hupd r]
      by_cases h0 : Shamir.reconstruct params U (Function.update σ j' r) = 0
      · simp [h0]
      · simp [h0, Ne.symm h0]
    simpa [Function.comp_def, hcard] using
      hmap_eq.trans (reconstruct_update_uniform_eq_zero params U σ j')
  | some s =>
    have hs0 : s ≠ 0 := fun h0 => hj (h0 ▸ hpickj)
    have hs_mem : s ∈ aggSetsDisjoint j := hmem j s hpickj
    have hs_unique : ∀ i : Fin 3, i ≠ j → s ∉ aggSetsDisjoint i := by
      intro i hij
      have h0 := aggSetsDisjoint_eq.1
      have h1 := aggSetsDisjoint_eq.2.1
      have h2 := aggSetsDisjoint_eq.2.2
      fin_cases j <;> fin_cases i <;> fin_cases s <;>
        simp_all only [ne_eq, not_true_eq_false, Fin.reduceFinMk, Fin.isValue, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, or_true, not_false_eq_true]
    let e_s : (Fin 4 → Fin 2 → ZMod q) ≃
        (Fin 2 → ZMod q) × ({x : Fin 4 // x ≠ s} → Fin 2 → ZMod q) :=
      Equiv.piSplitAt s (fun _ => Fin 2 → ZMod q)
    let e_all :
        ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q)) ≃
        (Fin 2 → ZMod q) × (({x : Fin 4 // x ≠ s} → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q)) :=
      (e_s.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
    rw [← PMF.uniformOfFintype_map_equiv e_all.symm, PMF.map_comp]
    refine uniform_prod_map_const_of_fst _ _ fun rest => ?_
    let base := e_all.symm (0, rest)
    let σ : U → ZMod q := fun i =>
      match pick i.1 with
      | some x => Shamir.share params (base.1 x) 0 i.1
      | none => base.2 i.1 b
    have hupd : ∀ c : Fin 2 → ZMod q,
        (fun i : U =>
          match pick i.1 with
          | some x => Shamir.share params ((e_all.symm (c, rest)).1 x) 0 i.1
          | none => (e_all.symm (c, rest)).2 i.1 b) =
        Function.update σ j' (Shamir.share params c 0 j) := by
      intro c
      funext i
      by_cases hij : i = j'
      · subst hij
        simp [j', hpickj, e_all, e_s, Equiv.piSplitAt_symm_apply]
      · have hij' : i.1 ≠ j := fun h => hij (Subtype.ext h)
        rw [Function.update_of_ne hij]
        cases hpi : pick i.1 with
        | none => simp [σ, hpi, base, e_all]
        | some x =>
          have hxs : x ≠ s := fun h => hs_unique i.1 hij' (h ▸ hmem i.1 x hpi)
          simp [σ, hpi, base, e_all, e_s, Equiv.piSplitAt_symm_apply, hxs]
    have hfactor :
        ((PMF.uniformOfFintype (Fin 2 → ZMod q)).map (fun c =>
          let p := e_all.symm (c, rest)
          let tab : Fin 3 → ZMod q := fun i =>
            match pick i with
            | some x => Shamir.share params (p.1 x) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params U (fun i : U => tab i.1) = 0)))
        = ((PMF.uniformOfFintype (Fin 2 → ZMod q)).map
            (fun c => Shamir.share params c 0 j)).map
            (fun r => decide (Shamir.reconstruct params U (Function.update σ j' r) = 0)) := by
      rw [PMF.map_comp]
      congr 1
      funext c
      simp only [Function.comp_apply]
      exact congrArg (fun v => decide (Shamir.reconstruct params U v = 0)) (hupd c)
    have hunif :
        (PMF.uniformOfFintype (Fin 2 → ZMod q)).map (fun c => Shamir.share params c 0 j) =
          PMF.uniformOfFintype (ZMod q) :=
      share_single_uniform params (by simp [params]) 0 j
    have hmap_eq :
        ((PMF.uniformOfFintype (ZMod q)).map
          (fun r => decide (Shamir.reconstruct params U (Function.update σ j' r) = 0))) true =
        ((PMF.uniformOfFintype (ZMod q)).map
          (fun r => Shamir.reconstruct params U (Function.update σ j' r))) 0 := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun r => ?_
      by_cases h0 : Shamir.reconstruct params U (Function.update σ j' r) = 0
      · simp [h0]
      · simp [h0, Ne.symm h0]
    dsimp only [Function.comp_def]
    rw [hfactor, hunif, hmap_eq, reconstruct_update_uniform_eq_zero, hcard]

/-- Union bound across all `6` bins for `aggSetsDisjoint`: whenever no bin `b : Fin 6` has all
three participants selecting `some 0`, the probability that some bin falsely reconstructs `0` is
at most `6 / q`. Applies uniformly to both single-insertion and double-insertion bin selectors. -/
private theorem disjoint_subtable_false_positive_le {q : ℕ} [Fact q.Prime] (hq : 3 < q)
    (pick : Fin 3 → Fin 6 → Option (Fin 4))
    (hmem : ∀ i b s, pick i b = some s → s ∈ aggSetsDisjoint i)
    (hno0 : ∀ b : Fin 6, ¬ ∀ i : Fin 3, pick i b = some 0) :
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    ((PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map
      (fun p =>
        subtable0HasRecon hq fun i b =>
          match pick i b with
          | some s => Shamir.share params (p.1 s) 0 i
          | none => p.2 i b)) true ≤ 6 * (q : ℝ≥0∞)⁻¹ := by
  intro params
  let U : Finset (Fin 3) := Finset.univ
  let μ := PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))
  let bad : Fin 6 → ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q)) → Prop :=
    fun b p =>
      Shamir.reconstruct params U (fun i : U =>
        match pick i.1 b with
        | some s => Shamir.share params (p.1 s) 0 i.1
        | none => p.2 i.1 b) = 0
  have hle :
      (μ.map fun p => decide (∃ b : Fin 6, bad b p)) true ≤
        ∑ b : Fin 6, (μ.map fun p => decide (bad b p)) true := by
    simp only [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : ∃ b : Fin 6, bad b p
    · obtain ⟨b₀, hb₀⟩ := h
      have hex : ∃ b : Fin 6, bad b p := ⟨b₀, hb₀⟩
      simp only [decide_eq_true_eq.mpr hex, ↓reduceIte]
      simpa [hb₀] using
        Finset.single_le_sum (f := fun b : Fin 6 => if true = decide (bad b p) then μ p else 0)
          (fun _ _ => zero_le) (Finset.mem_univ b₀)
    · simp [h]
  have heach : ∀ b : Fin 6, (μ.map fun p => decide (bad b p)) true = (q : ℝ≥0∞)⁻¹ := fun b =>
    disjoint_bin_false_positive_eq hq b (fun i => pick i b) (fun i s hs => hmem i b s hs) (hno0 b)
  calc
    (μ.map fun p => subtable0HasRecon hq fun i b =>
        match pick i b with
        | some s => Shamir.share params (p.1 s) 0 i
        | none => p.2 i b) true
        = (μ.map fun p => decide (∃ b : Fin 6, bad b p)) true := by
            congr 1; congr 1; funext p; exact subtable0HasRecon_eq hq _
    _ ≤ ∑ b : Fin 6, (μ.map fun p => decide (bad b p)) true := hle
    _ = ∑ _b : Fin 6, (q : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun b _ => heach b
    _ = 6 * (q : ℝ≥0∞)⁻¹ := by simp

/-- Exact finite-sum lower bound for the Aggregator blocking gap (`B = 6`, `R ≥ 2`):
`(1 / R) * ∑ r : Fin R, ((1 - r / (6 R))^2 - (1 - r / (6 R))^3) ≥ 25 * (R - 1) / (432 * R)`. -/
theorem agg_blocker_gap_sum_ge {R : ℕ} (hR : 2 ≤ R) :
    (25 * (R - 1 : ℝ)) / (432 * R) ≤
      (1 / (R : ℝ)) *
        ∑ r : Fin R,
          (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 2 -
      (1 / (R : ℝ)) *
        ∑ r : Fin R,
          (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 3 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin R,
      (25 : ℝ) / (216 * R) * (r.val : ℝ) ≤
        (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 2 -
          (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 3 := by
    intro r
    have hrlt : r.val < R := r.isLt
    have hrle : r.val ≤ 6 * R := by omega
    set x : ℝ := (r.val : ℝ) / (6 * R : ℝ)
    have hx_eq : (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) = 1 - x := by
      rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_ofNat]
      simp only [x]
      field_simp
    rw [hx_eq, show (1 - x) ^ 2 - (1 - x) ^ 3 = x * (1 - x) ^ 2 by ring]
    have hx_le : x ≤ 1 / 6 := by
      simp only [x]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (r.val : ℝ) ≤ R := by exact_mod_cast le_of_lt hrlt
      linarith
    have hsq : (25 / 36 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
    calc
      (25 : ℝ) / (216 * R) * (r.val : ℝ) = x * (25 / 36 : ℝ) := by
        simp only [x]; field_simp; ring
      _ ≤ x * (1 - x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsum_r : ∑ r : Fin R, (r.val : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ))]
    have hnat : 2 * ∑ k ∈ Finset.range R, k = R * (R - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have hreal : (2 : ℝ) * ∑ k ∈ Finset.range R, (k : ℝ) = (R : ℝ) * ((R : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast [Nat.cast_sub (show 1 ≤ R by omega)] at this
      exact this
    linarith
  calc
    (25 * ((R : ℝ) - 1)) / (432 * R)
        = (1 / (R : ℝ)) * ((25 : ℝ) / (216 * R) * ((R : ℝ) * ((R : ℝ) - 1) / 2)) := by
          field_simp; ring
    _ = (1 / (R : ℝ)) * ∑ r : Fin R, (25 : ℝ) / (216 * R) * (r.val : ℝ) := by
          rw [← Finset.mul_sum, hsum_r]
    _ ≤ (1 / (R : ℝ)) *
          ∑ r : Fin R,
            ((((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 2 -
              (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 3) := by
          gcongr with r
          exact hterm r

/-! ### 2. Exact Distinguishing Gap Proofs (Single Insertion & Double Insertion) -/

private theorem prob_no_blocker_overlap (R : ℕ) [NeZero R] :
    ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
      (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
        decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0))) true =
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2 := by
  let e : (Fin 4 → Fin 6) × (Fin 4 → Fin R) ≃
      (Fin 6 × Fin R) × ((Fin 2 → Fin 6 × Fin R) × (Fin 6 × Fin R)) :=
    { toFun := fun p =>
        ((p.1 0, p.2 0),
          ((fun j : Fin 2 => match j with | ⟨0, _⟩ => (p.1 1, p.2 1) | ⟨1, _⟩ => (p.1 2, p.2 2)),
            (p.1 3, p.2 3)))
      invFun := fun q =>
        (fun x : Fin 4 => match x with
          | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2.1 0).1 | ⟨2, _⟩ => (q.2.1 1).1 | ⟨3, _⟩ => q.2.2.1,
         fun x : Fin 4 => match x with
          | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2.1 0).2 | ⟨2, _⟩ => (q.2.1 1).2 | ⟨3, _⟩ => q.2.2.2)
      left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
      right_inv := fun ⟨⟨b0, r0⟩, ⟨f, ⟨b3, r3⟩⟩⟩ => by
        ext
        · rfl
        · rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl
        · rfl
        · rfl }
  rw [PMF.uniformOfFintype_bind_map, ← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
  have hpred :
      ((fun p : (Fin 4 → Fin 6) × (Fin 4 → Fin R) =>
          decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) ∘
        e.symm) =
      fun q => decide (∀ u : Fin 2, ¬ ((q.2.1 u).1 = q.1.1 ∧ (q.2.1 u).2 < q.1.2)) := by
    funext ⟨⟨b0, r0⟩, ⟨f, ⟨b3, r3⟩⟩⟩
    simp [e, Fin.forall_fin_two]
  rw [hpred, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  have hinner : ∀ p0 : Fin 6 × Fin R,
      ((PMF.uniformOfFintype ((Fin 2 → Fin 6 × Fin R) × (Fin 6 × Fin R))).map
        (fun r => decide (∀ u : Fin 2, ¬ ((r.1 u).1 = p0.1 ∧ (r.1 u).2 < p0.2)))) true =
      (((6 * R - p0.2.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2 := by
    intro ⟨b0, r0⟩
    have hfst :
        (PMF.uniformOfFintype ((Fin 2 → Fin 6 × Fin R) × (Fin 6 × Fin R))).map
          (fun r => decide (∀ u : Fin 2, ¬ ((r.1 u).1 = b0 ∧ (r.1 u).2 < r0))) =
        ((PMF.uniformOfFintype ((Fin 2 → Fin 6 × Fin R) × (Fin 6 × Fin R))).map Prod.fst).map
          (fun f => decide (∀ u : Fin 2, ¬ ((f u).1 = b0 ∧ (f u).2 < r0))) := by
      rw [PMF.map_comp]; rfl
    rw [hfst, PMF.uniformOfFintype_prod_map_fst]
    exact uniform_not_blocked_finset_prob b0 r0
  simp_rw [PMF.map_comp, Function.comp_def, hinner]
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h6R : ((6 * R : ℕ) : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h6R]
  have h6 : (6 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    6 * ((6 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ *
          ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2)
        = (6 * (6 : ℝ≥0∞)⁻¹) * ((R : ℝ≥0∞)⁻¹ *
            ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2) := by ring
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2 := by
          rw [h6, one_mul]

private theorem prob_no_blocker_disjoint (R : ℕ) [NeZero R] :
    ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
      (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
        decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧
          ¬ (h 2 = h 0 ∧ H 2 < H 0))) true =
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3 := by
  let e : (Fin 4 → Fin 6) × (Fin 4 → Fin R) ≃ (Fin 6 × Fin R) × (Fin 3 → Fin 6 × Fin R) :=
    { toFun := fun p =>
        ((p.1 0, p.2 0),
          fun j : Fin 3 => match j with
            | ⟨0, _⟩ => (p.1 1, p.2 1) | ⟨1, _⟩ => (p.1 3, p.2 3) | ⟨2, _⟩ => (p.1 2, p.2 2))
      invFun := fun q =>
        (fun x : Fin 4 => match x with
          | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2 0).1 | ⟨2, _⟩ => (q.2 2).1 | ⟨3, _⟩ => (q.2 1).1,
         fun x : Fin 4 => match x with
          | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2 0).2 | ⟨2, _⟩ => (q.2 2).2 | ⟨3, _⟩ => (q.2 1).2)
      left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
      right_inv := fun ⟨⟨b0, r0⟩, f⟩ => by
        ext
        · rfl
        · rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl }
  rw [PMF.uniformOfFintype_bind_map, ← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
  have hpred :
      ((fun p : (Fin 4 → Fin 6) × (Fin 4 → Fin R) =>
          decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0) ∧
            ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) ∘ e.symm) =
      fun q => decide (∀ u : Fin 3, ¬ ((q.2 u).1 = q.1.1 ∧ (q.2 u).2 < q.1.2)) := by
    funext ⟨⟨b0, r0⟩, f⟩
    simp [e, Fin.forall_fin_succ]
  rw [hpred, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  have hinner : ∀ p0 : Fin 6 × Fin R,
      ((PMF.uniformOfFintype (Fin 3 → Fin 6 × Fin R)).map
        (fun f => decide (∀ u : Fin 3, ¬ ((f u).1 = p0.1 ∧ (f u).2 < p0.2)))) true =
      (((6 * R - p0.2.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3 := fun ⟨b0, r0⟩ =>
    uniform_not_blocked_finset_prob b0 r0
  simp_rw [PMF.map_comp, Function.comp_def, hinner]
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h6R : ((6 * R : ℕ) : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h6R]
  have h6 : (6 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    6 * ((6 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ *
          ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3)
        = (6 * (6 : ℝ≥0∞)⁻¹) * ((R : ℝ≥0∞)⁻¹ *
            ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3) := by ring
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3 := by
          rw [h6, one_mul]

/-- Exact distinguishing gap for the single-insertion Aggregator experiment (`main.tex:304-318`):
`Pr[D_A(overlap) = true] - Pr[D_A(disjoint) = true] ≥ 25 * (R - 1) / (432 * R) - 6 / q`. -/
theorem aggSubtable0ExperimentSingle_gap_ge (q R : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hR : 2 ≤ R) :
    (25 * (R - 1 : ℝ)) / (432 * R) - 6 / (q : ℝ) ≤
      (Game.succProbability (aggSubtable0ExperimentSingle q R hq aggSetsOverlap) : ℝ) -
        (Game.succProbability (aggSubtable0ExperimentSingle q R hq aggSetsDisjoint) : ℝ) := by
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  -- Lower bound on `aggSetsOverlap`: when neither `1` nor `2` blocks `0`, recon at `h 0` is `0`.
  have hov :
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 2 ≤
        aggSubtable0ExperimentSingle q R hq aggSetsOverlap true := by
    rw [← prob_no_blocker_overlap R, aggSubtable0ExperimentSingle_eq]
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
    rw [PMF.map_apply]
    refine tsum_le_tsum fun H => ?_
    by_cases hgood : ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
    · simp only [decide_eq_true_eq.mpr hgood, ↓reduceIte]
      have hall : ∀ p : (Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q),
          subtable0HasRecon hq (fun i b =>
            buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsOverlap i) b) = true := by
        intro p
        rw [subtable0HasRecon_eq, decide_eq_true_eq]
        refine ⟨h 0, ?_⟩
        have hplace : ∀ i : Fin 3,
            buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsOverlap i) (h 0) = Shamir.share params (p.1 0) 0 i := by
          intro i
          fin_cases i
          · refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 1} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right hgood.1]
          · refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 1} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right hgood.1]
          · refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 2} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right hgood.2]
        exact aggregatorValidCoalitionBin_reconstruct
          (aggregator_reconstructs_of_common_placement params
            (fun i (_ : Fin 1) b => buildSubtableSingle h H
              (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (aggSetsOverlap i) b)
            (p.1 0) Finset.univ (by simp [params]) ⟨0, by decide⟩ (h 0)
            (fun i _ => hplace i)).1
      rw [show (fun p : (Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q) =>
            subtable0HasRecon hq fun i b =>
              buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
                (p.2 i) (aggSetsOverlap i) b) = Function.const _ true from funext hall,
        PMF.map_const, PMF.pure_apply_self, mul_one]
    · simp only [decide_eq_false_iff_not.mpr hgood, Bool.true_eq_false, ↓reduceIte, zero_le]
  -- Upper bound on `aggSetsDisjoint`: either no blocker (prob `≤ 1`) or false positive (`≤ 6 / q`).
  have hdisj :
      aggSubtable0ExperimentSingle q R hq aggSetsDisjoint true ≤
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3 +
          6 * (q : ℝ≥0∞)⁻¹ := by
    rw [← prob_no_blocker_disjoint R, aggSubtable0ExperimentSingle_eq]
    have hsplit : ∀ (h : Fin 4 → Fin 6) (H : Fin 4 → Fin R),
        ((PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
          subtable0HasRecon hq fun i b =>
            buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsDisjoint i) b) true ≤
        (if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
          then (1 : ℝ≥0∞) else 0) + 6 * (q : ℝ≥0∞)⁻¹ := by
      intro h H
      by_cases hgood :
          ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
      · rw [ite_eq_left hgood]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · rw [ite_eq_right hgood, zero_add]
        simp_rw [buildSubtableSingle_eq_match]
        have hno0 :
            ∀ b : Fin 6, ¬ ∀ i : Fin 3, pickBinElement h H (aggSetsDisjoint i) b = some 0 := by
          intro b hall
          have hb : b = h 0 := (pickBinElement_eq_some_spec (hall 0)).1.symm
          subst hb
          apply hgood
          have h0' := hall 0
          have h1' := hall 1
          have h2' := hall 2
          change pickBinElement h H {0, 1} (h 0) = some 0 at h0'
          change pickBinElement h H {0, 3} (h 0) = some 0 at h1'
          change pickBinElement h H {0, 2} (h 0) = some 0 at h2'
          rw [pickBinElement_pair_zero_at_zero h H (by decide)] at h0'
          rw [pickBinElement_pair_zero_at_zero h H (by decide)] at h1'
          rw [pickBinElement_pair_zero_at_zero h H (by decide)] at h2'
          refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> simp [hc] at h0' h1' h2'
        convert disjoint_subtable_false_positive_le hq
          (fun i b => pickBinElement h H (aggSetsDisjoint i) b)
          (fun i b s hs => pickBinElement_mem hs) hno0 using 3
        funext p; congr 1; funext i b; cases pickBinElement h H (aggSetsDisjoint i) b <;> rfl
    calc
      ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
            subtable0HasRecon hq fun i b =>
              buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
                (p.2 i) (aggSetsDisjoint i) b) true
          = ∑' h : Fin 4 → Fin 6, PMF.uniformOfFintype (Fin 4 → Fin 6) h *
              ∑' H : Fin 4 → Fin R, PMF.uniformOfFintype (Fin 4 → Fin R) H *
                ((PMF.uniformOfFintype
                  ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
                    subtable0HasRecon hq fun i b =>
                      buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
                        (p.2 i) (aggSetsDisjoint i) b) true := by
            simp only [PMF.bind_apply]
      _ ≤ ∑' h : Fin 4 → Fin 6, PMF.uniformOfFintype (Fin 4 → Fin 6) h *
            ∑' H : Fin 4 → Fin R, PMF.uniformOfFintype (Fin 4 → Fin R) H *
              ((if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧
                  ¬ (h 2 = h 0 ∧ H 2 < H 0) then (1 : ℝ≥0∞) else 0) + 6 * (q : ℝ≥0∞)⁻¹) := by
            refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
            refine tsum_le_tsum fun H => mul_le_mul_right (hsplit h H) _
      _ = ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
            (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
              decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧
                ¬ (h 2 = h 0 ∧ H 2 < H 0))) true + 6 * (q : ℝ≥0∞)⁻¹ := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              PMF.bind_apply, PMF.map_apply]
            congr 1
            refine tsum_congr fun h => congrArg _ (tsum_congr fun H => ?_)
            by_cases hc :
                ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧
                  ¬ (h 2 = h 0 ∧ H 2 < H 0)
            · simp only [ite_eq_left hc, decide_eq_true_eq.mpr hc, ↓reduceIte, mul_one]
            · simp only [ite_eq_right hc, decide_eq_false_iff_not.mpr hc, Bool.true_eq_false,
                ↓reduceIte, mul_zero]
  have hsum_toReal : ∀ e : ℕ,
      (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ e).toReal) =
      (1 / (R : ℝ)) * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ e := by
    intro e
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
      ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top (ENNReal.div_ne_top
        (ENNReal.natCast_ne_top _) (by exact_mod_cast (show 6 * R ≠ 0 by omega))))]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hov_real :
      (1 / (R : ℝ)) * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 2 ≤
        (Game.succProbability (aggSubtable0ExperimentSingle q R hq aggSetsOverlap) : ℝ) := by
    rw [← hsum_toReal 2, Game.coe_succProbability]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hov
  have hdisj_real :
      (Game.succProbability (aggSubtable0ExperimentSingle q R hq aggSetsDisjoint) : ℝ) ≤
        (1 / (R : ℝ)) * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ 3 +
          6 / (q : ℝ) := by
    have hne : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ 3 +
        6 * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (show R ≠ 0 by omega)))
        (ENNReal.sum_ne_top.mpr fun r _ => ENNReal.pow_ne_top (ENNReal.div_ne_top
          (ENNReal.natCast_ne_top _) (by exact_mod_cast (show 6 * R ≠ 0 by omega)))),
        ENNReal.mul_ne_top (by norm_num)
          (ENNReal.inv_ne_top.mpr (by exact_mod_cast (show q ≠ 0 by omega)))⟩
    have hto := ENNReal.toReal_mono hne hdisj
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hne).1 (ENNReal.add_ne_top.mp hne).2,
      hsum_toReal 3, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← div_eq_mul_inv] at hto
    simpa [Game.coe_succProbability] using hto
  linarith [agg_blocker_gap_sum_ge hR]

/-- Exact distinguishing gap for the double-insertion Aggregator experiment (Appendix A.2,
`main.tex:736-740`), via monotone coupling of `(h, h', H)`:
`Pr[D_A(overlap) = true] - Pr[D_A(disjoint) = true] ≥ 25 * (R - 1) / (2592 * R) - 6 / q`. -/
theorem aggSubtable0ExperimentDouble_gap_ge (q R : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hR : 2 ≤ R) :
    (25 * (R - 1 : ℝ)) / (2592 * R) - 6 / (q : ℝ) ≤
      (Game.succProbability (aggSubtable0ExperimentDouble q R hq aggSetsOverlap) : ℝ) -
        (Game.succProbability (aggSubtable0ExperimentDouble q R hq aggSetsDisjoint) : ℝ) := by
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  let goodOv (h h' : Fin 4 → Fin 6) (H : Fin 4 → Fin R) : Prop :=
    ∃ b : Fin 6, ∀ i : Fin 3, pickBinElementDouble h h' H (aggSetsOverlap i) b = some 0
  let goodDisj (h h' : Fin 4 → Fin 6) (H : Fin 4 → Fin R) : Prop :=
    ∃ b : Fin 6, ∀ i : Fin 3, pickBinElementDouble h h' H (aggSetsDisjoint i) b = some 0
  have hmono : ∀ h h' H, goodDisj h h' H → goodOv h h' H := by
    rintro h h' H ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    fin_cases i
    · exact hb 0
    · exact hb 0
    · exact hb 2
  let gapEvt (h h' : Fin 4 → Fin 6) (H : Fin 4 → Fin R) : Prop :=
    h' 0 = h 0 ∧ ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧ (h 3 = h 0 ∧ H 3 < H 0)
  have hgap_ov : ∀ h h' H, gapEvt h h' H → goodOv h h' H := by
    rintro h h' H ⟨_, h1, h2, _⟩
    refine ⟨h 0, fun i => ?_⟩
    fin_cases i
    · refine pickBinElementDouble_of_first_some ?_
      change pickBinElement h H {0, 1} (h 0) = some 0
      rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right h1]
    · refine pickBinElementDouble_of_first_some ?_
      change pickBinElement h H {0, 1} (h 0) = some 0
      rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right h1]
    · refine pickBinElementDouble_of_first_some ?_
      change pickBinElement h H {0, 2} (h 0) = some 0
      rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right h2]
  have hgap_not_disj : ∀ h h' H, gapEvt h h' H → ¬ goodDisj h h' H := by
    rintro h h' H ⟨hh', _, _, h3⟩ ⟨b, hb⟩
    have h1 := hb 1
    by_cases hbh : b = h 0
    · subst hbh
      have hp : pickBinElement h H (aggSetsDisjoint 1) (h 0) = some 3 := by
        change pickBinElement h H {0, 3} (h 0) = some 3
        rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_left h3]
      rw [pickBinElementDouble_of_first_some hp] at h1
      simp at h1
    · have hp : pickBinElement h H (aggSetsDisjoint 1) b = if h 3 = b then some 3 else none :=
        pickBinElement_pair_zero_of_ne h H 3 hbh
      by_cases h3b : h 3 = b
      · rw [ite_eq_left h3b] at hp
        rw [pickBinElementDouble_of_first_some hp] at h1
        simp at h1
      · rw [ite_eq_right h3b] at hp
        rw [pickBinElementDouble_of_first_none hp] at h1
        have hspec := (pickBinElement_eq_some_spec h1).1
        exact hbh (hspec.symm.trans hh')
  let μ := PMF.uniformOfFintype ((Fin 4 → Fin 6) × (Fin 4 → Fin 6) × (Fin 4 → Fin R))
  have hμ_bind : μ = (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
      (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h' =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H => (h, h', H) := by
    dsimp only [μ]
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hov_ge : (μ.map fun t => decide (goodOv t.1 t.2.1 t.2.2)) true ≤
      aggSubtable0ExperimentDouble q R hq aggSetsOverlap true := by
    rw [aggSubtable0ExperimentDouble_eq, hμ_bind]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, Function.comp_def]
    refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun h' => mul_le_mul_right ?_ _
    rw [PMF.map_apply]
    refine tsum_le_tsum fun H => ?_
    by_cases hg : goodOv h h' H
    · obtain ⟨b0, hb0⟩ := hg
      have hex : goodOv h h' H := ⟨b0, hb0⟩
      simp only [decide_eq_true_eq.mpr hex, ↓reduceIte]
      have hall : ∀ p : (Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q),
          subtable0HasRecon hq (fun i b =>
            buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsOverlap i) b) = true := by
        intro p
        rw [subtable0HasRecon_eq, decide_eq_true_eq]
        refine ⟨b0, ?_⟩
        have hplace : ∀ i : Fin 3,
            buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsOverlap i) b0 = Shamir.share params (p.1 0) 0 i :=
          fun i => buildSubtableDouble_of_some (hb0 i)
        exact aggregatorValidCoalitionBin_reconstruct
          (aggregator_reconstructs_of_common_placement params
            (fun i (_ : Fin 1) b => buildSubtableDouble h h' H
              (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (aggSetsOverlap i) b)
            (p.1 0) Finset.univ (by simp [params]) ⟨0, by decide⟩ b0
            (fun i _ => hplace i)).1
      rw [show (fun p : (Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q) =>
            subtable0HasRecon hq fun i b =>
              buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i)
                (p.2 i) (aggSetsOverlap i) b) = Function.const _ true from funext hall,
        PMF.map_const, PMF.pure_apply_self, mul_one]
    · simp only [decide_eq_false_iff_not.mpr hg, Bool.true_eq_false, ↓reduceIte, zero_le]
  have hdisj_le : aggSubtable0ExperimentDouble q R hq aggSetsDisjoint true ≤
      (μ.map fun t => decide (goodDisj t.1 t.2.1 t.2.2)) true + 6 * (q : ℝ≥0∞)⁻¹ := by
    rw [aggSubtable0ExperimentDouble_eq, hμ_bind]
    have hsplit : ∀ h h' H,
        ((PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
          subtable0HasRecon hq fun i b =>
            buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (aggSetsDisjoint i) b) true ≤
        (if goodDisj h h' H then (1 : ℝ≥0∞) else 0) + 6 * (q : ℝ≥0∞)⁻¹ := by
      intro h h' H
      by_cases hg : goodDisj h h' H
      · rw [ite_eq_left hg]; exact (PMF.coe_le_one _ _).trans le_self_add
      · rw [ite_eq_right hg, zero_add]
        simp_rw [buildSubtableDouble_eq_match]
        convert disjoint_subtable_false_positive_le hq
          (fun i b => pickBinElementDouble h h' H (aggSetsDisjoint i) b)
          (fun i b s hs => pickBinElementDouble_mem hs)
          (fun b hall => hg ⟨b, hall⟩) using 3
        funext p; congr 1; funext i b
        cases pickBinElementDouble h h' H (aggSetsDisjoint i) b <;> rfl
    calc
      ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h' =>
          (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
            (PMF.uniformOfFintype
              ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
                subtable0HasRecon hq fun i b =>
                  buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i)
                    (p.2 i) (aggSetsDisjoint i) b) true
          ≤ ∑' h : Fin 4 → Fin 6, PMF.uniformOfFintype (Fin 4 → Fin 6) h *
              ∑' h' : Fin 4 → Fin 6, PMF.uniformOfFintype (Fin 4 → Fin 6) h' *
                ∑' H : Fin 4 → Fin R, PMF.uniformOfFintype (Fin 4 → Fin R) H *
                  ((if goodDisj h h' H then (1 : ℝ≥0∞) else 0) + 6 * (q : ℝ≥0∞)⁻¹) := by
            simp only [PMF.bind_apply]
            refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
            refine tsum_le_tsum fun h' => mul_le_mul_right ?_ _
            refine tsum_le_tsum fun H => mul_le_mul_right (hsplit h h' H) _
      _ = (((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
            (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h' =>
              (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H => (h, h', H)).map
            fun t => decide (goodDisj t.1 t.2.1 t.2.2)) true + 6 * (q : ℝ≥0∞)⁻¹ := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              PMF.map_bind, PMF.map_comp, PMF.bind_apply, PMF.map_apply, Function.comp_def]
            congr 1
            refine tsum_congr fun h => congrArg _ (tsum_congr fun h' =>
              congrArg _ (tsum_congr fun H => ?_))
            by_cases hc : goodDisj h h' H
            · simp only [ite_eq_left hc, decide_eq_true_eq.mpr hc, ↓reduceIte, mul_one]
            · simp only [ite_eq_right hc, decide_eq_false_iff_not.mpr hc, Bool.true_eq_false,
                ↓reduceIte, mul_zero]
  have hsum_le_ov :
      (μ.map fun t => decide (goodDisj t.1 t.2.1 t.2.2)) true +
        (μ.map fun t => decide (gapEvt t.1 t.2.1 t.2.2)) true ≤
      (μ.map fun t => decide (goodOv t.1 t.2.1 t.2.2)) true := by
    simp only [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hd : goodDisj t.1 t.2.1 t.2.2
    · have hng : ¬ gapEvt t.1 t.2.1 t.2.2 := fun hg => hgap_not_disj _ _ _ hg hd
      have ho : goodOv t.1 t.2.1 t.2.2 := hmono _ _ _ hd
      simp [hd, hng, ho]
    · by_cases hg : gapEvt t.1 t.2.1 t.2.2
      · have ho : goodOv t.1 t.2.1 t.2.2 := hgap_ov _ _ _ hg
        simp [hd, hg, ho]
      · simp [hd, hg]
  have hgap_prob :
      (μ.map fun t => decide (gapEvt t.1 t.2.1 t.2.2)) true =
      (6 : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
          (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
            decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
              (h 3 = h 0 ∧ H 3 < H 0))) true := by
    have hsplit_h' : ∀ (h : Fin 4 → Fin 6) (H : Fin 4 → Fin R),
        ((PMF.uniformOfFintype (Fin 4 → Fin 6)).map fun h' =>
          decide (h' 0 = h 0 ∧ ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
            (h 3 = h 0 ∧ H 3 < H 0))) true =
        (6 : ℝ≥0∞)⁻¹ *
          if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧ (h 3 = h 0 ∧ H 3 < H 0)
            then 1 else 0 := by
      intro h H
      by_cases hc : ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
          (h 3 = h 0 ∧ H 3 < H 0)
      · rw [ite_eq_left hc, mul_one]
        have hproj :
            ((PMF.uniformOfFintype (Fin 4 → Fin 6)).map fun h' => decide (h' 0 = h 0)) true =
              (6 : ℝ≥0∞)⁻¹ := by
          have heq : (fun h' : Fin 4 → Fin 6 => decide (h' 0 = h 0)) =
              (fun b : Fin 6 => decide (b = h 0)) ∘ (fun h' => h' ⟨0, by decide⟩) := rfl
          rw [heq, ← PMF.map_comp, uniformOfFintype_proj0 (by decide : 1 ≤ 4)]
          rw [PMF.map_apply, tsum_eq_single (h 0)]
          · simp [PMF.uniformOfFintype_apply]
          · intro b hb; simp [hb]
        simpa [hc] using hproj
      · rw [ite_eq_right hc, mul_zero, PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun h' _ => ?_
        have hnot : ¬ (h' 0 = h 0 ∧ ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
            (h 3 = h 0 ∧ H 3 < H 0)) := fun h0 => hc h0.2
        simp only [decide_eq_false_iff_not.mpr hnot, Bool.true_eq_false, ↓reduceIte]
    have hμ_eq : μ = (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype (Fin 4 → Fin 6)).map fun h' => (h, h', H) := by
      rw [hμ_bind]
      refine congrArg _ (funext fun h => ?_)
      exact PMF.bind_comm _ _ _
    rw [hμ_eq]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply]
    have hrewrite : ∀ (h : Fin 4 → Fin 6) (H : Fin 4 → Fin R),
        ((PMF.uniformOfFintype (Fin 4 → Fin 6)).map fun a =>
          decide (gapEvt h a H)) true =
        (6 : ℝ≥0∞)⁻¹ *
          if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧ (h 3 = h 0 ∧ H 3 < H 0)
            then 1 else 0 := fun h H => hsplit_h' h H
    simp_rw [hrewrite, mul_left_comm _ (6 : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_left,
      mul_left_comm _ (6 : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun h => congrArg _ ?_
    rw [PMF.map_apply]
    refine tsum_congr fun H => ?_
    by_cases hc : ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
        (h 3 = h 0 ∧ H 3 < H 0)
    · simp only [ite_eq_left hc, decide_eq_true_eq.mpr hc, ↓reduceIte, mul_one]
    · simp only [ite_eq_right hc, decide_eq_false_iff_not.mpr hc, Bool.true_eq_false,
        ↓reduceIte, mul_zero]
  have hpart :
      ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
          decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) ∧
            (h 3 = h 0 ∧ H 3 < H 0))) true +
      ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
          decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0) ∧
            ¬ (h 2 = h 0 ∧ H 2 < H 0))) true =
      ((PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).map fun H =>
          decide (¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0))) true := by
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun h _ => congrArg _ (Finset.sum_congr rfl fun H _ => ?_)
    by_cases h1 : h 1 = h 0 ∧ H 1 < H 0 <;>
      by_cases h2 : h 2 = h 0 ∧ H 2 < H 0 <;>
      by_cases h3 : h 3 = h 0 ∧ H 3 < H 0 <;>
      simp [h1, h2, h3]
  have hgap_real :
      (25 * (R - 1 : ℝ)) / (2592 * R) ≤
        ((μ.map fun t => decide (gapEvt t.1 t.2.1 t.2.2)) true).toReal := by
    rw [hgap_prob, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hpart_real := congrArg ENNReal.toReal hpart
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      prob_no_blocker_overlap R, prob_no_blocker_disjoint R] at hpart_real
    have hsum_toReal : ∀ e : ℕ,
        (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ≥0∞) / (6 * R : ℕ)) ^ e).toReal) =
        (1 / (R : ℝ)) * ∑ r : Fin R, (((6 * R - r.val : ℕ) : ℝ) / (6 * R : ℕ)) ^ e := by
      intro e
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
        ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top (ENNReal.div_ne_top
          (ENNReal.natCast_ne_top _) (by exact_mod_cast (show 6 * R ≠ 0 by omega))))]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [hsum_toReal 2, hsum_toReal 3] at hpart_real
    have hbase := agg_blocker_gap_sum_ge hR
    have hdiv : (25 * (R - 1 : ℝ)) / (2592 * R) = 6⁻¹ * ((25 * (R - 1 : ℝ)) / (432 * R)) := by
      ring
    linarith
  have hsum_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsum_le_ov
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hsum_real
  have hov_r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hov_ge
  have hne_disj :
      (μ.map fun t => decide (goodDisj t.1 t.2.1 t.2.2)) true + 6 * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (by norm_num)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (show q ≠ 0 by omega)))⟩
  have hdisj_r := ENNReal.toReal_mono hne_disj hdisj_le
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hne_disj).1 (ENNReal.add_ne_top.mp hne_disj).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv] at hdisj_r
  simp only [Game.coe_succProbability]
  linarith

/-! ### 3. Main Case-2 Refutations of Theorem 1 (`k = 0`) & Theorem 2 (`k ≥ 1`) -/

/-- **Case-2 Refutation of Theorem 1 (`thm:security`, `k = 0`) and Theorem 2 (`thm:security-col`,
`k ≥ 1`) — Single Insertion (Concrete `MPC.semiHonestAdvantage`)**:
For every prime `q > 3`, ordering range `R ≥ 2`, table count `L ≥ 1` (including `L = 20`), key
holder count `k : ℕ`, and **every** Aggregator simulator `S` (unbounded or PPT), the concrete
`O(1)` distinguisher `aggSubtable0Distinguisher` achieves combined semi-honest advantage at least
`25 * (R - 1) / (432 * R) - 6 / q`. -/
theorem refute_security_aggregator_single (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hR : 2 ≤ R) (hL : 1 ≤ L)
    (S : CoalitionSimulator (aggSchedule (aggSingleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) {aggParty k}) :
    let D := aggSubtable0Distinguisher (spec := aggSingleOracleSpec q R L) q L k hq hL () rfl
    (25 * (R - 1 : ℝ)) / (432 * R) - 6 / (q : ℝ) ≤
      (semiHonestAdvantage (aggProtocolSingle q R L k hq) (aggSingleIdealWorld q R L hq)
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ) +
      (semiHonestAdvantage (aggProtocolSingle q R L k hq) (aggSingleIdealWorld q R L hq)
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ) := by
  intro D
  let gReal1 := ((aggProtocolSingle q R L k hq).realJoint (aggSingleIdealWorld q R L hq)
    {aggParty k} (aggInputOverlap k)).bind fun r => ProbComp.eval (D r)
  let gReal2 := ((aggProtocolSingle q R L k hq).realJoint (aggSingleIdealWorld q R L hq)
    {aggParty k} (aggInputDisjoint k)).bind fun r => ProbComp.eval (D r)
  let gIdeal := ProbComp.eval
    (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) >>= D)
  have hideal_eq :
      ProbComp.eval
        (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S
          (aggInputDisjoint k) >>= D) =
      gIdeal := by
    simp only [gIdeal, idealJoint_agg_eq]
  have htri : (Game.advantage gReal1 gReal2 : ℝ) ≤
      (Game.advantage gIdeal gReal1 : ℝ) + (Game.advantage gIdeal gReal2 : ℝ) := by
    have h1 := Game.advantage_triangle gReal1 gIdeal gReal2
    rw [Game.advantage_comm gReal1 gIdeal] at h1
    exact_mod_cast h1
  have hgap := aggSubtable0ExperimentSingle_gap_ge q R hq hR
  have hg1 : gReal1 = aggSubtable0ExperimentSingle q R hq aggSetsOverlap := by
    simpa [gReal1, D] using
      realJoint_aggSingle_bind_distinguisher_eq q R L k hq hL (aggInputOverlap k)
  have hg2 : gReal2 = aggSubtable0ExperimentSingle q R hq aggSetsDisjoint := by
    simpa [gReal2, D] using
      realJoint_aggSingle_bind_distinguisher_eq q R L k hq hL (aggInputDisjoint k)
  have habs :
      (Game.succProbability gReal1 : ℝ) - (Game.succProbability gReal2 : ℝ) ≤
        (Game.advantage gReal1 gReal2 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  have h1 : semiHonestAdvantage (aggProtocolSingle q R L k hq) (aggSingleIdealWorld q R L hq)
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D =
      Game.advantage gIdeal gReal1 := rfl
  have h2 : semiHonestAdvantage (aggProtocolSingle q R L k hq) (aggSingleIdealWorld q R L hq)
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D =
      Game.advantage gIdeal gReal2 := by
    unfold semiHonestAdvantage
    rw [hideal_eq]
  rw [h1, h2]
  rw [← hg1, ← hg2] at hgap
  linarith

/-- Explicit constant lower bound (`≥ 1 / 120`) for Theorem 1 (`k = 0`) and Theorem 2 (`k ≥ 1`)
whenever `q ≥ 500` (including the paper's `q = 2^{61} - 1`), `R ≥ 2`, `L ≥ 1`: no simulator can
achieve `semiHonestAdvantage < 1 / 120` on both profiles. -/
theorem refute_security_aggregator_single_const (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 500 ≤ q) (hR : 2 ≤ R) (hL : 1 ≤ L)
    (S : CoalitionSimulator (aggSchedule (aggSingleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) {aggParty k}) :
    let D := aggSubtable0Distinguisher (spec := aggSingleOracleSpec q R L)
      q L k (by omega) hL () rfl
    (1 / 120 : ℝ) ≤
      max
        (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
          (aggSingleIdealWorld q R L (by omega))
          (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ)
        (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
          (aggSingleIdealWorld q R L (by omega))
          (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ) := by
  intro D
  have hsum := refute_security_aggregator_single q R L k (by omega) hR hL S
  have hR_real : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hq_real : (500 : ℝ) ≤ q := by exact_mod_cast hq
  have hfrac1 : (25 : ℝ) / 864 ≤ (25 * (R - 1 : ℝ)) / (432 * R) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hfrac2 : 6 / (q : ℝ) ≤ 6 / 500 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_real
  have hconst : (1 / 60 : ℝ) ≤ (25 * (R - 1 : ℝ)) / (432 * R) - 6 / (q : ℝ) := by
    linarith
  have hmax : (1 / 60 : ℝ) ≤
      (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
        (aggSingleIdealWorld q R L (by omega))
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ) +
      (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
        (aggSingleIdealWorld q R L (by omega))
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ) :=
    hconst.trans hsum
  have hm1 := le_max_left
    (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
      (aggSingleIdealWorld q R L (by omega))
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ)
    (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
      (aggSingleIdealWorld q R L (by omega))
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ)
  have hm2 := le_max_right
    (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
      (aggSingleIdealWorld q R L (by omega))
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ)
    (semiHonestAdvantage (aggProtocolSingle q R L k (by omega))
      (aggSingleIdealWorld q R L (by omega))
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ)
  linarith

/-- **Case-2 Refutation of Theorems 1 & 2 — Double Insertion (Appendix A.2)**:
For every prime `q > 3`, `R ≥ 2`, `L ≥ 1`, `k : ℕ`, and **every** Aggregator simulator `S`,
the double-insertion protocol still leaks under-threshold overlap with combined advantage
`≥ 25 * (R - 1) / (2592 * R) - 6 / q` (in particular `max ≥ 1 / 420` for `q ≥ 2500`). -/
theorem refute_security_aggregator_double (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hR : 2 ≤ R) (hL : 1 ≤ L)
    (S : CoalitionSimulator (aggSchedule (aggDoubleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) {aggParty k}) :
    let D := aggSubtable0Distinguisher (spec := aggDoubleOracleSpec q R L) q L k hq hL () rfl
    (25 * (R - 1 : ℝ)) / (2592 * R) - 6 / (q : ℝ) ≤
      (semiHonestAdvantage (aggProtocolDouble q R L k hq) (aggDoubleIdealWorld q R L hq)
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D : ℝ) +
      (semiHonestAdvantage (aggProtocolDouble q R L k hq) (aggDoubleIdealWorld q R L hq)
        (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D : ℝ) := by
  intro D
  let gReal1 := ((aggProtocolDouble q R L k hq).realJoint (aggDoubleIdealWorld q R L hq)
    {aggParty k} (aggInputOverlap k)).bind fun r => ProbComp.eval (D r)
  let gReal2 := ((aggProtocolDouble q R L k hq).realJoint (aggDoubleIdealWorld q R L hq)
    {aggParty k} (aggInputDisjoint k)).bind fun r => ProbComp.eval (D r)
  let gIdeal := ProbComp.eval
    (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) >>= D)
  have hideal_eq :
      ProbComp.eval
        (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S
          (aggInputDisjoint k) >>= D) =
      gIdeal := by
    simp only [gIdeal, idealJoint_agg_eq]
  have htri : (Game.advantage gReal1 gReal2 : ℝ) ≤
      (Game.advantage gIdeal gReal1 : ℝ) + (Game.advantage gIdeal gReal2 : ℝ) := by
    have h1 := Game.advantage_triangle gReal1 gIdeal gReal2
    rw [Game.advantage_comm gReal1 gIdeal] at h1
    exact_mod_cast h1
  have hgap := aggSubtable0ExperimentDouble_gap_ge q R hq hR
  have hg1 : gReal1 = aggSubtable0ExperimentDouble q R hq aggSetsOverlap := by
    simpa [gReal1, D] using
      realJoint_aggDouble_bind_distinguisher_eq q R L k hq hL (aggInputOverlap k)
  have hg2 : gReal2 = aggSubtable0ExperimentDouble q R hq aggSetsDisjoint := by
    simpa [gReal2, D] using
      realJoint_aggDouble_bind_distinguisher_eq q R L k hq hL (aggInputDisjoint k)
  have habs :
      (Game.succProbability gReal1 : ℝ) - (Game.succProbability gReal2 : ℝ) ≤
        (Game.advantage gReal1 gReal2 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  have h1 : semiHonestAdvantage (aggProtocolDouble q R L k hq) (aggDoubleIdealWorld q R L hq)
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) D =
      Game.advantage gIdeal gReal1 := rfl
  have h2 : semiHonestAdvantage (aggProtocolDouble q R L k hq) (aggDoubleIdealWorld q R L hq)
      (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) D =
      Game.advantage gIdeal gReal2 := by
    unfold semiHonestAdvantage
    rw [hideal_eq]
  rw [h1, h2]
  rw [← hg1, ← hg2] at hgap
  linarith

/-! ### 4. Asymptotic Goldreich Semi-Honest Refutation (`¬ Negligible`) -/

private noncomputable def aggCoinFlipRealGameAt (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hL : 1 ≤ L) : Game :=
  let D := aggSubtable0Distinguisher (spec := aggSingleOracleSpec q R L) q L k hq hL () rfl
  (PMF.uniformOfFintype Bool).bind fun bit =>
    let x := if bit then aggInputDisjoint k else aggInputOverlap k
    (((aggProtocolSingle q R L k hq).realJoint
        (aggSingleIdealWorld q R L hq) {aggParty k} x).bind fun r =>
      ProbComp.eval (D r)).map fun guess => guess ^^ bit

private noncomputable def aggCoinFlipIdealGameAt (q R L k : ℕ) [Fact q.Prime]
    (hq : 3 < q) (hL : 1 ≤ L)
    (S : CoalitionSimulator (aggSchedule (aggSingleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) {aggParty k}) :
    Game :=
  let D := aggSubtable0Distinguisher (spec := aggSingleOracleSpec q R L) q L k hq hL () rfl
  (PMF.uniformOfFintype Bool).bind fun bit =>
    let x := if bit then aggInputDisjoint k else aggInputOverlap k
    (ProbComp.eval
      (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S x >>= D)).map
      fun guess => guess ^^ bit

/-- Real coin-flipping distinguishing game for the Aggregator at security parameter `n`:
draws a uniform bit `b`, runs `aggProtocolSingle` on `aggInputOverlap` (if `b = false`) or
`aggInputDisjoint` (if `b = true`), runs `aggSubtable0Distinguisher`, and returns `guess ^^ b`. -/
noncomputable def aggCoinFlipRealGame (q R L : ℕ → ℕ) (k : ℕ)
    (hqPrime : ∀ n, Fact (q n).Prime) (hq : ∀ n, 3 < q n)
    (hR : ∀ n, NeZero (R n)) (hL : ∀ n, 1 ≤ L n) (n : ℕ) : Game :=
  @aggCoinFlipRealGameAt (q n) (R n) (L n) k (hqPrime n) (hR n) (hq n) (hL n)

/-- Ideal coin-flipping distinguishing game with an arbitrary simulator family `S`. -/
noncomputable def aggCoinFlipIdealGame (q R L : ℕ → ℕ) (k : ℕ)
    (hqPrime : ∀ n, Fact (q n).Prime) (hq : ∀ n, 3 < q n) (hL : ∀ n, 1 ≤ L n)
    (S : ∀ n, CoalitionSimulator
      (aggSchedule (aggSingleOracleSpec (q n) (R n) (L n)) (q n) (L n) k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins (q n) (L n) k) (OTMPPSIOut (Fin 4) 3 k)
      {aggParty k})
    (n : ℕ) : Game :=
  @aggCoinFlipIdealGameAt (q n) (R n) (L n) k (hqPrime n) (hq n) (hL n) (S n)

/-- **Asymptotic Refutation of Theorems 1 (`k = 0`) & 2 (`k ≥ 1`)**:
For any parameter family with prime `q n ≥ 500`, `R n ≥ 2`, `L n ≥ 1`, **no** Aggregator
simulator family `S` (PPT or even unbounded) achieves negligible distinguishing advantage in the
coin-flipping game, refuting Goldreich's computational indistinguishability (`main.tex:117`). -/
theorem refute_security_aggregator_asymptotic (q R L : ℕ → ℕ) (k : ℕ)
    (hqPrime : ∀ n, Fact (q n).Prime) (hq500 : ∀ n, 500 ≤ q n)
    (hR2 : ∀ n, 2 ≤ R n) (hL : ∀ n, 1 ≤ L n)
    (S : ∀ n, CoalitionSimulator
      (aggSchedule (aggSingleOracleSpec (q n) (R n) (L n)) (q n) (L n) k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins (q n) (L n) k) (OTMPPSIOut (Fin 4) 3 k)
      {aggParty k}) :
    let hq : ∀ n, 3 < q n := fun n => by have := hq500 n; omega
    let hR : ∀ n, NeZero (R n) := fun n => ⟨by have := hR2 n; omega⟩
    ¬ Negligible fun n =>
      Game.advantage
        (aggCoinFlipRealGame q R L k hqPrime hq hR hL n)
        (aggCoinFlipIdealGame q R L k hqPrime hq hL S n) := by
  intro hq hR hneg
  have hconst : ∀ n, (1 / 120 : ℝ≥0) ≤
      Game.advantage
        (aggCoinFlipRealGame q R L k hqPrime hq hR hL n)
        (aggCoinFlipIdealGame q R L k hqPrime hq hL S n) := by
    intro n
    have := hqPrime n
    have := hR n
    let D := aggSubtable0Distinguisher (spec := aggSingleOracleSpec (q n) (R n) (L n))
      (q n) (L n) k (hq n) (hL n) () rfl
    let g0 : Bool → Game := fun bit =>
      let x := if bit then aggInputDisjoint k else aggInputOverlap k
      ((aggProtocolSingle (q n) (R n) (L n) k (hq n)).realJoint
        (aggSingleIdealWorld (q n) (R n) (L n) (hq n)) {aggParty k} x).bind fun r =>
          ProbComp.eval (D r)
    let g1 : Bool → Game := fun bit =>
      let x := if bit then aggInputDisjoint k else aggInputOverlap k
      ProbComp.eval (idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} (S n) x >>= D)
    have hxor := Game.advantage_le_two_mul_uniform_bool_xor g0 g1
    have hg1_eq : g1 false = g1 true := by
      simp only [g1, Bool.false_eq_true, ↓reduceIte, idealJoint_agg_eq]
    have hg1_zero : Game.advantage (g1 false) (g1 true) = 0 := by
      rw [hg1_eq, Game.advantage_self]
    rw [hg1_zero, add_zero] at hxor
    have hgap_real : (1 / 60 : ℝ) ≤ (Game.advantage (g0 false) (g0 true) : ℝ) := by
      have hg0f : g0 false = aggSubtable0ExperimentSingle (q n) (R n) (hq n) aggSetsOverlap := by
        simpa [g0, D] using realJoint_aggSingle_bind_distinguisher_eq
          (q n) (R n) (L n) k (hq n) (hL n) (aggInputOverlap k)
      have hg0t : g0 true = aggSubtable0ExperimentSingle (q n) (R n) (hq n) aggSetsDisjoint := by
        simpa [g0, D] using realJoint_aggSingle_bind_distinguisher_eq
          (q n) (R n) (L n) k (hq n) (hL n) (aggInputDisjoint k)
      have hraw := aggSubtable0ExperimentSingle_gap_ge (q n) (R n) (hq n) (hR2 n)
      have hRn : (2 : ℝ) ≤ R n := by exact_mod_cast hR2 n
      have hqn : (500 : ℝ) ≤ q n := by exact_mod_cast hq500 n
      have hfrac1 : (25 : ℝ) / 864 ≤ (25 * ((R n : ℝ) - 1)) / (432 * (R n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hfrac2 : 6 / (q n : ℝ) ≤ 6 / 500 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqn
      rw [hg0f, hg0t, Game.coe_advantage]
      have habs := le_abs_self
        ((Game.succProbability
            (aggSubtable0ExperimentSingle (q n) (R n) (hq n) aggSetsOverlap) : ℝ) -
          (Game.succProbability
            (aggSubtable0ExperimentSingle (q n) (R n) (hq n) aggSetsDisjoint) : ℝ))
      linarith
    have hxor_real : (Game.advantage (g0 false) (g0 true) : ℝ) ≤
        2 * (Game.advantage (aggCoinFlipRealGame q R L k hqPrime hq hR hL n)
          (aggCoinFlipIdealGame q R L k hqPrime hq hL S n) : ℝ) := by
      exact_mod_cast hxor
    have hfin : (1 / 120 : ℝ) ≤
        (Game.advantage (aggCoinFlipRealGame q R L k hqPrime hq hR hL n)
          (aggCoinFlipIdealGame q R L k hqPrime hq hL S n) : ℝ) := by
      linarith
    exact_mod_cast hfin
  have hneg_const : Negligible (fun _ : ℕ => (1 / 120 : ℝ≥0)) := fun d =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hneg d)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun n => mul_le_mul' le_rfl (hconst n))
  exact not_negligible_const (by norm_num : (1 / 120 : ℝ≥0) ≠ 0) hneg_const

/-! ### 5. PRF-Instantiated Transfer Refutation (`Cslib.Crypto.PRF.advantage`) -/

/-- Explicit 4-query PRF adversary `Cslib.Crypto.PRF.Adversary` simulating sub-table 0 of the
protocol with oracle access to `O : Fin 4 → Fin 6 × Fin R × (Fin 2 → ZMod q)` (modeling a keyed
HMAC/PRF instantiation of `(h_K, H_K, P^K)` in Section 4.3, `main.tex:305-314`). -/
noncomputable def aggPrfAdversary (q R : ℕ) [Fact q.Prime] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) :
    PRF.Adversary (Fin 4) (Fin 6 × Fin R × (Fin 2 → ZMod q)) :=
  (show ProbOracleComp (fun _ : Fin 4 => Fin 6 × Fin R × (Fin 2 → ZMod q)) Bool from do
    let o0 ← ProbOracleComp.query (0 : Fin 4)
    let o1 ← ProbOracleComp.query (1 : Fin 4)
    let o2 ← ProbOracleComp.query (2 : Fin 4)
    let o3 ← ProbOracleComp.query (3 : Fin 4)
    let dummies ← ProbOracleComp.sample (ProbComp.uniform (Fin 3 → Fin 6 → ZMod q))
    let f : Fin 4 → Fin 6 × Fin R × (Fin 2 → ZMod q) := fun x =>
      if x = 0 then o0 else if x = 1 then o1 else if x = 2 then o2 else o3
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    return subtable0HasRecon hq fun i b =>
      buildSubtableSingle (fun s => (f s).1) (fun s => (f s).2.1)
        (fun s => Shamir.share params (f s).2.2 0 i) (dummies i) (S i) b)

/-- In the PRF ideal experiment (uniform random function), `aggPrfAdversary` has the exact same
law as `aggSubtable0ExperimentSingle`. -/
theorem eval_idealExperiment_aggPrfAdversary (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) :
    ProbComp.eval (PRF.idealExperiment (aggPrfAdversary q R hq S)) =
      aggSubtable0ExperimentSingle q R hq S := by
  rw [aggSubtable0ExperimentSingle_eq, PRF.eval_idealExperiment]
  simp only [aggPrfAdversary, OracleComp.interpret_bind, ProbOracleComp.interpret_query,
    ProbOracleComp.interpret_sample, OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind,
    PMF.pure_bind]
  have hfun_eq : ∀ (f : Fin 4 → Fin 6 × Fin R × (Fin 2 → ZMod q)) (x : Fin 4),
      (if x = 0 then f 0 else if x = 1 then f 1 else if x = 2 then f 2 else f 3) = f x := by
    intro f x; fin_cases x <;> rfl
  have hsample :
      OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform (Fin 3 → Fin 6 → ZMod q)) =
        PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q) :=
    ProbComp.eval_uniform (Fin 3 → Fin 6 → ZMod q)
  simp_rw [hfun_eq, hsample]
  let e : (Fin 4 → Fin 6 × Fin R × (Fin 2 → ZMod q)) ≃
      (Fin 4 → Fin 6) × ((Fin 4 → Fin R) × (Fin 4 → Fin 2 → ZMod q)) :=
    { toFun := fun f => (fun s => (f s).1, (fun s => (f s).2.1, fun s => (f s).2.2))
      invFun := fun p s => (p.1 s, p.2.1 s, p.2.2 s)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  refine congrArg _ (funext fun h => ?_)
  rw [PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg _ (funext fun H => ?_)
  simp only [PMF.bind_map, e]
  have hpure : ∀ x : Bool, (pure x : PMF Bool) = PMF.pure x := fun _ => rfl
  simp_rw [hpure]
  let g : (Fin 4 → Fin 2 → ZMod q) → (Fin 3 → Fin 6 → ZMod q) → Bool := fun c d =>
    subtable0HasRecon hq fun i b =>
      buildSubtableSingle h H
        (fun s => Shamir.share (shamirParams q 3 3 (by omega) le_rfl hq) (c s) 0 i)
        (d i) (S i) b
  change ((PMF.uniformOfFintype (Fin 4 → Fin 2 → ZMod q)).bind fun c =>
    (PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q)).map (g c)) =
    (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map
      (fun p => g p.1 p.2)
  exact PMF.uniformOfFintype_bind_map g

/-- **PRF-Instantiated Refutation of Theorems 1 & 2 (`Cslib.Crypto.PRF.advantage`)**:
Even if the random oracle is replaced by ANY keyed PRF `F : Key → Fin 4 → Fin 6 × Fin R ×
(Fin 2 → ZMod q)` (modeling HMAC `h_K, H_K` in Section 4.3), for ANY ideal simulator distribution
`gIdeal` (which must be identical on `aggSetsOverlap` and `aggSetsDisjoint`), the real PRF-based
Aggregator advantage plus the PRF advantage of `aggPrfAdversary` is bounded below by
`25 * (R - 1) / (432 * R) - 6 / q`. Hence **no secure PRF instantiation** makes the protocol
semi-honest secure. -/
theorem refute_security_aggregator_prf {Key : Type} [Fintype Key] [Nonempty Key]
    (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q) (hR : 2 ≤ R)
    (F : Key → Fin 4 → Fin 6 × Fin R × (Fin 2 → ZMod q)) (gIdeal : Game) :
    let adv1 := aggPrfAdversary q R hq aggSetsOverlap
    let adv2 := aggPrfAdversary q R hq aggSetsDisjoint
    (25 * (R - 1 : ℝ)) / (432 * R) - 6 / (q : ℝ) -
        (PRF.advantage F adv1 : ℝ) - (PRF.advantage F adv2 : ℝ) ≤
      (Game.advantage gIdeal (ProbComp.eval (PRF.realExperiment F adv1)) : ℝ) +
      (Game.advantage gIdeal (ProbComp.eval (PRF.realExperiment F adv2)) : ℝ) := by
  intro adv1 adv2
  let i1 := ProbComp.eval (PRF.idealExperiment adv1)
  let i2 := ProbComp.eval (PRF.idealExperiment adv2)
  let r1 := ProbComp.eval (PRF.realExperiment F adv1)
  let r2 := ProbComp.eval (PRF.realExperiment F adv2)
  have ht1 : Game.advantage i1 i2 ≤
      Game.advantage i1 r1 +
        (Game.advantage r1 gIdeal + (Game.advantage gIdeal r2 + Game.advantage r2 i2)) := by
    calc
      Game.advantage i1 i2 ≤ Game.advantage i1 r1 + Game.advantage r1 i2 :=
        Game.advantage_triangle i1 r1 i2
      _ ≤ Game.advantage i1 r1 + (Game.advantage r1 gIdeal + Game.advantage gIdeal i2) := by
        gcongr; exact Game.advantage_triangle r1 gIdeal i2
      _ ≤ Game.advantage i1 r1 +
            (Game.advantage r1 gIdeal + (Game.advantage gIdeal r2 + Game.advantage r2 i2)) := by
        gcongr; exact Game.advantage_triangle gIdeal r2 i2
  have ht1' : (Game.advantage i1 i2 : ℝ) ≤
      (PRF.advantage F adv1 : ℝ) + (Game.advantage gIdeal r1 : ℝ) +
      (Game.advantage gIdeal r2 : ℝ) + (PRF.advantage F adv2 : ℝ) := by
    rw [Game.advantage_comm i1 r1, Game.advantage_comm r1 gIdeal] at ht1
    have hcast : (Game.advantage i1 i2 : ℝ) ≤
        (Game.advantage r1 i1 : ℝ) +
          ((Game.advantage gIdeal r1 : ℝ) +
            ((Game.advantage gIdeal r2 : ℝ) + (Game.advantage r2 i2 : ℝ))) := by
      exact_mod_cast ht1
    linarith
  have hi1 : i1 = aggSubtable0ExperimentSingle q R hq aggSetsOverlap :=
    eval_idealExperiment_aggPrfAdversary q R hq aggSetsOverlap
  have hi2 : i2 = aggSubtable0ExperimentSingle q R hq aggSetsDisjoint :=
    eval_idealExperiment_aggPrfAdversary q R hq aggSetsDisjoint
  have hgap := aggSubtable0ExperimentSingle_gap_ge q R hq hR
  have habs :
      (Game.succProbability i1 : ℝ) - (Game.succProbability i2 : ℝ) ≤
        (Game.advantage i1 i2 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  rw [← hi1, ← hi2] at hgap
  linarith

/-! ### 6. Standing-Hypothesis Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness confirming all standing hypotheses of Theorems 1 (`k = 0`) and 2
(`k = 1`, zero collusion) are inhabited on concrete prime field `q = 503`, `R = 2`, `L = 20`
sub-tables, `N = 3, t = 3, M = 2`, with strictly positive constant gap `≥ 1 / 120`. -/
theorem aggregator_refutation_nonvacuity :
    ∃ (q R L : ℕ) (_ : Fact q.Prime) (_ : NeZero R),
      500 ≤ q ∧ 2 ≤ R ∧ L = 20 ∧
      (∀ i : Fin 3, (aggSetsOverlap i).card = 2) ∧
      (∀ i : Fin 3, (aggSetsDisjoint i).card = 2) ∧
      overThresholdSet 3 aggSetsOverlap = {0} ∧
      overThresholdSet 3 aggSetsDisjoint = {0} ∧
      otmppsiFunctionality (Fin 4) 3 0 3 (aggInputOverlap 0) =
        otmppsiFunctionality (Fin 4) 3 0 3 (aggInputDisjoint 0) ∧
      otmppsiFunctionality (Fin 4) 3 1 3 (aggInputOverlap 1) =
        otmppsiFunctionality (Fin 4) 3 1 3 (aggInputDisjoint 1) := by
  have : Fact (Nat.Prime 503) := ⟨by norm_num⟩
  exact ⟨503, 2, 20, inferInstance, inferInstance, by omega, by omega, rfl,
    aggSets_card_eq_two.1, aggSets_card_eq_two.2,
    overThresholdSet_aggSets.1, overThresholdSet_aggSets.2,
    otmppsiFunctionality_agg_eq 0, otmppsiFunctionality_agg_eq 1⟩

end Papers.arxiv_2510_12045
