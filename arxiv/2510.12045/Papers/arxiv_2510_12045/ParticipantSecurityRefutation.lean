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
public import Papers.arxiv_2510_12045.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2510_12045.HashingAnalysis

/-!
# Case-2 Refutation of Theorems 1 & 2 via Participant View Leakage (`arXiv:2510.12045`)

This module establishes two independent participant-side refutations of **Theorem 1**
(`thm:security`, `main.tex:377-380`) and **Theorem 2** (`thm:security-col`, `main.tex:389-392`)
under Goldreich's semi-honest view definition (Equation (1), `main.tex:117`), strictly under
standard Lean axioms:

1. **Impossibility of ANY Participant Simulator for `N = 3, t = 2, M = 2`**
   (`refute_security_participant_multiplicity`):
   Compare two equal-set-size (`|S_i| = 2`) profiles on universe `Fin 5`:
   - `partSetsThreeHolders`: `S_0 = {0, 1}`, `S_1 = {0, 2}`, `S_2 = {0, 3}` (`0` in 3 sets),
   - `partSetsTwoHolders`: `S_0 = {0, 1}`, `S_1 = {0, 2}`, `S_2 = {3, 4}` (`0` in 2 sets).
   Both profiles give participant `P_0` the **identical** input `S_0 = {0, 1}` and **identical**
   ideal output `I ∩ S_0 = {0}`. Yet Step 4 (`main.tex:316`) returns to `P_0` the bin indexes of
   valid reconstructions in `Shares_0`. Testing whether `(0, h 0)` appears in `P_0`'s Step-4
   message separates the two profiles by `≥ 9 * (R - 1) / (128 * R) - 2 / q` (`≥ 1 / 40` for
   `R ≥ 2, q ≥ 200`), proving no simulator `SIM_{P_0}(S_0, I ∩ S_0)` can exist.
2. **Direct Refutation of the Paper's Claimed Simulator `SIM_{P_0}` (`main.tex:384`) Even at
   `N = t = 2, M = 2`** (`refute_authors_participant_simulator`):
   The proof of Theorem 1 (`main.tex:384`) defines `SIM_{P_i}` by returning **all** bin indexes of
   `Shares_i` containing elements of `I ∩ S_i`, claiming these are identical to `P_i`'s real view.
   Even for `N = t = 2, M = 2` (`S_0 = {0, 1}`, `S_1 = {0, 2}`), `P_0` places `0` at `(0, h 0)`
   while `P_1` is blocked by `2` with probability `≥ 3 * (R - 1) / (32 * R) ≥ 3 / 64`, giving an
   explicit distinguishing advantage `≥ 3 * (R - 1) / (32 * R) - 1 / q` (`≥ 1 / 40` for
   `R ≥ 2, q ≥ 100`) between the authors' simulator and the real Step-4 view.
-/

public section

namespace Papers.arxiv_2510_12045

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. `N = 3, t = 2, M = 2` Profiles & Identical `P_0` Input/Output -/

/-- `N = 3, t = 2, M = 2` profile where element `0` is held by **all 3** participants:
`S_0 = {0, 1}`, `S_1 = {0, 2}`, `S_2 = {0, 3}`. -/
def partSetsThreeHolders : Fin 3 → Finset (Fin 5)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}

/-- `N = 3, t = 2, M = 2` profile where element `0` is held by **only 2** participants:
`S_0 = {0, 1}`, `S_1 = {0, 2}`, `S_2 = {3, 4}`. -/
def partSetsTwoHolders : Fin 3 → Finset (Fin 5)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {3, 4}

/-- Both `N = 3, t = 2` profiles have equal set sizes `|S_i| = M = 2`, identical `P_0` input
`S_0 = {0, 1}`, identical over-threshold set `I = {0}`, and identical `P_0` ideal output
`I ∩ S_0 = {0}`. -/
theorem partSets_same_p0_input_output :
    (∀ i : Fin 3, (partSetsThreeHolders i).card = 2) ∧
    (∀ i : Fin 3, (partSetsTwoHolders i).card = 2) ∧
    partSetsThreeHolders 0 = partSetsTwoHolders 0 ∧
    overThresholdSet 2 partSetsThreeHolders = {0} ∧
    overThresholdSet 2 partSetsTwoHolders = {0} ∧
    participantOutput 2 partSetsThreeHolders 0 = participantOutput 2 partSetsTwoHolders 0 := by
  have h3 : overThresholdSet 2 partSetsThreeHolders = {0} := by
    ext s
    rw [mem_overThresholdSet_iff (by omega), elementMultiplicity_eq, Finset.mem_singleton]
    fin_cases s <;> decide
  have h2 : overThresholdSet 2 partSetsTwoHolders = {0} := by
    ext s
    rw [mem_overThresholdSet_iff (by omega), elementMultiplicity_eq, Finset.mem_singleton]
    fin_cases s <;> decide
  refine ⟨?_, ?_, rfl, h3, h2, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · rw [participantOutput_eq, participantOutput_eq, h3, h2]
    rfl

/-- Real Step-4 view test for participant `P_0` on sub-table `0` (`N = 3, t = 2, M = 2`,
`B = M * t = 4` bins, `main.tex:316`): returns `true` iff Aggregator `A` includes `(0, h 0)` in
`aggregatorValidIndexes params tables 0`. -/
noncomputable def part0Step4Experiment (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 5)) : Game :=
  let params := shamirParams q 3 2 (by decide) (by decide) hq
  (PMF.uniformOfFintype (Fin 5 → Fin 4)).bind fun h =>
    (PMF.uniformOfFintype (Fin 5 → Fin R)).bind fun H =>
      (PMF.uniformOfFintype ((Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q))).map fun p =>
        let tables : Fin 3 → Fin 1 → Fin 4 → ZMod q := fun i _ b =>
          buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (S i) b
        decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params tables (0 : Fin 3))

/-! ### 2. Exact Pairwise False-Positive Lemma for `t = 2` -/

/-- Exact false-positive probability for a `2`-element coalition `T = {0, j}` (`j ≠ 0`) at bin `b`
whenever party `i ∈ T` selects either `none` (dummy share) or a unique element `s ∈ S_i \ S_{i'}`
not held by the other member of `T`. -/
private theorem pair_coalition_false_positive_eq {q N n B : ℕ} [Fact q.Prime]
    (htN : 2 ≤ N) (hNq : N < q)
    (T : Finset (Fin N))
    (b : Fin B) (pick : Fin N → Option (Fin n))
    (j : Fin N) (hjT : j ∈ T)
    (huniq : ∀ s, pick j = some s → ∀ i ∈ T, i ≠ j → pick i ≠ some s) :
    let params := shamirParams q N 2 (by decide) htN hNq
    ((PMF.uniformOfFintype ((Fin n → Fin 1 → ZMod q) × (Fin N → Fin B → ZMod q))).map
      (fun p =>
        let tab : Fin N → ZMod q := fun i =>
          match pick i with
          | some s => Shamir.share params (p.1 s) 0 i
          | none => p.2 i b
        decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)))
      true = (q : ℝ≥0∞)⁻¹ := by
  intro params
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  let j' : T := ⟨j, hjT⟩
  cases hpickj : pick j with
  | none =>
    let e_jb : (Fin N × Fin B → ZMod q) ≃
        ZMod q × ({p : Fin N × Fin B // p ≠ (j, b)} → ZMod q) :=
      Equiv.piSplitAt (j, b) (fun _ => ZMod q)
    let e_cur : (Fin N → Fin B → ZMod q) ≃ (Fin N × Fin B → ZMod q) :=
      (Equiv.curry (Fin N) (Fin B) (ZMod q)).symm
    let e_all :
        ((Fin n → Fin 1 → ZMod q) × (Fin N → Fin B → ZMod q)) ≃
        ZMod q × ((Fin n → Fin 1 → ZMod q) × ({p : Fin N × Fin B // p ≠ (j, b)} → ZMod q)) :=
      ((Equiv.refl _).prodCongr (e_cur.trans e_jb)).trans
        (((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans
          (Equiv.prodAssoc _ _ _))
    rw [← PMF.uniformOfFintype_map_equiv e_all.symm, PMF.map_comp, ← PMF.uniformOfFintype_prod,
      PMF.map_bind]
    have hconst : ∀ rest,
        ((PMF.uniformOfFintype (ZMod q)).map (fun r =>
          let p := e_all.symm (r, rest)
          let tab : Fin N → ZMod q := fun i =>
            match pick i with
            | some s => Shamir.share params (p.1 s) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)))
        true = (q : ℝ≥0∞)⁻¹ := by
      intro rest
      let base := e_all.symm (0, rest)
      let σ : T → ZMod q := fun i =>
        match pick i.1 with
        | some s => Shamir.share params (base.1 s) 0 i.1
        | none => base.2 i.1 b
      have hupd : ∀ r : ZMod q,
          (fun i : T =>
            match pick i.1 with
            | some s => Shamir.share params ((e_all.symm (r, rest)).1 s) 0 i.1
            | none => (e_all.symm (r, rest)).2 i.1 b) =
          Function.update σ j' r := by
        intro r; funext i
        by_cases hij : i = j'
        · subst hij; simp [j', hpickj, e_all, e_jb, e_cur, Equiv.piSplitAt_symm_apply]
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
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some s => Shamir.share params (p.1 s) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0))) true =
          ((PMF.uniformOfFintype (ZMod q)).map
            (fun r => Shamir.reconstruct params T (Function.update σ j' r))) 0 := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun r => ?_
        dsimp only
        simp only [hupd r]
        by_cases h0 : Shamir.reconstruct params T (Function.update σ j' r) = 0
        · simp [h0]
        · simp [h0, Ne.symm h0]
      rw [hmap_eq, reconstruct_update_uniform_eq_zero, hcard]
    have hcomm :
        ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ((PMF.uniformOfFintype _).map fun rest => (r, rest)).map fun x =>
            let p := e_all.symm x
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some s => Shamir.share params (p.1 s) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)) =
        (PMF.uniformOfFintype _).bind fun rest =>
          (PMF.uniformOfFintype (ZMod q)).map fun r =>
            let p := e_all.symm (r, rest)
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some s => Shamir.share params (p.1 s) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0) := by
      simp only [PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _
    change ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        ((PMF.uniformOfFintype _).map fun rest => (r, rest)).map fun x =>
          let p := e_all.symm x
          let tab : Fin N → ZMod q := fun i =>
            match pick i with
            | some s => Shamir.share params (p.1 s) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)) true = (q : ℝ≥0∞)⁻¹
    rw [hcomm, PMF.bind_apply]
    calc
      ∑' rest, (PMF.uniformOfFintype _ rest) *
          ((PMF.uniformOfFintype (ZMod q)).map (fun r =>
            let p := e_all.symm (r, rest)
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some s => Shamir.share params (p.1 s) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0))) true
          = ∑' rest, (PMF.uniformOfFintype _ rest) * (q : ℝ≥0∞)⁻¹ :=
              tsum_congr fun rest => by rw [hconst rest]
      _ = (∑' rest, PMF.uniformOfFintype _ rest) * (q : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (q : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, one_mul]
  | some s =>
    let e_s : (Fin n → Fin 1 → ZMod q) ≃
        (Fin 1 → ZMod q) × ({x : Fin n // x ≠ s} → Fin 1 → ZMod q) :=
      Equiv.piSplitAt s (fun _ => Fin 1 → ZMod q)
    let e_all :
        ((Fin n → Fin 1 → ZMod q) × (Fin N → Fin B → ZMod q)) ≃
        (Fin 1 → ZMod q) × (({x : Fin n // x ≠ s} → Fin 1 → ZMod q) × (Fin N → Fin B → ZMod q)) :=
      (e_s.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
    rw [← PMF.uniformOfFintype_map_equiv e_all.symm, PMF.map_comp, ← PMF.uniformOfFintype_prod,
      PMF.map_bind]
    have hconst : ∀ rest,
        ((PMF.uniformOfFintype (Fin 1 → ZMod q)).map (fun c =>
          let p := e_all.symm (c, rest)
          let tab : Fin N → ZMod q := fun i =>
            match pick i with
            | some x => Shamir.share params (p.1 x) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)))
        true = (q : ℝ≥0∞)⁻¹ := by
      intro rest
      let base := e_all.symm (0, rest)
      let σ : T → ZMod q := fun i =>
        match pick i.1 with
        | some x => Shamir.share params (base.1 x) 0 i.1
        | none => base.2 i.1 b
      have hupd : ∀ c : Fin 1 → ZMod q,
          (fun i : T =>
            match pick i.1 with
            | some x => Shamir.share params ((e_all.symm (c, rest)).1 x) 0 i.1
            | none => (e_all.symm (c, rest)).2 i.1 b) =
          Function.update σ j' (Shamir.share params c 0 j) := by
        intro c; funext i
        by_cases hij : i = j'
        · subst hij; simp [j', hpickj, e_all, e_s, Equiv.piSplitAt_symm_apply]
        · have hij' : i.1 ≠ j := fun h => hij (Subtype.ext h)
          rw [Function.update_of_ne hij]
          cases hpi : pick i.1 with
          | none => simp [σ, hpi, base, e_all]
          | some x =>
            have hxs : x ≠ s := fun h => huniq s hpickj i.1 i.2 hij' (h ▸ hpi)
            simp [σ, hpi, base, e_all, e_s, Equiv.piSplitAt_symm_apply, hxs]
      have hfactor :
          ((PMF.uniformOfFintype (Fin 1 → ZMod q)).map (fun c =>
            let p := e_all.symm (c, rest)
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some x => Shamir.share params (p.1 x) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)))
          = ((PMF.uniformOfFintype (Fin 1 → ZMod q)).map
              (fun c => Shamir.share params c 0 j)).map
              (fun r => decide (Shamir.reconstruct params T (Function.update σ j' r) = 0)) := by
        rw [PMF.map_comp]; congr 1; funext c; simp only [Function.comp_apply, hupd c]
      have hunif :
          (PMF.uniformOfFintype (Fin 1 → ZMod q)).map (fun c => Shamir.share params c 0 j) =
            PMF.uniformOfFintype (ZMod q) :=
        share_single_uniform params (by simp [params]) 0 j
      rw [hfactor, hunif]
      have hmap_eq :
          ((PMF.uniformOfFintype (ZMod q)).map
            (fun r => decide (Shamir.reconstruct params T (Function.update σ j' r) = 0))) true =
          ((PMF.uniformOfFintype (ZMod q)).map
            (fun r => Shamir.reconstruct params T (Function.update σ j' r))) 0 := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun r => ?_
        by_cases h0 : Shamir.reconstruct params T (Function.update σ j' r) = 0
        · simp [h0]
        · simp [h0, Ne.symm h0]
      rw [hmap_eq, reconstruct_update_uniform_eq_zero, hcard]
    have hcomm :
        ((PMF.uniformOfFintype (Fin 1 → ZMod q)).bind fun c =>
          ((PMF.uniformOfFintype _).map fun rest => (c, rest)).map fun x =>
            let p := e_all.symm x
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some x => Shamir.share params (p.1 x) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)) =
        (PMF.uniformOfFintype _).bind fun rest =>
          (PMF.uniformOfFintype (Fin 1 → ZMod q)).map fun c =>
            let p := e_all.symm (c, rest)
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some x => Shamir.share params (p.1 x) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0) := by
      simp only [PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _
    change ((PMF.uniformOfFintype (Fin 1 → ZMod q)).bind fun c =>
        ((PMF.uniformOfFintype _).map fun rest => (c, rest)).map fun x =>
          let p := e_all.symm x
          let tab : Fin N → ZMod q := fun i =>
            match pick i with
            | some x => Shamir.share params (p.1 x) 0 i
            | none => p.2 i b
          decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0)) true = (q : ℝ≥0∞)⁻¹
    rw [hcomm, PMF.bind_apply]
    calc
      ∑' rest, (PMF.uniformOfFintype _ rest) *
          ((PMF.uniformOfFintype (Fin 1 → ZMod q)).map (fun c =>
            let p := e_all.symm (c, rest)
            let tab : Fin N → ZMod q := fun i =>
              match pick i with
              | some x => Shamir.share params (p.1 x) 0 i
              | none => p.2 i b
            decide (Shamir.reconstruct params T (fun i : T => tab i.1) = 0))) true
          = ∑' rest, (PMF.uniformOfFintype _ rest) * (q : ℝ≥0∞)⁻¹ :=
              tsum_congr fun rest => by rw [hconst rest]
      _ = (∑' rest, PMF.uniformOfFintype _ rest) * (q : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (q : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, one_mul]

/-! ### 3. Refutation of ANY Participant Simulator (`N = 3, t = 2, M = 2`) -/

/-- Exact finite-sum lower bound for the participant multiplicity gap (`B = 4`, `R ≥ 2`):
`(1 / R) * ∑ r : Fin R, (r / (4 R)) * (1 - r / (4 R))^2 ≥ 9 * (R - 1) / (128 * R)`. -/
theorem part_multiplicity_gap_sum_ge {R : ℕ} (hR : 2 ≤ R) :
    (9 * (R - 1 : ℝ)) / (128 * R) ≤
      (1 / (R : ℝ)) *
        ∑ r : Fin R,
          (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 -
      (1 / (R : ℝ)) *
        ∑ r : Fin R,
          (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 3 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin R,
      (9 : ℝ) / (64 * R) * (r.val : ℝ) ≤
        (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 -
          (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 3 := by
    intro r
    have hrlt : r.val < R := r.isLt
    have hrle : r.val ≤ 4 * R := by omega
    set x : ℝ := (r.val : ℝ) / (4 * R : ℝ)
    have hx_eq : (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) = 1 - x := by
      rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_ofNat]
      simp only [x]; field_simp
    rw [hx_eq, show (1 - x) ^ 2 - (1 - x) ^ 3 = x * (1 - x) ^ 2 by ring]
    have hx_le : x ≤ 1 / 4 := by
      simp only [x]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (r.val : ℝ) ≤ R := by exact_mod_cast le_of_lt hrlt
      linarith
    have hsq : (9 / 16 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
    calc
      (9 : ℝ) / (64 * R) * (r.val : ℝ) = x * (9 / 16 : ℝ) := by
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
    (9 * ((R : ℝ) - 1)) / (128 * R)
        = (1 / (R : ℝ)) * ((9 : ℝ) / (64 * R) * ((R : ℝ) * ((R : ℝ) - 1) / 2)) := by
          field_simp; ring
    _ = (1 / (R : ℝ)) * ∑ r : Fin R, (9 : ℝ) / (64 * R) * (r.val : ℝ) := by
          rw [← Finset.mul_sum, hsum_r]
    _ ≤ (1 / (R : ℝ)) *
          ∑ r : Fin R,
            ((((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 -
              (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 3) := by
          gcongr with r
          exact hterm r

private theorem prob_fst_not_blocked_four {α : Type*} [Fintype α] [Nonempty α]
    (R m : ℕ) [NeZero R] :
    ((PMF.uniformOfFintype ((Fin 4 × Fin R) × ((Fin m → Fin 4 × Fin R) × α))).map
      fun q => decide (∀ u : Fin m, ¬ ((q.2.1 u).1 = q.1.1 ∧ (q.2.1 u).2 < q.1.2))) true =
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ m := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  have hinner : ∀ p0 : Fin 4 × Fin R,
      ((PMF.uniformOfFintype ((Fin m → Fin 4 × Fin R) × α)).map
        (fun r => decide (∀ u : Fin m, ¬ ((r.1 u).1 = p0.1 ∧ (r.1 u).2 < p0.2)))) true =
      (((4 * R - p0.2.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ m := by
    intro ⟨b0, r0⟩
    have hfst :
        (PMF.uniformOfFintype ((Fin m → Fin 4 × Fin R) × α)).map
          (fun r => decide (∀ u : Fin m, ¬ ((r.1 u).1 = b0 ∧ (r.1 u).2 < r0))) =
        ((PMF.uniformOfFintype ((Fin m → Fin 4 × Fin R) × α)).map Prod.fst).map
          (fun f => decide (∀ u : Fin m, ¬ ((f u).1 = b0 ∧ (f u).2 < r0))) := by
      rw [PMF.map_comp]; rfl
    rw [hfst, PMF.uniformOfFintype_prod_map_fst]
    exact uniform_not_blocked_finset_prob b0 r0
  simp_rw [PMF.map_comp, Function.comp_def, hinner]
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h4R : ((4 * R : ℕ) : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h4R]
  have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    4 * ((4 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ *
          ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ m)
        = (4 * (4 : ℝ≥0∞)⁻¹) * ((R : ℝ≥0∞)⁻¹ *
            ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ m) := by ring
    _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ m := by
          rw [h4, one_mul]

private theorem part_prob_no_blocker2 (R : ℕ) [NeZero R] :
    ((PMF.uniformOfFintype ((Fin 5 → Fin 4) × (Fin 5 → Fin R))).map fun p =>
      decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) true =
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2 := by
  let e : (Fin 5 → Fin 4) × (Fin 5 → Fin R) ≃
      (Fin 4 × Fin R) × ((Fin 2 → Fin 4 × Fin R) × (Fin 2 → Fin 4 × Fin R)) :=
    { toFun := fun p =>
        ((p.1 0, p.2 0),
          ((fun j : Fin 2 => match j with | ⟨0, _⟩ => (p.1 1, p.2 1) | ⟨1, _⟩ => (p.1 3, p.2 3)),
           (fun j : Fin 2 => match j with | ⟨0, _⟩ => (p.1 2, p.2 2) | ⟨1, _⟩ => (p.1 4, p.2 4))))
      invFun := fun q =>
        (fun x : Fin 5 => match x with
          | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2.1 0).1 | ⟨2, _⟩ => (q.2.2 0).1
          | ⟨3, _⟩ => (q.2.1 1).1 | ⟨4, _⟩ => (q.2.2 1).1,
         fun x : Fin 5 => match x with
          | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2.1 0).2 | ⟨2, _⟩ => (q.2.2 0).2
          | ⟨3, _⟩ => (q.2.1 1).2 | ⟨4, _⟩ => (q.2.2 1).2)
      left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
      right_inv := fun ⟨⟨b0, r0⟩, ⟨f1, f2⟩⟩ => by
        ext
        · rfl
        · rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl }
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
  have hpred :
      ((fun p : (Fin 5 → Fin 4) × (Fin 5 → Fin R) =>
          decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) ∘
        e.symm) =
      fun q => decide (∀ u : Fin 2, ¬ ((q.2.1 u).1 = q.1.1 ∧ (q.2.1 u).2 < q.1.2)) := by
    funext ⟨⟨b0, r0⟩, ⟨f1, f2⟩⟩
    simp [e, Fin.forall_fin_two]
  rw [hpred]
  exact prob_fst_not_blocked_four R 2

private theorem part_prob_no_blocker3 (R : ℕ) [NeZero R] :
    ((PMF.uniformOfFintype ((Fin 5 → Fin 4) × (Fin 5 → Fin R))).map fun p =>
      decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
        ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0) ∧ ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) true =
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 3 := by
  let e : (Fin 5 → Fin 4) × (Fin 5 → Fin R) ≃
      (Fin 4 × Fin R) × ((Fin 3 → Fin 4 × Fin R) × (Fin 4 × Fin R)) :=
    { toFun := fun p =>
        ((p.1 0, p.2 0),
          ((fun j : Fin 3 => match j with
              | ⟨0, _⟩ => (p.1 1, p.2 1) | ⟨1, _⟩ => (p.1 2, p.2 2) | ⟨2, _⟩ => (p.1 3, p.2 3)),
            (p.1 4, p.2 4)))
      invFun := fun q =>
        (fun x : Fin 5 => match x with
          | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2.1 0).1 | ⟨2, _⟩ => (q.2.1 1).1
          | ⟨3, _⟩ => (q.2.1 2).1 | ⟨4, _⟩ => q.2.2.1,
         fun x : Fin 5 => match x with
          | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2.1 0).2 | ⟨2, _⟩ => (q.2.1 1).2
          | ⟨3, _⟩ => (q.2.1 2).2 | ⟨4, _⟩ => q.2.2.2)
      left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
      right_inv := fun ⟨⟨b0, r0⟩, ⟨f1, ⟨b4, r4⟩⟩⟩ => by
        ext
        · rfl
        · rfl
        · rename_i j; fin_cases j <;> rfl
        · rename_i j; fin_cases j <;> rfl
        · rfl
        · rfl }
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
  have hpred :
      ((fun p : (Fin 5 → Fin 4) × (Fin 5 → Fin R) =>
          decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0) ∧
            ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) ∘ e.symm) =
      fun q => decide (∀ u : Fin 3, ¬ ((q.2.1 u).1 = q.1.1 ∧ (q.2.1 u).2 < q.1.2)) := by
    funext ⟨⟨b0, r0⟩, ⟨f1, ⟨b4, r4⟩⟩⟩
    simp [e, Fin.forall_fin_succ]
  rw [hpred]
  exact prob_fst_not_blocked_four R 3

/-- **Case-2 Participant View Refutation of Theorems 1 & 2 (`N = 3, t = 2, M = 2`)**:
Even though `partSetsThreeHolders` and `partSetsTwoHolders` give `P_0` the **exact same** input
`{0, 1}`, equal set sizes `|S_i| = 2`, and **exact same** ideal output `I ∩ S_0 = {0}`, checking
whether `(0, h 0)` is returned to `P_0` in Step 4 (`main.tex:316`) distinguishes them by at least
`9 * (R - 1) / (128 * R) - 2 / q`. Therefore, for **any** participant simulator game `gSim`
depending solely on `(S_0, I ∩ S_0)`,
`9 * (R - 1) / (128 * R) - 2 / q ≤ Game.advantage gSim real_three + Game.advantage gSim real_two`
(hence `max ≥ 1 / 80` for `R ≥ 2, q ≥ 200`). -/
theorem refute_security_participant_multiplicity (q R : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hR : 2 ≤ R) (gSim : Game) :
    (9 * (R - 1 : ℝ)) / (128 * R) - 2 / (q : ℝ) ≤
      (Game.advantage gSim (part0Step4Experiment q R hq partSetsThreeHolders) : ℝ) +
      (Game.advantage gSim (part0Step4Experiment q R hq partSetsTwoHolders) : ℝ) := by
  let params := shamirParams q 3 2 (by decide) (by decide) hq
  -- Event A: `P_0` puts `0` AND (`P_1` puts `0` OR `P_2` puts `0`).
  let evA (h : Fin 5 → Fin 4) (H : Fin 5 → Fin R) : Prop :=
    ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ (¬ (h 2 = h 0 ∧ H 2 < H 0) ∨ ¬ (h 3 = h 0 ∧ H 3 < H 0))
  -- Event B: `P_0` puts `0` AND `P_1` puts `0`.
  let evB (h : Fin 5 → Fin 4) (H : Fin 5 → Fin R) : Prop :=
    ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
  -- Witness gap event `evGap`: `1` doesn't block `0`, `2` DOES block `0`, `3` doesn't block `0`.
  let evGap (h : Fin 5 → Fin 4) (H : Fin 5 → Fin R) : Prop :=
    ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ (h 2 = h 0 ∧ H 2 < H 0) ∧ ¬ (h 3 = h 0 ∧ H 3 < H 0)
  let μhH := PMF.uniformOfFintype ((Fin 5 → Fin 4) × (Fin 5 → Fin R))
  -- 1. Lower bound on `partSetsThreeHolders`: `Pr[evA] ≤ Pr[real_three]`.
  have hthree_ge :
      (μhH.map fun p => decide (evA p.1 p.2)) true ≤
        part0Step4Experiment q R hq partSetsThreeHolders true := by
    unfold part0Step4Experiment
    rw [show μhH = (PMF.uniformOfFintype (Fin 5 → Fin 4)).bind (fun h =>
        (PMF.uniformOfFintype (Fin 5 → Fin R)).map fun H => (h, H)) by
      dsimp only [μhH]; rw [← PMF.uniformOfFintype_prod]]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, Function.comp_def]
    refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
    rw [PMF.map_apply]
    refine tsum_le_tsum fun H => ?_
    by_cases hA : evA h H
    · simp only [decide_eq_true_eq.mpr hA, ↓reduceIte]
      have hall : ∀ p : (Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q),
          decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
            (fun i (_ : Fin 1) b => buildSubtableSingle h H
              (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (partSetsThreeHolders i) b) (0 : Fin 3)) = true := by
        intro p
        rw [decide_eq_true_eq]
        rcases hA.2 with h2 | h3
        · refine (aggregator_reconstructs_of_common_placement params _ (p.1 0)
            ({0, 1} : Finset (Fin 3)) (by simp [params]) (0 : Fin 1) (h 0) ?_).2 0 (by decide)
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 1} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right hA.1]
          · rw [Finset.mem_singleton.mp hi']
            refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 2} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right h2]
        · refine (aggregator_reconstructs_of_common_placement params _ (p.1 0)
            ({0, 2} : Finset (Fin 3)) (by simp [params]) (0 : Fin 1) (h 0) ?_).2 0 (by decide)
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 1} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right hA.1]
          · rw [Finset.mem_singleton.mp hi']
            refine buildSubtableSingle_of_some ?_
            change pickBinElement h H {0, 3} (h 0) = some 0
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_right h3]
      rw [show (fun p : (Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q) =>
            decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
              (fun i (_ : Fin 1) b => buildSubtableSingle h H
                (fun s => Shamir.share params (p.1 s) 0 i)
                (p.2 i) (partSetsThreeHolders i) b) (0 : Fin 3))) =
          Function.const _ true from funext hall,
        PMF.map_const, PMF.pure_apply_self, mul_one]
    · simp only [decide_eq_false_iff_not.mpr hA, Bool.true_eq_false, ↓reduceIte, zero_le]
  -- 2. Upper bound on `partSetsTwoHolders`: `Pr[real_two] ≤ Pr[evB] + 2 / q`.
  have htwo_le :
      part0Step4Experiment q R hq partSetsTwoHolders true ≤
        (μhH.map fun p => decide (evB p.1 p.2)) true + 2 * (q : ℝ≥0∞)⁻¹ := by
    unfold part0Step4Experiment
    have hsplit : ∀ (h : Fin 5 → Fin 4) (H : Fin 5 → Fin R),
        ((PMF.uniformOfFintype ((Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q))).map fun p =>
          decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
            (fun i (_ : Fin 1) b => buildSubtableSingle h H
              (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (partSetsTwoHolders i) b) (0 : Fin 3))) true ≤
        (if evB h H then (1 : ℝ≥0∞) else 0) + 2 * (q : ℝ≥0∞)⁻¹ := by
      intro h H
      by_cases hB : evB h H
      · rw [ite_eq_left hB]; exact (PMF.coe_le_one _ _).trans le_self_add
      · rw [ite_eq_right hB, zero_add]
        let μ := PMF.uniformOfFintype ((Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q))
        let pick : Fin 3 → Option (Fin 5) := fun i =>
          pickBinElement h H (partSetsTwoHolders i) (h 0)
        -- Only two 2-element coalitions contain party `0`: `T01 = {0, 1}` and `T02 = {0, 2}`.
        let bad01 (p : (Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q)) : Prop :=
          Shamir.reconstruct params ({0, 1} : Finset (Fin 3))
            (fun i => buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i.1)
              (p.2 i.1) (partSetsTwoHolders i.1) (h 0)) = 0
        let bad02 (p : (Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q)) : Prop :=
          Shamir.reconstruct params ({0, 2} : Finset (Fin 3))
            (fun i => buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i.1)
              (p.2 i.1) (partSetsTwoHolders i.1) (h 0)) = 0
        have hsub :
            (μ.map fun p =>
              decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
                (fun i (_ : Fin 1) b => buildSubtableSingle h H
                  (fun s => Shamir.share params (p.1 s) 0 i)
                  (p.2 i) (partSetsTwoHolders i) b) (0 : Fin 3))) true ≤
            (μ.map fun p => decide (bad01 p)) true + (μ.map fun p => decide (bad02 p)) true := by
          simp only [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hmem :
              ((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
                (fun i (_ : Fin 1) b => buildSubtableSingle h H
                  (fun s => Shamir.share params (p.1 s) 0 i)
                  (p.2 i) (partSetsTwoHolders i) b) (0 : Fin 3)
          · simp only [decide_eq_true_eq.mpr hmem, ↓reduceIte]
            have hT : ∃ T : Finset (Fin 3), (0 : Fin 3) ∈ T ∧ T.card = 2 ∧
                Shamir.reconstruct params T (fun i : T =>
                  buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i.1)
                    (p.2 i.1) (partSetsTwoHolders i.1) (h 0)) = 0 := by
              rw [mem_aggregatorValidIndexes_iff] at hmem
              simpa [params] using hmem
            obtain ⟨T, h0T, hTcard, hTrec⟩ := hT
            have hcases : T = {0, 1} ∨ T = {0, 2} := by
              have h12 : (T.erase 0).card = 1 := by
                rw [Finset.card_erase_of_mem h0T, hTcard]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h12
              have hyne : y ≠ 0 := by
                intro h0
                subst h0
                have : (0 : Fin 3) ∈ T.erase 0 := hy ▸ Finset.mem_singleton_self 0
                exact (Finset.mem_erase.mp this).1 rfl
              have hTeq : T = {0, y} := by
                ext z
                by_cases hz0 : z = 0
                · subst hz0; simp [h0T]
                · have : z ∈ T ↔ z ∈ T.erase 0 := by simp [hz0]
                  rw [this, hy]; simp [hz0]
              fin_cases y
              · exact absurd rfl hyne
              · left; exact hTeq
              · right; exact hTeq
            rcases hcases with rfl | rfl
            · have hb1 : bad01 p := hTrec
              simp [hb1]
            · have hb2 : bad02 p := hTrec
              simp [hb2]
          · simp only [decide_eq_false_iff_not.mpr hmem, Bool.true_eq_false, ↓reduceIte, zero_le]
        -- Bound `bad01` by `1 / q`: since `¬ evB h H`, either `P_0` picked `1` or `P_1` picked `2`.
        have hbad01 : (μ.map fun p => decide (bad01 p)) true = (q : ℝ≥0∞)⁻¹ := by
          dsimp only [bad01]
          simp_rw [buildSubtableSingle_eq_match]
          by_cases h1 : h 1 = h 0 ∧ H 1 < H 0
          · have hp0 : pick 0 = some 1 := by
              change pickBinElement h H {0, 1} (h 0) = some 1
              rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_left h1]
            have huniq : ∀ s, pick 0 = some s →
                ∀ i ∈ ({0, 1} : Finset (Fin 3)), i ≠ 0 → pick i ≠ some s := by
              intro s hs i hi hij hpi
              have hs1 : s = 1 := Option.some.inj (hs.symm.trans hp0)
              subst hs1
              have hi1 : i = 1 := by
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · exact absurd rfl hij
                · exact Finset.mem_singleton.mp hi'
              subst hi1
              have hmem1 : (1 : Fin 5) ∈ partSetsTwoHolders 1 := pickBinElement_mem hpi
              simp [partSetsTwoHolders] at hmem1
            convert pair_coalition_false_positive_eq (by decide) hq ({0, 1} : Finset (Fin 3))
              (h 0) pick 0 (by decide) huniq using 3
            funext p; congr 1; congr 1; congr 1; funext i
            dsimp only [pick]; cases pickBinElement h H (partSetsTwoHolders i.1) (h 0) <;> rfl
          · have h2 : h 2 = h 0 ∧ H 2 < H 0 := by
              by_contra h2'
              exact hB ⟨h1, h2'⟩
            have hp1 : pick 1 = some 2 := by
              change pickBinElement h H {0, 2} (h 0) = some 2
              rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_left h2]
            have huniq : ∀ s, pick 1 = some s →
                ∀ i ∈ ({0, 1} : Finset (Fin 3)), i ≠ 1 → pick i ≠ some s := by
              intro s hs i hi hij hpi
              have hs2 : s = 2 := Option.some.inj (hs.symm.trans hp1)
              subst hs2
              have hi0 : i = 0 := by
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · rfl
                · exact absurd (Finset.mem_singleton.mp hi') hij
              subst hi0
              have hmem0 : (2 : Fin 5) ∈ partSetsTwoHolders 0 := pickBinElement_mem hpi
              simp [partSetsTwoHolders] at hmem0
            convert pair_coalition_false_positive_eq (by decide) hq ({0, 1} : Finset (Fin 3))
              (h 0) pick 1 (by decide) huniq using 3
            funext p; congr 1; congr 1; congr 1; funext i
            dsimp only [pick]; cases pickBinElement h H (partSetsTwoHolders i.1) (h 0) <;> rfl
        -- Bound `bad02` by `1 / q`: `partSetsTwoHolders 2 = {3, 4}` is disjoint from `{0, 1}`!
        have hbad02 : (μ.map fun p => decide (bad02 p)) true = (q : ℝ≥0∞)⁻¹ := by
          dsimp only [bad02]
          simp_rw [buildSubtableSingle_eq_match]
          have huniq : ∀ s, pick 2 = some s →
              ∀ i ∈ ({0, 2} : Finset (Fin 3)), i ≠ 2 → pick i ≠ some s := by
            intro s hs i hi hij hpi
            have hi0 : i = 0 := by
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · rfl
              · exact absurd (Finset.mem_singleton.mp hi') hij
            subst hi0
            have hs2 : s ∈ partSetsTwoHolders 2 := pickBinElement_mem hs
            have hs0 : s ∈ partSetsTwoHolders 0 := pickBinElement_mem hpi
            fin_cases s <;> simp [partSetsTwoHolders] at hs2 hs0
          convert pair_coalition_false_positive_eq (by decide) hq ({0, 2} : Finset (Fin 3))
            (h 0) pick 2 (by decide) huniq using 3
          funext p; congr 1; congr 1; congr 1; funext i
          dsimp only [pick]; cases pickBinElement h H (partSetsTwoHolders i.1) (h 0) <;> rfl
        calc
          _ ≤ (μ.map fun p => decide (bad01 p)) true +
                (μ.map fun p => decide (bad02 p)) true := hsub
          _ = (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ := by rw [hbad01, hbad02]
          _ = 2 * (q : ℝ≥0∞)⁻¹ := by rw [two_mul]
    rw [show μhH = (PMF.uniformOfFintype (Fin 5 → Fin 4)).bind (fun h =>
        (PMF.uniformOfFintype (Fin 5 → Fin R)).map fun H => (h, H)) by
      dsimp only [μhH]; rw [← PMF.uniformOfFintype_prod]]
    calc
      ((PMF.uniformOfFintype (Fin 5 → Fin 4)).bind fun h =>
        (PMF.uniformOfFintype (Fin 5 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype
            ((Fin 5 → Fin 1 → ZMod q) × (Fin 3 → Fin 4 → ZMod q))).map fun p =>
              decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
                (fun i (_ : Fin 1) b => buildSubtableSingle h H
                  (fun s => Shamir.share params (p.1 s) 0 i)
                  (p.2 i) (partSetsTwoHolders i) b) (0 : Fin 3))) true
          ≤ ∑' h : Fin 5 → Fin 4, PMF.uniformOfFintype (Fin 5 → Fin 4) h *
              ∑' H : Fin 5 → Fin R, PMF.uniformOfFintype (Fin 5 → Fin R) H *
                ((if evB h H then (1 : ℝ≥0∞) else 0) + 2 * (q : ℝ≥0∞)⁻¹) := by
            simp only [PMF.bind_apply]
            refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
            refine tsum_le_tsum fun H => mul_le_mul_right (hsplit h H) _
      _ = (((PMF.uniformOfFintype (Fin 5 → Fin 4)).bind fun h =>
            (PMF.uniformOfFintype (Fin 5 → Fin R)).map fun H => (h, H)).map
            fun p => decide (evB p.1 p.2)) true + 2 * (q : ℝ≥0∞)⁻¹ := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              PMF.map_bind, PMF.map_comp, PMF.bind_apply, PMF.map_apply, Function.comp_def]
            congr 1
            refine tsum_congr fun h => congrArg _ (tsum_congr fun H => ?_)
            by_cases hc : evB h H
            · simp only [ite_eq_left hc, decide_eq_true_eq.mpr hc, ↓reduceIte, mul_one]
            · simp only [ite_eq_right hc, decide_eq_false_iff_not.mpr hc, Bool.true_eq_false,
                ↓reduceIte, mul_zero]
  -- 3. Disjoint decomposition `evB ∪ evGap = evA` and exact probability of `evGap`.
  have hdisj_sum :
      (μhH.map fun p => decide (evB p.1 p.2)) true +
        (μhH.map fun p => decide (evGap p.1 p.2)) true =
      (μhH.map fun p => decide (evA p.1 p.2)) true := by
    simp only [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨h, H⟩ _ => ?_
    by_cases h1 : h 1 = h 0 ∧ H 1 < H 0 <;>
      by_cases h2 : h 2 = h 0 ∧ H 2 < H 0 <;>
      by_cases h3 : h 3 = h 0 ∧ H 3 < H 0 <;>
      simp only [evA, evB, evGap, h1, h2, h3, not_true_eq_false, not_false_eq_true,
        and_true, and_false, or_true, or_false,
        decide_true, decide_false, ↓reduceIte, Bool.true_eq_false, add_zero, zero_add]
  -- Evaluate `Pr[evGap] = Pr[¬blk1 ∧ ¬blk3] - Pr[¬blk1 ∧ ¬blk2 ∧ ¬blk3]`.
  have hgap_part :
      (μhH.map fun p => decide (evGap p.1 p.2)) true +
        (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
          ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0) ∧ ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) true =
      (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
          ¬ (p.1 3 = p.1 0 ∧ p.2 3 < p.2 0))) true := by
    simp only [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨h, H⟩ _ => ?_
    by_cases h1 : h 1 = h 0 ∧ H 1 < H 0 <;>
      by_cases h2 : h 2 = h 0 ∧ H 2 < H 0 <;>
      by_cases h3 : h 3 = h 0 ∧ H 3 < H 0 <;>
      simp only [evGap, h1, h2, h3, not_true_eq_false, not_false_eq_true,
        and_true, and_false,
        decide_true, decide_false, ↓reduceIte, Bool.true_eq_false, add_zero, zero_add]
  -- Combine in `ℝ` and apply triangle inequality on `Game.advantage`.
  have hsum_toReal : ∀ e : ℕ,
      (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ e).toReal) =
      (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ e := by
    intro e
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
      ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
          (by exact_mod_cast (show 4 * R ≠ 0 by omega))))]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hgap_r :
      (9 * (R - 1 : ℝ)) / (128 * R) ≤ ((μhH.map fun p => decide (evGap p.1 p.2)) true).toReal := by
    have h1 := congrArg ENNReal.toReal hgap_part
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      part_prob_no_blocker2 R, part_prob_no_blocker3 R, hsum_toReal 2, hsum_toReal 3] at h1
    linarith [part_multiplicity_gap_sum_ge hR]
  have hdisj_r := congrArg ENNReal.toReal hdisj_sum
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hdisj_r
  have h3_r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hthree_ge
  have hne2 : (μhH.map fun p => decide (evB p.1 p.2)) true + 2 * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (by norm_num)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast (show q ≠ 0 by omega)))⟩
  have h2_r := ENNReal.toReal_mono hne2 htwo_le
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hne2).1 (ENNReal.add_ne_top.mp hne2).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv] at h2_r
  let g3 := part0Step4Experiment q R hq partSetsThreeHolders
  let g2 := part0Step4Experiment q R hq partSetsTwoHolders
  have htri :
      (Game.advantage g3 g2 : ℝ) ≤ (Game.advantage gSim g3 : ℝ) + (Game.advantage gSim g2 : ℝ) := by
    have h := Game.advantage_triangle g3 gSim g2
    rw [Game.advantage_comm g3 gSim] at h
    exact_mod_cast h
  have habs : (Game.succProbability g3 : ℝ) - (Game.succProbability g2 : ℝ) ≤
      (Game.advantage g3 g2 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  simp only [Game.coe_succProbability] at habs
  linarith

/-! ### 4. Direct Refutation of the Paper's Simulator `SIM_{P_0}` (`main.tex:384`) at `N = t = 2` -/

/-- Two-party sets `S_0 = {0, 1}`, `S_1 = {0, 2}` on `Fin 3` (`N = t = 2, M = 2`,
`I ∩ S_0 = {0}`). -/
def twoPartySets : Fin 2 → Finset (Fin 3)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}

/-- The paper's explicit participant simulator `SIM_{P_0}` (`main.tex:384`) on sub-table `0` for
`N = t = 2, M = 2`: identifies `(0, h 0)` as a reconstructed index iff `P_0` itself places `0` in
its own `Shares_0` table (ignoring whether `P_1` also placed `0`). -/
noncomputable def authorsSimP0TwoPartyExperiment (R : ℕ) [NeZero R] : Game :=
  (PMF.uniformOfFintype (Fin 3 → Fin 4)).bind fun h =>
    (PMF.uniformOfFintype (Fin 3 → Fin R)).map fun H =>
      decide (pickBinElement h H (twoPartySets 0) (h 0) = some 0)

/-- The real Step-4 view of `P_0` on sub-table `0` for `N = t = 2, M = 2` (`main.tex:316`). -/
noncomputable def realP0TwoPartyExperiment (q R : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 2 < q) : Game :=
  let params := shamirParams q 2 2 (by decide) le_rfl hq
  (PMF.uniformOfFintype (Fin 3 → Fin 4)).bind fun h =>
    (PMF.uniformOfFintype (Fin 3 → Fin R)).bind fun H =>
      (PMF.uniformOfFintype ((Fin 3 → Fin 1 → ZMod q) × (Fin 2 → Fin 4 → ZMod q))).map fun p =>
        let tables : Fin 2 → Fin 1 → Fin 4 → ZMod q := fun i _ b =>
          buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i)
            (p.2 i) (twoPartySets i) b
        decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params tables (0 : Fin 2))

/-- **Direct Refutation of the Paper's Explicit Participant Simulator (`main.tex:384`)**:
Even in the minimal two-party case `N = t = 2, M = 2`, the authors' claimed simulator `SIM_{P_0}`
is separated from `P_0`'s real Step-4 view by at least `3 * (R - 1) / (32 * R) - 1 / q`
(`≥ 1 / 40` for `R ≥ 2, q ≥ 100`), refuting the proof claim *"These indexes will be
indistinguishable with the `VIEW` of `P_i` as they will be identical"* (`main.tex:384`). -/
theorem refute_authors_participant_simulator (q R : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 2 < q) (hR : 2 ≤ R) :
    (3 * (R - 1 : ℝ)) / (32 * R) - 1 / (q : ℝ) ≤
      (Game.advantage (authorsSimP0TwoPartyExperiment R)
        (realP0TwoPartyExperiment q R hq) : ℝ) := by
  let params := shamirParams q 2 2 (by decide) le_rfl hq
  let μhH := PMF.uniformOfFintype ((Fin 3 → Fin 4) × (Fin 3 → Fin R))
  -- Exact probability of `authorsSim`: `Pr[¬blk1]`.
  have hsim_eq :
      authorsSimP0TwoPartyExperiment R true =
        (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0))) true := by
    unfold authorsSimP0TwoPartyExperiment
    rw [show μhH = (PMF.uniformOfFintype (Fin 3 → Fin 4)).bind (fun h =>
        (PMF.uniformOfFintype (Fin 3 → Fin R)).map fun H => (h, H)) by
      dsimp only [μhH]; rw [← PMF.uniformOfFintype_prod]]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (fun ν : PMF Bool => ν true)
      (congrArg (PMF.bind (PMF.uniformOfFintype (Fin 3 → Fin 4)))
        (funext fun h => congrArg (fun g => PMF.map g (PMF.uniformOfFintype (Fin 3 → Fin R)))
          (funext fun H => ?_)))
    change decide (pickBinElement h H {0, 1} (h 0) = some 0) = decide (¬ (h 1 = h 0 ∧ H 1 < H 0))
    rw [pickBinElement_pair_zero_at_zero h H (by decide)]
    by_cases hc : h 1 = h 0 ∧ H 1 < H 0 <;> simp [hc]
  -- Upper bound on `realP0TwoPartyExperiment`: `Pr[¬blk1 ∧ ¬blk2] + 1 / q`.
  have hreal_le :
      realP0TwoPartyExperiment q R hq true ≤
        (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
          ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) true + (q : ℝ≥0∞)⁻¹ := by
    unfold realP0TwoPartyExperiment
    have hsplit : ∀ (h : Fin 3 → Fin 4) (H : Fin 3 → Fin R),
        ((PMF.uniformOfFintype ((Fin 3 → Fin 1 → ZMod q) × (Fin 2 → Fin 4 → ZMod q))).map fun p =>
          decide (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
            (fun i (_ : Fin 1) b => buildSubtableSingle h H
              (fun s => Shamir.share params (p.1 s) 0 i)
              (p.2 i) (twoPartySets i) b) (0 : Fin 2))) true ≤
        (if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) then (1 : ℝ≥0∞) else 0) +
          (q : ℝ≥0∞)⁻¹ := by
      intro h H
      by_cases hgood : ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
      · rw [ite_eq_left hgood]; exact (PMF.coe_le_one _ _).trans le_self_add
      · rw [ite_eq_right hgood, zero_add]
        let pick : Fin 2 → Option (Fin 3) := fun i => pickBinElement h H (twoPartySets i) (h 0)
        have honly_univ : ∀ p : (Fin 3 → Fin 1 → ZMod q) × (Fin 2 → Fin 4 → ZMod q),
            (((0 : Fin 1), h 0) ∈ aggregatorValidIndexes params
              (fun i (_ : Fin 1) b => buildSubtableSingle h H
                (fun s => Shamir.share params (p.1 s) 0 i)
                (p.2 i) (twoPartySets i) b) (0 : Fin 2)) ↔
            Shamir.reconstruct params Finset.univ (fun i : (Finset.univ : Finset (Fin 2)) =>
              buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i.1)
                (p.2 i.1) (twoPartySets i.1) (h 0)) = 0 := by
          intro p
          rw [mem_aggregatorValidIndexes_iff]
          constructor
          · rintro ⟨T, _, hcard, hrec⟩
            have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa [params] using hcard)
            subst hTu; exact hrec
          · intro hrec
            exact ⟨Finset.univ, Finset.mem_univ _, by simp [params], hrec⟩
        simp_rw [honly_univ, buildSubtableSingle_eq_match]
        by_cases h1 : h 1 = h 0 ∧ H 1 < H 0
        · have hp0 : pick 0 = some 1 := by
            change pickBinElement h H {0, 1} (h 0) = some 1
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_left h1]
          have huniq : ∀ s, pick 0 = some s →
              ∀ i ∈ (Finset.univ : Finset (Fin 2)), i ≠ 0 → pick i ≠ some s := by
            intro s hs i _ hij hpi
            have hs1 : s = 1 := Option.some.inj (hs.symm.trans hp0)
            subst hs1
            have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hij; rfl]
            subst hi1
            have hmem := pickBinElement_mem hpi
            simp [twoPartySets] at hmem
          exact le_of_eq (by
            convert pair_coalition_false_positive_eq le_rfl hq Finset.univ
              (h 0) pick 0 (Finset.mem_univ _) huniq using 3
            funext p; congr 1; congr 1; congr 1; funext i
            dsimp only [pick]; cases pickBinElement h H (twoPartySets i.1) (h 0) <;> rfl)
        · have h2 : h 2 = h 0 ∧ H 2 < H 0 := by
            by_contra h2'; exact hgood ⟨h1, h2'⟩
          have hp1 : pick 1 = some 2 := by
            change pickBinElement h H {0, 2} (h 0) = some 2
            rw [pickBinElement_pair_zero_at_zero h H (by decide), ite_eq_left h2]
          have huniq : ∀ s, pick 1 = some s →
              ∀ i ∈ (Finset.univ : Finset (Fin 2)), i ≠ 1 → pick i ≠ some s := by
            intro s hs i _ hij hpi
            have hs2 : s = 2 := Option.some.inj (hs.symm.trans hp1)
            subst hs2
            have hi0 : i = 0 := by fin_cases i <;> [rfl; exact absurd rfl hij]
            subst hi0
            have hmem := pickBinElement_mem hpi
            simp [twoPartySets] at hmem
          exact le_of_eq (by
            convert pair_coalition_false_positive_eq le_rfl hq Finset.univ
              (h 0) pick 1 (Finset.mem_univ _) huniq using 3
            funext p; congr 1; congr 1; congr 1; funext i
            dsimp only [pick]; cases pickBinElement h H (twoPartySets i.1) (h 0) <;> rfl)
    rw [show μhH = (PMF.uniformOfFintype (Fin 3 → Fin 4)).bind (fun h =>
        (PMF.uniformOfFintype (Fin 3 → Fin R)).map fun H => (h, H)) by
      dsimp only [μhH]; rw [← PMF.uniformOfFintype_prod]]
    calc
      _ ≤ ∑' h : Fin 3 → Fin 4, PMF.uniformOfFintype (Fin 3 → Fin 4) h *
            ∑' H : Fin 3 → Fin R, PMF.uniformOfFintype (Fin 3 → Fin R) H *
              ((if ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0) then (1 : ℝ≥0∞) else 0) +
                (q : ℝ≥0∞)⁻¹) := by
          simp only [PMF.bind_apply]
          refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
          refine tsum_le_tsum fun H => mul_le_mul_right (hsplit h H) _
      _ = (((PMF.uniformOfFintype (Fin 3 → Fin 4)).bind fun h =>
            (PMF.uniformOfFintype (Fin 3 → Fin R)).map fun H => (h, H)).map
            fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
              ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) true + (q : ℝ≥0∞)⁻¹ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.map_bind, PMF.map_comp, PMF.bind_apply, PMF.map_apply, Function.comp_def]
          congr 1
          refine tsum_congr fun h => congrArg _ (tsum_congr fun H => ?_)
          by_cases hc : ¬ (h 1 = h 0 ∧ H 1 < H 0) ∧ ¬ (h 2 = h 0 ∧ H 2 < H 0)
          · simp only [ite_eq_left hc, decide_eq_true_eq.mpr hc, ↓reduceIte, mul_one]
          · simp only [ite_eq_right hc, decide_eq_false_iff_not.mpr hc, Bool.true_eq_false,
              ↓reduceIte, mul_zero]
  -- Exact probabilities on `Fin 3 → Fin 4 × Fin R` for `m = 1` and `m = 2`.
  have hprob1 :
      (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0))) true =
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 1 := by
    let e : (Fin 3 → Fin 4) × (Fin 3 → Fin R) ≃
        (Fin 4 × Fin R) × ((Fin 1 → Fin 4 × Fin R) × (Fin 4 × Fin R)) :=
      { toFun := fun p => ((p.1 0, p.2 0), ((fun _ => (p.1 1, p.2 1)), (p.1 2, p.2 2)))
        invFun := fun q =>
          (fun x : Fin 3 => match x with
            | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2.1 0).1 | ⟨2, _⟩ => q.2.2.1,
           fun x : Fin 3 => match x with
            | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2.1 0).2 | ⟨2, _⟩ => q.2.2.2)
        left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
        right_inv := fun ⟨⟨b0, r0⟩, ⟨f1, ⟨b2, r2⟩⟩⟩ => by
          ext
          · rfl
          · rfl
          · rename_i j; fin_cases j; rfl
          · rename_i j; fin_cases j; rfl
          · rfl
          · rfl }
    rw [show μhH = PMF.uniformOfFintype _ from rfl, ← PMF.uniformOfFintype_map_equiv e.symm,
      PMF.map_comp]
    have hpred :
        ((fun p : (Fin 3 → Fin 4) × (Fin 3 → Fin R) =>
            decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0))) ∘ e.symm) =
        fun q => decide (∀ u : Fin 1, ¬ ((q.2.1 u).1 = q.1.1 ∧ (q.2.1 u).2 < q.1.2)) := by
      funext ⟨⟨b0, r0⟩, ⟨f1, ⟨b2, r2⟩⟩⟩
      simp [e]
    rw [hpred]
    exact prob_fst_not_blocked_four R 1
  have hprob2 :
      (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
        ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) true =
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2 := by
    let e : (Fin 3 → Fin 4) × (Fin 3 → Fin R) ≃ (Fin 4 × Fin R) × (Fin 2 → Fin 4 × Fin R) :=
      { toFun := fun p =>
          ((p.1 0, p.2 0),
            fun j : Fin 2 => match j with | ⟨0, _⟩ => (p.1 1, p.2 1) | ⟨1, _⟩ => (p.1 2, p.2 2))
        invFun := fun q =>
          (fun x : Fin 3 => match x with
            | ⟨0, _⟩ => q.1.1 | ⟨1, _⟩ => (q.2 0).1 | ⟨2, _⟩ => (q.2 1).1,
           fun x : Fin 3 => match x with
            | ⟨0, _⟩ => q.1.2 | ⟨1, _⟩ => (q.2 0).2 | ⟨2, _⟩ => (q.2 1).2)
        left_inv := fun ⟨h, H⟩ => by ext x <;> fin_cases x <;> rfl
        right_inv := fun ⟨⟨b0, r0⟩, f⟩ => by
          ext
          · rfl
          · rfl
          · rename_i j; fin_cases j <;> rfl
          · rename_i j; fin_cases j <;> rfl }
    rw [show μhH = PMF.uniformOfFintype _ from rfl, ← PMF.uniformOfFintype_map_equiv e.symm,
      PMF.map_comp]
    have hpred :
        ((fun p : (Fin 3 → Fin 4) × (Fin 3 → Fin R) =>
            decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧ ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) ∘
          e.symm) =
        fun q => decide (∀ u : Fin 2, ¬ ((q.2 u).1 = q.1.1 ∧ (q.2 u).2 < q.1.2)) := by
      funext ⟨⟨b0, r0⟩, f⟩
      simp [e, Fin.forall_fin_two]
    rw [hpred, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
    have hinner : ∀ p0 : Fin 4 × Fin R,
        ((PMF.uniformOfFintype (Fin 2 → Fin 4 × Fin R)).map
          (fun f => decide (∀ u : Fin 2, ¬ ((f u).1 = p0.1 ∧ (f u).2 < p0.2)))) true =
        (((4 * R - p0.2.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2 := fun ⟨b0, r0⟩ =>
      uniform_not_blocked_finset_prob b0 r0
    simp_rw [PMF.map_comp, Function.comp_def, hinner]
    rw [tsum_fintype, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h4R : ((4 * R : ℕ) : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [h4R]
    have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    calc
      4 * ((4 : ℝ≥0∞)⁻¹ * (R : ℝ≥0∞)⁻¹ *
            ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2)
          = (4 * (4 : ℝ≥0∞)⁻¹) * ((R : ℝ≥0∞)⁻¹ *
              ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2) := by ring
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ 2 := by
            rw [h4, one_mul]
  -- Convert to `ℝ` and bound the sum `∑ (1 - x) - (1 - x)^2 = ∑ x(1 - x) ≥ (3/4) ∑ x`.
  have hsum_toReal : ∀ e : ℕ,
      (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ≥0∞) / (4 * R : ℕ)) ^ e).toReal) =
      (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ e := by
    intro e
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
      ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
          (by exact_mod_cast (show 4 * R ≠ 0 by omega))))]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hsim_r :
      (Game.succProbability (authorsSimP0TwoPartyExperiment R) : ℝ) =
        (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 1 := by
    rw [Game.coe_succProbability, hsim_eq, hprob1, hsum_toReal 1]
  have hreal_r :
      (Game.succProbability (realP0TwoPartyExperiment q R hq) : ℝ) ≤
        (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 +
          1 / (q : ℝ) := by
    have hne : (μhH.map fun p => decide (¬ (p.1 1 = p.1 0 ∧ p.2 1 < p.2 0) ∧
        ¬ (p.1 2 = p.1 0 ∧ p.2 2 < p.2 0))) true + (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
        ENNReal.inv_ne_top.mpr (by exact_mod_cast (show q ≠ 0 by omega))⟩
    have hto := ENNReal.toReal_mono hne hreal_le
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hne).1 (ENNReal.add_ne_top.mp hne).2,
      hprob2, hsum_toReal 2, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hto
    simpa [Game.coe_succProbability] using hto
  have hgap_sum :
      (3 * (R - 1 : ℝ)) / (32 * R) ≤
        (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 1 -
        (1 / (R : ℝ)) * ∑ r : Fin R, (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 := by
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin R,
        (3 : ℝ) / (16 * R) * (r.val : ℝ) ≤
          (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 1 -
            (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2 := by
      intro r
      have hrlt : r.val < R := r.isLt
      have hrle : r.val ≤ 4 * R := by omega
      set x : ℝ := (r.val : ℝ) / (4 * R : ℝ)
      have hx_eq : (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) = 1 - x := by
        rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_ofNat]
        simp only [x]; field_simp
      rw [hx_eq, show (1 - x) ^ 1 - (1 - x) ^ 2 = x * (1 - x) by ring]
      have hx_le : x ≤ 1 / 4 := by
        simp only [x]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (r.val : ℝ) ≤ R := by exact_mod_cast le_of_lt hrlt
        linarith
      calc
        (3 : ℝ) / (16 * R) * (r.val : ℝ) = x * (3 / 4 : ℝ) := by
          simp only [x]; field_simp; ring
        _ ≤ x * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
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
      (3 * ((R : ℝ) - 1)) / (32 * R)
          = (1 / (R : ℝ)) * ((3 : ℝ) / (16 * R) * ((R : ℝ) * ((R : ℝ) - 1) / 2)) := by
            field_simp; ring
      _ = (1 / (R : ℝ)) * ∑ r : Fin R, (3 : ℝ) / (16 * R) * (r.val : ℝ) := by
            rw [← Finset.mul_sum, hsum_r]
      _ ≤ (1 / (R : ℝ)) *
            ∑ r : Fin R,
              ((((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 1 -
                (((4 * R - r.val : ℕ) : ℝ) / (4 * R : ℕ)) ^ 2) := by
            gcongr with r
            exact hterm r
  rw [Game.coe_advantage]
  have habs := le_abs_self
    ((Game.succProbability (authorsSimP0TwoPartyExperiment R) : ℝ) -
      (Game.succProbability (realP0TwoPartyExperiment q R hq) : ℝ))
  linarith

/-! ### 5. Standing-Hypothesis Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness confirming all hypotheses of both participant-view refutations are
simultaneously satisfied on concrete prime field `q = 211`, ordering range `R = 2`, with strictly
positive separation bounds (`> 1 / 40`) and identical `P_0` input and ideal output. -/
theorem participant_refutation_nonvacuity :
    ∃ (q R : ℕ) (_ : Fact q.Prime) (_ : NeZero R),
      3 < q ∧ 2 ≤ R ∧
      (∀ i : Fin 3, (partSetsThreeHolders i).card = 2) ∧
      (∀ i : Fin 3, (partSetsTwoHolders i).card = 2) ∧
      partSetsThreeHolders 0 = partSetsTwoHolders 0 ∧
      participantOutput 2 partSetsThreeHolders 0 = participantOutput 2 partSetsTwoHolders 0 ∧
      (1 / 40 : ℝ) < (9 * (R - 1 : ℝ)) / (128 * R) - 2 / (q : ℝ) ∧
      (1 / 40 : ℝ) < (3 * (R - 1 : ℝ)) / (32 * R) - 1 / (q : ℝ) := by
  have : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  refine ⟨211, 2, inferInstance, inferInstance, by omega, by omega,
    partSets_same_p0_input_output.1, partSets_same_p0_input_output.2.1,
    partSets_same_p0_input_output.2.2.1, partSets_same_p0_input_output.2.2.2.2.2,
    by norm_num, by norm_num⟩

end Papers.arxiv_2510_12045
