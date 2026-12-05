module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticHashCompressWitness
public import Papers.arxiv_2512_09374.ReachabilityCatalyticOracle
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Catalytic Derandomization of Reachability Isolation (`log2.tex`)

This module combines the compiled unambiguous oracle `reachOracle_spec`
(`ReachabilityCatalyticOracle.lean`), the catalytic hash-compression engine
`CatalyticHashCompressCompile` / `CatalyticHashCompressWitness`, and `reach_goodhash_lemma`
(`ReachabilityCatalyticCore.lean`) to prove all main results of `log2.tex`:

* **`lemma_check_of_constructible` / `lemma_check`** (`Lemma \ref{lemma:check}`,
  `log2.tex:132-138`):
  native `CatalyticOracleTM` in `CTISP[poly(n), log n, log^{2-α} n]^{UTISP[poly(n), log^{1+α} n]}`
  computing `⌈ℓ/Δ⌉` hash seeds whose `reachWeightV` is min-isolating for the layered digraph.
* **`thm_nl_of_constructible` / `thm_nl`** (`Theorem \ref{thm:nl}`, `log2.tex:117-123`):
  `NL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UTISP[poly(n), log^{1+α} n]}` for all `α ∈ [0, 1/2]`.
* **`cor_nl`** (`Corollary \ref{cor:nl}`, `log2.tex:163-182`):
  1. `NL ⊆ CTISP[poly(n), log n, log² n] ↔ UL ⊆ CTISP[poly(n), log n, log² n]`.
  2. `NL ⊆ CSPACE[log n, log² n] ↔ UL ⊆ CSPACE[log n, log² n]`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

/-! ### 1. Block-System Monotonicity, Base Isolation, and Density Estimates -/

section ReachHelpers

private theorem isMinIsolatingBlocks_mono {G : RectLayeredDigraph}
    {w : Fin (G.depth + 1) × Fin G.width → ℕ} {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂)
    (h : IsMinIsolatingBlocks G w i₂) : IsMinIsolatingBlocks G w i₁ := by
  intro q a b ha hb
  set k := i₂ - i₁
  have hpow : 2 ^ i₂ = 2 ^ k * 2 ^ i₁ := by rw [← pow_add, Nat.sub_add_cancel hle]
  have hq : q / 2 ^ k * 2 ^ k ≤ q := Nat.div_mul_le_self q (2 ^ k)
  have hq' : q + 1 ≤ (q / 2 ^ k + 1) * 2 ^ k := by
    have := Nat.lt_div_mul_add (a := q) (b := 2 ^ k) (Nat.pow_pos two_pos)
    rw [Nat.add_mul, one_mul]; omega
  refine h (q / 2 ^ k) a b ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · calc q / 2 ^ k * 2 ^ i₂ = q / 2 ^ k * 2 ^ k * 2 ^ i₁ := by rw [hpow, Nat.mul_assoc]
      _ ≤ q * 2 ^ i₁ := Nat.mul_le_mul_right _ hq
      _ ≤ a.1.val := ha.1
  · calc a.1.val ≤ (q + 1) * 2 ^ i₁ := ha.2
      _ ≤ (q / 2 ^ k + 1) * 2 ^ k * 2 ^ i₁ := Nat.mul_le_mul_right _ hq'
      _ = (q / 2 ^ k + 1) * 2 ^ i₂ := by rw [hpow, Nat.mul_assoc]
  · calc q / 2 ^ k * 2 ^ i₂ = q / 2 ^ k * 2 ^ k * 2 ^ i₁ := by rw [hpow, Nat.mul_assoc]
      _ ≤ q * 2 ^ i₁ := Nat.mul_le_mul_right _ hq
      _ ≤ b.1.val := hb.1
  · calc b.1.val ≤ (q + 1) * 2 ^ i₁ := hb.2
      _ ≤ (q / 2 ^ k + 1) * 2 ^ k * 2 ^ i₁ := Nat.mul_le_mul_right _ hq'
      _ = (q / 2 ^ k + 1) * 2 ^ i₂ := by rw [hpow, Nat.mul_assoc]

/-- Full-depth block isolation (`blockExp = ℓ` with `G.depth = 2 ^ ℓ`) implies global pairwise
min-isolation (`IsMinIsolatingPair`) on `G.toLayeredDigraph`. -/
theorem isMinIsolating_of_blocks_depth {G : RectLayeredDigraph}
    {w : Fin (G.depth + 1) × Fin G.width → ℕ} {ℓ : ℕ} (hd : G.depth = 2 ^ ℓ)
    (h : IsMinIsolatingBlocks G w ℓ) :
    ∀ a b : Fin (G.depth + 1) × Fin G.width, IsMinIsolatingPair G.toLayeredDigraph w a b :=
  (isMinIsolatingBlocks_top_iff hd w).mp h

private theorem reachWeightV_append_mod (G : RectLayeredDigraph) (Δ r : ℕ) (hs : List ℕ)
    (seed : ℕ) :
    let m := G.numVertices
    let p := cwPrime m r
    let M := cwSeedSpace m r
    let seed' := ((seed % M) / p) * p + (seed % M) % p
    reachWeightV G Δ r (hs ++ [seed]) = reachWeightV G Δ r (hs ++ [seed']) := by
  intro m p M seed'
  have hmod : seed' = seed % M := by
    dsimp only [seed']; rw [Nat.mul_comm, Nat.div_add_mod]
  funext v
  rw [reachWeightV_eq, reachWeightV_eq, reachWeight_eq, reachWeight_eq]
  dsimp only
  simp only [List.length_append, List.length_singleton]
  split_ifs with h
  · rfl
  · congr 1
    set idx := (layerLevel v.1.val - 1) / Δ
    by_cases hlt : idx < hs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · by_cases heq : idx = hs.length
      · rw [heq]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [cwHashBits_eq]
        dsimp only [M] at hmod
        rw [hmod]
        dsimp only [cwSeedSpace_eq]
        dsimp only [m]
        simp only [Nat.mod_mod]
      · have hgt : hs.length + 1 ≤ idx := by omega
        have h1 : (hs ++ [seed])[idx]? = none := List.getElem?_eq_none (by simp; omega)
        have h2 : (hs ++ [seed'])[idx]? = none := List.getElem?_eq_none (by simp; omega)
        simp [List.getD_eq_getElem?_getD, h1, h2]

private theorem reach_cwSeedSpace_and_ratio {k : ℕ} {State : Type} [Fintype State]
    (c n Δ : ℕ) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let L0 := Nat.log2 n + 1
    let cHash := 120 * D * R + 220
    let b := cHash * L0
    let vB := vertexBound (k := k) (radix D n)
    let ℓ := Nat.log2 vB + 1
    let depth := 2 ^ ℓ
    let numV := (depth + 1) * (vB + 1)
    let r := (numV + 1) ^ 7
    Δ ≤ ℓ →
    cwSeedSpace numV r ≤ 2 ^ b ∧ 2 * (Δ * numV ^ 4) * 2 ^ L0 ≤ r := by
  intro D R L0 cHash b vB ℓ depth numV r hΔℓ
  have hD4 : 4 ≤ D := by unfold D radixExponent; omega
  have hR1 : 1 ≤ R := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hDR4 : 4 ≤ D * R := (by omega : 4 ≤ 4 * 1).trans (Nat.mul_le_mul hD4 hR1)
  have hvB_eq : vB = (n + 2) ^ (D * R) := vertexBound_eq_pow D n
  have hL0_pos : 1 ≤ L0 := Nat.succ_pos _
  have hlt1 : n + 2 ≤ 2 ^ (2 * L0) := by
    have h0 : n < 2 ^ L0 := Nat.lt_log2_self
    have h1 : 2 ≤ 2 ^ L0 := Nat.pow_le_pow_right two_pos hL0_pos
    rw [two_mul, pow_add]; nlinarith
  have hvB_le : vB ≤ 2 ^ (2 * D * R * L0) := by
    rw [hvB_eq]
    calc (n + 2) ^ (D * R) ≤ (2 ^ (2 * L0)) ^ (D * R) := Nat.pow_le_pow_left hlt1 _
      _ = 2 ^ (2 * D * R * L0) := by rw [← pow_mul]; congr 1; ring
  have hpow1 : 1 ≤ 2 ^ (2 * D * R * L0) := Nat.one_le_two_pow
  have hdep_le : depth ≤ 2 ^ (2 + 2 * D * R * L0) := by
    have h1 : depth ≤ 2 * (vB + 1) := by
      dsimp only [depth, ℓ]
      by_cases h0 : vB = 0
      · simp [h0]
      · rw [pow_succ']; have := Nat.log2_self_le h0; omega
    rw [pow_add, show (2 ^ 2 : ℕ) = 4 by decide]; omega
  have hnum_le : numV ≤ 2 ^ (4 + 4 * D * R * L0) := by
    have h1 : depth + 1 ≤ 5 * 2 ^ (2 * D * R * L0) := by
      rw [pow_add, show (2 ^ 2 : ℕ) = 4 by decide] at hdep_le; omega
    have h2 : vB + 1 ≤ 2 * 2 ^ (2 * D * R * L0) := by omega
    calc numV = (depth + 1) * (vB + 1) := rfl
      _ ≤ (5 * 2 ^ (2 * D * R * L0)) * (2 * 2 ^ (2 * D * R * L0)) := Nat.mul_le_mul h1 h2
      _ = 10 * (2 ^ (2 * D * R * L0) * 2 ^ (2 * D * R * L0)) := by ring
      _ ≤ 16 * 2 ^ (4 * D * R * L0) := by
          rw [← pow_add, show 2 * D * R * L0 + 2 * D * R * L0 = 4 * D * R * L0 by ring]
          exact Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (4 + 4 * D * R * L0) := by rw [pow_add]; norm_num
  have hpow4 : 1 ≤ 2 ^ (4 + 4 * D * R * L0) := Nat.one_le_two_pow
  have hr_le : r ≤ 2 ^ (35 + 28 * D * R * L0) := by
    have h1 : numV + 1 ≤ 2 ^ (5 + 4 * D * R * L0) := by
      have : 2 ^ (5 + 4 * D * R * L0) = 2 * 2 ^ (4 + 4 * D * R * L0) := by
        rw [show 5 + 4 * D * R * L0 = (4 + 4 * D * R * L0) + 1 by omega, pow_succ']
      omega
    calc r = (numV + 1) ^ 7 := rfl
      _ ≤ (2 ^ (5 + 4 * D * R * L0)) ^ 7 := Nat.pow_le_pow_left h1 7
      _ = 2 ^ (35 + 28 * D * R * L0) := by rw [← pow_mul]; congr 1; ring
  have hr2_le : r ^ 2 ≤ 2 ^ (70 + 56 * D * R * L0) := by
    calc r ^ 2 ≤ (2 ^ (35 + 28 * D * R * L0)) ^ 2 := Nat.pow_le_pow_left hr_le 2
      _ = 2 ^ (70 + 56 * D * R * L0) := by rw [← pow_mul]; congr 1; ring
  have hnum_le_r : numV ≤ r :=
    (Nat.le_succ numV).trans (Nat.le_self_pow (by decide) (numV + 1))
  have hr_le_r2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
  have hpb_le : cwPrimeBase numV r ≤ 2 ^ (72 + 56 * D * R * L0) := by
    have h1 : cwPrimeBase numV r ≤ r ^ 2 + numV + 2 := by dsimp only [cwPrimeBase_eq]; omega
    have h2 : 2 ≤ 2 ^ (70 + 56 * D * R * L0) :=
      show 2 ^ 1 ≤ 2 ^ (70 + 56 * D * R * L0) from
        Nat.pow_le_pow_right two_pos (Nat.le_add_right_of_le (by decide))
    have h3 : 2 ^ (72 + 56 * D * R * L0) = 4 * 2 ^ (70 + 56 * D * R * L0) := by
      rw [show 72 + 56 * D * R * L0 = 2 + (70 + 56 * D * R * L0) by ring, pow_add]; norm_num
    linarith only [h1, h2, h3, hr2_le, hnum_le_r, hr_le_r2]
  have hp_le : cwPrime numV r ≤ 2 ^ (73 + 56 * D * R * L0) := by
    have h1 := (cwPrime_spec numV r).2.2
    have h2 : 2 ^ (73 + 56 * D * R * L0) = 2 * 2 ^ (72 + 56 * D * R * L0) := by
      rw [show 73 + 56 * D * R * L0 = (72 + 56 * D * R * L0) + 1 by ring, pow_succ']
    linarith only [h1, h2, hpb_le]
  have hM_le : cwSeedSpace numV r ≤ 2 ^ b := by
    have h1 : cwSeedSpace numV r ≤ (cwPrime numV r) ^ 2 := by
      dsimp only [cwSeedSpace_eq]; rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have h2 : (cwPrime numV r) ^ 2 ≤ 2 ^ (146 + 112 * D * R * L0) := by
      calc (cwPrime numV r) ^ 2 ≤ (2 ^ (73 + 56 * D * R * L0)) ^ 2 := Nat.pow_le_pow_left hp_le 2
        _ = 2 ^ (146 + 112 * D * R * L0) := by
            rw [← pow_mul, show (73 + 56 * D * R * L0) * 2 = 146 + 112 * D * R * L0 by ring]
    have hexp : 146 + 112 * D * R * L0 ≤ b := by
      have h146 : 146 ≤ 220 * L0 :=
        (by decide : 146 ≤ 220).trans (Nat.le_mul_of_pos_right 220 hL0_pos)
      have h112 : 112 * D * R * L0 ≤ 120 * D * R * L0 :=
        Nat.mul_le_mul_right L0 (Nat.mul_le_mul_right R (Nat.mul_le_mul_right D (by decide)))
      have hbE : b = 120 * D * R * L0 + 220 * L0 := by dsimp only [b, cHash]; ring
      omega
    exact h1.trans (h2.trans (Nat.pow_le_pow_right two_pos hexp))
  refine ⟨hM_le, ?_⟩
  have hvB_ge : n + 2 ≤ vB := by
    rw [hvB_eq]; exact (Nat.le_self_pow (by omega : D * R ≠ 0) (n + 2))
  have hvB_16 : 16 ≤ vB := by
    rw [hvB_eq]
    calc 16 = 2 ^ 4 := by decide
      _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (n + 2) ^ (D * R) := Nat.pow_le_pow_right (by omega) hDR4
  have h2L0_le : 2 ^ L0 ≤ 2 * numV := by
    have h0 : 2 ^ Nat.log2 n ≤ n + 1 := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · exact (Nat.log2_self_le hn0).trans (Nat.le_succ n)
    have h1 : 2 ^ L0 ≤ 2 * (n + 1) := by dsimp only [L0]; rw [pow_succ']; omega
    have h2 : vB ≤ numV := by
      dsimp only [numV]; exact (Nat.le_succ vB).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have hΔ_num : Δ ≤ numV := by
    have h1 : ℓ ≤ depth := Nat.lt_two_pow_self.le
    have h2 : depth ≤ numV := by
      dsimp only [numV]
      exact (Nat.le_succ depth).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  have hnum_ge : 4 ≤ numV := by
    have h2 : vB ≤ numV := by
      dsimp only [numV]; exact (Nat.le_succ vB).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  calc 2 * (Δ * numV ^ 4) * 2 ^ L0
      ≤ 2 * (numV * numV ^ 4) * (2 * numV) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hΔ_num)) h2L0_le
    _ = 4 * numV ^ 6 := by ring
    _ ≤ numV * numV ^ 6 := Nat.mul_le_mul_right _ hnum_ge
    _ = numV ^ 7 := by ring
    _ ≤ (numV + 1) ^ 7 := Nat.pow_le_pow_left (Nat.le_succ numV) 7

private theorem reach_ellFn_bounds {k : ℕ} {State : Type} [Fintype State] (c : ℕ) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let dL := 2 * (D * R + 1)
    let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
    (∀ n, 1 ≤ ℓFn n) ∧
    (∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1)) ∧
    ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1) := by
  intro D R dL ℓFn
  refine ⟨fun _ => Nat.succ_pos _, fun n => ?_, ?_⟩
  · have hvB : vertexBound (k := k) (radix D n) = (n + 2) ^ (D * R) := vertexBound_eq_pow D n
    dsimp only [ℓFn]; rw [hvB]
    have hL1 : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    have hlt1 : n + 2 ≤ 2 ^ (2 * (Nat.log2 n + 1)) := by
      have h0 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
      have h1 : 2 ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right two_pos hL1
      rw [two_mul, pow_add]; nlinarith
    have hlt2 : (n + 2) ^ (D * R) < 2 ^ (2 * (D * R) * (Nat.log2 n + 1) + 1) := by
      calc (n + 2) ^ (D * R) ≤ (2 ^ (2 * (Nat.log2 n + 1))) ^ (D * R) :=
            Nat.pow_le_pow_left hlt1 _
        _ = 2 ^ (2 * (D * R) * (Nat.log2 n + 1)) := by rw [← pow_mul]; congr 1; ring
        _ < 2 ^ (2 * (D * R) * (Nat.log2 n + 1) + 1) :=
            Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hlg : Nat.log2 ((n + 2) ^ (D * R)) ≤ 2 * (D * R) * (Nat.log2 n + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hlt2)
    have hdL : dL * (Nat.log2 n + 1) = 2 * (D * R) * (Nat.log2 n + 1) + 2 * (Nat.log2 n + 1) := by
      dsimp only [dL]; ring
    omega
  · open Turing.MultiTapeTM.ComputableInSpace in
    obtain ⟨_, hidO⟩ := PolyTimeLinSpace.id (encA := encNat)
    have hid : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length + 1) :=
      ComputableInSpace.of_inO hidO
    have hadd2 := budget_natAdd hid (budget_const 2)
    have hpow := budget_natPow hadd2 (D * R)
    have hlog := budget_natSucc (Papers.arxiv_2512_09374.ComputableInSpace.budget_natLog2 hpow)
    exact hlog.of_enc_eq fun n => by
      dsimp only [ℓFn, id]; rw [vertexBound_eq_pow D n]

/-- Unified setup connecting `reachOracle_spec` to `CatalyticHashCompressCompile` and
`CatalyticHashCompressWitness` for any `NL` configuration-graph family `(ntm, c)`. -/
private theorem reach_hashComp_setup {β : Type} {enc : β ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let cHash := 120 * D * R + 220
    let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
    ∃ (A : Set (List Bool)) (pA : Polynomial ℕ)
      (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha α) ∧
      (∀ a hs cand,
        hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 (enc a).length + 1))) →
        (hashCompQuery false (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
          (cHash * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true)) ∧
      (∀ a hs,
        hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 (enc a).length + 1))) →
        (hashCompQuery true (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
          (cHash * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true)) ∧
      (∀ a hs,
        hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
        let G := reachGraphOfInput ntm D (enc a)
        let Δ := min (ℓFn (enc a).length) (ΔFn (enc a).length)
        let r := (G.numVertices + 1) ^ 7
        IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (ℓFn (enc a).length) ∧
        (eval a hs = true ↔ STCON.configurationInstance ntm c (enc a) ∈ STCON)) ∧
      (∀ a hs,
        hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
          min (ℓFn (enc a).length) (ΔFn (enc a).length) →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
        ((List.range (2 ^ (cHash * (Nat.log2 (enc a).length + 1)))).filter
          fun h => !good a hs h).length ≤
          2 ^ (cHash * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) := by
  classical
  intro D R cHash ℓFn
  let dL := 2 * (D * R + 1)
  let cCap := cHash + dL + 10
  obtain ⟨A, pA, hAUT, hAspec⟩ :=
    reachOracle_spec ntm c cHash cCap (by dsimp only [cCap]; omega) hα0 hα1 ΔFn hΔ
  obtain ⟨hℓ1, hℓle, _⟩ := reach_ellFn_bounds (k := k) (State := State) c
  have hΔ1 : ∀ n, 1 ≤ ΔFn n := hΔ.1
  let good : β → List ℕ → ℕ → Bool := fun a hs cand =>
    decide (hashCompQuery false (enc a)
      (min (ℓFn (enc a).length) (ΔFn (enc a).length))
      (cHash * (Nat.log2 (enc a).length + 1)) hs cand ∈ A)
  let eval : β → List ℕ → Bool := fun a hs =>
    decide (hashCompQuery true (enc a)
      (min (ℓFn (enc a).length) (ΔFn (enc a).length))
      (cHash * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A)
  have hQuerySpec : ∀ (isEval : Bool) (a : β) (hs : List ℕ) (cand : ℕ),
      let n := (enc a).length
      let L0 := Nat.log2 n + 1
      let b := cHash * L0
      let Δ := min (ℓFn n) (ΔFn n)
      let q := (ℓFn n + Δ - 1) / Δ
      let G := reachGraphOfInput ntm D (enc a)
      let r := (G.numVertices + 1) ^ 7
      let mEff := if isEval then hs.length else hs.length + 1
      let hsEff := if isEval then hs else hs ++ [cand]
      (∀ h ∈ hs, h < 2 ^ b) → cand < 2 ^ b →
      mEff ≤ q → (isEval = true → hs.length = q) →
      (isEval = false →
        (hashCompQuery false (enc a) Δ b hs cand ∈ A ↔
          IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) (min (ℓFn n) (mEff * Δ)))) ∧
      (isEval = true →
        (hashCompQuery true (enc a) Δ b hs cand ∈ A ↔
          IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) (ℓFn n) ∧
          STCON.configurationInstance ntm c (enc a) ∈ STCON)) := by
    intro isEval a hs cand n L0 b Δ q G r mEff hsEff hhsLt hcandLt hmEff hEvEq
    set input := hashCompQuery isEval (enc a) Δ b hs cand
    have hInGe : n ≤ input.length := by
      simp only [input, hashCompQuery_eq, encPair_apply, encBits_apply, List.length_append]
      omega
    have hL0_le : L0 ≤ Nat.log2 input.length + 1 := Nat.succ_le_succ (nat_log2_mono hInGe)
    set L := Nat.log2 input.length + 1
    set cap := cCap * L + 20
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hΔle : Δ ≤ ΔFn n := min_le_right ..
    have hb1 : 1 ≤ b := by
      have : 1 ≤ L0 := Nat.succ_pos _
      have : 1 ≤ cHash := by dsimp only [cHash]; omega
      exact Nat.mul_pos (by omega) (by omega)
    have hbLe : b ≤ cHash * L := Nat.mul_le_mul_left cHash hL0_le
    have hq_le_ℓ : q ≤ ℓFn n := by
      have hlt : ℓFn n + Δ - 1 < (ℓFn n + 1) * Δ := by
        rw [Nat.add_mul, one_mul]
        have : ℓFn n ≤ ℓFn n * Δ := Nat.le_mul_of_pos_right _ hΔpos
        omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
    have hL0_cap : L0 ≤ cap := by
      have : 1 ≤ cCap := by dsimp only [cCap]; omega
      calc L0 ≤ L := hL0_le
        _ ≤ cCap * L := Nat.le_mul_of_pos_left L (by omega)
        _ ≤ cap := Nat.le_add_right _ 20
    have hLenN : (encNat n).length ≤ cap := by
      have h1 : (encNat n).length ≤ L0 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self
      exact h1.trans hL0_cap
    have hLenΔ : (encNat Δ).length ≤ cap := by
      have h1 : (encNat Δ).length ≤ Δ := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : Δ ≤ dL * L0 := (min_le_left ..).trans (hℓle n)
      have h3 : dL * L0 ≤ cCap * L := Nat.mul_le_mul (by dsimp only [cCap]; omega) hL0_le
      exact (h1.trans h2).trans (h3.trans (Nat.le_add_right _ 20))
    have hLenB : (encNat b).length ≤ cap := by
      have h1 : (encNat b).length ≤ b := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : b ≤ cCap * L := hbLe.trans (Nat.mul_le_mul_right L (by dsimp only [cCap]; omega))
      exact h1.trans (h2.trans (Nat.le_add_right _ 20))
    have hLenM : (encNat hs.length).length ≤ cap := by
      have h1 : (encNat hs.length).length ≤ hs.length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : hs.length ≤ dL * L0 := by
        have hm' : hs.length ≤ mEff := by dsimp only [mEff]; split_ifs <;> omega
        exact (hm'.trans (hmEff.trans hq_le_ℓ)).trans (hℓle n)
      have h3 : dL * L0 ≤ cCap * L := Nat.mul_le_mul (by dsimp only [cCap]; omega) hL0_le
      exact (h1.trans h2).trans (h3.trans (Nat.le_add_right _ 20))
    have hLenC : (encNat cand).length ≤ cap := by
      have h1 : (encNat cand).length ≤ b := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hcandLt
      have h2 : b ≤ cCap * L := hbLe.trans (Nat.mul_le_mul_right L (by dsimp only [cCap]; omega))
      exact h1.trans (h2.trans (Nat.le_add_right _ 20))
    have hEvLe : isEval = true → ℓFn n ≤ hs.length * Δ := by
      intro ht
      rw [hEvEq ht]
      have hdiv := Nat.div_add_mod (ℓFn n + Δ - 1) Δ
      have hmod := Nat.mod_lt (ℓFn n + Δ - 1) hΔpos
      rw [Nat.mul_comm] at hdiv; dsimp only [q]; omega
    have hSpec := hAspec isEval (enc a) Δ b hs cand hΔpos hΔle hb1 hbLe hhsLt hLenN hLenΔ hLenB
      hLenM hLenC (hmEff.trans hq_le_ℓ) hEvLe
    exact ⟨fun hf => by subst hf; exact hSpec.1 rfl,
      fun ht => by subst ht; exact hSpec.2 rfl⟩
  have hGoodIso : ∀ (a : β) (hs : List ℕ),
      let n := (enc a).length
      let b := cHash * (Nat.log2 n + 1)
      let Δ := min (ℓFn n) (ΔFn n)
      let q := (ℓFn n + Δ - 1) / Δ
      let G := reachGraphOfInput ntm D (enc a)
      let r := (G.numVertices + 1) ^ 7
      hs.length ≤ q → IsGoodHashPrefix (good a) b hs →
      IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (min (ℓFn n) (hs.length * Δ)) := by
    intro a hs n b Δ q G r hlen hpref
    cases hs using List.reverseRecOn with
    | nil =>
      simp only [List.length_nil, zero_mul, Nat.min_zero]
      exact isMinIsolatingBlocks_zero G _
    | append_singleton init last =>
      have hlen' : init.length + 1 ≤ q := by simpa using hlen
      have hlast_idx : init.length < (init ++ [last]).length := by simp
      have hpref' : ∀ j (hj : j < (init ++ [last]).length),
          (init ++ [last])[j] < 2 ^ b ∧
            good a ((init ++ [last]).take j) (init ++ [last])[j] = true := by
        cases init <;> exact hpref
      have hspec := hpref' init.length hlast_idx
      have htake : (init ++ [last]).take init.length = init := by simp
      have hget : (init ++ [last])[init.length] = last := by simp
      rw [htake, hget] at hspec
      have hinitLt : ∀ h ∈ init, h < 2 ^ b := fun h hh =>
        isGoodHashPrefix_mem_lt hpref h (List.mem_append_left [last] hh)
      have hqs := (hQuerySpec false a init last hinitLt hspec.1 hlen' (fun h => by cases h)).1 rfl
      have hmem : hashCompQuery false (enc a) Δ b init last ∈ A :=
        of_decide_eq_true hspec.2
      simpa only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton] using
        hqs.mp hmem
  refine ⟨A, pA, good, eval, hAUT,
    fun _ _ _ _ _ => by simp [good],
    fun _ _ _ _ => by simp [eval], ?_, ?_⟩
  · intro a hs hlen hpref
    set n := (enc a).length
    set b := cHash * (Nat.log2 n + 1)
    set Δ := min (ℓFn n) (ΔFn n)
    set q := (ℓFn n + Δ - 1) / Δ
    set G := reachGraphOfInput ntm D (enc a)
    set r := (G.numVertices + 1) ^ 7
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hqΔ : ℓFn n ≤ q * Δ := by
      have hdiv := Nat.div_add_mod (ℓFn n + Δ - 1) Δ
      have hmod := Nat.mod_lt (ℓFn n + Δ - 1) hΔpos
      rw [Nat.mul_comm] at hdiv; dsimp only [q]; omega
    have hiso : IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (ℓFn n) := by
      have h1 := hGoodIso a hs hlen.le hpref
      rw [hlen, min_eq_left hqΔ] at h1
      exact h1
    have hqs := (hQuerySpec true a hs 0 (isGoodHashPrefix_mem_lt hpref) (Nat.pow_pos two_pos)
      hlen.le (fun _ => hlen)).2 rfl
    refine ⟨hiso, ?_⟩
    change decide (hashCompQuery true (enc a) Δ b hs 0 ∈ A) = true ↔ _
    rw [decide_eq_true_eq, hqs]
    exact ⟨fun h => h.2, fun h => ⟨hiso, h⟩⟩
  · intro a hs hlen hpref
    set n := (enc a).length
    set L0 := Nat.log2 n + 1
    set b := cHash * L0
    set Δ := min (ℓFn n) (ΔFn n)
    set q := (ℓFn n + Δ - 1) / Δ
    set G := reachGraphOfInput ntm D (enc a)
    set numV := G.numVertices
    set r := (numV + 1) ^ 7
    have hΔpos : 1 ≤ Δ := le_min (hℓ1 n) (hΔ1 n)
    have hΔℓ : Δ ≤ ℓFn n := min_le_left ..
    have hkΔ_lt : hs.length * Δ < ℓFn n := by
      by_contra hge
      have hge' : ℓFn n ≤ hs.length * Δ := by omega
      have hdiv : q ≤ hs.length := by
        have hlt : ℓFn n + Δ - 1 < (hs.length + 1) * Δ := by rw [Nat.add_mul, one_mul]; omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
      omega
    have hisoPrev : IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (hs.length * Δ) := by
      have h1 := hGoodIso a hs hlen.le hpref
      rwa [min_eq_right hkΔ_lt.le] at h1
    have hrPos : 0 < r := Nat.pow_pos (Nat.succ_pos _)
    have hG_bad := reach_goodhash_lemma G hΔpos hrPos hs hisoPrev
    obtain ⟨hM_le, hRatio⟩ := reach_cwSeedSpace_and_ratio (k := k) (State := State) c n Δ hΔℓ
    have hNumEq : numV = (2 ^ ℓFn n + 1) * (vertexBound (k := k) (radix D n) + 1) := by
      simp only [numV, G, n, RectLayeredDigraph.numVertices_eq, reachGraphOfInput_depth,
        reachGraphOfInput_width, ℓFn]
    have hM_le' : cwSeedSpace numV r ≤ 2 ^ b := by
      simpa only [r, hNumEq] using hM_le
    have hRatio' : 2 * (Δ * numV ^ 4) * 2 ^ L0 ≤ r := by
      simpa only [r, hNumEq] using hRatio
    have hsb : L0 ≤ b := Nat.le_mul_of_pos_left L0 (by dsimp only [cHash]; omega)
    have hG_bad' : r * (Finset.univ.filter fun ab :
          Fin (cwPrime numV r - 1) × Fin (cwPrime numV r) =>
          ¬ IsMinIsolatingBlocks G
            (reachWeightV G Δ r (hs ++ [ab.1.val * cwPrime numV r + ab.2.val]))
            ((hs.length + 1) * Δ)).card ≤ Δ * numV ^ 4 * cwSeedSpace numV r :=
      (congrArg (fun s : Finset (Fin (cwPrime numV r - 1) × Fin (cwPrime numV r)) => r * s.card)
        (@Finset.filter_congr_decidable _ Finset.univ _ _
          (fun _ => Classical.propDecidable _))).trans_le hG_bad
    refine filter_range_bad_cwHashBits_le hrPos hsb hM_le' hRatio'
      (fun ab => ¬ IsMinIsolatingBlocks G
        (reachWeightV G Δ r (hs ++ [ab.1.val * cwPrime numV r + ab.2.val]))
        ((hs.length + 1) * Δ))
      hG_bad' (good a hs) ?_
    intro seed hseedLt hbad
    have hqs := (hQuerySpec false a hs seed (isGoodHashPrefix_mem_lt hpref) hseedLt hlen
      (fun h => by cases h)).1 rfl
    have hnotMem : hashCompQuery false (enc a) Δ b hs seed ∉ A := by
      intro hm
      have : good a hs seed = true := decide_eq_true hm
      rw [hbad] at this; cases this
    have hnotMin : ¬ IsMinIsolatingBlocks G (reachWeightV G Δ r (hs ++ [seed]))
        (min (ℓFn n) ((hs.length + 1) * Δ)) := fun h => hnotMem (hqs.mpr h)
    intro hisoBig
    have hisoMod : IsMinIsolatingBlocks G (reachWeightV G Δ r (hs ++ [seed]))
        ((hs.length + 1) * Δ) := by
      rw [reachWeightV_append_mod G Δ r hs seed]; exact hisoBig
    exact hnotMin (isMinIsolatingBlocks_mono (Nat.min_le_right ..) hisoMod)

end ReachHelpers

/-! ### 2. `Lemma \ref{lemma:check}`, `Theorem \ref{thm:nl}`, and `Corollary \ref{cor:nl}` -/

section MainResults

/-- **`Lemma \ref{lemma:check}` (`log2.tex:132-138`, constructible real `α ∈ [0, 1/2]`)**: for any
`NL` configuration layered digraph family `G(a) = reachGraphOfInput ntm D (enc a)` and constructible
`ΔFn = Θ(log^α n)`, there exist an oracle `A ∈ UTISP[poly(n), log^{1+α} n]` and a native
`CatalyticOracleTM` in `CTISP[poly(n), log n, log^{2-α} n]^A` finding `⌈ℓ/Δ⌉` hash seeds whose
`reachWeightV` is min-isolating for `G(a)`. -/
theorem lemma_check_of_constructible {β : Type} {enc : β ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let cHash := 120 * D * R + 220
    let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
    let IsolRel : β → List Bool → Prop := fun a w =>
      let L0 := Nat.log2 (enc a).length + 1
      let b := cHash * L0
      let Δ := min (ℓFn (enc a).length) (ΔFn (enc a).length)
      let q := (ℓFn (enc a).length + Δ - 1) / Δ
      let G := reachGraphOfInput ntm D (enc a)
      let r := (G.numVertices + 1) ^ 7
      ∃ hs : List ℕ,
        hs.length = q ∧ (∀ h ∈ hs, h < 2 ^ b) ∧
        w = encodeHashList b hs ∧
        IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (ℓFn (enc a).length) ∧
        ∀ u v, IsMinIsolatingPair G.toLayeredDigraph (reachWeightV G Δ r hs) u v
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha α) ∧
      CTISPRelWithOracle A IsolRel enc encBits (fun n => p.eval n) Nat.log2
        (log2MinusAlpha α) := by
  intro D R cHash ℓFn IsolRel
  let dL := 2 * (D * R + 1)
  obtain ⟨hℓ1, hℓle, hℓS⟩ := reach_ellFn_bounds (k := k) (State := State) c
  obtain ⟨A, pA, good, eval, hAUT, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    reach_hashComp_setup (enc := enc) ntm c hα0 hα1 ΔFn hΔ
  obtain ⟨p, hrel⟩ := hashComp_witness_CTISPRelWithOracle_of_constructible false hα0 hα1
    cHash dL (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
    ℓFn ΔFn hℓ1 hℓle hℓS hΔ good eval A hA_good hA_eval hdens
  refine ⟨A, pA, p, hAUT, ?_⟩
  obtain ⟨kM, StM, hFinM, M, ct1, ct2, cs1, cs2, cc1, cc2, hM⟩ := hrel
  refine ⟨kM, StM, hFinM, M, ct1, ct2, cs1, cs2, cc1, cc2, fun a τ => ?_⟩
  obtain ⟨hh, hcat, hws, w, ⟨hsGood, hlenG, hprefG, hwEq⟩, hout⟩ := hM a τ
  refine ⟨hh, hcat, hws, w, ?_, hout⟩
  have hiso := (hIsoEval a hsGood hlenG hprefG).1
  refine ⟨hsGood, hlenG, isGoodHashPrefix_mem_lt hprefG, by simpa using hwEq, hiso,
    isMinIsolating_of_blocks_depth rfl hiso⟩

/-- **`Lemma \ref{lemma:check}` (`log2.tex:132-138`, unconditional for every rational
`α ∈ [0, 1/2]`)**. -/
theorem lemma_check {β : Type} {enc : β ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let cHash := 120 * D * R + 220
    let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
    let ΔFn := ratLogAlpha α.num.toNat α.den
    let IsolRel : β → List Bool → Prop := fun a w =>
      let L0 := Nat.log2 (enc a).length + 1
      let b := cHash * L0
      let Δ := min (ℓFn (enc a).length) (ΔFn (enc a).length)
      let q := (ℓFn (enc a).length + Δ - 1) / Δ
      let G := reachGraphOfInput ntm D (enc a)
      let r := (G.numVertices + 1) ^ 7
      ∃ hs : List ℕ,
        hs.length = q ∧ (∀ h ∈ hs, h < 2 ^ b) ∧
        w = encodeHashList b hs ∧
        IsMinIsolatingBlocks G (reachWeightV G Δ r hs) (ℓFn (enc a).length) ∧
        ∀ u v, IsMinIsolatingPair G.toLayeredDigraph (reachWeightV G Δ r hs) u v
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha (α : ℝ)) ∧
      CTISPRelWithOracle A IsolRel enc encBits (fun n => p.eval n) Nat.log2
        (log2MinusAlpha (α : ℝ)) :=
  lemma_check_of_constructible ntm c (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    (ratLogAlpha α.num.toNat α.den) (isConstructibleLogAlpha_of_rat hα0 hα1)

/-- **`Theorem \ref{thm:nl}` (`log2.tex:117-123`, constructible real `α ∈ [0, 1/2]`)**:
`NL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UTISP[poly(n), log^{1+α} n]}`. -/
theorem thm_nl_of_constructible {β : Type} {enc : β ↪ List Bool}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn)
    {L : Set β} (hL : L ∈ NL enc) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha α) ∧
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha α) := by
  classical
  obtain ⟨k, State, hFin, ntm, c, hSpace, _⟩ := hL
  cases nonempty_fintype State
  let D := radixExponent State c
  let R := Fintype.card (Register k)
  let dL := 2 * (D * R + 1)
  let cHash := 120 * D * R + 220
  let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
  obtain ⟨hℓ1, hℓle, hℓS⟩ := reach_ellFn_bounds (k := k) (State := State) c
  obtain ⟨A, pA, good, eval, hAUT, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    reach_hashComp_setup (enc := enc) ntm c hα0 hα1 ΔFn hΔ
  let dec : β → Bool := fun a => decide (a ∈ L)
  have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
  have heval_sound : ∀ a hs,
      hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      IsGoodHashPrefix (good a) (cHash * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a := by
    intro a hs hlen hpref
    have hev := (hIsoEval a hs hlen hpref).2
    have hst : STCON.configurationInstance ntm c (enc a) ∈ STCON ↔ a ∈ L :=
      (STCON.configurationInstance_mem_iff ntm c (hSpace a).1).trans (hSpace a).2.symm
    cases h1 : eval a hs <;> cases h2 : dec a <;> simp_all [dec]
  obtain ⟨p, hmem⟩ := hashComp_mem_CTISPWithOracle_of_constructible dec hdec hα0 hα1
    cHash dL (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
    ℓFn ΔFn hℓ1 hℓle hℓS hΔ good eval A hA_good hA_eval heval_sound hdens
  exact ⟨A, pA, p, hAUT, hmem⟩

/-- **`Theorem \ref{thm:nl}` (`log2.tex:117-123`, unconditional for rational `α ∈ [0, 1/2]`)**:
`NL ⊆ CTISP[poly(n), log n, log^{2-α} n]^{UTISP[poly(n), log^{1+α} n]}`. -/
theorem thm_nl {β : Type} {enc : β ↪ List Bool}
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {L : Set β} (hL : L ∈ NL enc) :
    ∃ (A : Set (List Bool)) (pA p : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha (α : ℝ)) ∧
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha (α : ℝ)) :=
  thm_nl_of_constructible (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    (ratLogAlpha α.num.toNat α.den) (isConstructibleLogAlpha_of_rat hα0 hα1) hL

private theorem reach_UL_oracle_setup {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ) :
    let D := radixExponent State c
    let R := Fintype.card (Register k)
    let cHash := 120 * D * R + 220
    let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
    ∃ (A : Set (List Bool)) (good : List Bool → List ℕ → ℕ → Bool)
      (eval : List Bool → List ℕ → Bool),
      A ∈ UL encBits ∧
      (∀ a hs cand, hs.length < ℓFn a.length →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 a.length + 1))) →
        (hashCompQuery false a 1 (cHash * (Nat.log2 a.length + 1)) hs cand ∈ A ↔
          good a hs cand = true)) ∧
      (∀ a hs, hs.length = ℓFn a.length →
        (∀ h ∈ hs, h < 2 ^ (cHash * (Nat.log2 a.length + 1))) →
        (hashCompQuery true a 1 (cHash * (Nat.log2 a.length + 1)) hs 0 ∈ A ↔
          eval a hs = true)) ∧
      (∀ a hs, hs.length = ℓFn a.length →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs →
        (eval a hs = true ↔ STCON.configurationInstance ntm c a ∈ STCON)) ∧
      (∀ a hs, hs.length < ℓFn a.length →
        IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs →
        ((List.range (2 ^ (cHash * (Nat.log2 a.length + 1)))).filter
          fun h => !good a hs h).length ≤
          2 ^ (cHash * (Nat.log2 a.length + 1) - (Nat.log2 a.length + 1))) := by
  intro D R cHash ℓFn
  obtain ⟨hℓ1, _, _⟩ := reach_ellFn_bounds (k := k) (State := State) c
  obtain ⟨A, pA, good, eval, hAUT, hA_good, hA_eval, hIsoEval, hdens⟩ :=
    reach_hashComp_setup (enc := encBits) ntm c le_rfl (by norm_num)
      (fun _ => 1) isConstructibleLogAlpha_zero
  have hA_UL : A ∈ UL encBits := by
    rw [mem_UL_iff_exists_mem_UTISP_poly]
    refine ⟨pA, UTISP_mono_of_le_mul_add (Ct := 1) (Cs := 1)
      (fun m => by omega) (fun m => by rw [log1PlusAlpha_zero]; omega) hAUT⟩
  have hmin1 : ∀ n, min (ℓFn n) 1 = 1 := fun n => min_eq_right (hℓ1 n)
  have hq1 : ∀ n, (ℓFn n + min (ℓFn n) 1 - 1) / min (ℓFn n) 1 = ℓFn n := fun n => by
    rw [hmin1 n]; omega
  refine ⟨A, good, eval, hA_UL,
    fun a hs cand hlen hlt => by
      have h := hA_good a hs cand (by rw [encBits_apply, hq1]; exact hlen) hlt
      rw [encBits_apply, hmin1] at h; exact h,
    fun a hs hlen hlt => by
      have h := hA_eval a hs (by rw [encBits_apply, hq1]; exact hlen) hlt
      rw [encBits_apply, hmin1] at h; exact h,
    fun a hs hlen hpref =>
      (hIsoEval a hs (by rw [encBits_apply, hq1]; exact hlen) hpref).2,
    fun a hs hlen hpref => by
      have h := hdens a hs (by rw [encBits_apply, hq1]; exact hlen) hpref
      rw [encBits_apply] at h; exact h⟩

/-- **`Corollary \ref{cor:nl}` (`log2.tex:163-182`)**:
1. `NL ⊆ CTISP[poly(n), log n, log² n] ↔ UL ⊆ CTISP[poly(n), log n, log² n]`.
2. `NL ⊆ CSPACE[log n, log² n] ↔ UL ⊆ CSPACE[log n, log² n]`. -/
theorem cor_nl :
    ((∀ L : Set (List Bool), L ∈ NL encBits →
        ∃ p : Polynomial ℕ,
          L ∈ CTISP encBits (fun n => p.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) ↔
      (∀ A : Set (List Bool), A ∈ UL encBits →
        ∃ p : Polynomial ℕ,
          A ∈ CTISP encBits (fun n => p.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2))) ∧
    ((∀ L : Set (List Bool), L ∈ NL encBits →
        L ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) ↔
      (∀ A : Set (List Bool), A ∈ UL encBits →
        A ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2))) := by
  classical
  constructor
  · constructor
    · exact fun hNL A hA => hNL A (UL_subset_NL hA)
    · intro hUL L hL
      obtain ⟨k, State, hFin, ntm, c, hSpace, _⟩ := hL
      cases nonempty_fintype State
      let D := radixExponent State c
      let R := Fintype.card (Register k)
      let dL := 2 * (D * R + 1)
      let cHash := 120 * D * R + 220
      let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
      obtain ⟨hℓ1, hℓle, hℓS⟩ := reach_ellFn_bounds (k := k) (State := State) c
      obtain ⟨A, good, eval, hA_UL, hA_good, hA_eval, hEval, hdens⟩ :=
        reach_UL_oracle_setup ntm c
      let dec : List Bool → Bool := fun a => decide (a ∈ L)
      have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
      have heval_sound : ∀ a hs, hs.length = ℓFn a.length →
          IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs → eval a hs = dec a := by
        intro a hs hlen hpref
        have hev := hEval a hs hlen hpref
        have hst : STCON.configurationInstance ntm c a ∈ STCON ↔ a ∈ L :=
          (STCON.configurationInstance_mem_iff ntm c (hSpace a).1).trans (hSpace a).2.symm
        exact Bool.eq_iff_iff.mpr ((hev.trans hst).trans (hdec a))
      exact hashComp_elim_CTISP_log2_sq (enc := encBits) dec hdec cHash dL
        (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
        ℓFn hℓ1 hℓle hℓS good eval A hA_good hA_eval heval_sound hdens (hUL A hA_UL)
  · constructor
    · exact fun hNL A hA => hNL A (UL_subset_NL hA)
    · intro hUL L hL
      obtain ⟨k, State, hFin, ntm, c, hSpace, _⟩ := hL
      cases nonempty_fintype State
      let D := radixExponent State c
      let R := Fintype.card (Register k)
      let dL := 2 * (D * R + 1)
      let cHash := 120 * D * R + 220
      let ℓFn : ℕ → ℕ := fun n => Nat.log2 (vertexBound (k := k) (radix D n)) + 1
      obtain ⟨hℓ1, hℓle, hℓS⟩ := reach_ellFn_bounds (k := k) (State := State) c
      obtain ⟨A, good, eval, hA_UL, hA_good, hA_eval, hEval, hdens⟩ :=
        reach_UL_oracle_setup ntm c
      let dec : List Bool → Bool := fun a => decide (a ∈ L)
      have hdec : ∀ a, a ∈ L ↔ dec a = true := fun _ => by simp [dec]
      have heval_sound : ∀ a hs, hs.length = ℓFn a.length →
          IsGoodHashPrefix (good a) (cHash * (Nat.log2 a.length + 1)) hs → eval a hs = dec a := by
        intro a hs hlen hpref
        have hev := hEval a hs hlen hpref
        have hst : STCON.configurationInstance ntm c a ∈ STCON ↔ a ∈ L :=
          (STCON.configurationInstance_mem_iff ntm c (hSpace a).1).trans (hSpace a).2.symm
        exact Bool.eq_iff_iff.mpr ((hev.trans hst).trans (hdec a))
      exact hashComp_elim_CSPACE_log2_sq (enc := encBits) dec hdec cHash dL
        (by dsimp only [cHash]; omega) (by dsimp only [dL]; omega)
        ℓFn hℓ1 hℓle hℓS good eval A hA_good hA_eval heval_sound hdens (hUL A hA_UL)

end MainResults

end Papers.arxiv_2512_09374
