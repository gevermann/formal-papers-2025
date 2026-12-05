module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPHardness3Emit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-3 CSP Closed-Form Threshold Split and Auxiliary Word-RAM Calculator

Proves the closed-form nonnegative threshold split (`deg3PosPart`, `deg3NegPart`,
`deg3Threshold_eq_sub`) across Cases 1, 2, and 3 and certifies the straight-line `O(1)` Word-RAM
threshold calculator (`deg3CalcAuxCode`, `exec_deg3CalcAuxCode`) for **Theorem 4.2 (Part 2)**
(`article.tex:469–471`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev exec_load' := @reg_exec_load
private abbrev exec_bin' := @reg_exec_bin

/-! ### 1. Closed-Form Nonnegative Threshold Split for Degree-3 Reduction -/

/-- Multiplier for the `β` term in the degree-3 threshold expansion. -/
abbrev deg3BMult (φ : (Fin 3 → Bool) → Bool) (k n lam : ℕ) : ℕ :=
  if deg3NeedIntra φ then k.choose 2 * lam + k * (k - 1) * (n - 1) else k.choose 2 * lam

/-- Multiplier for the `γ` term in the degree-3 threshold expansion. -/
abbrev deg3GMult (φ : (Fin 3 → Bool) → Bool) (k n deg1 nC2 : ℕ) : ℕ :=
  if deg3NeedIntra φ then k * (deg1 + (nC2 * k + (n - 1) * (k * n - 3))) else k * deg1

/-- Multiplier for the `δ` term in the degree-3 threshold expansion. -/
abbrev deg3DMult (φ : (Fin 3 → Bool) → Bool) (k n m_tgt nC2 : ℕ) : ℕ :=
  if deg3NeedIntra φ then m_tgt + k * nC2 * (k * n - 2) else m_tgt

private abbrev deg3ATerm (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : ℕ :=
  if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0

private abbrev deg3PosNat (z : ℤ) : ℕ := if 0 ≤ z then z.natAbs else 0

private abbrev deg3NegNat (z : ℤ) : ℕ := if 0 ≤ z then 0 else z.natAbs

private abbrev deg3Reg {r : ℕ} (i : ℕ) (hi : i < 8 := by decide) : Fin (r + 8) :=
  ⟨r + i, Nat.add_lt_add_left hi r⟩

/-- Nonnegative positive part `posPart` of `deg3Threshold` on the padded regularized `k`-partite
`3`-uniform hypergraph for an `N`-vertex input. -/
@[expose] def deg3PosPart (φ : (Fin 3 → Bool) → Bool) (k N : ℕ) : ℕ :=
  let N_pad := N + deg3PadCap φ k
  let n := N_pad * templateSize 3 k
  let μ := (k - 2) * N_pad
  let lam := targetLambda φ k n μ
  let deg1 := (lam * (k - 1) * n) / 2
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let nC2 := (n * (n - 1)) / 2
  let bMult := deg3BMult φ k n lam
  let gMult := deg3GMult φ k n deg1 nC2
  let dMult := deg3DMult φ k n m_tgt nC2
  let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
  let bPos := if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0
  let gPos := if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0
  let dPos := if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0
  aTerm + bPos * bMult + gPos * gMult + dPos * dMult

/-- Nonnegative negative part `negPart` of `deg3Threshold` on the padded regularized `k`-partite
`3`-uniform hypergraph for an `N`-vertex input. -/
@[expose] def deg3NegPart (φ : (Fin 3 → Bool) → Bool) (k N : ℕ) : ℕ :=
  let N_pad := N + deg3PadCap φ k
  let n := N_pad * templateSize 3 k
  let μ := (k - 2) * N_pad
  let lam := targetLambda φ k n μ
  let deg1 := (lam * (k - 1) * n) / 2
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let nC2 := (n * (n - 1)) / 2
  let bMult := deg3BMult φ k n lam
  let gMult := deg3GMult φ k n deg1 nC2
  let dMult := deg3DMult φ k n m_tgt nC2
  let bNeg := if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs
  let gNeg := if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs
  let dNeg := if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs
  bNeg * bMult + gNeg * gMult + dNeg * dMult

/-- Explicit sum expansion of `deg3NegPart φ k N`. -/
theorem deg3NegPart_eq (φ : (Fin 3 → Bool) → Bool) (k N : ℕ) :
    let n := (N + deg3PadCap φ k) * templateSize 3 k
    let lam := targetLambda φ k n ((k - 2) * (N + deg3PadCap φ k))
    let deg1 := (lam * (k - 1) * n) / 2
    let m_tgt := (lam * k.choose 2 * (n * n)) / 3
    let nC2 := (n * (n - 1)) / 2
    deg3NegPart φ k N =
      (if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs) *
        (if deg3NeedIntra φ then k.choose 2 * lam + k * (k - 1) * (n - 1) else k.choose 2 * lam) +
      (if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs) *
        (if deg3NeedIntra φ then k * (deg1 + (nC2 * k + (n - 1) * (k * n - 3))) else k * deg1) +
      (if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs) *
        (if deg3NeedIntra φ then m_tgt + k * nC2 * (k * n - 2) else m_tgt) := rfl

private lemma int_split_natAbs (z : ℤ) :
    (((if 0 ≤ z then z.natAbs else 0 : ℕ) : ℤ)) -
      (((if 0 ≤ z then 0 else z.natAbs : ℕ) : ℤ)) = z := by
  split_ifs with hz
  · simp [Int.natAbs_of_nonneg hz]
  · have h1 := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hz)
    omega

/-- Exact closed-form identity `(deg3PosPart φ k N : ℤ) - (deg3NegPart φ k N : ℤ) =
deg3Threshold φ ((k - 2) * (N + deg3PadCap φ k)) G` across Cases 1, 2, and 3. -/
theorem deg3Threshold_eq_sub (φ : (Fin 3 → Bool) → Bool) {k N : ℕ}
    (hk : 3 < k) (hdeg : charDeg φ = 3)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    let N_cap := deg3PadCap φ k
    let N_pad := N + N_cap
    let G := regularizeHypergraph (k := k) (by decide : 2 ≤ 3) (padHypergraph N_cap H)
    (deg3PosPart φ k N : ℤ) - (deg3NegPart φ k N : ℤ) =
      deg3Threshold φ ((k - 2) * N_pad) G := by
  extract_lets N_cap N_pad G
  have hα : symAlpha φ ≠ 0 := (symAlpha_ne_zero_iff φ).mpr hdeg
  let B := templateSize 3 k
  let n := N_pad * B
  let μ := (k - 2) * N_pad
  have hG_reg : G.IsRegular μ := by
    have h1 := (regularizeHypergraph_properties (k := k) (by decide : 2 ≤ 3) hk
      (padHypergraph N_cap H)).1
    have hsub : k - 3 + 1 = k - 2 := by omega
    simpa only [μ, hsub] using h1
  have hcard_tgt : (targetGraph φ G).edges.card =
      (targetLambda φ k n μ * k.choose 2 * (n * n)) / 3 := by
    rw [card_edges_targetGraph_eq φ hk hα hG_reg, sq]
  have hnC2 : n.choose 2 = (n * (n - 1)) / 2 := Nat.choose_two_right n
  let lam := targetLambda φ k n μ
  let deg1 := (lam * (k - 1) * n) / 2
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let nC2 := (n * (n - 1)) / 2
  let bMult := deg3BMult φ k n lam
  let gMult := deg3GMult φ k n deg1 nC2
  let dMult := deg3DMult φ k n m_tgt nC2
  let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
  have hsub_lin : (deg3PosPart φ k N : ℤ) - (deg3NegPart φ k N : ℤ) =
      (aTerm : ℤ) + (bMult : ℤ) * symBeta φ + (gMult : ℤ) * symGamma φ +
        (dMult : ℤ) * symDelta φ := by
    change ((aTerm + (if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0) * bMult +
        (if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0) * gMult +
        (if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0) * dMult : ℕ) : ℤ) -
      (((if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs) * bMult +
        (if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs) * gMult +
        (if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs) * dMult : ℕ) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul]
    calc _ = (aTerm : ℤ) +
          (((if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0 : ℕ) : ℤ) -
            ((if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs : ℕ) : ℤ)) * (bMult : ℤ) +
          (((if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0 : ℕ) : ℤ) -
            ((if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs : ℕ) : ℤ)) * (gMult : ℤ) +
          (((if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0 : ℕ) : ℤ) -
            ((if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs : ℕ) : ℤ)) * (dMult : ℤ) := by
          ring
      _ = _ := by rw [int_split_natAbs, int_split_natAbs, int_split_natAbs]; ring
  rw [hsub_lin]
  have ha_eq : (aTerm : ℤ) = if 0 < symAlpha φ then (k.choose 3 : ℤ) * symAlpha φ else 0 := by
    dsimp only [aTerm]
    by_cases ha : 0 < symAlpha φ
    · rw [ite_eq_left ha, ite_eq_left ha, Nat.cast_mul, Int.ofNat_natAbs_of_nonneg ha.le]
    · rw [ite_eq_right ha, ite_eq_right ha, Nat.cast_zero]
  rw [ha_eq]
  dsimp only [bMult, gMult, dMult, deg3BMult, deg3GMult, deg3DMult,
    lam, deg1, m_tgt, nC2, n, B, μ] at hcard_tgt ⊢
  simp only [deg3Threshold_eq, case3Threshold_eq, case1Threshold_eq, case2Threshold_eq,
    deg3NeedIntra_eq] at hcard_tgt ⊢
  rw [hcard_tgt]
  generalize (N_pad * templateSize 3 k) = n₀
  generalize ((k - 2) * N_pad) = μ₀
  rw [Nat.choose_two_right n₀]
  by_cases hb_pos : 0 < symBeta φ <;> by_cases hb_neg : symBeta φ < 0 <;>
    by_cases ha_pos : 0 < symAlpha φ
  all_goals
    simp only [hb_pos, hb_neg, ha_pos, not_true_eq_false, not_false_eq_true,
      and_self, and_true, and_false, or_true, or_false, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, zero_add]
  all_goals ring

/-! ### 2. Straight-Line `O(1)` Auxiliary Threshold Calculator (`deg3CalcAuxCode`) -/

private def deg3CalcPart1 {r : ℕ} (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : Code .standard (r + 8) :=
  let N_cap := deg3PadCap φ k
  let B := templateSize 3 k
  let needIntra := deg3NeedIntra φ
  let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
  let bPos := if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0
  let bNeg := if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s0 : Fin (r + 8) := ⟨r + 3, Nat.add_lt_add_left (by decide) r⟩
  let s1 : Fin (r + 8) := ⟨r + 4, Nat.add_lt_add_left (by decide) r⟩
  let s2 : Fin (r + 8) := ⟨r + 5, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let lamCode : Code .standard (r + 8) :=
    if 0 < symAlpha φ then .op (.copy s1 s1)
    else
      .seq (.op (.const s2 (k - 2))) <|
      .seq (.op (.bin .mul s2 s2 s0)) <|
      .op (.bin .sub s1 s2 s1)
  let bExtraCode : Code .standard (r + 8) :=
    if needIntra then
      .seq (.op (.const s3 1)) <|
      .seq (.op (.bin .sub s3 s0 s3)) <|
      .seq (.op (.const s4 (k * (k - 1)))) <|
      .seq (.op (.bin .mul s3 s4 s3)) <|
      .op (.bin .add s2 s2 s3)
    else .op (.copy s2 s2)
  .seq (.op (.const s0 1)) <|
  .seq (.op (.load s0 s0)) <|
  .seq (.op (.const s1 N_cap)) <|
  .seq (.op (.bin .add s0 s0 s1)) <|
  .seq (.op (.const s1 (k - 2))) <|
  .seq (.op (.bin .mul s1 s1 s0)) <|
  .seq (.op (.const s2 B)) <|
  .seq (.op (.bin .mul s0 s0 s2)) <|
  .seq lamCode <|
  .seq (.op (.const rAux1 aTerm)) <|
  .seq (.op (.const rAux2 0)) <|
  .seq (.op (.const s2 (k.choose 2))) <|
  .seq (.op (.bin .mul s2 s2 s1)) <|
  .seq bExtraCode <|
  .seq (.op (.const s3 bPos)) <|
  .seq (.op (.bin .mul s3 s3 s2)) <|
  .seq (.op (.bin .add rAux1 rAux1 s3)) <|
  .seq (.op (.const s3 bNeg)) <|
  .seq (.op (.bin .mul s3 s3 s2)) <|
  .seq (.op (.bin .add rAux2 rAux2 s3)) <|
  .seq (.op (.const s3 1)) <|
  .seq (.op (.bin .sub s3 s0 s3)) <|
  .seq (.op (.bin .mul s2 s0 s3)) <|
  .seq (.op (.const s3 2)) <|
  .op (.bin .div s2 s2 s3)

private def deg3CalcPart2G {r : ℕ} (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : Code .standard (r + 8) :=
  let needIntra := deg3NeedIntra φ
  let gPos := if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0
  let gNeg := if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs
  let rFlag : Fin (r + 8) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s0 : Fin (r + 8) := ⟨r + 3, Nat.add_lt_add_left (by decide) r⟩
  let s1 : Fin (r + 8) := ⟨r + 4, Nat.add_lt_add_left (by decide) r⟩
  let s2 : Fin (r + 8) := ⟨r + 5, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let gExtraCode : Code .standard (r + 8) :=
    if needIntra then
      .seq (.op (.const s4 k)) <|
      .seq (.op (.bin .mul s4 s2 s4)) <|
      .seq (.op (.bin .add s3 s3 s4)) <|
      .seq (.op (.const rFlag k)) <|
      .seq (.op (.bin .mul rFlag rFlag s0)) <|
      .seq (.op (.const s4 3)) <|
      .seq (.op (.bin .sub rFlag rFlag s4)) <|
      .seq (.op (.const s4 1)) <|
      .seq (.op (.bin .sub s4 s0 s4)) <|
      .seq (.op (.bin .mul s4 s4 rFlag)) <|
      .op (.bin .add s3 s3 s4)
    else .op (.copy s3 s3)
  .seq (.op (.const s4 (k - 1))) <|
  .seq (.op (.bin .mul s3 s1 s4)) <|
  .seq (.op (.bin .mul s3 s3 s0)) <|
  .seq (.op (.const s4 2)) <|
  .seq (.op (.bin .div s3 s3 s4)) <|
  .seq gExtraCode <|
  .seq (.op (.const s4 k)) <|
  .seq (.op (.bin .mul s3 s4 s3)) <|
  .seq (.op (.const s4 gPos)) <|
  .seq (.op (.bin .mul s4 s4 s3)) <|
  .seq (.op (.bin .add rAux1 rAux1 s4)) <|
  .seq (.op (.const s4 gNeg)) <|
  .seq (.op (.bin .mul s4 s4 s3)) <|
  .op (.bin .add rAux2 rAux2 s4)

private def deg3CalcPart2Da {r : ℕ} (needIntra : Bool) (k : ℕ) :
    Code .standard (r + 8) :=
  let rFlag : Fin (r + 8) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩
  let s0 : Fin (r + 8) := ⟨r + 3, Nat.add_lt_add_left (by decide) r⟩
  let s1 : Fin (r + 8) := ⟨r + 4, Nat.add_lt_add_left (by decide) r⟩
  let s2 : Fin (r + 8) := ⟨r + 5, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let dExtraCode : Code .standard (r + 8) :=
    if needIntra then
      .seq (.op (.const s4 k)) <|
      .seq (.op (.bin .mul s4 s4 s2)) <|
      .seq (.op (.const rFlag k)) <|
      .seq (.op (.bin .mul rFlag rFlag s0)) <|
      .seq (.op (.const s1 2)) <|
      .seq (.op (.bin .sub rFlag rFlag s1)) <|
      .seq (.op (.bin .mul s4 s4 rFlag)) <|
      .op (.bin .add s3 s3 s4)
    else .op (.copy s3 s3)
  .seq (.op (.const s4 (k.choose 2))) <|
  .seq (.op (.bin .mul s3 s1 s4)) <|
  .seq (.op (.bin .mul s4 s0 s0)) <|
  .seq (.op (.bin .mul s3 s3 s4)) <|
  .seq (.op (.const s4 3)) <|
  .seq (.op (.bin .div s3 s3 s4)) <|
  dExtraCode

private def deg3CalcPart2Db {r : ℕ} (dPos dNeg : ℕ) :
    Code .standard (r + 8) :=
  let rFlag : Fin (r + 8) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  .seq (.op (.const s4 dPos)) <|
  .seq (.op (.bin .mul s4 s4 s3)) <|
  .seq (.op (.bin .add rAux1 rAux1 s4)) <|
  .seq (.op (.const s4 dNeg)) <|
  .seq (.op (.bin .mul s4 s4 s3)) <|
  .seq (.op (.bin .add rAux2 rAux2 s4)) <|
  .op (.const rFlag 0)

private def deg3CalcPart2D {r : ℕ} (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : Code .standard (r + 8) :=
  .seq (deg3CalcPart2Da (deg3NeedIntra φ) k)
    (deg3CalcPart2Db
      (if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0)
      (if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs))

/-- Straight-line `Code .standard (r + 8)` routine loading `N = mem[1]` and computing
`rFlag = 0`, `rAux1 = deg3PosPart φ k N`, `rAux2 = deg3NegPart φ k N` without touching memory. -/
def deg3CalcAuxCode {r : ℕ} (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : Code .standard (r + 8) :=
  .seq (deg3CalcPart1 φ k) (.seq (deg3CalcPart2G φ k) (deg3CalcPart2D φ k))

/-- Upper bound constant `deg3CalcBound φ k` such that every intermediate value of
`deg3CalcAuxCode φ k` on an `N`-vertex hypergraph is `≤ deg3CalcBound φ k * (N + 1) ^ 3`. -/
@[expose] def deg3CalcBound (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : ℕ :=
  let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs + (symGamma φ).natAbs +
    (symDelta φ).natAbs + 10
  let M_n := (deg3PadCap φ k + 1) * templateSize 3 k + 4
  20 * S_coeff * (k + k.choose 2 + k.choose 3 + 4) ^ 2 * M_n ^ 3

/-- Formula for `deg3CalcBound φ k`. -/
theorem deg3CalcBound_eq (φ : (Fin 3 → Bool) → Bool) (k : ℕ) :
    let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs + (symGamma φ).natAbs +
      (symDelta φ).natAbs + 10
    let M_n := (deg3PadCap φ k + 1) * templateSize 3 k + 4
    deg3CalcBound φ k =
      20 * S_coeff * (k + k.choose 2 + k.choose 3 + 4) ^ 2 * M_n ^ 3 := rfl

private lemma deg3Calc_bounds (φ : (Fin 3 → Bool) → Bool) {k N : ℕ} (hk : 3 < k) :
    let N_cap := deg3PadCap φ k
    let N_pad := N + N_cap
    let B := templateSize 3 k
    let n := N_pad * B
    let μ := (k - 2) * N_pad
    let lam := targetLambda φ k n μ
    let deg1 := (lam * (k - 1) * n) / 2
    let m_tgt := (lam * k.choose 2 * (n * n)) / 3
    let nC2 := (n * (n - 1)) / 2
    let needIntra := deg3NeedIntra φ
    let bMult := if needIntra then k.choose 2 * lam + k * (k - 1) * (n - 1) else k.choose 2 * lam
    let gBase := if needIntra then deg1 + (nC2 * k + (n - 1) * (k * n - 3)) else deg1
    let gMult :=
      if needIntra then k * (deg1 + (nC2 * k + (n - 1) * (k * n - 3))) else k * deg1
    let dMult := if needIntra then m_tgt + k * nC2 * (k * n - 2) else m_tgt
    let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs +
      (symGamma φ).natAbs + (symDelta φ).natAbs + 10
    let K_f := k + k.choose 2 + k.choose 3 + 4
    let M_n := (N_cap + 1) * B + 4
    let Q := M_n * (N + 1)
    let U := deg3CalcBound φ k * (N + 1) ^ 3
    N_pad ≤ Q ∧ n ≤ Q ∧ B ≤ Q ∧
    μ ≤ K_f * Q ∧ (k - 2) * n ≤ K_f * Q ∧ lam ≤ K_f * Q ∧
    bMult ≤ 2 * K_f ^ 2 * Q ∧ nC2 ≤ Q * Q ∧
    lam * (k - 1) * n ≤ K_f ^ 2 * (Q * Q) ∧ deg1 ≤ K_f ^ 2 * (Q * Q) ∧
    gBase ≤ 3 * K_f ^ 2 * (Q * Q) ∧ gMult ≤ 3 * K_f ^ 2 * Q ^ 3 ∧
    lam * k.choose 2 * (n * n) ≤ K_f ^ 2 * Q ^ 3 ∧ m_tgt ≤ K_f ^ 2 * Q ^ 3 ∧
    dMult ≤ 2 * K_f ^ 2 * Q ^ 3 ∧ deg3PosPart φ k N ≤ U ∧ deg3NegPart φ k N ≤ U ∧
    Q ≤ Q ^ 3 ∧ Q * Q ≤ Q ^ 3 ∧ Q ^ 3 ≤ U ∧
    3 * K_f ^ 2 * Q ^ 3 ≤ U ∧ 2 * K_f ^ 2 * Q ≤ U ∧ K_f * Q ≤ U ∧ K_f ^ 2 ≤ U ∧
    (∀ v ≤ K_f, v ≤ U) ∧ S_coeff ≤ U ∧ 3 * K_f ^ 2 * (Q * Q) ≤ U ∧
    K_f * (Q * Q) ≤ U ∧ 1 ≤ U ∧ 2 ≤ U ∧ 3 ≤ U := by
  intro N_cap N_pad B n μ lam deg1 m_tgt nC2 needIntra bMult gBase gMult dMult
    S_coeff K_f M_n Q U
  have hk_pow_all : ∀ m : ℕ, 3 < m → m ≤ 3 ^ m.choose 3 := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm1
      by_cases hm3 : m = 3
      · subst hm3; decide
      · have hih := ih (by omega)
        have hch : m.choose 3 < (m + 1).choose 3 := by
          have hstep : (m + 1).choose 3 = m.choose 3 + m.choose 2 := by
            simpa [Nat.add_comm] using Nat.choose_succ_succ m 2
          have : 0 < m.choose 2 := Nat.choose_pos (by omega)
          omega
        calc m + 1 ≤ 3 ^ m.choose 3 + 1 := Nat.add_le_add_right hih 1
          _ ≤ 3 ^ m.choose 3 * 3 := by
              have := Nat.one_le_pow (m.choose 3) 3 (by decide); omega
          _ = 3 ^ (m.choose 3 + 1) := by rw [pow_succ]
          _ ≤ 3 ^ (m + 1).choose 3 := Nat.pow_le_pow_right (by decide) hch
  have hgMult_eq : gMult = k * gBase := by dsimp [gMult, gBase]; split_ifs <;> rfl
  let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
  let bPos := if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0
  let bNeg := if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs
  let gPos := if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0
  let gNeg := if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs
  let dPos := if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0
  let dNeg := if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs
  obtain ⟨S_c, hS_def⟩ : ∃ x, x = S_coeff := ⟨_, rfl⟩
  obtain ⟨Kf, hKf_def⟩ : ∃ x, x = K_f := ⟨_, rfl⟩
  obtain ⟨Mn, hMn_def⟩ : ∃ x, x = M_n := ⟨_, rfl⟩
  obtain ⟨Qv, hQ_def⟩ : ∃ x, x = Mn * (N + 1) := ⟨_, rfl⟩
  have hQ_eq : Q = Qv := by rw [hQ_def, hMn_def]
  rw [hQ_eq, ← hS_def, ← hKf_def]
  have hNpad_le : N_pad ≤ (N_cap + 1) * (N + 1) := by
    have : (N_cap + 1) * (N + 1) = N + N_cap + N_cap * N + 1 := by ring
    dsimp only [N_pad]; omega
  have hn_le_Q : n ≤ Qv := by
    rw [hQ_def, hMn_def]; dsimp only [M_n]
    calc N_pad * B ≤ ((N_cap + 1) * (N + 1)) * B := Nat.mul_le_mul_right B hNpad_le
      _ = ((N_cap + 1) * B) * (N + 1) := by ring
      _ ≤ ((N_cap + 1) * B + 4) * (N + 1) := Nat.mul_le_mul_right _ (by omega)
  have hB_pos : 1 ≤ B := templateSize_pos (by decide) k
  have hMn_ge5 : 5 ≤ Mn := by
    rw [hMn_def]; dsimp only [M_n]
    have : 1 ≤ (N_cap + 1) * B := Nat.mul_pos (Nat.succ_pos N_cap) hB_pos; omega
  have hN1_pos : 1 ≤ N + 1 := Nat.succ_pos N
  have hB_le_Q : B ≤ Qv := by
    have hBM : B ≤ Mn := by
      rw [hMn_def]; dsimp only [M_n]
      exact (Nat.le_mul_of_pos_left B (Nat.succ_pos N_cap)).trans (Nat.le_add_right _ 4)
    rw [hQ_def]; exact hBM.trans (Nat.le_mul_of_pos_right Mn hN1_pos)
  have hU_eq : U = 20 * S_c * Kf ^ 2 * Qv ^ 3 := by
    dsimp only [U, deg3CalcBound]
    rw [hQ_def, Nat.mul_pow Mn (N + 1) 3, hS_def, hKf_def, hMn_def]; ring
  have hQ_ge5 : 5 ≤ Qv := by rw [hQ_def]; exact hMn_ge5.trans (Nat.le_mul_of_pos_right Mn hN1_pos)
  have hNpad_le_Q : N_pad ≤ Qv :=
    ((Nat.mul_one N_pad).symm.trans_le (Nat.mul_le_mul_left N_pad hB_pos)).trans hn_le_Q
  have hk_le_Kf : k ≤ Kf := by rw [hKf_def]; dsimp [K_f]; omega
  have hc2_le_Kf : k.choose 2 ≤ Kf := by rw [hKf_def]; dsimp [K_f]; omega
  have hc3_le_Kf : k.choose 3 ≤ Kf := by rw [hKf_def]; dsimp [K_f]; omega
  have hμ_le : μ ≤ Kf * Qv := Nat.mul_le_mul (by omega) hNpad_le_Q
  have hkn_le : (k - 2) * n ≤ Kf * Qv := Nat.mul_le_mul (by omega) hn_le_Q
  have hlam_le : lam ≤ Kf * Qv := by
    dsimp only [lam]; rw [targetLambda_eq]; split_ifs
    · exact hμ_le
    · exact (Nat.sub_le _ _).trans hkn_le
  have hQ_le_Q3 : Qv ≤ Qv ^ 3 := Nat.le_self_pow (by decide) Qv
  have hQ2_le_Q3 : Qv * Qv ≤ Qv ^ 3 := by
    calc Qv * Qv = Qv * Qv * 1 := (Nat.mul_one _).symm
      _ ≤ Qv * Qv * Qv := Nat.mul_le_mul_left _ (by omega)
      _ = Qv ^ 3 := by ring
  have hKf_pos : 4 ≤ Kf := by rw [hKf_def]; dsimp [K_f]; omega
  have hSc_pos : 10 ≤ S_c := by rw [hS_def]; dsimp [S_coeff]; omega
  have hU_ge : 20 * S_c * Kf ^ 2 * Qv ^ 3 ≤ U := le_of_eq hU_eq.symm
  have h1_U : ∀ c ≤ 20 * S_c * Kf ^ 2, c * Qv ^ 3 ≤ U := fun c hc ↦
    (Nat.mul_le_mul_right (Qv ^ 3) hc).trans hU_ge
  have hbMult_le : bMult ≤ 2 * Kf ^ 2 * Qv := by
    dsimp only [bMult]
    have h1 : k.choose 2 * lam ≤ Kf ^ 2 * Qv := by
      calc k.choose 2 * lam ≤ Kf * (Kf * Qv) := Nat.mul_le_mul hc2_le_Kf hlam_le
        _ = Kf ^ 2 * Qv := by ring
    split_ifs
    · have h2 : k * (k - 1) * (n - 1) ≤ Kf ^ 2 * Qv := by
        calc k * (k - 1) * (n - 1) ≤ Kf * Kf * Qv :=
              Nat.mul_le_mul (Nat.mul_le_mul hk_le_Kf (by omega)) ((Nat.sub_le n 1).trans hn_le_Q)
          _ = Kf ^ 2 * Qv := by ring
      have h3 : Kf ^ 2 * Qv + Kf ^ 2 * Qv = 2 * Kf ^ 2 * Qv := by ring
      omega
    · calc k.choose 2 * lam ≤ 1 * (Kf ^ 2 * Qv) := by rw [Nat.one_mul]; exact h1
        _ ≤ 2 * (Kf ^ 2 * Qv) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 * Kf ^ 2 * Qv := by ring
  have hnC2_le : nC2 ≤ Qv * Qv :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul hn_le_Q ((Nat.sub_le n 1).trans hn_le_Q))
  have hlam_k1_n_le : lam * (k - 1) * n ≤ Kf ^ 2 * (Qv * Qv) := by
    calc lam * (k - 1) * n ≤ ((Kf * Qv) * Kf) * Qv :=
          Nat.mul_le_mul (Nat.mul_le_mul hlam_le (by omega)) hn_le_Q
      _ = Kf ^ 2 * (Qv * Qv) := by ring
  have hdeg1_le : deg1 ≤ Kf ^ 2 * (Qv * Qv) := (Nat.div_le_self _ 2).trans hlam_k1_n_le
  have hKf_le_Kf2 : Kf ≤ Kf ^ 2 := Nat.le_self_pow (by decide) Kf
  have hgBase_le : gBase ≤ 3 * Kf ^ 2 * (Qv * Qv) := by
    dsimp only [gBase]; split_ifs
    · have h1 : nC2 * k ≤ Kf ^ 2 * (Qv * Qv) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul (hk_le_Kf.trans hKf_le_Kf2) hnC2_le
      have h2 : (n - 1) * (k * n - 3) ≤ Kf ^ 2 * (Qv * Qv) := by
        calc (n - 1) * (k * n - 3) ≤ Qv * (Kf * Qv) :=
              Nat.mul_le_mul ((Nat.sub_le n 1).trans hn_le_Q)
                ((Nat.sub_le _ 3).trans (Nat.mul_le_mul hk_le_Kf hn_le_Q))
          _ = Kf * (Qv * Qv) := by ring
          _ ≤ Kf ^ 2 * (Qv * Qv) := Nat.mul_le_mul_right _ hKf_le_Kf2
      have h3 : Kf ^ 2 * (Qv * Qv) + (Kf ^ 2 * (Qv * Qv) + Kf ^ 2 * (Qv * Qv)) =
          3 * Kf ^ 2 * (Qv * Qv) := by ring
      omega
    · calc deg1 ≤ 1 * (Kf ^ 2 * (Qv * Qv)) := by rw [Nat.one_mul]; exact hdeg1_le
        _ ≤ 3 * (Kf ^ 2 * (Qv * Qv)) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 * Kf ^ 2 * (Qv * Qv) := by ring
  have hgMult_le : gMult ≤ 3 * Kf ^ 2 * Qv ^ 3 := by
    rw [hgMult_eq]
    have hk_le_Q : k ≤ Qv := (hk_pow_all k hk).trans hB_le_Q
    calc k * gBase ≤ Qv * (3 * Kf ^ 2 * (Qv * Qv)) := Nat.mul_le_mul hk_le_Q hgBase_le
      _ = 3 * Kf ^ 2 * Qv ^ 3 := by ring
  have hlam_c2_n2_le : lam * k.choose 2 * (n * n) ≤ Kf ^ 2 * Qv ^ 3 := by
    calc lam * k.choose 2 * (n * n) ≤ (Kf * Qv) * Kf * (Qv * Qv) :=
          Nat.mul_le_mul (Nat.mul_le_mul hlam_le hc2_le_Kf) (Nat.mul_le_mul hn_le_Q hn_le_Q)
      _ = Kf ^ 2 * Qv ^ 3 := by ring
  have hm_tgt_le : m_tgt ≤ Kf ^ 2 * Qv ^ 3 := (Nat.div_le_self _ 3).trans hlam_c2_n2_le
  have hdMult_le : dMult ≤ 2 * Kf ^ 2 * Qv ^ 3 := by
    dsimp only [dMult]; split_ifs
    · have h2 : k * nC2 * (k * n - 2) ≤ Kf ^ 2 * Qv ^ 3 := by
        calc k * nC2 * (k * n - 2) ≤ Kf * (Qv * Qv) * (Kf * Qv) :=
              Nat.mul_le_mul (Nat.mul_le_mul hk_le_Kf hnC2_le)
                ((Nat.sub_le _ 2).trans (Nat.mul_le_mul hk_le_Kf hn_le_Q))
          _ = Kf ^ 2 * Qv ^ 3 := by ring
      have h3 : Kf ^ 2 * Qv ^ 3 + Kf ^ 2 * Qv ^ 3 = 2 * Kf ^ 2 * Qv ^ 3 := by ring
      omega
    · calc m_tgt ≤ 1 * (Kf ^ 2 * Qv ^ 3) := by rw [Nat.one_mul]; exact hm_tgt_le
        _ ≤ 2 * (Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 * Kf ^ 2 * Qv ^ 3 := by ring
  have hpos_le : deg3PosPart φ k N ≤ U := by
    have ha_le : aTerm ≤ S_c * Kf ^ 2 * Qv ^ 3 := by
      dsimp only [aTerm]; split_ifs
      · have h1 : k.choose 3 * (symAlpha φ).natAbs ≤ S_c * Kf ^ 2 := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul (by rw [hS_def]; dsimp [S_coeff]; omega) (hc3_le_Kf.trans hKf_le_Kf2)
        exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 Qv (by omega)))
      · exact Nat.zero_le _
    have hb_le : bPos * bMult ≤ 2 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hbP : bPos ≤ S_c := by rw [hS_def]; dsimp [bPos, S_coeff]; split_ifs <;> omega
      calc bPos * bMult ≤ S_c * (2 * Kf ^ 2 * Qv) := Nat.mul_le_mul hbP hbMult_le
        _ ≤ S_c * (2 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_le_Q3)
        _ = 2 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    have hg_le : gPos * gMult ≤ 3 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hgP : gPos ≤ S_c := by rw [hS_def]; dsimp [gPos, S_coeff]; split_ifs <;> omega
      calc gPos * gMult ≤ S_c * (3 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul hgP hgMult_le
        _ = 3 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    have hd_le : dPos * dMult ≤ 2 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hdP : dPos ≤ S_c := by rw [hS_def]; dsimp [dPos, S_coeff]; split_ifs <;> omega
      calc dPos * dMult ≤ S_c * (2 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul hdP hdMult_le
        _ = 2 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    change aTerm + bPos * bMult + gPos * gMult + dPos * dMult ≤ U
    calc aTerm + bPos * bMult + gPos * gMult + dPos * dMult
        ≤ 8 * (S_c * Kf ^ 2 * Qv ^ 3) := by
          have : S_c * Kf ^ 2 * Qv ^ 3 + 2 * S_c * Kf ^ 2 * Qv ^ 3 +
              3 * S_c * Kf ^ 2 * Qv ^ 3 + 2 * S_c * Kf ^ 2 * Qv ^ 3 =
              8 * (S_c * Kf ^ 2 * Qv ^ 3) := by ring
          omega
      _ ≤ 20 * (S_c * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 20 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
      _ ≤ U := hU_ge
  have hneg_le : deg3NegPart φ k N ≤ U := by
    have hb_le : bNeg * bMult ≤ 2 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hbN : bNeg ≤ S_c := by rw [hS_def]; dsimp [bNeg, S_coeff]; split_ifs <;> omega
      calc bNeg * bMult ≤ S_c * (2 * Kf ^ 2 * Qv) := Nat.mul_le_mul hbN hbMult_le
        _ ≤ S_c * (2 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_le_Q3)
        _ = 2 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    have hg_le : gNeg * gMult ≤ 3 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hgN : gNeg ≤ S_c := by rw [hS_def]; dsimp [gNeg, S_coeff]; split_ifs <;> omega
      calc gNeg * gMult ≤ S_c * (3 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul hgN hgMult_le
        _ = 3 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    have hd_le : dNeg * dMult ≤ 2 * S_c * Kf ^ 2 * Qv ^ 3 := by
      have hdN : dNeg ≤ S_c := by rw [hS_def]; dsimp [dNeg, S_coeff]; split_ifs <;> omega
      calc dNeg * dMult ≤ S_c * (2 * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul hdN hdMult_le
        _ = 2 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
    change bNeg * bMult + gNeg * gMult + dNeg * dMult ≤ U
    calc bNeg * bMult + gNeg * gMult + dNeg * dMult
        ≤ 7 * (S_c * Kf ^ 2 * Qv ^ 3) := by
          have : 2 * S_c * Kf ^ 2 * Qv ^ 3 + 3 * S_c * Kf ^ 2 * Qv ^ 3 +
              2 * S_c * Kf ^ 2 * Qv ^ 3 = 7 * (S_c * Kf ^ 2 * Qv ^ 3) := by ring
          omega
      _ ≤ 20 * (S_c * Kf ^ 2 * Qv ^ 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 20 * S_c * Kf ^ 2 * Qv ^ 3 := by ring
      _ ≤ U := hU_ge
  have hKf2_pos : 1 ≤ Kf ^ 2 := Nat.one_le_pow 2 Kf (by omega)
  have hQ3_pos : 1 ≤ Qv ^ 3 := Nat.one_le_pow 3 Qv (by omega)
  have hQ3_le_U : Qv ^ 3 ≤ U :=
    (Nat.one_mul (Qv ^ 3)).symm.trans_le (h1_U 1 (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      hKf2_pos))
  have hKf2Q3_le_U : 3 * Kf ^ 2 * Qv ^ 3 ≤ U :=
    h1_U (3 * Kf ^ 2) (by
      calc 3 * Kf ^ 2 ≤ (20 * S_c) * Kf ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = 20 * S_c * Kf ^ 2 := by ring)
  have h2Kf2Q_le_U : 2 * Kf ^ 2 * Qv ≤ U :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hQ_le_Q3).trans hKf2Q3_le_U
  have hKfQ_le_U : Kf * Qv ≤ U :=
    (Nat.mul_le_mul_right Qv (hKf_le_Kf2.trans (Nat.le_mul_of_pos_left _ (by decide)))).trans
      h2Kf2Q_le_U
  have hKf2_le_U : Kf ^ 2 ≤ U := by
    calc Kf ^ 2 ≤ Kf ^ 2 * Qv := Nat.le_mul_of_pos_right (Kf ^ 2) (by omega : 0 < Qv)
      _ ≤ 2 * (Kf ^ 2 * Qv) := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
      _ = 2 * Kf ^ 2 * Qv := by ring
      _ ≤ U := h2Kf2Q_le_U
  have hKf_U : ∀ v ≤ Kf, v ≤ U := fun v hv ↦
    (hv.trans (Nat.le_mul_of_pos_right Kf (by omega))).trans hKfQ_le_U
  have hS_le_U : S_c ≤ U :=
    (Nat.le_mul_of_pos_right S_c hQ3_pos).trans
      (h1_U S_c (by
        calc S_c ≤ S_c * (20 * Kf ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) hKf2_pos)
          _ = 20 * S_c * Kf ^ 2 := by ring))
  have h3Kf2Q2_le_U : 3 * Kf ^ 2 * (Qv * Qv) ≤ U :=
    (Nat.mul_le_mul_left _ hQ2_le_Q3).trans hKf2Q3_le_U
  have hKfQ2_le_U : Kf * (Qv * Qv) ≤ U :=
    (Nat.mul_le_mul_right _ (hKf_le_Kf2.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))).trans
      h3Kf2Q2_le_U
  exact ⟨hNpad_le_Q, hn_le_Q, hB_le_Q, hμ_le, hkn_le, hlam_le, hbMult_le, hnC2_le, hlam_k1_n_le,
    hdeg1_le, hgBase_le, hgMult_le, hlam_c2_n2_le, hm_tgt_le, hdMult_le, hpos_le, hneg_le,
    hQ_le_Q3, hQ2_le_Q3, hQ3_le_U, hKf2Q3_le_U, h2Kf2Q_le_U, hKfQ_le_U, hKf2_le_U, hKf_U,
    hS_le_U, h3Kf2Q2_le_U, hKfQ2_le_U, (by omega : 1 ≤ Qv).trans (hQ_le_Q3.trans hQ3_le_U),
    (by omega : 2 ≤ Qv).trans (hQ_le_Q3.trans hQ3_le_U),
    (by omega : 3 ≤ Qv).trans (hQ_le_Q3.trans hQ3_le_U)⟩

private lemma exec_deg3CalcPart1 {r w k N : ℕ} (φ : (Fin 3 → Bool) → Bool)
    (hk : 3 < k) (H : TauCeti.UniformHypergraph 3 (Fin N))
    (hfit : Fits w (deg3CalcBound φ k * (N + 1) ^ 3)) :
    let inp := encodeUniformHypergraph N H
    let N_pad := N + deg3PadCap φ k
    let n := N_pad * templateSize 3 k
    let μ := (k - 2) * N_pad
    let lam := targetLambda φ k n μ
    let bMult :=
      if deg3NeedIntra φ then k.choose 2 * lam + k * (k - 1) * (n - 1) else k.choose 2 * lam
    let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
    let bPos := if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0
    let bNeg := if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs
    ∃ c5 : Data (r + 8),
      ExecWithin w (deg3CalcPart1 (r := r) φ k) (.init inp) c5 32 ∧
      c5.mem = (Data.init inp : Data (r + 8)).mem ∧
      c5.regs ⟨r + 3, by omega⟩ = n ∧
      c5.regs ⟨r + 4, by omega⟩ = lam ∧
      c5.regs ⟨r + 5, by omega⟩ = (n * (n - 1)) / 2 ∧
      c5.regs ⟨r + 1, by omega⟩ = aTerm + bPos * bMult ∧
      c5.regs ⟨r + 2, by omega⟩ = bNeg * bMult := by
  extract_lets inp N_pad n μ lam bMult aTerm bPos bNeg
  let N_cap := deg3PadCap φ k
  let B := templateSize 3 k
  let deg1 := (lam * (k - 1) * n) / 2
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let nC2 := (n * (n - 1)) / 2
  let needIntra := deg3NeedIntra φ
  let gMult :=
    if needIntra then k * (deg1 + (nC2 * k + (n - 1) * (k * n - 3))) else k * deg1
  let dMult := if needIntra then m_tgt + k * nC2 * (k * n - 2) else m_tgt
  let gPos := if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0
  let gNeg := if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs
  let dPos := if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0
  let dNeg := if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs
  let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs +
    (symGamma φ).natAbs + (symDelta φ).natAbs + 10
  let K_f := k + k.choose 2 + k.choose 3 + 4
  let M_n := (N_cap + 1) * B + 4
  let Q := M_n * (N + 1)
  let U := deg3CalcBound φ k * (N + 1) ^ 3
  have hk_le_Kf : k ≤ K_f := by dsimp [K_f]; omega
  have hc2_le_Kf : k.choose 2 ≤ K_f := by dsimp [K_f]; omega
  have hpos_def : deg3PosPart φ k N = aTerm + bPos * bMult + gPos * gMult + dPos * dMult := rfl
  have hneg_def : deg3NegPart φ k N = bNeg * bMult + gNeg * gMult + dNeg * dMult := rfl
  have hbd : ∀ v ≤ U, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hNpad_le_Q, hn_le_Q, hB_le_Q, hμ_le, hkn_le, hlam_le, hbMult_le, hnC2_le, _,
    _, _, _, _, _, _, hpos_le, hneg_le,
    hQ_le_Q3, hQ2_le_Q3, hQ3_le_U, _, h2Kf2Q_le_U, hKfQ_le_U, hKf2_le_U, hKf_U,
    hS_le_U, _, _, h1_le_U, h2_le_U, _⟩ := deg3Calc_bounds φ (N := N) hk
  rw [hpos_def] at hpos_le; rw [hneg_def] at hneg_le
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s0 : Fin (r + 8) := ⟨r + 3, Nat.add_lt_add_left (by decide) r⟩
  let s1 : Fin (r + 8) := ⟨r + 4, Nat.add_lt_add_left (by decide) r⟩
  let s2 : Fin (r + 8) := ⟨r + 5, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let x0 : Data (r + 8) := .init inp
  have hx0_m1 : x0.mem 1 = N := init_mem_encodeUniformHypergraph_one N H
  let p1 := x0.set s0 1; let p2 := p1.set s0 N; let p3 := p2.set s1 N_cap
  let p4 := p3.set s0 N_pad; let p5 := p4.set s1 (k - 2); let p6 := p5.set s1 μ
  let p7 := p6.set s2 B; let p8 := p7.set s0 n
  have ep1 : ExecWithin (B := .standard) w (.op (.const s0 1)) x0 p1 1 :=
    ExecWithin.const (hbd 1 h1_le_U)
  have ep2 : ExecWithin (B := .standard) w (.op (.load s0 s0)) p1 p2 1 :=
    exec_load' s0 s0 p1 N (by change x0.mem ((x0.set s0 1).regs s0) = N; simp [hx0_m1])
  have ep3 : ExecWithin (B := .standard) w (.op (.const s1 N_cap)) p2 p3 1 :=
    ExecWithin.const (hbd N_cap (le_trans (Nat.le_add_left N_cap N) (hNpad_le_Q.trans
      (hQ_le_Q3.trans hQ3_le_U))))
  have ep4 : ExecWithin w (.op (.bin .add s0 s0 s1)) p3 p4 1 :=
    exec_bin' .add _ _ _ p3 N_pad
      (by simp [p3, p2, s0, s1, Fin.ext_iff, BinOp.eval, N_pad, N_cap])
      (hbd N_pad (hNpad_le_Q.trans (hQ_le_Q3.trans hQ3_le_U)))
  have ep5 : ExecWithin (B := .standard) w (.op (.const s1 (k - 2))) p4 p5 1 :=
    ExecWithin.const (hbd (k - 2) (hKf_U _ (by omega)))
  have ep6 : ExecWithin w (.op (.bin .mul s1 s1 s0)) p5 p6 1 :=
    exec_bin' .mul _ _ _ p5 μ (by simp [p5, p4, s0, s1, Fin.ext_iff, BinOp.eval, μ])
      (hbd μ (hμ_le.trans hKfQ_le_U))
  have ep7 : ExecWithin (B := .standard) w (.op (.const s2 B)) p6 p7 1 :=
    ExecWithin.const (hbd B ((hB_le_Q.trans hQ_le_Q3).trans hQ3_le_U))
  have ep8 : ExecWithin w (.op (.bin .mul s0 s0 s2)) p7 p8 1 :=
    exec_bin' .mul _ _ _ p7 n (by simp [p7, p6, p5, p4, s0, s1, s2, Fin.ext_iff, BinOp.eval, n, B])
      (hbd n ((hn_le_Q.trans hQ_le_Q3).trans hQ3_le_U))
  have elam : ∃ p9 : Data (r + 8),
      ExecWithin w
        (if 0 < symAlpha φ then .op (.copy s1 s1)
         else .seq (.op (.const s2 (k - 2)))
           (.seq (.op (.bin .mul s2 s2 s0)) (.op (.bin .sub s1 s2 s1)))) p8 p9 3 ∧
      p9.mem = x0.mem ∧ p9.regs s0 = n ∧ p9.regs s1 = lam := by
    by_cases ha : 0 < symAlpha φ
    · rw [ite_eq_left ha]
      refine ⟨p8.set s1 (p8.regs s1), ExecWithin.copy.mono (by decide), rfl,
        by simp [p8, s0, s1, Fin.ext_iff],
        by simp [p8, p7, p6, s0, s1, s2, Fin.ext_iff, lam, targetLambda_eq, ha]⟩
    · rw [ite_eq_right ha]
      let q1 := p8.set s2 (k - 2); let q2 := q1.set s2 ((k - 2) * n); let p9 := q2.set s1 lam
      have eq1 : ExecWithin (B := .standard) w (.op (.const s2 (k - 2))) p8 q1 1 :=
        ExecWithin.const (hbd (k - 2) (hKf_U _ (by omega)))
      have eq2 : ExecWithin w (.op (.bin .mul s2 s2 s0)) q1 q2 1 :=
        exec_bin' .mul _ _ _ q1 ((k - 2) * n) (by simp [q1, p8, s0, s2, Fin.ext_iff, BinOp.eval])
          (hbd ((k - 2) * n) (hkn_le.trans hKfQ_le_U))
      have eq3 : ExecWithin w (.op (.bin .sub s1 s2 s1)) q2 p9 1 :=
        exec_bin' .sub _ _ _ q2 lam
          (by simp [q2, q1, p8, p7, p6, s0, s1, s2, Fin.ext_iff, BinOp.eval, lam, targetLambda_eq,
                ha])
          (hbd lam (hlam_le.trans hKfQ_le_U))
      exact ⟨p9, (eq1.seq (eq2.seq eq3)).mono (by decide), rfl,
        by simp [p9, q2, q1, p8, s0, s1, s2, Fin.ext_iff], by simp [p9]⟩
  obtain ⟨p9, ep9, hp9_mem, hp9_s0, hp9_s1⟩ := elam
  let p10 := p9.set rAux1 aTerm; let p11 := p10.set rAux2 0
  have ep10 : ExecWithin (B := .standard) w (.op (.const rAux1 aTerm)) p9 p10 1 :=
    ExecWithin.const (hbd aTerm (by omega))
  have ep11 : ExecWithin (B := .standard) w (.op (.const rAux2 0)) p10 p11 1 :=
    ExecWithin.const (fits_zero w)
  let b1 := p11.set s2 (k.choose 2); let b2 := b1.set s2 (k.choose 2 * lam)
  have eb1 : ExecWithin (B := .standard) w (.op (.const s2 (k.choose 2))) p11 b1 1 :=
    ExecWithin.const (hbd (k.choose 2) (hKf_U _ hc2_le_Kf))
  have eb2 : ExecWithin w (.op (.bin .mul s2 s2 s1)) b1 b2 1 :=
    exec_bin' .mul _ _ _ b1 (k.choose 2 * lam)
      (by simp [b1, p11, p10, rAux1, rAux2, s1, s2, Fin.ext_iff, hp9_s1, BinOp.eval])
      (hbd _ (le_trans (Nat.mul_le_mul hc2_le_Kf hlam_le)
        (by calc K_f * (K_f * Q) = 1 * K_f ^ 2 * Q := by ring
              _ ≤ 2 * K_f ^ 2 * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (by decide))
              _ ≤ U := h2Kf2Q_le_U)))
  have ebExtra : ∃ b3 : Data (r + 8),
      ExecWithin w
        (if needIntra then
          .seq (.op (.const s3 1)) <| .seq (.op (.bin .sub s3 s0 s3)) <|
          .seq (.op (.const s4 (k * (k - 1)))) <| .seq (.op (.bin .mul s3 s4 s3)) <|
          .op (.bin .add s2 s2 s3)
         else .op (.copy s2 s2)) b2 b3 5 ∧
      b3.mem = x0.mem ∧ b3.regs s0 = n ∧ b3.regs s1 = lam ∧
      b3.regs s2 = bMult ∧ b3.regs rAux1 = aTerm ∧ b3.regs rAux2 = 0 := by
    cases hni : needIntra
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨b2.set s2 (b2.regs s2), ExecWithin.copy.mono (by decide), hp9_mem,
        by simp [b2, b1, p11, p10, rAux1, rAux2, s0, s2, Fin.ext_iff, hp9_s0],
        by simp [b2, b1, p11, p10, rAux1, rAux2, s1, s2, Fin.ext_iff, hp9_s1],
        by simp [b2, bMult, needIntra, hni],
        by simp [b2, b1, p11, p10, rAux1, rAux2, s2, Fin.ext_iff],
        by simp [b2, b1, p11, rAux2, s2, Fin.ext_iff]⟩
    · simp only [↓reduceIte]
      let q1 := b2.set s3 1; let q2 := q1.set s3 (n - 1); let q3 := q2.set s4 (k * (k - 1))
      let q4 := q3.set s3 (k * (k - 1) * (n - 1)); let b3 := q4.set s2 bMult
      have eq1 : ExecWithin (B := .standard) w (.op (.const s3 1)) b2 q1 1 :=
        ExecWithin.const (hbd 1 h1_le_U)
      have eq2 : ExecWithin w (.op (.bin .sub s3 s0 s3)) q1 q2 1 :=
        exec_bin' .sub _ _ _ q1 (n - 1)
          (by simp [q1, b2, b1, p11, p10, rAux1, rAux2, s0, s2, s3, Fin.ext_iff, hp9_s0,
                BinOp.eval])
          (hbd _ (((Nat.sub_le n 1).trans hn_le_Q).trans (hQ_le_Q3.trans hQ3_le_U)))
      have eq3 : ExecWithin (B := .standard) w (.op (.const s4 (k * (k - 1)))) q2 q3 1 :=
        ExecWithin.const (hbd (k * (k - 1)) (by
          have hk1 : k * (k - 1) ≤ K_f ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul hk_le_Kf (by omega)
          exact hk1.trans hKf2_le_U))
      have eq4 : ExecWithin w (.op (.bin .mul s3 s4 s3)) q3 q4 1 :=
        exec_bin' .mul _ _ _ q3 (k * (k - 1) * (n - 1))
          (by simp [q3, q2, s3, s4, Fin.ext_iff, BinOp.eval])
          (hbd _ (by
            have hk1 : k * (k - 1) ≤ 2 * K_f ^ 2 := by
              have : k * (k - 1) ≤ K_f ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk_le_Kf (by omega)
              exact this.trans (Nat.le_mul_of_pos_left _ (by decide))
            exact (Nat.mul_le_mul hk1 ((Nat.sub_le n 1).trans hn_le_Q)).trans h2Kf2Q_le_U))
      have eq5 : ExecWithin w (.op (.bin .add s2 s2 s3)) q4 b3 1 :=
        exec_bin' .add _ _ _ q4 bMult
          (by simp [q4, q3, q2, q1, b2, s2, s3, s4, Fin.ext_iff, BinOp.eval, bMult, needIntra,
                hni])
          (hbd bMult (hbMult_le.trans h2Kf2Q_le_U))
      exact ⟨b3, (eq1.seq (eq2.seq (eq3.seq (eq4.seq eq5)))).mono (by decide), hp9_mem,
        by simp [b3, q4, q3, q2, q1, b2, b1, p11, p10, rAux1, rAux2, s0, s2, s3, s4, Fin.ext_iff,
          hp9_s0],
        by simp [b3, q4, q3, q2, q1, b2, b1, p11, p10, rAux1, rAux2, s1, s2, s3, s4, Fin.ext_iff,
          hp9_s1],
        by simp [b3],
        by simp [b3, q4, q3, q2, q1, b2, b1, p11, p10, rAux1, rAux2, s2, s3, s4, Fin.ext_iff],
        by simp [b3, q4, q3, q2, q1, b2, b1, p11, rAux2, s2, s3, s4, Fin.ext_iff]⟩
  obtain ⟨b3, eb3, hb3_mem, hb3_s0, hb3_s1, hb3_s2, hb3_a1, hb3_a2⟩ := ebExtra
  let b4 := b3.set s3 bPos; let b5 := b4.set s3 (bPos * bMult)
  let b6 := b5.set rAux1 (aTerm + bPos * bMult); let b7 := b6.set s3 bNeg
  let b8 := b7.set s3 (bNeg * bMult); let b9 := b8.set rAux2 (bNeg * bMult)
  have eb4 : ExecWithin (B := .standard) w (.op (.const s3 bPos)) b3 b4 1 :=
    ExecWithin.const (hbd bPos (le_trans (by dsimp [bPos, S_coeff]; split_ifs <;> omega) hS_le_U))
  have eb5 : ExecWithin w (.op (.bin .mul s3 s3 s2)) b4 b5 1 :=
    exec_bin' .mul _ _ _ b4 (bPos * bMult)
      (by simp [b4, s2, s3, Fin.ext_iff, hb3_s2, BinOp.eval]) (hbd _ (by omega))
  have eb6 : ExecWithin w (.op (.bin .add rAux1 rAux1 s3)) b5 b6 1 :=
    exec_bin' .add _ _ _ b5 (aTerm + bPos * bMult)
      (by simp [b5, b4, rAux1, s3, Fin.ext_iff, hb3_a1, BinOp.eval]) (hbd _ (by omega))
  have eb7 : ExecWithin (B := .standard) w (.op (.const s3 bNeg)) b6 b7 1 :=
    ExecWithin.const (hbd bNeg (le_trans (by dsimp [bNeg, S_coeff]; split_ifs <;> omega) hS_le_U))
  have eb8 : ExecWithin w (.op (.bin .mul s3 s3 s2)) b7 b8 1 :=
    exec_bin' .mul _ _ _ b7 (bNeg * bMult)
      (by simp [b7, b6, b5, b4, rAux1, s2, s3, Fin.ext_iff, hb3_s2, BinOp.eval]) (hbd _ (by omega))
  have eb9 : ExecWithin w (.op (.bin .add rAux2 rAux2 s3)) b8 b9 1 :=
    exec_bin' .add _ _ _ b8 (bNeg * bMult)
      (by simp [b8, b7, b6, b5, b4, rAux1, rAux2, s3, Fin.ext_iff, hb3_a2, BinOp.eval])
      (hbd _ (by omega))
  let c1 := b9.set s3 1; let c2 := c1.set s3 (n - 1); let c3 := c2.set s2 (n * (n - 1))
  let c4 := c3.set s3 2; let c5 := c4.set s2 nC2
  have hb9_s0 : b9.regs s0 = n := by
    simp [b9, b8, b7, b6, b5, b4, rAux1, rAux2, s0, s3, Fin.ext_iff, hb3_s0]
  have hb9_s1 : b9.regs s1 = lam := by
    simp [b9, b8, b7, b6, b5, b4, rAux1, rAux2, s1, s3, Fin.ext_iff, hb3_s1]
  have ec1 : ExecWithin (B := .standard) w (.op (.const s3 1)) b9 c1 1 :=
    ExecWithin.const (hbd 1 h1_le_U)
  have ec2 : ExecWithin w (.op (.bin .sub s3 s0 s3)) c1 c2 1 :=
    exec_bin' .sub _ _ _ c1 (n - 1) (by simp [c1, s0, s3, Fin.ext_iff, hb9_s0, BinOp.eval])
      (hbd _ (((Nat.sub_le n 1).trans hn_le_Q).trans (hQ_le_Q3.trans hQ3_le_U)))
  have ec3 : ExecWithin w (.op (.bin .mul s2 s0 s3)) c2 c3 1 :=
    exec_bin' .mul _ _ _ c2 (n * (n - 1))
      (by simp [c2, c1, s0, s3, Fin.ext_iff, hb9_s0, BinOp.eval])
      (hbd _ ((Nat.mul_le_mul hn_le_Q ((Nat.sub_le n 1).trans hn_le_Q)).trans
        (hQ2_le_Q3.trans hQ3_le_U)))
  have ec4 : ExecWithin (B := .standard) w (.op (.const s3 2)) c3 c4 1 :=
    ExecWithin.const (hbd 2 h2_le_U)
  have ec5 : ExecWithin w (.op (.bin .div s2 s2 s3)) c4 c5 1 :=
    exec_bin' .div _ _ _ c4 nC2 (by simp [c4, c3, s2, s3, Fin.ext_iff, BinOp.eval, nC2])
      (hbd nC2 (hnC2_le.trans (hQ2_le_Q3.trans hQ3_le_U)))
  have eP1 := ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq (ep7.seq (ep8.seq
    (ep9.seq (ep10.seq (ep11.seq (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq
      (eb7.seq (eb8.seq (eb9.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq ec5)))))))))))))))))))))))
  exact ⟨c5, eP1.mono (by decide), hb3_mem,
    by simp [c5, c4, c3, c2, c1, s0, s2, s3, Fin.ext_iff, hb9_s0],
    by simp [c5, c4, c3, c2, c1, s1, s2, s3, Fin.ext_iff, hb9_s1],
    by simp [c5, s2, nC2],
    by simp [c5, c4, c3, c2, c1, b9, b8, b7, b6, rAux1, rAux2, s2, s3, Fin.ext_iff],
    by simp [c5, c4, c3, c2, c1, b9, rAux2, s2, s3, Fin.ext_iff]⟩

private lemma exec_deg3CalcPart2G {r w k N : ℕ} (φ : (Fin 3 → Bool) → Bool)
    (hk : 3 < k) (c5 : Data (r + 8))
    (hfit : Fits w (deg3CalcBound φ k * (N + 1) ^ 3)) :
    let N_pad := N + deg3PadCap φ k
    let n := N_pad * templateSize 3 k
    let μ := (k - 2) * N_pad
    let lam := targetLambda φ k n μ
    let deg1 := (lam * (k - 1) * n) / 2
    let nC2 := (n * (n - 1)) / 2
    let bMult := deg3BMult φ k n lam
    let gMult := deg3GMult φ k n deg1 nC2
    let aTerm := if 0 < symAlpha φ then k.choose 3 * (symAlpha φ).natAbs else 0
    let bPos := if 0 ≤ symBeta φ then (symBeta φ).natAbs else 0
    let bNeg := if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs
    let gPos := if 0 ≤ symGamma φ then (symGamma φ).natAbs else 0
    let gNeg := if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs
    c5.regs ⟨r + 3, by omega⟩ = n →
    c5.regs ⟨r + 4, by omega⟩ = lam →
    c5.regs ⟨r + 5, by omega⟩ = nC2 →
    c5.regs ⟨r + 1, by omega⟩ = aTerm + bPos * bMult →
    c5.regs ⟨r + 2, by omega⟩ = bNeg * bMult →
    ∃ g14 : Data (r + 8),
      ExecWithin w (deg3CalcPart2G (r := r) φ k) c5 g14 25 ∧
      g14.mem = c5.mem ∧
      g14.regs ⟨r + 3, by omega⟩ = n ∧
      g14.regs ⟨r + 4, by omega⟩ = lam ∧
      g14.regs ⟨r + 5, by omega⟩ = nC2 ∧
      g14.regs ⟨r + 1, by omega⟩ = aTerm + bPos * bMult + gPos * gMult ∧
      g14.regs ⟨r + 2, by omega⟩ = bNeg * bMult + gNeg * gMult := by
  extract_lets N_pad n μ lam deg1 nC2 bMult gMult aTerm bPos bNeg gPos gNeg
  intro hc5_s0 hc5_s1 hc5_s2 hc5_a1 hc5_a2
  let N_cap := deg3PadCap φ k; let B := templateSize 3 k; let needIntra := deg3NeedIntra φ
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let gBase := if needIntra then deg1 + (nC2 * k + (n - 1) * (k * n - 3)) else deg1
  have hgMult_eq : gMult = k * gBase := by
    dsimp [gMult, deg3GMult, gBase, needIntra]; split_ifs <;> rfl
  let dMult := if needIntra then m_tgt + k * nC2 * (k * n - 2) else m_tgt
  let dPos := if 0 ≤ symDelta φ then (symDelta φ).natAbs else 0
  let dNeg := if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs
  let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs +
    (symGamma φ).natAbs + (symDelta φ).natAbs + 10
  let K_f := k + k.choose 2 + k.choose 3 + 4
  let M_n := (N_cap + 1) * B + 4; let Q := M_n * (N + 1)
  let U := deg3CalcBound φ k * (N + 1) ^ 3
  have hk_le_Kf : k ≤ K_f := by dsimp [K_f]; omega
  have hk1_le_Kf : k - 1 ≤ K_f := by dsimp [K_f]; omega
  have hpos_def : deg3PosPart φ k N = aTerm + bPos * bMult + gPos * gMult + dPos * dMult := rfl
  have hneg_def : deg3NegPart φ k N = bNeg * bMult + gNeg * gMult + dNeg * dMult := rfl
  have hbd : ∀ v ≤ U, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨_, hn_le_Q, _, _, _, hlam_le, _, hnC2_le, hlam_k1_n_le,
    hdeg1_le, hgBase_le, hgMult_le, _, _, _, hpos_le, hneg_le,
    hQ_le_Q3, _, hQ3_le_U, hKf2Q3_le_U, h2Kf2Q_le_U, hKfQ_le_U, _, hKf_U,
    hS_le_U, h3Kf2Q2_le_U, hKfQ2_le_U, h1_le_U, h2_le_U, h3_le_U⟩ := deg3Calc_bounds φ (N := N) hk
  rw [hpos_def] at hpos_le; rw [hneg_def] at hneg_le
  let rFlag : Fin (r + 8) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s0 : Fin (r + 8) := ⟨r + 3, Nat.add_lt_add_left (by decide) r⟩
  let s1 : Fin (r + 8) := ⟨r + 4, Nat.add_lt_add_left (by decide) r⟩
  let s2 : Fin (r + 8) := ⟨r + 5, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let g1 := c5.set s4 (k - 1); let g2 := g1.set s3 (lam * (k - 1))
  let g3 := g2.set s3 (lam * (k - 1) * n); let g4 := g3.set s4 2; let g5 := g4.set s3 deg1
  have eg1 : ExecWithin (B := .standard) w (.op (.const s4 (k - 1))) c5 g1 1 :=
    ExecWithin.const (hbd (k - 1) (hKf_U _ hk1_le_Kf))
  have eg2 : ExecWithin w (.op (.bin .mul s3 s1 s4)) g1 g2 1 :=
    exec_bin' .mul _ _ _ g1 (lam * (k - 1)) (by simp [g1, s1, s4, Fin.ext_iff, hc5_s1, BinOp.eval])
      (hbd _ (le_trans (Nat.mul_le_mul hlam_le hk1_le_Kf)
        (by calc (K_f * Q) * K_f = 1 * K_f ^ 2 * Q := by ring
              _ ≤ 2 * K_f ^ 2 * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (by decide))
              _ ≤ U := h2Kf2Q_le_U)))
  have eg3 : ExecWithin w (.op (.bin .mul s3 s3 s0)) g2 g3 1 :=
    exec_bin' .mul _ _ _ g2 (lam * (k - 1) * n)
      (by simp [g2, g1, s0, s3, s4, Fin.ext_iff, hc5_s0, BinOp.eval])
      (hbd _ ((hlam_k1_n_le.trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))).trans
          h3Kf2Q2_le_U))
  have eg4 : ExecWithin (B := .standard) w (.op (.const s4 2)) g3 g4 1 :=
    ExecWithin.const (hbd 2 h2_le_U)
  have eg5 : ExecWithin w (.op (.bin .div s3 s3 s4)) g4 g5 1 :=
    exec_bin' .div _ _ _ g4 deg1 (by simp [g4, g3, s3, s4, Fin.ext_iff, BinOp.eval, deg1])
      (hbd deg1 ((hdeg1_le.trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))).trans
          h3Kf2Q2_le_U))
  have egExtra : ∃ g6 : Data (r + 8),
      ExecWithin w
        (if needIntra then
          .seq (.op (.const s4 k)) <| .seq (.op (.bin .mul s4 s2 s4)) <|
          .seq (.op (.bin .add s3 s3 s4)) <| .seq (.op (.const rFlag k)) <|
          .seq (.op (.bin .mul rFlag rFlag s0)) <| .seq (.op (.const s4 3)) <|
          .seq (.op (.bin .sub rFlag rFlag s4)) <| .seq (.op (.const s4 1)) <|
          .seq (.op (.bin .sub s4 s0 s4)) <| .seq (.op (.bin .mul s4 s4 rFlag)) <|
          .op (.bin .add s3 s3 s4)
         else .op (.copy s3 s3)) g5 g6 11 ∧
      g6.mem = c5.mem ∧ g6.regs s0 = n ∧ g6.regs s1 = lam ∧ g6.regs s2 = nC2 ∧
      g6.regs s3 = gBase ∧
      g6.regs rAux1 = aTerm + bPos * bMult ∧ g6.regs rAux2 = bNeg * bMult := by
    cases hni : needIntra
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨g5.set s3 (g5.regs s3), ExecWithin.copy.mono (by decide), rfl,
        by simp [g5, g4, g3, g2, g1, s0, s3, s4, Fin.ext_iff, hc5_s0],
        by simp [g5, g4, g3, g2, g1, s1, s3, s4, Fin.ext_iff, hc5_s1],
        by simp [g5, g4, g3, g2, g1, s2, s3, s4, Fin.ext_iff, hc5_s2],
        by simp [g5, gBase, hni],
        by simp [g5, g4, g3, g2, g1, rAux1, s3, s4, Fin.ext_iff, hc5_a1],
        by simp [g5, g4, g3, g2, g1, rAux2, s3, s4, Fin.ext_iff, hc5_a2]⟩
    · simp only [↓reduceIte]
      let q1 := g5.set s4 k; let q2 := q1.set s4 (nC2 * k); let q3 := q2.set s3 (deg1 + nC2 * k)
      let q4 := q3.set rFlag k; let q5 := q4.set rFlag (k * n); let q6 := q5.set s4 3
      let q7 := q6.set rFlag (k * n - 3); let q8 := q7.set s4 1; let q9 := q8.set s4 (n - 1)
      let q10 := q9.set s4 ((n - 1) * (k * n - 3)); let g6 := q10.set s3 gBase
      have hk_U : Fits w k := hbd k (hKf_U _ hk_le_Kf)
      have eq1 : ExecWithin (B := .standard) w (.op (.const s4 k)) g5 q1 1 := ExecWithin.const hk_U
      have eq2 : ExecWithin w (.op (.bin .mul s4 s2 s4)) q1 q2 1 :=
        exec_bin' .mul _ _ _ q1 (nC2 * k)
          (by simp [q1, g5, g4, g3, g2, g1, s2, s3, s4, Fin.ext_iff, hc5_s2, BinOp.eval])
          (hbd _ ((show nC2 * k ≤ K_f * (Q * Q) by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul hk_le_Kf hnC2_le).trans hKfQ2_le_U))
      have eq3 : ExecWithin w (.op (.bin .add s3 s3 s4)) q2 q3 1 :=
        exec_bin' .add _ _ _ q2 (deg1 + nC2 * k)
          (by simp [q2, q1, g5, s3, s4, Fin.ext_iff, BinOp.eval])
          (hbd _ (le_trans (by change deg1 + nC2 * k ≤ gBase; simp [gBase, hni])
            (hgBase_le.trans h3Kf2Q2_le_U)))
      have eq4 : ExecWithin (B := .standard) w (.op (.const rFlag k)) q3 q4 1 :=
        ExecWithin.const hk_U
      have eq5 : ExecWithin w (.op (.bin .mul rFlag rFlag s0)) q4 q5 1 :=
        exec_bin' .mul _ _ _ q4 (k * n)
          (by simp [q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, s0, s3, s4, Fin.ext_iff, hc5_s0,
                BinOp.eval])
          (hbd _ ((Nat.mul_le_mul hk_le_Kf hn_le_Q).trans hKfQ_le_U))
      have eq6 : ExecWithin (B := .standard) w (.op (.const s4 3)) q5 q6 1 :=
        ExecWithin.const (hbd 3 h3_le_U)
      have eq7 : ExecWithin w (.op (.bin .sub rFlag rFlag s4)) q6 q7 1 :=
        exec_bin' .sub _ _ _ q6 (k * n - 3)
          (by simp [q6, q5, rFlag, s4, Fin.ext_iff, BinOp.eval])
          (hbd _ (((Nat.sub_le _ 3).trans (Nat.mul_le_mul hk_le_Kf hn_le_Q)).trans hKfQ_le_U))
      have eq8 : ExecWithin (B := .standard) w (.op (.const s4 1)) q7 q8 1 :=
        ExecWithin.const (hbd 1 h1_le_U)
      have eq9 : ExecWithin w (.op (.bin .sub s4 s0 s4)) q8 q9 1 :=
        exec_bin' .sub _ _ _ q8 (n - 1)
          (by simp [q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, s0, s3, s4,
                Fin.ext_iff, hc5_s0, BinOp.eval])
          (hbd _ (((Nat.sub_le n 1).trans hn_le_Q).trans (hQ_le_Q3.trans hQ3_le_U)))
      have eq10 : ExecWithin w (.op (.bin .mul s4 s4 rFlag)) q9 q10 1 :=
        exec_bin' .mul _ _ _ q9 ((n - 1) * (k * n - 3))
          (by simp [q9, q8, q7, rFlag, s4, Fin.ext_iff, BinOp.eval])
          (hbd _ (le_trans (by change (n - 1) * (k * n - 3) ≤ gBase; simp [gBase, hni]; omega)
            (hgBase_le.trans h3Kf2Q2_le_U)))
      have eq11 : ExecWithin w (.op (.bin .add s3 s3 s4)) q10 g6 1 :=
        exec_bin' .add _ _ _ q10 gBase
          (by simp [q10, q9, q8, q7, q6, q5, q4, q3, rFlag, s3, s4, Fin.ext_iff, BinOp.eval,
                gBase, hni, Nat.add_assoc])
          (hbd gBase (hgBase_le.trans h3Kf2Q2_le_U))
      exact ⟨g6, (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq
          (eq8.seq (eq9.seq (eq10.seq eq11)))))))))).mono (by decide), rfl,
        by simp [g6, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, s0, s3,
          s4, Fin.ext_iff, hc5_s0],
        by simp [g6, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, s1, s3,
          s4, Fin.ext_iff, hc5_s1],
        by simp [g6, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, s2, s3,
          s4, Fin.ext_iff, hc5_s2],
        by simp [g6],
        by simp [g6, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, rAux1,
          s3, s4, Fin.ext_iff, hc5_a1],
        by simp [g6, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, g5, g4, g3, g2, g1, rFlag, rAux2,
          s3, s4, Fin.ext_iff, hc5_a2]⟩
  obtain ⟨g6, eg6, hg6_mem, hg6_s0, hg6_s1, hg6_s2, hg6_s3, hg6_a1, hg6_a2⟩ := egExtra
  let g7 := g6.set s4 k; let g8 := g7.set s3 gMult; let g9 := g8.set s4 gPos
  let g10 := g9.set s4 (gPos * gMult)
  let g11 := g10.set rAux1 (aTerm + bPos * bMult + gPos * gMult)
  let g12 := g11.set s4 gNeg; let g13 := g12.set s4 (gNeg * gMult)
  let g14 := g13.set rAux2 (bNeg * bMult + gNeg * gMult)
  have eg7 : ExecWithin (B := .standard) w (.op (.const s4 k)) g6 g7 1 :=
    ExecWithin.const (hbd k (hKf_U _ hk_le_Kf))
  have eg8 : ExecWithin w (.op (.bin .mul s3 s4 s3)) g7 g8 1 :=
    exec_bin' .mul _ _ _ g7 gMult (by simp [g7, s3, s4, Fin.ext_iff, hg6_s3, BinOp.eval, hgMult_eq])
      (hbd gMult (hgMult_le.trans hKf2Q3_le_U))
  have eg9 : ExecWithin (B := .standard) w (.op (.const s4 gPos)) g8 g9 1 :=
    ExecWithin.const (hbd gPos (le_trans (by dsimp [gPos, S_coeff]; split_ifs <;> omega) hS_le_U))
  have eg10 : ExecWithin w (.op (.bin .mul s4 s4 s3)) g9 g10 1 :=
    exec_bin' .mul _ _ _ g9 (gPos * gMult) (by simp [g9, g8, s3, s4, Fin.ext_iff, BinOp.eval])
      (hbd _ (by omega))
  have eg11 : ExecWithin w (.op (.bin .add rAux1 rAux1 s4)) g10 g11 1 :=
    exec_bin' .add _ _ _ g10 (aTerm + bPos * bMult + gPos * gMult)
      (by simp [g10, g9, g8, g7, rAux1, s3, s4, Fin.ext_iff, hg6_a1, BinOp.eval]) (hbd _ (by omega))
  have eg12 : ExecWithin (B := .standard) w (.op (.const s4 gNeg)) g11 g12 1 :=
    ExecWithin.const (hbd gNeg (le_trans (by dsimp [gNeg, S_coeff]; split_ifs <;> omega) hS_le_U))
  have eg13 : ExecWithin w (.op (.bin .mul s4 s4 s3)) g12 g13 1 :=
    exec_bin' .mul _ _ _ g12 (gNeg * gMult)
      (by simp [g12, g11, g10, g9, g8, rAux1, s3, s4, Fin.ext_iff, BinOp.eval]) (hbd _ (by omega))
  have eg14 : ExecWithin w (.op (.bin .add rAux2 rAux2 s4)) g13 g14 1 :=
    exec_bin' .add _ _ _ g13 (bNeg * bMult + gNeg * gMult)
      (by simp [g13, g12, g11, g10, g9, g8, g7, rAux1, rAux2, s3, s4, Fin.ext_iff, hg6_a2,
            BinOp.eval]) (hbd _ (by omega))
  have ePG := eg1.seq (eg2.seq (eg3.seq (eg4.seq (eg5.seq (eg6.seq (eg7.seq (eg8.seq (eg9.seq
    (eg10.seq (eg11.seq (eg12.seq (eg13.seq eg14))))))))))))
  exact ⟨g14, ePG.mono (by decide), hg6_mem,
    by simp [g14, g13, g12, g11, g10, g9, g8, g7, rAux1, rAux2, s0, s3, s4, Fin.ext_iff, hg6_s0],
    by simp [g14, g13, g12, g11, g10, g9, g8, g7, rAux1, rAux2, s1, s3, s4, Fin.ext_iff, hg6_s1],
    by simp [g14, g13, g12, g11, g10, g9, g8, g7, rAux1, rAux2, s2, s3, s4, Fin.ext_iff, hg6_s2],
    by simp [g14, g13, g12, g11, rAux1, rAux2, s4, Fin.ext_iff], by simp [g14, rAux2]⟩

private lemma exec_deg3CalcPart2D_a {r w k n lam nC2 : ℕ} (needIntra : Bool)
    (g14 : Data (r + 8))
    (hg14_s0 : g14.regs ⟨r + 3, by omega⟩ = n)
    (hg14_s1 : g14.regs ⟨r + 4, by omega⟩ = lam)
    (hg14_s2 : g14.regs ⟨r + 5, by omega⟩ = nC2)
    (hf_k : Fits w k) (hf_c2 : Fits w (k.choose 2)) (hf_3 : Fits w 3)
    (hf_lc2 : Fits w (lam * k.choose 2)) (hf_n2 : Fits w (n * n))
    (hf_lc2n2 : Fits w (lam * k.choose 2 * (n * n)))
    (hf_knC2 : Fits w (k * nC2)) (hf_kn : Fits w (k * n))
    (hf_dMult : Fits w (if needIntra then
      (lam * k.choose 2 * (n * n)) / 3 + k * nC2 * (k * n - 2)
      else (lam * k.choose 2 * (n * n)) / 3)) :
    let m_tgt := (lam * k.choose 2 * (n * n)) / 3
    let dMult := if needIntra then m_tgt + k * nC2 * (k * n - 2) else m_tgt
    ∃ d7 : Data (r + 8),
      ExecWithin w (deg3CalcPart2Da (r := r) needIntra k) g14 d7 14 ∧
      d7.mem = g14.mem ∧ d7.regs ⟨r + 6, by omega⟩ = dMult ∧
      d7.regs ⟨r + 1, by omega⟩ = g14.regs ⟨r + 1, by omega⟩ ∧
      d7.regs ⟨r + 2, by omega⟩ = g14.regs ⟨r + 2, by omega⟩ := by
  extract_lets m_tgt dMult
  let rFlag : Fin (r + 8) := deg3Reg 0
  let rAux1 : Fin (r + 8) := deg3Reg 1
  let rAux2 : Fin (r + 8) := deg3Reg 2
  let s0 : Fin (r + 8) := deg3Reg 3
  let s1 : Fin (r + 8) := deg3Reg 4
  let s2 : Fin (r + 8) := deg3Reg 5
  let s3 : Fin (r + 8) := deg3Reg 6
  let s4 : Fin (r + 8) := deg3Reg 7
  let d1 := g14.set s4 (k.choose 2); let d2 := d1.set s3 (lam * k.choose 2)
  let d3 := d2.set s4 (n * n); let d4 := d3.set s3 (lam * k.choose 2 * (n * n))
  let d5 := d4.set s4 3; let d6 := d5.set s3 m_tgt
  have ed1 : ExecWithin (B := .standard) w (.op (.const s4 (k.choose 2))) g14 d1 1 :=
    ExecWithin.const hf_c2
  have ed2 : ExecWithin w (.op (.bin .mul s3 s1 s4)) d1 d2 1 :=
    exec_bin' .mul _ _ _ d1 (lam * k.choose 2)
      (by simp [d1, s1, s4, Fin.ext_iff, hg14_s1, BinOp.eval]) hf_lc2
  have ed3 : ExecWithin w (.op (.bin .mul s4 s0 s0)) d2 d3 1 :=
    exec_bin' .mul _ _ _ d2 (n * n)
      (by simp [d2, d1, s0, s3, s4, Fin.ext_iff, hg14_s0, BinOp.eval]) hf_n2
  have ed4 : ExecWithin w (.op (.bin .mul s3 s3 s4)) d3 d4 1 :=
    exec_bin' .mul _ _ _ d3 (lam * k.choose 2 * (n * n))
      (by simp [d3, d2, s3, s4, Fin.ext_iff, BinOp.eval]) hf_lc2n2
  have ed5 : ExecWithin (B := .standard) w (.op (.const s4 3)) d4 d5 1 :=
    ExecWithin.const hf_3
  have ed6 : ExecWithin w (.op (.bin .div s3 s3 s4)) d5 d6 1 :=
    exec_bin' .div _ _ _ d5 m_tgt (by simp [d5, d4, s3, s4, Fin.ext_iff, BinOp.eval, m_tgt])
      (hf_lc2n2.of_le (Nat.div_le_self _ _))
  have hd6_keep : ∀ reg : Fin (r + 8), reg ≠ s3 → reg ≠ s4 → d6.regs reg = g14.regs reg :=
    fun reg h3 h4 ↦ by simp [d6, d5, d4, d3, d2, d1, Function.update_of_ne h3,
      Function.update_of_ne h4]
  have hd6_s0 : d6.regs s0 = n := (hd6_keep s0 (by simp [s0, s3, Fin.ext_iff])
    (by simp [s0, s4, Fin.ext_iff])).trans hg14_s0
  have hd6_s2 : d6.regs s2 = nC2 := (hd6_keep s2 (by simp [s2, s3, Fin.ext_iff])
    (by simp [s2, s4, Fin.ext_iff])).trans hg14_s2
  have hd6_a1 : d6.regs rAux1 = g14.regs rAux1 :=
    hd6_keep rAux1 (by simp [rAux1, s3, Fin.ext_iff]) (by simp [rAux1, s4, Fin.ext_iff])
  have hd6_a2 : d6.regs rAux2 = g14.regs rAux2 :=
    hd6_keep rAux2 (by simp [rAux2, s3, Fin.ext_iff]) (by simp [rAux2, s4, Fin.ext_iff])
  have edExtra : ∃ d7 : Data (r + 8),
      ExecWithin w
        (if needIntra then
          .seq (.op (.const s4 k)) <| .seq (.op (.bin .mul s4 s4 s2)) <|
          .seq (.op (.const rFlag k)) <| .seq (.op (.bin .mul rFlag rFlag s0)) <|
          .seq (.op (.const s1 2)) <| .seq (.op (.bin .sub rFlag rFlag s1)) <|
          .seq (.op (.bin .mul s4 s4 rFlag)) <| .op (.bin .add s3 s3 s4)
         else .op (.copy s3 s3)) d6 d7 8 ∧
      d7.mem = g14.mem ∧ d7.regs s3 = dMult ∧
      d7.regs rAux1 = g14.regs rAux1 ∧ d7.regs rAux2 = g14.regs rAux2 := by
    cases needIntra
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨d6.set s3 (d6.regs s3), ExecWithin.copy.mono (by decide), rfl,
        by simp [d6, dMult],
        by rw [Data.set_regs, Function.update_of_ne (by simp [rAux1, s3, Fin.ext_iff]), hd6_a1],
        by rw [Data.set_regs, Function.update_of_ne (by simp [rAux2, s3, Fin.ext_iff]), hd6_a2]⟩
    · simp only [↓reduceIte] at hf_dMult ⊢
      let q1 := d6.set s4 k; let q2 := q1.set s4 (k * nC2); let q3 := q2.set rFlag k
      let q4 := q3.set rFlag (k * n); let q5 := q4.set s1 2; let q6 := q5.set rFlag (k * n - 2)
      let q7 := q6.set s4 (k * nC2 * (k * n - 2)); let d7 := q7.set s3 dMult
      have eq1 : ExecWithin (B := .standard) w (.op (.const s4 k)) d6 q1 1 := ExecWithin.const hf_k
      have eq2 : ExecWithin w (.op (.bin .mul s4 s4 s2)) q1 q2 1 :=
        exec_bin' .mul _ _ _ q1 (k * nC2)
          (by simp [q1, s2, s4, Fin.ext_iff, hd6_s2, BinOp.eval]) hf_knC2
      have eq3 : ExecWithin (B := .standard) w (.op (.const rFlag k)) q2 q3 1 :=
        ExecWithin.const hf_k
      have eq4 : ExecWithin w (.op (.bin .mul rFlag rFlag s0)) q3 q4 1 :=
        exec_bin' .mul _ _ _ q3 (k * n)
          (by simp [q3, q2, q1, rFlag, s0, s4, Fin.ext_iff, hd6_s0, BinOp.eval]) hf_kn
      have eq5 : ExecWithin (B := .standard) w (.op (.const s1 2)) q4 q5 1 :=
        ExecWithin.const (hf_3.of_le (by decide))
      have eq6 : ExecWithin w (.op (.bin .sub rFlag rFlag s1)) q5 q6 1 :=
        exec_bin' .sub _ _ _ q5 (k * n - 2)
          (by simp [q5, q4, rFlag, s1, Fin.ext_iff, BinOp.eval])
          (hf_kn.of_le (Nat.sub_le _ 2))
      have eq7 : ExecWithin w (.op (.bin .mul s4 s4 rFlag)) q6 q7 1 :=
        exec_bin' .mul _ _ _ q6 (k * nC2 * (k * n - 2))
          (by simp [q6, q5, q4, q3, q2, rFlag, s1, s4, Fin.ext_iff, BinOp.eval])
          (hf_dMult.of_le (Nat.le_add_left _ _))
      have eq8 : ExecWithin w (.op (.bin .add s3 s3 s4)) q7 d7 1 :=
        exec_bin' .add _ _ _ q7 dMult
          (by simp [q7, q6, q5, q4, q3, q2, q1, d6, rFlag, s1, s3, s4, Fin.ext_iff, BinOp.eval,
                dMult]) hf_dMult
      have hd7_keep : ∀ reg : Fin (r + 8), reg ≠ s3 → reg ≠ s4 → reg ≠ rFlag → reg ≠ s1 →
          d7.regs reg = d6.regs reg := fun reg h3 h4 hf h1 ↦ by
        simp [d7, q7, q6, q5, q4, q3, q2, q1, Function.update_of_ne h3, Function.update_of_ne h4,
          Function.update_of_ne hf, Function.update_of_ne h1]
      exact ⟨d7, (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq eq8))))))).mono
          (by decide), rfl, by simp [d7],
        (hd7_keep rAux1 (by simp [rAux1, s3, Fin.ext_iff]) (by simp [rAux1, s4, Fin.ext_iff])
          (by simp [rAux1, rFlag, Fin.ext_iff]) (by simp [rAux1, s1, Fin.ext_iff])).trans hd6_a1,
        (hd7_keep rAux2 (by simp [rAux2, s3, Fin.ext_iff]) (by simp [rAux2, s4, Fin.ext_iff])
          (by simp [rAux2, rFlag, Fin.ext_iff]) (by simp [rAux2, s1, Fin.ext_iff])).trans hd6_a2⟩
  obtain ⟨d7, ed7, hd7_mem, hd7_s3, hd7_a1, hd7_a2⟩ := edExtra
  exact ⟨d7, (ed1.seq (ed2.seq (ed3.seq (ed4.seq (ed5.seq (ed6.seq ed7)))))).mono (by decide),
    hd7_mem, hd7_s3, hd7_a1, hd7_a2⟩

private lemma exec_deg3CalcPart2D_b {r w dPos dNeg dMult a1 a2 : ℕ}
    (d7 : Data (r + 8))
    (hd7_s3 : d7.regs ⟨r + 6, by omega⟩ = dMult)
    (hd7_a1 : d7.regs ⟨r + 1, by omega⟩ = a1)
    (hd7_a2 : d7.regs ⟨r + 2, by omega⟩ = a2)
    (hf_dPos : Fits w dPos) (hf_dNeg : Fits w dNeg)
    (hf_a1' : Fits w (a1 + dPos * dMult)) (hf_a2' : Fits w (a2 + dNeg * dMult)) :
    ∃ y : Data (r + 8),
      ExecWithin w (deg3CalcPart2Db (r := r) dPos dNeg) d7 y 7 ∧
      y.mem = d7.mem ∧
      y.regs ⟨r, by omega⟩ = 0 ∧
      y.regs ⟨r + 1, by omega⟩ = a1 + dPos * dMult ∧
      y.regs ⟨r + 2, by omega⟩ = a2 + dNeg * dMult := by
  let rFlag : Fin (r + 8) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩
  let rAux1 : Fin (r + 8) := ⟨r + 1, Nat.add_lt_add_left (by decide) r⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, Nat.add_lt_add_left (by decide) r⟩
  let s3 : Fin (r + 8) := ⟨r + 6, Nat.add_lt_add_left (by decide) r⟩
  let s4 : Fin (r + 8) := ⟨r + 7, Nat.add_lt_add_left (by decide) r⟩
  let d8 := d7.set s4 dPos; let d9 := d8.set s4 (dPos * dMult)
  let d10 := d9.set rAux1 (a1 + dPos * dMult); let d11 := d10.set s4 dNeg
  let d12 := d11.set s4 (dNeg * dMult); let d13 := d12.set rAux2 (a2 + dNeg * dMult)
  let y := d13.set rFlag 0
  have ed8 : ExecWithin (B := .standard) w (.op (.const s4 dPos)) d7 d8 1 :=
    ExecWithin.const hf_dPos
  have ed9 : ExecWithin w (.op (.bin .mul s4 s4 s3)) d8 d9 1 :=
    exec_bin' .mul _ _ _ d8 (dPos * dMult)
      (by simp [d8, s3, s4, Fin.ext_iff, hd7_s3, BinOp.eval])
      (hf_a1'.of_le (Nat.le_add_left _ _))
  have ed10 : ExecWithin w (.op (.bin .add rAux1 rAux1 s4)) d9 d10 1 :=
    exec_bin' .add _ _ _ d9 (a1 + dPos * dMult)
      (by simp [d9, d8, rAux1, s4, Fin.ext_iff, hd7_a1, BinOp.eval]) hf_a1'
  have ed11 : ExecWithin (B := .standard) w (.op (.const s4 dNeg)) d10 d11 1 :=
    ExecWithin.const hf_dNeg
  have ed12 : ExecWithin w (.op (.bin .mul s4 s4 s3)) d11 d12 1 :=
    exec_bin' .mul _ _ _ d11 (dNeg * dMult)
      (by simp [d11, d10, d9, d8, rAux1, s3, s4, Fin.ext_iff, hd7_s3, BinOp.eval])
      (hf_a2'.of_le (Nat.le_add_left _ _))
  have ed13 : ExecWithin w (.op (.bin .add rAux2 rAux2 s4)) d12 d13 1 :=
    exec_bin' .add _ _ _ d12 (a2 + dNeg * dMult)
      (by simp [d12, d11, d10, d9, d8, rAux1, rAux2, s4, Fin.ext_iff, hd7_a2, BinOp.eval]) hf_a2'
  have ey : ExecWithin (B := .standard) w (.op (.const rFlag 0)) d13 y 1 :=
    ExecWithin.const (fits_zero w)
  exact ⟨y, (ed8.seq (ed9.seq (ed10.seq (ed11.seq (ed12.seq (ed13.seq ey)))))).mono (by decide),
    rfl, by simp [y, rFlag],
    by simp [y, d13, d12, d11, d10, rFlag, rAux1, rAux2, s4, Fin.ext_iff],
    by simp [y, d13, rFlag, rAux2, Fin.ext_iff]⟩

private lemma exec_deg3CalcPart2D {r w k N : ℕ} (φ : (Fin 3 → Bool) → Bool)
    (hk : 3 < k) (g14 : Data (r + 8))
    (hfit : Fits w (deg3CalcBound φ k * (N + 1) ^ 3)) :
    let N_pad := N + deg3PadCap φ k
    let n := N_pad * templateSize 3 k
    let μ := (k - 2) * N_pad
    let lam := targetLambda φ k n μ
    let deg1 := (lam * (k - 1) * n) / 2
    let nC2 := (n * (n - 1)) / 2
    let bMult := deg3BMult φ k n lam
    let gMult := deg3GMult φ k n deg1 nC2
    g14.regs ⟨r + 3, by omega⟩ = n →
    g14.regs ⟨r + 4, by omega⟩ = lam →
    g14.regs ⟨r + 5, by omega⟩ = nC2 →
    g14.regs ⟨r + 1, by omega⟩ =
      deg3ATerm φ k + deg3PosNat (symBeta φ) * bMult + deg3PosNat (symGamma φ) * gMult →
    g14.regs ⟨r + 2, by omega⟩ =
      deg3NegNat (symBeta φ) * bMult + deg3NegNat (symGamma φ) * gMult →
    ∃ y : Data (r + 8),
      ExecWithin w (deg3CalcPart2D (r := r) φ k) g14 y 23 ∧
      y.mem = g14.mem ∧
      y.regs ⟨r, by omega⟩ = 0 ∧
      y.regs ⟨r + 1, by omega⟩ = deg3PosPart φ k N ∧
      y.regs ⟨r + 2, by omega⟩ = deg3NegPart φ k N := by
  extract_lets N_pad n μ lam deg1 nC2 bMult gMult
  intro hg14_s0 hg14_s1 hg14_s2 hg14_a1 hg14_a2
  let m_tgt := (lam * k.choose 2 * (n * n)) / 3
  let dMult := deg3DMult φ k n m_tgt nC2
  let dPos := deg3PosNat (symDelta φ)
  let dNeg := deg3NegNat (symDelta φ)
  let S_coeff := (symAlpha φ).natAbs + (symBeta φ).natAbs +
    (symGamma φ).natAbs + (symDelta φ).natAbs + 10
  let K_f := k + k.choose 2 + k.choose 3 + 4
  let Q := ((deg3PadCap φ k + 1) * templateSize 3 k + 4) * (N + 1)
  let U := deg3CalcBound φ k * (N + 1) ^ 3
  have hpos_def : deg3PosPart φ k N =
      deg3ATerm φ k + deg3PosNat (symBeta φ) * bMult +
        deg3PosNat (symGamma φ) * gMult + dPos * dMult := rfl
  have hneg_def : deg3NegPart φ k N =
      deg3NegNat (symBeta φ) * bMult + deg3NegNat (symGamma φ) * gMult + dNeg * dMult := rfl
  have hbd : ∀ v ≤ U, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hk_le_Kf : k ≤ K_f := by dsimp [K_f]; omega
  have hc2_le_Kf : k.choose 2 ≤ K_f := by dsimp [K_f]; omega
  obtain ⟨_, hn_le_Q, _, _, _, hlam_le, _, hnC2_le, _,
    _, _, _, hlam_c2_n2_le, _, hdMult_le, hpos_le, hneg_le,
    _, hQ2_le_Q3, hQ3_le_U, hKf2Q3_le_U, h2Kf2Q_le_U, hKfQ_le_U, _, hKf_U,
    hS_le_U, _, hKfQ2_le_U, _, _, h3_le_U⟩ := deg3Calc_bounds φ (N := N) hk
  rw [hpos_def] at hpos_le; rw [hneg_def] at hneg_le
  obtain ⟨d7, edA, hd7_mem, hd7_s3_raw, hd7_a1_raw, hd7_a2_raw⟩ :=
    exec_deg3CalcPart2D_a (r := r) (deg3NeedIntra φ) g14 hg14_s0 hg14_s1 hg14_s2
      (hbd k (hKf_U _ hk_le_Kf)) (hbd (k.choose 2) (hKf_U _ hc2_le_Kf)) (hbd 3 h3_le_U)
      (hbd _ (le_trans (Nat.mul_le_mul hlam_le hc2_le_Kf)
        (by calc (K_f * Q) * K_f = 1 * K_f ^ 2 * Q := by ring
              _ ≤ 2 * K_f ^ 2 * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (by decide))
              _ ≤ U := h2Kf2Q_le_U)))
      (hbd _ ((Nat.mul_le_mul hn_le_Q hn_le_Q).trans (hQ2_le_Q3.trans hQ3_le_U)))
      (hbd _ (hlam_c2_n2_le.trans (le_trans (by
        calc K_f ^ 2 * Q ^ 3 = 1 * K_f ^ 2 * Q ^ 3 := by ring
          _ ≤ 3 * K_f ^ 2 * Q ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hKf2Q3_le_U)))
      (hbd _ ((Nat.mul_le_mul hk_le_Kf hnC2_le).trans hKfQ2_le_U))
      (hbd _ ((Nat.mul_le_mul hk_le_Kf hn_le_Q).trans hKfQ_le_U))
      (hbd _ (hdMult_le.trans (le_trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hKf2Q3_le_U)))
  obtain ⟨y, edB, hy_mem, hy_f, hy_a1, hy_a2⟩ :=
    exec_deg3CalcPart2D_b (r := r) (dPos := dPos) (dNeg := dNeg) d7
      hd7_s3_raw (hd7_a1_raw.trans hg14_a1) (hd7_a2_raw.trans hg14_a2)
      (hbd dPos (le_trans (by dsimp [dPos, deg3PosNat, S_coeff]; split_ifs <;> omega) hS_le_U))
      (hbd dNeg (le_trans (by dsimp [dNeg, deg3NegNat, S_coeff]; split_ifs <;> omega) hS_le_U))
      (hbd _ hpos_le) (hbd _ hneg_le)
  exact ⟨y, (edA.seq edB).mono (by decide), hy_mem.trans hd7_mem, hy_f,
    hy_a1.trans hpos_def.symm, hy_a2.trans hneg_def.symm⟩

/-- Execution certificate for `deg3CalcAuxCode φ k`: computes `rFlag = 0`,
`rAux1 = deg3PosPart φ k N`, and `rAux2 = deg3NegPart φ k N` in at most `80` steps without
modifying memory. -/
theorem exec_deg3CalcAuxCode {r w k N : ℕ} (φ : (Fin 3 → Bool) → Bool)
    (hk : 3 < k) (H : TauCeti.UniformHypergraph 3 (Fin N))
    (hfit : Fits w (deg3CalcBound φ k * (N + 1) ^ 3)) :
    let inp := encodeUniformHypergraph N H
    ∃ y : Data (r + 8),
      ExecWithin w (deg3CalcAuxCode (r := r) φ k) (.init inp) y 80 ∧
      y.mem = (Data.init inp : Data (r + 8)).mem ∧
      y.regs ⟨r, by omega⟩ = 0 ∧
      y.regs ⟨r + 1, by omega⟩ = deg3PosPart φ k N ∧
      y.regs ⟨r + 2, by omega⟩ = deg3NegPart φ k N := by
  intro inp
  obtain ⟨c5, e1, hc5_m, hc5_0, hc5_1, hc5_2, hc5_a1, hc5_a2⟩ :=
    exec_deg3CalcPart1 (r := r) φ hk H hfit
  obtain ⟨g14, e2, hg14_m, hg14_0, hg14_1, hg14_2, hg14_a1, hg14_a2⟩ :=
    exec_deg3CalcPart2G (r := r) φ hk c5 hfit hc5_0 hc5_1 hc5_2 hc5_a1 hc5_a2
  obtain ⟨y, e3, hy_m, hy_f, hy_a1, hy_a2⟩ :=
    exec_deg3CalcPart2D (r := r) φ hk g14 hfit hg14_0 hg14_1 hg14_2 hg14_a1 hg14_a2
  exact ⟨y, (e1.seq (e2.seq e3)).mono (by decide), hy_m.trans (hg14_m.trans hc5_m),
    hy_f, hy_a1, hy_a2⟩


end Papers.arxiv_2505_17314

end
