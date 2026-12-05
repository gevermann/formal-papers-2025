module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionLongHelpers
public import Papers.arxiv_2506_01832.WidthReductionShort
public import Papers.arxiv_2506_01832.WidthReductionSpill
public import Papers.arxiv_2506_01832.WidthReductionLong
public import Papers.arxiv_2506_01832.WidthReductionSbpnfp
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-iteration width reduction (`thm:one-iter`, Section 6.1)

This module proves Theorem `thm:one-iter` (`thm_one_iter_rep` in representation operator norm with
tracked `spillDepCount`, and `thm_one_iter` in statistical distance) by combining
`thm_width_reduction`, `lem_sbpnfp_with_spill`, and `lem_reduce_short_prod_spillDep`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Representation-norm fooling with tracked `spillDepCount` -/

/-- A distribution `D` on `BitString n` `ε`-fools all `(ℓ', w, q)`-block products over `G`
with `ℓ' ≤ ℓ` and `B.spillDepCount ≤ s_max` in **representation operator norm** if for every
irreducible unitary representation `c : IrrepClass ℂ G` and every such block product `B`,
`‖𝔼_{x ~ D}[ρ_c(B.eval x)] - 𝔼_{x ~ U_n}[ρ_c(B.eval x)]‖_op ≤ ε`. -/
@[expose] def FoolsBlockProductsRepBounded {n : ℕ} (ℓ w q s_max : ℕ)
    (G : Type*) [Group G] (D : PMF (BitString n)) (ε : ℝ) : Prop :=
  let _ : TopologicalSpace G := ⊥
  ∀ (c : TauCeti.IrrepClass ℂ G) (ℓ' : ℕ) (B : BlockProduct n ℓ' w q G),
    ℓ' ≤ ℓ → B.spillDepCount ≤ s_max →
    ‖matrixExpect D (fun x => irrepMatrix c.model (B.eval x)) -
      matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x))‖ ≤ ε

/-- Unconstrained representation-norm fooling for all `(ℓ', w, q)`-block products with `ℓ' ≤ ℓ`. -/
abbrev FoolsBlockProductsRep {n : ℕ} (ℓ w q : ℕ) (G : Type*) [Group G]
    (D : PMF (BitString n)) (ε : ℝ) : Prop :=
  FoolsBlockProductsRepBounded ℓ w q ℓ G D ε

/-- Monotonicity of `FoolsBlockProductsRepBounded` in `ℓ, w, q, s_max, ε`. -/
theorem FoolsBlockProductsRepBounded.mono {n ℓ₁ ℓ₂ w₁ w₂ q₁ q₂ s₁ s₂ : ℕ}
    {G : Type*} [Group G] {D : PMF (BitString n)} {ε₁ ε₂ : ℝ}
    (h : FoolsBlockProductsRepBounded ℓ₂ w₂ q₂ s₂ G D ε₁)
    (hℓ : ℓ₁ ≤ ℓ₂) (hw : w₁ ≤ w₂) (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) (hε : ε₁ ≤ ε₂) :
    FoolsBlockProductsRepBounded ℓ₁ w₁ q₁ s₁ G D ε₂ := by
  let _ : TopologicalSpace G := ⊥
  intro c ℓ' B hℓ' hsd
  have hsd' : (B.weaken hw hq).spillDepCount ≤ s₂ := by
    rw [B.spillDepCount_weaken hw hq]; exact hsd.trans hs
  have hb := h c ℓ' (B.weaken hw hq) (hℓ'.trans hℓ) hsd'
  have heq : (B.weaken hw hq).eval = B.eval := funext fun x => B.eval_weaken hw hq x
  rw [heq] at hb
  exact hb.trans hε

/-- Converting `FoolsBlockProductsRepBounded` (with `s_max`) to statistical-distance fooling for
any block product `B` with `B.spillDepCount ≤ s_max` via `claim_closeness`. -/
theorem foolsFn_of_foolsBlockProductsRepBounded {n ℓ ℓ' w q s_max : ℕ}
    {G : Type*} [Group G] [Fintype G] {D : PMF (BitString n)} {ε : ℝ}
    (hε : 0 ≤ ε) (hrep : FoolsBlockProductsRepBounded ℓ w q s_max G D ε)
    (B : BlockProduct n ℓ' w q G) (hℓ' : ℓ' ≤ ℓ) (hsd : B.spillDepCount ≤ s_max) :
    FoolsFn D (Real.sqrt (Fintype.card G) * ε / 2) B.eval := by
  classical
  simp only [foolsFn_iff]
  refine claim_closeness (D.map B.eval) ((uniformBits n).map B.eval) hε fun c => ?_
  let _ : TopologicalSpace G := ⊥
  have hexp : ∀ P : PMF (BitString n),
      ∑ g : G, ((P.map B.eval) g).toReal • irrepMatrix c.model g =
      matrixExpect P (fun x => irrepMatrix c.model (B.eval x)) := by
    intro P; simp only [matrixExpect_eq_sum]
    have hterm : ∀ g : G,
        ((P.map B.eval) g).toReal • irrepMatrix c.model g =
        ∑ x : BitString n,
          if g = B.eval x then (P x).toReal • irrepMatrix c.model (B.eval x) else 0 := by
      intro g
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : g = B.eval x
      · subst h; simp
      · simp [h]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (B.eval x)]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexp D, hexp (uniformBits n)]
  exact hrep c ℓ' B hℓ' hsd

/-- Converting `FoolsBlockProductsRep` to statistical-distance fooling `FoolsBlockProducts` via
`claim_closeness` (`dist ≤ √|G| * ε / 2`). -/
theorem foolsBlockProducts_of_foolsBlockProductsRep {n ℓ w q : ℕ}
    {G : Type*} [Group G] [Fintype G]
    {D : PMF (BitString n)} {ε : ℝ} (hε : 0 ≤ ε)
    (hrep : FoolsBlockProductsRep ℓ w q G D ε) :
    FoolsBlockProducts ℓ w q G D (Real.sqrt (Fintype.card G) * ε / 2) := fun B =>
  foolsFn_of_foolsBlockProductsRepBounded hε hrep B le_rfl B.spillDepCount_le_len

/-! ### Seed-overhead arithmetic for one iteration (`thm:one-iter`) -/

/-- Bound the long-product seed contribution `2 * rDL + 2 * rTL` from `thm_width_reduction`. -/
private lemma long_iter_seed_bound {m n w L : ℕ} (hm2 : 2 ≤ m) (hw12 : 12 ≤ w) :
    let logM : ℕ := Nat.clog 2 (m + 2) + 1
    let θ : ℝ := 1 / (m : ℝ)
    let mL : ℕ := L / w + 2
    let kL : ℕ := 6 * mL * w
    let cθ : ℕ := Nat.clog 2 (Nat.ceil (1 / θ) + 1)
    let bL : ℕ := 25 * w + 3 * cθ
    let δL : ℝ := (2 : ℝ) ^ (-(92 * w * mL + L + 4 : ℤ)) * θ ^ (6 * mL + 3)
    let dDL : ℕ := max 1 (Nat.clog 2 (n + 1))
    let rDL : ℕ := max 1 ((kL + 1) / 2 + Nat.clog 2 (kL * dDL + 1) +
      Nat.clog 2 (Nat.ceil (1 / δL) + 1) + 1)
    let dTL : ℕ := max 1 (Nat.clog 2 (n * bL + 1))
    let rTL : ℕ := max 1 (2 * kL + Nat.clog 2 (kL * bL * dTL + 1) +
      Nat.clog 2 (Nat.ceil (1 / δL) + 1) + 1)
    2 * rDL + 2 * rTL ≤
      (2 ^ 12 * (logM + 10)) *
        ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) := by
  intro logM θ mL kL cθ bL δL dDL rDL dTL rTL
  set Lw : ℕ := Nat.clog 2 (w + 2)
  set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  set B_term : ℕ := (L + w) * Lw + LLn + 1
  have hLw_pos : 1 ≤ Lw := Nat.clog_pos (by norm_num) (by omega)
  have hLw_B : L + w ≤ B_term := by
    have : (L + w) * 1 ≤ (L + w) * Lw := Nat.mul_le_mul_left _ hLw_pos
    dsimp only [B_term]; omega
  have hmLw_le : mL * w ≤ L + 2 * w := by
    dsimp only [mL]; rw [Nat.add_mul]
    have := Nat.div_mul_le_self L w
    omega
  have hkL_le : kL ≤ 6 * L + 12 * w := by
    dsimp only [kL]; rw [Nat.mul_assoc]; nlinarith
  have hcθ_le : cθ ≤ logM := by
    have hinv : 1 / θ = (m : ℝ) := by dsimp only [θ]; rw [one_div_one_div]
    have hceil : Nat.ceil (1 / θ) = m := by rw [hinv, Nat.ceil_natCast]
    dsimp only [cθ, logM]; rw [hceil]
    have : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (m + 2) := Nat.clog_mono_right 2 (by omega)
    omega
  have hbL_le : bL ≤ 25 * w + 3 * logM := by dsimp only [bL]; omega
  have hδL_log : Nat.clog 2 (Nat.ceil (1 / δL) + 1) ≤
      (92 * (L + 2 * w) + L + 5) + (6 * (L + 2) + 3) * logM := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hinv_eq : 1 / δL = ((2 ^ (92 * w * mL + L + 4) * m ^ (6 * mL + 3) : ℕ) : ℝ) := by
      dsimp only [δL, θ]
      have hz : (2 : ℝ) ^ (-(92 * w * mL + L + 4 : ℤ)) =
          ((2 : ℝ) ^ (92 * w * mL + L + 4))⁻¹ := by
        rw [zpow_neg]
        have heq : (92 * (w : ℤ) * (mL : ℤ) + (L : ℤ) + 4 : ℤ) =
            ((92 * w * mL + L + 4 : ℕ) : ℤ) := by push_cast; ring
        rw [heq, zpow_natCast]
      rw [hz, one_div, mul_inv, inv_inv, one_div, inv_pow, inv_inv]
      push_cast; ring
    have hceil_eq : Nat.ceil (1 / δL) = 2 ^ (92 * w * mL + L + 4) * m ^ (6 * mL + 3) := by
      rw [hinv_eq, Nat.ceil_natCast]
    rw [hceil_eq]
    have h1 : 2 ^ (92 * w * mL + L + 4) * m ^ (6 * mL + 3) + 1 ≤
        2 ^ (92 * w * mL + L + 5) * (m + 2) ^ (6 * mL + 3) := by
      have hp1 : 2 ^ (92 * w * mL + L + 4) * m ^ (6 * mL + 3) ≤
          2 ^ (92 * w * mL + L + 4) * (m + 2) ^ (6 * mL + 3) := by
        gcongr; omega
      have h2p : 1 ≤ 2 ^ (92 * w * mL + L + 4) := one_le_pow₀ (by norm_num)
      have hmp : 1 ≤ (m + 2) ^ (6 * mL + 3) := one_le_pow₀ (by omega)
      have hp2 : 1 ≤ 2 ^ (92 * w * mL + L + 4) * (m + 2) ^ (6 * mL + 3) := Nat.mul_pos h2p hmp
      have hpow : 2 ^ (92 * w * mL + L + 5) = 2 * 2 ^ (92 * w * mL + L + 4) := by
        rw [show 92 * w * mL + L + 5 = (92 * w * mL + L + 4) + 1 by omega, pow_succ']
      rw [hpow]; linarith only [hp1, hp2]
    have h2 : Nat.clog 2 (2 ^ (92 * w * mL + L + 5) * (m + 2) ^ (6 * mL + 3)) ≤
        (92 * w * mL + L + 5) + (6 * mL + 3) * Nat.clog 2 (m + 2) := by
      calc _ ≤ Nat.clog 2 (2 ^ (92 * w * mL + L + 5)) + Nat.clog 2 ((m + 2) ^ (6 * mL + 3)) :=
            clog_two_mul_le _ _
        _ ≤ (92 * w * mL + L + 5) + (6 * mL + 3) * Nat.clog 2 (m + 2) := by
            rw [Nat.clog_pow 2 _ (by norm_num)]; exact Nat.add_le_add_left (clog_two_pow_le _ _) _
    have hmL_le : mL ≤ L + 2 := by
      dsimp only [mL]; exact Nat.add_le_add_right (Nat.div_le_self L w) 2
    have hwmL : w * mL ≤ L + 2 * w := by rw [Nat.mul_comm]; exact hmLw_le
    have hclog_m : Nat.clog 2 (m + 2) ≤ logM := by dsimp only [logM]; omega
    exact (Nat.clog_mono_right 2 h1).trans (h2.trans (by nlinarith only [hmL_le, hwmL, hclog_m]))
  have hdDL_log : Nat.clog 2 (dDL + 1) ≤ LLn := by
    refine Nat.clog_mono_right 2 ?_
    have : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    dsimp only [dDL]; omega
  have hdTL_log : Nat.clog 2 (dTL + 1) ≤ Nat.clog 2 (bL + 2) + LLn + 3 := by
    have h1 : n * bL + 1 ≤ (n + 2) * (bL + 2) := by nlinarith
    have h2 : Nat.clog 2 (n * bL + 1) ≤ Nat.clog 2 (n + 2) + Nat.clog 2 (bL + 2) :=
      (Nat.clog_mono_right 2 h1).trans (clog_two_mul_le _ _)
    have h3 : dTL + 1 ≤ (Nat.clog 2 (n + 2) + 2) + (Nat.clog 2 (bL + 2) + 1) := by
      dsimp only [dTL]; omega
    have h4 : Nat.clog 2 (Nat.clog 2 (bL + 2) + 1) ≤ Nat.clog 2 (bL + 2) + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (by have := @Nat.lt_two_pow_self (Nat.clog 2 (bL + 2) + 1); omega)
    calc Nat.clog 2 (dTL + 1)
        ≤ Nat.clog 2 ((Nat.clog 2 (n + 2) + 2) + (Nat.clog 2 (bL + 2) + 1)) :=
          Nat.clog_mono_right 2 h3
      _ ≤ LLn + Nat.clog 2 (Nat.clog 2 (bL + 2) + 1) + 1 := clog_two_add_le _ _
      _ ≤ Nat.clog 2 (bL + 2) + LLn + 3 := by omega
  have hclog_self : ∀ x : ℕ, Nat.clog 2 (x + 1) ≤ x + 1 := fun x =>
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by have := @Nat.lt_two_pow_self (x + 1); omega)
  have hkLdDL : Nat.clog 2 (kL * dDL + 1) ≤ kL + LLn + 2 := by
    have h1 : kL * dDL + 1 ≤ (kL + 1) * (dDL + 1) := by nlinarith
    calc Nat.clog 2 (kL * dDL + 1) ≤ Nat.clog 2 ((kL + 1) * (dDL + 1)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (kL + 1) + Nat.clog 2 (dDL + 1) := clog_two_mul_le _ _
      _ ≤ kL + LLn + 2 := by linarith only [hclog_self kL, hdDL_log]
  have hkLbLdTL : Nat.clog 2 (kL * bL * dTL + 1) ≤ kL + 2 * bL + LLn + 10 := by
    have h1 : kL * bL * dTL + 1 ≤ (kL + 1) * (bL + 2) * (dTL + 1) := by nlinarith
    have hbL_c : Nat.clog 2 (bL + 2) ≤ bL + 2 := hclog_self (bL + 1)
    calc Nat.clog 2 (kL * bL * dTL + 1)
        ≤ Nat.clog 2 ((kL + 1) * (bL + 2) * (dTL + 1)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 ((kL + 1) * (bL + 2)) + Nat.clog 2 (dTL + 1) := clog_two_mul_le _ _
      _ ≤ Nat.clog 2 (kL + 1) + Nat.clog 2 (bL + 2) + (Nat.clog 2 (bL + 2) + LLn + 3) := by
          linarith only [clog_two_mul_le (kL + 1) (bL + 2), hdTL_log]
      _ ≤ kL + 2 * bL + LLn + 10 := by linarith only [hclog_self kL, hbL_c]
  have hrDL_le : rDL ≤ kL + 1 + (kL + LLn + 2) + Nat.clog 2 (Nat.ceil (1 / δL) + 1) + 1 := by
    dsimp only [rDL]; omega
  have hrTL_le : rTL ≤ 2 * kL + (kL + 2 * bL + LLn + 10) +
      Nat.clog 2 (Nat.ceil (1 / δL) + 1) + 1 := by
    dsimp only [rTL]; omega
  have hLLn_B : LLn ≤ B_term := by dsimp only [B_term]; omega
  have hB1 : 1 ≤ B_term := by dsimp only [B_term]; omega
  nlinarith only [hrDL_le, hrTL_le, hkL_le, hbL_le, hδL_log, hLw_B, hLLn_B, hB1]

/-- Combine the short-product (`lem_sbpnfp_with_spill`) and long-product (`thm_width_reduction`)
seed bounds into the uniform `2 ^ 38 * (logM + 10) ^ 2 * ((L + w) * log(w + 2) + log log n + 1)`
step overhead bound (parametric in `P30` to avoid kernel exponent expansion). -/
private lemma combine_iter_seed_bound {m n w L sShort sLong P30 : ℕ} {ε : ℝ}
    (hm2 : 2 ≤ m) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw12 : 12 ≤ w) (hwm : Nat.clog 2 (m + 1) ≤ w) (hP30 : 2 ^ 12 ≤ P30)
    (hsShort : sShort ≤ (P30 * (Nat.clog 2 (m + 2) + 11) ^ 2) *
      ((2 * L + max L (2 * w * (L / (3 * w) + 1)) + 3 * w +
          Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
        Nat.clog 2 (3 * w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1))
    (hsLong : sLong ≤ (2 ^ 12 * (Nat.clog 2 (m + 2) + 11)) *
      ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)) :
    sShort + sLong ≤ (2 ^ 8 * P30 * (Nat.clog 2 (m + 2) + 11) ^ 2) *
      ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) := by
  set M11 : ℕ := Nat.clog 2 (m + 2) + 11
  set Lw : ℕ := Nat.clog 2 (w + 2)
  set LLn : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  set B_term : ℕ := (L + w) * Lw + LLn + 1
  have hLw_pos : 1 ≤ Lw := Nat.clog_pos (by norm_num) (by omega)
  have hcm_le : Nat.clog 2 (m + 2) ≤ w + 1 := by
    have h1 : m + 2 ≤ 2 * (m + 1) := by omega
    have h2 : Nat.clog 2 (m + 2) ≤ 1 + Nat.clog 2 (m + 1) := by
      calc Nat.clog 2 (m + 2) ≤ Nat.clog 2 (2 * (m + 1)) := Nat.clog_mono_right 2 h1
        _ ≤ Nat.clog 2 2 + Nat.clog 2 (m + 1) := clog_two_mul_le _ _
        _ = 1 + Nat.clog 2 (m + 1) := by
            have h22 : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by norm_num)
            rw [h22]
    omega
  have hk_extra_le : max L (2 * w * (L / (3 * w) + 1)) ≤ L + 2 * w := by
    have h1 : 2 * w * (L / (3 * w) + 1) ≤ L + 2 * w := by
      have hd : 3 * w * (L / (3 * w)) ≤ L := Nat.mul_div_le L (3 * w)
      have h2w : 2 * w * (L / (3 * w)) ≤ 3 * w * (L / (3 * w)) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith only [hd, h2w]
    exact max_le (by omega) h1
  have hℓ_clog : Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2) ≤ 36 * w + 10 := by
    have h1 : m ^ 5 * 2 ^ (30 * w) + 2 ≤ 2 ^ 2 * (m + 2) ^ 5 * 2 ^ (30 * w) := by
      have hp1 : m ^ 5 * 2 ^ (30 * w) ≤ (m + 2) ^ 5 * 2 ^ (30 * w) := by gcongr; omega
      have hmp : 1 ≤ (m + 2) ^ 5 := one_le_pow₀ (by omega)
      have h2p : 1 ≤ 2 ^ (30 * w) := one_le_pow₀ (by norm_num)
      have hp2 : 1 ≤ (m + 2) ^ 5 * 2 ^ (30 * w) := Nat.mul_pos hmp h2p
      linarith only [hp1, hp2]
    calc Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2)
        ≤ Nat.clog 2 (2 ^ 2 * (m + 2) ^ 5 * 2 ^ (30 * w)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (2 ^ 2 * (m + 2) ^ 5) + 30 * w := by
          have := clog_two_mul_le (2 ^ 2 * (m + 2) ^ 5) (2 ^ (30 * w))
          rw [Nat.clog_pow 2 _ (by norm_num)] at this; exact this
      _ ≤ 2 + 5 * Nat.clog 2 (m + 2) + 30 * w := by
          have h1 := clog_two_mul_le (2 ^ 2) ((m + 2) ^ 5)
          rw [Nat.clog_pow 2 _ (by norm_num)] at h1
          have h2 := clog_two_pow_le (m + 2) 5
          linarith only [h1, h2]
      _ ≤ 36 * w + 10 := by omega
  have hε_clog : Nat.clog 2 (Nat.ceil (1 / ε) + 2) ≤ L + 1 := by
    have h1 : Nat.ceil (1 / ε) + 2 ≤ 2 * (Nat.ceil (1 / ε) + 1) := by omega
    have h2 : Nat.clog 2 (Nat.ceil (1 / ε) + 2) ≤ 1 + Nat.clog 2 (Nat.ceil (1 / ε) + 1) := by
      calc _ ≤ Nat.clog 2 (2 * (Nat.ceil (1 / ε) + 1)) := Nat.clog_mono_right 2 h1
        _ ≤ Nat.clog 2 2 + Nat.clog 2 (Nat.ceil (1 / ε) + 1) := clog_two_mul_le _ _
        _ = 1 + Nat.clog 2 (Nat.ceil (1 / ε) + 1) := by
            have h22 : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by norm_num)
            rw [h22]
    have h3 : Nat.clog 2 (Nat.ceil (1 / ε) + 1) ≤ L := by
      rw [hL_def]; exact le_trans (Nat.le_succ _) (le_max_right _ _)
    omega
  have h3w_clog : Nat.clog 2 (3 * w + 2) ≤ 3 * Lw := by
    have h1 : 3 * w + 2 ≤ 2 ^ 2 * (w + 2) := by omega
    have h2 : Nat.clog 2 (3 * w + 2) ≤ 2 + Lw := by
      calc _ ≤ Nat.clog 2 (2 ^ 2 * (w + 2)) := Nat.clog_mono_right 2 h1
        _ ≤ 2 + Lw := by
            have := clog_two_mul_le (2 ^ 2) (w + 2)
            rw [Nat.clog_pow 2 _ (by norm_num)] at this; exact this
    omega
  have hbrack :
      (2 * L + max L (2 * w * (L / (3 * w) + 1)) + 3 * w +
          Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
        Nat.clog 2 (3 * w + 2) + LLn + 1 ≤ 200 * B_term := by
    have hsum_le : 2 * L + max L (2 * w * (L / (3 * w) + 1)) + 3 * w +
        Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2) ≤
        43 * (L + w) := by omega
    have hmul : (2 * L + max L (2 * w * (L / (3 * w) + 1)) + 3 * w +
          Nat.clog 2 (m ^ 5 * 2 ^ (30 * w) + 2) + Nat.clog 2 (Nat.ceil (1 / ε) + 2)) *
        Nat.clog 2 (3 * w + 2) ≤ 129 * ((L + w) * Lw) := by
      calc _ ≤ (43 * (L + w)) * (3 * Lw) := Nat.mul_le_mul hsum_le h3w_clog
        _ = 129 * ((L + w) * Lw) := by ring
    dsimp only [B_term]; omega
  have hshort' : sShort ≤ 200 * (P30 * M11 ^ 2 * B_term) := by
    calc sShort ≤ (P30 * M11 ^ 2) * (200 * B_term) :=
          hsShort.trans (Nat.mul_le_mul_left _ hbrack)
      _ = 200 * (P30 * M11 ^ 2 * B_term) := by ring
  have hlong' : sLong ≤ P30 * M11 ^ 2 * B_term := by
    have hM : M11 ≤ M11 ^ 2 := by nlinarith only []
    calc sLong ≤ (2 ^ 12 * M11) * B_term := hsLong
      _ ≤ (P30 * M11 ^ 2) * B_term :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hP30 hM)
      _ = P30 * M11 ^ 2 * B_term := by ring
  calc sShort + sLong
      ≤ 200 * (P30 * M11 ^ 2 * B_term) + P30 * M11 ^ 2 * B_term :=
        Nat.add_le_add hshort' hlong'
    _ = 201 * (P30 * M11 ^ 2 * B_term) := by ring
    _ ≤ 2 ^ 8 * (P30 * M11 ^ 2 * B_term) := Nat.mul_le_mul_right _ (by norm_num)
    _ = (2 ^ 8 * P30 * M11 ^ 2) * B_term := by ring

/-! ### Theorem `thm:one-iter` (representation-norm & statistical-distance forms) -/

/-- **Representation-norm form of Theorem `thm:one-iter`** (Section 6.1) with tracked
`spillDepCount`: given a finite `(1 / m)`-mixing group `G` (`m := Fintype.card G ≥ 2`),
`ε ∈ (0, 1 / 2]`, `L := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)`,
`w ≥ max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))`,
a PRG `P` (`s` bits) that `ε_P`-fools `(min ℓ_cap (m^5 * 2^(30 * w)), 2 * w, 2 * L)`-block
products with `spillDepCount ≤ s_max + L / (2 * w)` in representation operator norm, and a PRG
`P₁` (`s₁` bits) that `ε`-fools every `(ℓ', 1, 3 * L)`-block product with `ℓ' ≤ ℓ_cap`, constructs
an explicit PRG `P'` of seed length `s + s_step` with
`s_step ≤ s₁ + (2 ^ 38 * (Nat.clog 2 (m + 2) + 11) ^ 2) *`
`  ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)`
that `(ε_P + 5 * ε)`-fools every `(min ℓ_cap (m^5 * 2^(45 * w)), 3 * w, 2 * L)`-block product
with `spillDepCount ≤ s_max` in representation operator norm. -/
theorem thm_one_iter_rep {G : Type*} [Group G] [Fintype G]
    (hm2 : 2 ≤ Fintype.card G) (hG : IsThetaMixing (1 / (Fintype.card G : ℝ)) G)
    {n w ℓ_cap s_max s s₁ : ℕ} {ε ε_P : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hεP : 0 ≤ ε_P)
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw12 : 12 ≤ w)
    (hwm : Nat.clog 2 (Fintype.card G + 1) ≤ w)
    (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (P : BitString s → BitString n)
    (hP : FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w)))
      (2 * w) (2 * L) (s_max + L / (2 * w)) G (genDist P) ε_P)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) :
    ∃ (s_step : ℕ) (P' : BitString (s + s_step) → BitString n),
      s_step ≤ s₁ + (2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2) *
        ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
      FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (45 * w)))
        (3 * w) (2 * L) s_max G (genDist P') (ε_P + 5 * ε) := by
  let m : ℕ := Fintype.card G
  let θ : ℝ := 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < θ := one_div_pos.mpr hm_pos
  have hθhalf : θ ≤ 1 / 2 := by
    dsimp only [θ]; rw [one_div_le_one_div hm_pos (by norm_num)]; exact_mod_cast hm2
  have hL1 : 1 ≤ L := hL_def ▸ le_max_left _ _
  have h2L_le : (1 / 2 : ℝ) ^ L ≤ ε := by
    have hinv : 1 / ε ≤ (2 : ℝ) ^ L := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / ε) ≤ 2 ^ L := by
        have hc := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / ε) + 1)
        have hp : 2 ^ Nat.clog 2 (Nat.ceil (1 / ε) + 1) ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by norm_num)
            (by rw [hL_def]; exact le_trans (Nat.le_succ _) (le_max_right _ _))
        omega
      exact h1.trans (by exact_mod_cast h2)
    rw [one_div, inv_pow, inv_le_comm₀ (pow_pos zero_lt_two _) hε0]
    simpa [one_div] using hinv
  have hm_le_2w : m ≤ 2 ^ w := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hwm
    omega
  -- 1. Build `P_LONG` via `thm_width_reduction`.
  obtain ⟨P_LONG, hPLONG⟩ := thm_width_reduction hθ0 hθhalf hG hε0 hεhalf L hL_def hw12 hLw P₁ hP₁
  -- 2. Build `(gD, gT)` via `lem_sbpnfp_with_spill` for short products.
  let ℓ_short : ℕ := m ^ 5 * 2 ^ (30 * w)
  let k_extra : ℕ := max L (2 * w * (L / (3 * w) + 1))
  obtain ⟨sD, sT, gD, gT, δT, hsDT_le, hgT, hδT_extra, hFK_short⟩ :=
    lem_sbpnfp_with_spill (G := G) n ℓ_short (3 * w) (2 * L) k_extra hε0 hεhalf
  -- 3. Combine into `P' = iterStepGen gD gT P P_LONG`.
  let P' := iterStepGen gD gT P P_LONG
  have hgenP' : genDist P' = pmfXor (pmfRestrict (genDist gD) (genDist gT) (genDist P))
      (genDist P_LONG) := genDist_iterStepGen gD gT P P_LONG
  refine ⟨_, P', ?_, ?_⟩
  · -- Seed bound: combine `hsDT_le` and `long_iter_seed_bound`.
    have hlong := long_iter_seed_bound (m := m) (n := n) (w := w) (L := L) hm2 hw12
    have h11 : Nat.clog 2 (m + 2) + 1 + 10 = Nat.clog 2 (m + 2) + 11 := Nat.add_assoc _ 1 10
    dsimp only at hlong
    rw [h11] at hlong
    have hcomb := combine_iter_seed_bound (m := m) (n := n) (w := w) (L := L) (P30 := 2 ^ 30)
      (ε := ε) hm2 hL_def hw12 hwm (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hsDT_le hlong
    have hpow38 : 2 ^ 8 * 2 ^ 30 = 2 ^ 38 := (pow_add 2 8 30).symm
    rw [hpow38] at hcomb
    linarith only [hcomb]
  · -- Operator-norm fooling bound `≤ ε_P + 5 * ε`.
    let _ : TopologicalSpace G := ⊥
    intro c ℓ' B hℓ'_cap hB_sd
    have hℓ'_le_cap : ℓ' ≤ ℓ_cap := hℓ'_cap.trans (min_le_left _ _)
    have hℓ'_le_hi : ℓ' ≤ m ^ 5 * 2 ^ (45 * w) := hℓ'_cap.trans (min_le_right _ _)
    let NC : Finset (Fin ℓ') := Finset.univ.filter fun i : Fin ℓ' =>
      ∃ a b : B.blocks i → Bool,
        irrepMatrix c.model (B.blockFn i a) ≠ irrepMatrix c.model (B.blockFn i b)
    have hθinv5 : (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5 = ((m ^ 5 * 2 ^ (45 * w) : ℕ) : ℝ) := by
      dsimp only [θ]; rw [one_div, inv_inv]; push_cast; ring
    have hθinv30 : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 = ((m ^ 5 * 2 ^ (30 * w) : ℕ) : ℝ) := by
      dsimp only [θ]; rw [one_div, inv_inv]; push_cast; ring
    rw [hgenP']
    by_cases hlong : m ^ 5 * 2 ^ (30 * w) ≤ NC.card
    · -- LONG CASE: condition on `x ~ pmfRestrict (genDist gD) (genDist gT) (genDist P)`.
      rw [matrixExpect_pmfXor_left]
      set μX := pmfRestrict (genDist gD) (genDist gT) (genDist P)
      have hunif_eq : matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x)) =
          ∑ x : BitString n, (μX x).toReal •
            matrixExpect (uniformBits n) (fun y => irrepMatrix c.model ((B.shift x).eval y)) := by
        have hshift : ∀ x : BitString n,
            matrixExpect (uniformBits n) (fun y => irrepMatrix c.model ((B.shift x).eval y)) =
            matrixExpect (uniformBits n) (fun y => irrepMatrix c.model (B.eval y)) := fun x => by
          simpa [BlockProduct.eval_shift] using
            matrixExpect_uniformBits_xor_shift x (fun y => irrepMatrix c.model (B.eval y))
        simp_rw [hshift, ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
      rw [hunif_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ x : BitString n,
              ((μX x).toReal • matrixExpect (genDist P_LONG)
                  (fun y => irrepMatrix c.model (B.eval (bitXor x y))) -
               (μX x).toReal • matrixExpect (uniformBits n)
                  (fun y => irrepMatrix c.model ((B.shift x).eval y)))‖
          ≤ ∑ x : BitString n, (μX x).toReal *
              ‖matrixExpect (genDist P_LONG) (fun y => irrepMatrix c.model ((B.shift x).eval y)) -
               matrixExpect (uniformBits n)
                 (fun y => irrepMatrix c.model ((B.shift x).eval y))‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcomm : (fun y => irrepMatrix c.model (B.eval (bitXor x y))) =
                fun y => irrepMatrix c.model ((B.shift x).eval y) := funext fun y => by
              rw [BlockProduct.eval_shift, bitXor_comm]
            rw [hcomm, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ x : BitString n, (μX x).toReal * (5 * ε) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hℓ_r : (ℓ' : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5 := by
              rw [hθinv5]; exact_mod_cast hℓ'_le_hi
            have hNC_x : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 ≤
                ((@Finset.filter _ (fun i : Fin ℓ' =>
                  ∃ a b : (B.shift x).blocks i → Bool,
                    @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c)
                        ((B.shift x).blockFn i a) ≠
                      @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c)
                        ((B.shift x).blockFn i b))
                  (Classical.decPred _) Finset.univ).card : ℝ) := by
              have hcard_eq : (@Finset.filter _ (fun i : Fin ℓ' =>
                  ∃ a b : (B.shift x).blocks i → Bool,
                    @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c)
                        ((B.shift x).blockFn i a) ≠
                      @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c)
                        ((B.shift x).blockFn i b))
                  (Classical.decPred _) Finset.univ) = NC := by
                refine Finset.ext fun i => ?_
                rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
                simp only [Finset.mem_univ, true_and, BlockProduct.shift_blocks,
                  BlockProduct.shift_blockFn]
                constructor
                · rintro ⟨a, b, hne⟩
                  exact ⟨fun j => xor (a j) (x j.1), fun j => xor (b j) (x j.1), hne⟩
                · rintro ⟨a, b, hne⟩
                  refine ⟨fun j => xor (a j) (x j.1), fun j => xor (b j) (x j.1), ?_⟩
                  have ha : (fun j : B.blocks i => xor (xor (a j) (x j.1)) (x j.1)) = a := by
                    funext j; cases a j <;> cases x j.1 <;> rfl
                  have hb : (fun j : B.blocks i => xor (xor (b j) (x j.1)) (x j.1)) = b := by
                    funext j; cases b j <;> cases x j.1 <;> rfl
                  rw [ha, hb]; exact hne
              rw [hcard_eq, hθinv30]
              exact_mod_cast hlong
            exact hPLONG c (B.shift x) hℓ'_le_cap hℓ_r hNC_x
        _ = 5 * ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ ε_P + 5 * ε := by linarith
    · -- SHORT CASE: condition on `y ~ genDist P_LONG`, fold constant blocks, apply FK + short-prod!
      push Not at hlong
      rw [matrixExpect_pmfXor_right]
      have hunif_eq : matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x)) =
          ∑ y : BitString n, ((genDist P_LONG) y).toReal •
            matrixExpect (uniformBits n) (fun x => irrepMatrix c.model ((B.shift y).eval x)) := by
        have hshift : ∀ y : BitString n,
            matrixExpect (uniformBits n) (fun x => irrepMatrix c.model ((B.shift y).eval x)) =
            matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x)) := fun y => by
          simpa [BlockProduct.eval_shift] using
            matrixExpect_uniformBits_xor_shift y (fun x => irrepMatrix c.model (B.eval x))
        simp_rw [hshift, ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
      rw [hunif_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ y : BitString n,
              (((genDist P_LONG) y).toReal •
                matrixExpect (pmfRestrict (genDist gD) (genDist gT) (genDist P))
                  (fun x => irrepMatrix c.model (B.eval (bitXor x y))) -
               ((genDist P_LONG) y).toReal •
                matrixExpect (uniformBits n) (fun x => irrepMatrix c.model ((B.shift y).eval x)))‖
          ≤ ∑ y : BitString n, ((genDist P_LONG) y).toReal *
              ‖matrixExpect (pmfRestrict (genDist gD) (genDist gT) (genDist P))
                  (fun x => irrepMatrix c.model ((B.shift y).eval x)) -
               matrixExpect (uniformBits n)
                 (fun x => irrepMatrix c.model ((B.shift y).eval x))‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            rfl
        _ ≤ ∑ y : BitString n, ((genDist P_LONG) y).toReal * (ε_P + 5 * ε) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            let By := B.shift y
            let Bf := By.foldConstBlocks NC
            have hBf_sd : Bf.spillDepCount ≤ s_max := by
              calc Bf.spillDepCount ≤ By.spillDepCount := By.spillDepCount_foldConstBlocks_le NC
                _ = B.spillDepCount := B.spillDepCount_shift y
                _ ≤ s_max := hB_sd
            have hfold_eq : ∀ x : BitString n,
                irrepMatrix c.model (Bf.eval x) = irrepMatrix c.model (By.eval x) := by
              intro x
              refine By.map_eval_foldConstBlocks (irrepMatrix c.model) NC (fun i hni a => ?_) x
              by_contra hne
              have hi_nc : i ∈ NC := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨fun j => xor (a j) (y j.1), fun j => xor false (y j.1), hne⟩⟩
              exact hni hi_nc
            have hNC_le_short : NC.card ≤ ℓ_short := by omega
            have hNC_le_cap : NC.card ≤ min ℓ_cap ℓ_short :=
              le_min ((Finset.card_le_univ NC).trans (by simpa using hℓ'_le_cap)) hNC_le_short
            have hE_eq : ∀ μ : PMF (BitString n),
                matrixExpect μ (fun x => irrepMatrix c.model (By.eval x)) =
                matrixExpect μ (fun x => irrepMatrix c.model (Bf.eval x)) := fun μ => by
              simp only [matrixExpect_eq_sum]
              exact Finset.sum_congr rfl fun x _ => by rw [hfold_eq x]
            rw [hE_eq _, hE_eq _]
            -- Hybrid 1: `D + T ∧ U_n` vs `U_n` (`≤ 2 * ε` by `lem_sbpnfp_with_spill`).
            have hhyb1 :
                ‖matrixExpect (pmfRestrict (genDist gD) (genDist gT) (uniformBits n))
                    (fun x => irrepMatrix c.model (Bf.eval x)) -
                 matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (Bf.eval x))‖ ≤
                2 * ε := by
              have hd := hFK_short NC.card Bf hNC_le_short
              exact (norm_matrixExpect_sub_le_two_mul_dist' c _ _ Bf.eval).trans (by linarith)
            -- Hybrid 2: `D + T ∧ P` vs `D + T ∧ U_n` (`≤ ε_P + 2 * ε` by
            -- `lem_reduce_short_prod_spillDep`).
            have hhyb2 :
                ‖matrixExpect (pmfRestrict (genDist gD) (genDist gT) (genDist P))
                    (fun x => irrepMatrix c.model (Bf.eval x)) -
                 matrixExpect (pmfRestrict (genDist gD) (genDist gT) (uniformBits n))
                    (fun x => irrepMatrix c.model (Bf.eval x))‖ ≤ ε_P + 2 * ε := by
              have hred := lem_reduce_short_prod_spillDep (w := w) (m := m) (L := L)
                (by omega) hL1 hm_le_2w hNC_le_short le_rfl
                (zpow_nonneg zero_le_two _) (le_refl _) hδT_extra hgT Bf
              dsimp only at hred
              rcases hred with ⟨hbadT, hgoodT⟩
              rw [matrixExpect_pmfRestrict, matrixExpect_pmfRestrict, ← Finset.sum_sub_distrib]
              calc ‖∑ xD : BitString n,
                      (((genDist gD) xD).toReal • ∑ t : BitString n, ((genDist gT) t).toReal •
                          matrixExpect (genDist P)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) -
                       ((genDist gD) xD).toReal • ∑ t : BitString n, ((genDist gT) t).toReal •
                          matrixExpect (uniformBits n)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))))‖
                  ≤ ∑ xD : BitString n, ((genDist gD) xD).toReal *
                      ‖∑ t : BitString n, ((genDist gT) t).toReal •
                        (matrixExpect (genDist P)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) -
                         matrixExpect (uniformBits n)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))))‖ := by
                    refine (norm_sum_le _ _).trans (le_of_eq ?_)
                    refine Finset.sum_congr rfl fun xD _ => ?_
                    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
                      abs_of_nonneg ENNReal.toReal_nonneg]
                    congr 1; congr 1
                    exact Finset.sum_congr rfl fun t _ => (smul_sub _ _ _).symm
                _ ≤ ∑ xD : BitString n, ((genDist gD) xD).toReal * (ε_P + 2 * ε) := by
                    refine Finset.sum_le_sum fun xD _ =>
                      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    let goodT (t : BitString n) : Prop :=
                      (Bf.spill.filter fun j => t j = true).card ≤ L ∧
                      ((Finset.univ.filter fun i : Fin NC.card =>
                          2 * w ≤ ((Bf.blocks i).filter fun j => t j = true).card).biUnion
                        fun i => (Bf.blocks i).filter fun j => t j = true).card ≤ L
                    have hany2 : ∀ t : BitString n,
                        ‖matrixExpect (genDist P)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) -
                         matrixExpect (uniformBits n)
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u)))‖ ≤
                              2 := by
                      intro t
                      have h1 : ∀ μ : PMF (BitString n),
                          ‖matrixExpect μ
                            (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u)))‖ ≤
                          1 := by
                        intro μ; simp only [matrixExpect_eq_sum]
                        calc ‖∑ u : BitString n, (μ u).toReal •
                                irrepMatrix c.model (Bf.eval (restrictAssign xD t u))‖
                            ≤ ∑ u : BitString n, (μ u).toReal * 1 :=
                              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
                                rw [norm_smul, Real.norm_eq_abs,
                                  abs_of_nonneg ENNReal.toReal_nonneg]
                                exact mul_le_mul_of_nonneg_left
                                  (opNorm_irrepMatrix_le_one c.model _) ENNReal.toReal_nonneg)
                          _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
                      have h1P := h1 (genDist P)
                      have h1U := h1 (uniformBits n)
                      exact (norm_sub_le _ _).trans (by linarith)
                    calc ‖∑ t : BitString n, ((genDist gT) t).toReal •
                            (matrixExpect (genDist P)
                                (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) -
                             matrixExpect (uniformBits n)
                                (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))))‖
                        ≤ ∑ t : BitString n, ((genDist gT) t).toReal *
                            ‖matrixExpect (genDist P)
                                (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) -
                             matrixExpect (uniformBits n)
                                (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u)))‖ :=
                          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => by
                            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]))
                      _ ≤ ∑ t : BitString n, (((genDist gT) t).toReal * ε_P +
                            if ¬ goodT t then 2 * ((genDist gT) t).toReal else 0) := by
                          refine Finset.sum_le_sum fun t _ => ?_
                          by_cases hg : goodT t
                          · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
                            rcases hgoodT xD t hg with ⟨ℓr, Br, hℓr_le, hBr_sd, hBr_eval⟩
                            have hEq : ∀ μ : PMF (BitString n),
                                matrixExpect μ
                                  (fun u => irrepMatrix c.model (Bf.eval (restrictAssign xD t u))) =
                                matrixExpect μ (fun u => irrepMatrix c.model (Br.eval u)) :=
                                  fun μ => by
                              simp only [matrixExpect_eq_sum]
                              exact Finset.sum_congr rfl fun u _ => by rw [hBr_eval u]
                            rw [hEq (genDist P), hEq (uniformBits n)]
                            exact mul_le_mul_of_nonneg_left
                              (hP c ℓr Br (hℓr_le.trans hNC_le_cap)
                                (hBr_sd.trans (Nat.add_le_add_right hBf_sd _)))
                              ENNReal.toReal_nonneg
                          · simp only [hg, not_false_eq_true, ↓reduceIte]
                            have h1 := mul_le_mul_of_nonneg_left (hany2 t)
                              (ENNReal.toReal_nonneg (a := (genDist gT) t))
                            have h2 : 0 ≤ ((genDist gT) t).toReal * ε_P :=
                              mul_nonneg ENNReal.toReal_nonneg hεP
                            linarith
                      _ = ε_P + 2 * ∑ t : BitString n with ¬ goodT t, ((genDist gT) t).toReal := by
                          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
                            Cslib.Probability.PMF.sum_toReal, one_mul, Finset.sum_filter,
                            Finset.mul_sum]
                          congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
                      _ ≤ ε_P + 2 * (1 / 2 : ℝ) ^ L := by
                          have hbadT' :
                              (∑ t : BitString n with ¬ goodT t, ((genDist gT) t).toReal) ≤
                              (1 / 2 : ℝ) ^ L :=
                            (Finset.sum_congr (by ext t; simp [goodT])
                              fun _ _ => rfl).trans_le hbadT
                          linarith
                      _ ≤ ε_P + 2 * ε := by linarith [h2L_le]
                _ = ε_P + 2 * ε := by
                  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
            have htri := norm_add_le
              (matrixExpect (pmfRestrict (genDist gD) (genDist gT) (genDist P))
                  (fun x => irrepMatrix c.model (Bf.eval x)) -
               matrixExpect (pmfRestrict (genDist gD) (genDist gT) (uniformBits n))
                  (fun x => irrepMatrix c.model (Bf.eval x)))
              (matrixExpect (pmfRestrict (genDist gD) (genDist gT) (uniformBits n))
                  (fun x => irrepMatrix c.model (Bf.eval x)) -
               matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (Bf.eval x)))
            rw [sub_add_sub_cancel] at htri
            linarith [htri, hhyb1, hhyb2]
        _ = ε_P + 5 * ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Theorem `thm:one-iter`** (Section 6, statistical-distance statement):
Given a finite `(1 / m)`-mixing group `G` (`m := Fintype.card G ≥ 2`), `ε ∈ (0, 1 / 2]`,
`L := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)`,
`w ≥ max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))`,
a PRG `P` (`s` bits) that `ε`-fools `(ℓ', 2 * w, 2 * L)`-block products for all
`ℓ' ≤ min ℓ_cap (m^5 * 2^(30 * w))`, and a PRG `P₁` (`s₁` bits) that `ε`-fools
`(ℓ', 1, 3 * L)`-block products for all `ℓ' ≤ ℓ_cap`, there exists an explicit PRG `P'` of seed
length `s + s_step` with
`s_step ≤ s₁ + O_m((L + w) * log(w + 2) + log log n)` that
`(7 * √m / 2 * ε)`-fools every `(ℓ', 3 * w, 2 * L)`-block product with
`ℓ' ≤ min ℓ_cap (m^5 * 2^(45 * w))`. -/
theorem thm_one_iter {G : Type*} [Group G] [Fintype G]
    (hm2 : 2 ≤ Fintype.card G) (hG : IsThetaMixing (1 / (Fintype.card G : ℝ)) G)
    {n w ℓ_cap s s₁ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw12 : 12 ≤ w)
    (hwm : Nat.clog 2 (Fintype.card G + 1) ≤ w)
    (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (P : BitString s → BitString n)
    (hP : ∀ (ℓ' : ℕ) (B : BlockProduct n ℓ' (2 * w) (2 * L) G),
      ℓ' ≤ min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w)) → FoolsFn (genDist P) ε B.eval)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) :
    ∃ (s_step : ℕ) (P' : BitString (s + s_step) → BitString n),
      s_step ≤ s₁ + (2 ^ 38 * (Nat.clog 2 (Fintype.card G + 2) + 11) ^ 2) *
        ((L + w) * Nat.clog 2 (w + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
      ∀ (ℓ' : ℕ) (B : BlockProduct n ℓ' (3 * w) (2 * L) G),
        ℓ' ≤ min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (45 * w)) →
        FoolsFn (genDist P') (7 * Real.sqrt (Fintype.card G) * ε / 2) B.eval := by
  have hP_rep : FoolsBlockProductsRepBounded (min ℓ_cap (Fintype.card G ^ 5 * 2 ^ (30 * w)))
      (2 * w) (2 * L) (ℓ_cap + L / (2 * w)) G (genDist P) (2 * ε) := by
    let _ : TopologicalSpace G := ⊥
    intro c ℓ' B hℓ' _
    have hf := hP ℓ' B hℓ'
    simp only [foolsFn_iff] at hf
    exact (norm_matrixExpect_sub_le_two_mul_dist' c (genDist P) (uniformBits n) B.eval).trans
      (by linarith)
  obtain ⟨s_step, P', hs_le, hP'_rep⟩ :=
    thm_one_iter_rep (s_max := ℓ_cap) hm2 hG hε0 hεhalf (by linarith) L hL_def hw12 hwm hLw
      P hP_rep P₁ hP₁
  refine ⟨s_step, P', hs_le, fun ℓ' B hℓ' => ?_⟩
  have hsd : B.spillDepCount ≤ ℓ_cap := B.spillDepCount_le_len.trans (hℓ'.trans (min_le_left _ _))
  have hf := foolsFn_of_foolsBlockProductsRepBounded (by linarith) hP'_rep B hℓ' hsd
  have heq : Real.sqrt (Fintype.card G) * (2 * ε + 5 * ε) / 2 =
      7 * Real.sqrt (Fintype.card G) * ε / 2 := by ring
  rwa [heq] at hf

end Papers.arxiv_2506_01832
