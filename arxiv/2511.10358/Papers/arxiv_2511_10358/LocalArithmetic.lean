module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.LatticesAndDensity

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

/-!
# Local Arithmetic Estimate, Unique Continuation, and Quasimodes on `ℤ` (`arXiv:2511.10358`)

This module formalizes the three local arithmetic lemmas of Section 2 in Zhiqiang Wan and
Heng Zhang (*Observable sets for Schrödinger equations on combinatorial graphs*,
`arXiv:2511.10358`) under standard Lean axioms:

* `localEstimate_H0_c`: uniform local `ℓ²` observability estimate for `-Δ_disc + c - λ` on
  `[-L, L]` whenever `localGcd S = 1`.
* `no_hidden_eigenfunctions_asymptotic_c`: absence of `ℓ²(ℤ)` eigenfunctions of `H = -Δ_disc + V`
  vanishing on an LAC set `E` when `V(n) → c` as `|n| → ∞`.
* `arithmetic_quasimodes_H0`: normalized quasimodes of `H₀ = -Δ_disc + c` supported off `E`
  with vanishing `ℓ∞`-norm when `E` fails LAC.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Second-order constant-coefficient recurrence on `ℤ` -/

private def fwdRec (a x₀ x₁ : ℂ) : ℕ → ℂ
  | 0 => x₀ | 1 => x₁ | k + 2 => a * fwdRec a x₀ x₁ (k + 1) - fwdRec a x₀ x₁ k

private def bwdRec (a x₀ x₁ : ℂ) : ℕ → ℂ
  | 0 => x₀ | 1 => a * x₀ - x₁ | k + 2 => a * bwdRec a x₀ x₁ (k + 1) - bwdRec a x₀ x₁ k

private def extendRec (a x₀ x₁ : ℂ) : ℤ → ℂ
  | Int.ofNat k => fwdRec a x₀ x₁ k | Int.negSucc k => bwdRec a x₀ x₁ (k + 1)

private lemma extendRec_eq_zero (a x₀ x₁ : ℂ) :
    ∀ n : ℤ, -extendRec a x₀ x₁ (n + 1) - extendRec a x₀ x₁ (n - 1) +
      a * extendRec a x₀ x₁ n = 0
  | Int.ofNat 0 => by
    rw [show Int.ofNat 0 + 1 = Int.ofNat 1 from rfl, show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl]
    simp [extendRec, fwdRec, bwdRec]; ring
  | Int.ofNat (k + 1) => by
    rw [show Int.ofNat (k + 1) + 1 = Int.ofNat (k + 2) from rfl,
      show Int.ofNat (k + 1) - 1 = Int.ofNat k by simp [Int.ofNat_eq_natCast]]
    simp [extendRec, fwdRec]
  | Int.negSucc 0 => by
    rw [show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl,
      show Int.negSucc 0 - 1 = Int.negSucc 1 from rfl]; simp [extendRec, fwdRec, bwdRec]; ring
  | Int.negSucc (k + 1) => by
    rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by simp [Int.negSucc_eq],
      show Int.negSucc (k + 1) - 1 = Int.negSucc (k + 2) by simp [Int.negSucc_eq]; omega]
    simp [extendRec, bwdRec]; ring

private lemma eq_of_rec_eq_on_Icc {a : ℂ} (L : ℕ) {u w : ℤ → ℂ} (h0 : u 0 = w 0) (h1 : u 1 = w 1)
    (hu : ∀ n ∈ Finset.Icc (-L : ℤ) L, -u (n + 1) - u (n - 1) + a * u n = 0)
    (hw : ∀ n ∈ Finset.Icc (-L : ℤ) L, -w (n + 1) - w (n - 1) + a * w n = 0) :
    ∀ n ∈ Finset.Icc (-L : ℤ) L, u n = w n := by
  have hstep : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ n ∈ Finset.Icc (-L : ℤ) L,
      u n = w n → u (n - σ) = w (n - σ) → u (n + σ) = w (n + σ) := fun σ hσ n hn h h' ↦ by
    rcases hσ with rfl | rfl
    · linear_combination -(hu n hn) + hw n hn + a * h - h'
    · rw [show n + -1 = n - 1 by ring]; rw [show n - -1 = n + 1 by ring] at h'
      linear_combination -(hu n hn) + hw n hn + a * h - h'
  have hsign : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ k ≤ L, u (σ * k) = w (σ * k) := fun σ hσ k hk ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      rcases k with _ | _ | k
      · simpa using h0
      · rcases hσ with rfl | rfl
        · simpa using h1
        · simpa using hstep (-1) (.inr rfl) 0 (Finset.mem_Icc.mpr (by omega)) h0 (by simpa using h1)
      · have hs := hstep σ hσ (σ * ↑(k + 1))
          (Finset.mem_Icc.mpr (by rcases hσ with rfl | rfl <;> omega))
          (ih (k + 1) (by omega) (by omega))
        rw [show σ * ↑(k + 1) + σ = σ * ↑(k + 2) by push_cast; ring,
          show σ * ↑(k + 1) - σ = σ * ↑k by push_cast; ring] at hs
        exact hs (ih k (by omega) (by omega))
  intro n hn; rw [Finset.mem_Icc] at hn; by_cases hn0 : 0 ≤ n
  · simpa [Int.natAbs_of_nonneg hn0] using hsign 1 (.inl rfl) n.natAbs (by omega)
  · have h := hsign (-1) (.inr rfl) n.natAbs (by omega)
    rwa [show (-1 : ℤ) * (n.natAbs : ℤ) = n by omega] at h

private lemma eq_of_rec_eq {a : ℂ} {u w : ℤ → ℂ} (h0 : u 0 = w 0) (h1 : u 1 = w 1)
    (hu : ∀ n : ℤ, -u (n + 1) - u (n - 1) + a * u n = 0)
    (hw : ∀ n : ℤ, -w (n + 1) - w (n - 1) + a * w n = 0) : ∀ n : ℤ, u n = w n := fun n ↦
  eq_of_rec_eq_on_Icc (n.natAbs + 1) h0 h1 (fun m _ ↦ hu m) (fun m _ ↦ hw m) n
    (Finset.mem_Icc.mpr (by omega))

private lemma zpow_gcd_eq_one {α : Type*} {w : ℂ} (hw : w ≠ 0) (t : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ t, w ^ f x = 1) : w ^ ((t.gcd (fun x ↦ (f x).natAbs) : ℕ) : ℤ) = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert]; let m := (f a).natAbs; let g := s.gcd (fun x ↦ (f x).natAbs)
    have hfa : w ^ (m : ℤ) = 1 := by
      have ha1 := hf a (Finset.mem_insert_self a s); rcases Int.natAbs_eq (f a) with h | h
      · dsimp [m]; rw [← h]; exact ha1
      · rw [show (m : ℤ) = -f a by dsimp [m]; omega, zpow_neg, ha1, inv_one]
    have hs : w ^ (g : ℤ) = 1 := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    change w ^ ((GCDMonoid.gcd m g : ℕ) : ℤ) = 1
    rw [show GCDMonoid.gcd m g = Nat.gcd m g from rfl, Nat.gcd_eq_gcd_ab m g,
      zpow_add₀ hw, zpow_mul, zpow_mul, hfa, hs, one_zpow, one_zpow, mul_one]

private lemma vanish_of_distinct_char_roots {a r₁ r₂ : ℂ} {S : Finset ℤ} {u : ℤ → ℂ}
    (hmul : r₁ * r₂ = 1) (hadd : r₁ + r₂ = a) (hsq : r₁ ^ 2 ≠ 1)
    (hu : ∀ n : ℤ, -u (n + 1) - u (n - 1) + a * u n = 0)
    (hS : localGcd S = 1) (hvan : ∀ s ∈ S, u s = 0) : ∀ n : ℤ, u n = 0 := by
  have hr₁ := left_ne_zero_of_mul_eq_one hmul; have hr₂ := right_ne_zero_of_mul_eq_one hmul
  have hne : r₁ - r₂ ≠ 0 := fun h ↦ hsq (by rw [sq, ← hmul, sub_eq_zero.mp h])
  let A := (u 1 - r₂ * u 0) / (r₁ - r₂); let B := (r₁ * u 0 - u 1) / (r₁ - r₂)
  let w (n : ℤ) : ℂ := A * r₁ ^ n + B * r₂ ^ n
  have hr₂_eq := eq_inv_of_mul_eq_one_right hmul; have hr₁_eq := eq_inv_of_mul_eq_one_left hmul
  have huw : ∀ n : ℤ, u n = w n := eq_of_rec_eq
    (by simp only [w, zpow_zero, mul_one, A, B]; field_simp [hne]; ring)
    (by simp only [w, zpow_one, A, B]; field_simp [hne]; ring) hu fun n ↦ by
      have hpow : ∀ r s : ℂ, r ≠ 0 → s = r⁻¹ → r + s = a →
          r ^ (n + 1) + r ^ (n - 1) = a * r ^ n := fun r s hr hs hsum ↦ by
        rw [zpow_add_one₀ hr, sub_eq_add_neg, zpow_add₀ hr, zpow_neg_one, ← hs, ← mul_add,
          hsum, mul_comm]
      simp only [w]
      linear_combination -A * hpow r₁ r₂ hr₁ hr₂_eq hadd -
        B * hpow r₂ r₁ hr₂ hr₁_eq (add_comm r₂ r₁ ▸ hadd)
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp
    (by have := two_le_card_of_localGcd_eq_one hS; omega : 0 < S.card)
  have hu0 : A * r₁ ^ s₀ + B * r₂ ^ s₀ = 0 := by change w s₀ = 0; rw [← huw s₀]; exact hvan s₀ hs₀
  have hAB : A = 0 ↔ B = 0 :=
    ⟨fun hA ↦ (mul_eq_zero.mp (by simpa [hA] using hu0)).resolve_right (zpow_ne_zero s₀ hr₂),
     fun hB ↦ (mul_eq_zero.mp (by simpa [hB] using hu0)).resolve_right (zpow_ne_zero s₀ hr₁)⟩
  by_cases hA : A = 0
  · intro n; rw [huw n]; simp [w, hA, hAB.mp hA]
  · have hB := mt hAB.mpr hA
    have hpow : ∀ s ∈ S, (r₁ ^ 2) ^ s = -B / A := fun s hs ↦ by
      have hus : A * r₁ ^ s + B * r₁ ^ (-s) = 0 := by
        simpa [w, hr₂_eq, inv_zpow, zpow_neg] using (huw s).symm.trans (hvan s hs)
      rw [show (r₁ ^ 2) ^ s = r₁ ^ s / r₁ ^ (-s) by
        rw [zpow_neg, div_inv_eq_mul, ← zpow_add₀ hr₁, ← zpow_natCast r₁ 2, ← zpow_mul]
        congr 1; ring, div_eq_div_iff (zpow_ne_zero (-s) hr₁) hA]; linear_combination hus
    have hgcd := zpow_gcd_eq_one (pow_ne_zero 2 hr₁) (S ×ˢ S) (fun p ↦ p.1 - p.2) fun p hp ↦ by
      rw [Finset.mem_product] at hp; rw [zpow_sub₀ (pow_ne_zero 2 hr₁), hpow p.1 hp.1,
        hpow p.2 hp.2]; exact div_self (div_ne_zero (neg_ne_zero.mpr hB) hA)
    change (r₁ ^ 2) ^ ((localGcd S : ℕ) : ℤ) = 1 at hgcd
    rw [hS, Int.natCast_one, zpow_one] at hgcd; exact absurd hgcd hsq

private lemma vanish_of_rec_vanish_on_localGcd_eq_one {a : ℝ} {S : Finset ℤ} {u : ℤ → ℂ}
    (hu : ∀ n : ℤ, -u (n + 1) - u (n - 1) + (a : ℂ) * u n = 0)
    (hS : localGcd S = 1) (hvan : ∀ s ∈ S, u s = 0) : ∀ n : ℤ, u n = 0 := by
  classical
  by_cases hlt : |a| < 2
  · let θ := Real.arccos (a / 2)
    have hθ_pos := Real.arccos_pos.mpr (by linarith [abs_lt.mp hlt] : a / 2 < 1)
    have hθ_lt := Real.arccos_lt_pi.mpr (by linarith [abs_lt.mp hlt] : -1 < a / 2)
    have hcos : 2 * Real.cos θ = a := by
      rw [Real.cos_arccos (by linarith [abs_lt.mp hlt]) (by linarith [abs_lt.mp hlt])]; ring
    let r₁ := Complex.exp ((θ : ℂ) * I); let r₂ := Complex.exp (-(θ : ℂ) * I)
    exact vanish_of_distinct_char_roots (r₁ := r₁) (r₂ := r₂)
      (by simp only [r₁, r₂, ← Complex.exp_add]; ring_nf; simp)
      (by simp only [r₁, r₂, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
          rw [← Complex.ofReal_cos, show (((Real.cos θ : ℝ) : ℂ) + Complex.sin ↑θ * I) +
            (((Real.cos θ : ℝ) : ℂ) + -Complex.sin ↑θ * I) = 2 * ((Real.cos θ : ℝ) : ℂ) by ring]
          exact_mod_cast hcos)
      (fun h ↦ by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (((2 * θ : ℝ) : ℂ) * I) = 1 by
          simpa [r₁, ← Complex.exp_nat_mul, mul_assoc] using h)
        have him : 2 * θ = (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
        have : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
        have : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
        omega) hu hS hvan
  · by_cases heq : a = 2 ∨ a = -2
    · obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le one_lt_two (two_le_card_of_localGcd_eq_one hS))
      let σ : ℂ := if a = 2 then 1 else -1
      have hσ2 : σ * σ = 1 := by by_cases h2 : a = 2 <;> simp [σ, h2]
      have hσ_ne := left_ne_zero_of_mul_eq_one hσ2
      have ha_eq : (a : ℂ) = 2 * σ := by
        rcases heq with rfl | rfl <;> [simp [σ]; (dsimp [σ]; norm_num)]
      let A := u 0; let B := σ * u 1 - u 0; let w (n : ℤ) : ℂ := σ ^ n * (A + B * (n : ℂ))
      have huw : ∀ n : ℤ, u n = w n := eq_of_rec_eq (a := (a : ℂ)) (by simp [w, A])
        (by simp only [w, zpow_one, Int.cast_one, mul_one, A, B]; linear_combination -(u 1) * hσ2)
        hu fun n ↦ by
          dsimp [w]; rw [zpow_add_one₀ hσ_ne n, zpow_sub_one₀ hσ_ne n,
            inv_eq_of_mul_eq_one_right hσ2, ha_eq]; push_cast; ring
      have hz : ∀ s ∈ S, A + B * (s : ℂ) = 0 := fun s hs ↦ (mul_eq_zero.mp
        ((huw s).symm.trans (hvan s hs))).resolve_left (zpow_ne_zero s hσ_ne)
      have hB : B = 0 := (mul_eq_zero.mp (by linear_combination hz s₁ hs₁ - hz s₂ hs₂ :
        B * ((s₁ : ℂ) - (s₂ : ℂ)) = 0)).resolve_right
          fun h ↦ hne (by exact_mod_cast sub_eq_zero.mp h)
      intro n; rw [huw n]; simp [w, show A = 0 by simpa [hB] using hz s₁ hs₁, hB]
    · have hgt : 2 < |a| := lt_of_le_of_ne (not_lt.mp hlt)
        fun h ↦ heq ((abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp h.symm)
      let σ₀ : ℝ := if 0 ≤ a then 1 else -1; let b := σ₀ * a
      have hσ₀2 : σ₀ ^ 2 = 1 := by by_cases ha : 0 ≤ a <;> simp [σ₀, ha]
      have hb2 : 2 < b := by dsimp [b, σ₀]; split_ifs with ha <;>
        [simpa [abs_of_nonneg ha] using hgt; simpa [abs_of_neg (not_le.mp ha)] using hgt]
      have hdisc : 0 < b ^ 2 - 4 := by nlinarith
      let r := (b + Real.sqrt (b ^ 2 - 4)) / 2
      have hr1 : 1 < r := by have := Real.sqrt_pos.mpr hdisc; dsimp [r]; linarith
      have hrr : r + r⁻¹ = b := by
        have hs := Real.sq_sqrt hdisc.le; field_simp [(by linarith : r ≠ 0)]
        dsimp [r]; linear_combination hs / 4
      let r₁ : ℂ := (σ₀ : ℂ) * (r : ℂ); let r₂ : ℂ := (σ₀ : ℂ) * (r⁻¹ : ℂ)
      exact vanish_of_distinct_char_roots (r₁ := r₁) (r₂ := r₂)
        (by rw [show r₁ * r₂ = ((σ₀ ^ 2 * (r * r⁻¹) : ℝ) : ℂ) by dsimp [r₁, r₂]; push_cast; ring,
              hσ₀2, mul_inv_cancel₀ (by linarith)]; norm_num)
        (by rw [show r₁ + r₂ = ((σ₀ * (r + r⁻¹) : ℝ) : ℂ) by dsimp [r₁, r₂]; push_cast; ring, hrr]
            dsimp [b]; rw [show σ₀ * (σ₀ * a) = σ₀ ^ 2 * a by ring, hσ₀2, one_mul])
        (fun h ↦ by
          have hs : |σ₀| = 1 := by by_cases ha : 0 ≤ a <;> simp [σ₀, ha]
          have h1 : ‖r₁‖ = r := by
            dsimp [r₁]; rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (by linarith), hs, one_mul]
          have hn := congrArg norm h; rw [norm_pow, h1, norm_one] at hn; nlinarith) hu hS hvan

/-! ### 2. Uniform local estimate (`lem:local-estimate-H0-c`) -/

/-- Uniform local `ℓ²` estimate on `[-L, L]` for `-Δ_disc + c - λ` whenever `localGcd S = 1`. -/
theorem localEstimate_H0_c (L : ℕ) (hL : 0 < L) (K : ℝ) (hK : 0 < K) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℤ), S ⊆ Finset.Icc (-L : ℤ) L → localGcd S = 1 →
      ∀ (lam : ℝ), |lam| ≤ K → ∀ (v : ℤ → ℂ),
        ∑ n ∈ Finset.Icc (-L : ℤ) L, ‖v n‖ ^ 2 ≤
          C * (∑ n ∈ Finset.Icc (-L : ℤ) L,
            ‖-v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n‖ ^ 2 +
            ∑ s ∈ S, ‖v s‖ ^ 2) := by
  by_contra hnot; push Not at hnot
  let I := Finset.Icc (-L : ℤ) L; let Iext := Finset.Icc (-(L : ℤ) - 1) (L + 1)
  have hex : ∀ j : ℕ, ∃ (S : Finset ℤ) (lam : ℝ) (v : ℤ → ℂ),
      S ⊆ I ∧ localGcd S = 1 ∧ |lam| ≤ K ∧ (∑ n ∈ I, ‖v n‖ ^ 2 = 1) ∧
        (∑ n ∈ I, ‖-v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n‖ ^ 2 +
          ∑ s ∈ S, ‖v s‖ ^ 2) < 1 / ((j : ℝ) + 1) := fun j ↦ by
    obtain ⟨S, hS_sub, hS_gcd, lam, hlam, v₀, hlt⟩ := hnot ((j : ℝ) + 1) (by positivity)
    set N2 : ℝ := ∑ n ∈ I, ‖v₀ n‖ ^ 2
    have hN2_pos : 0 < N2 := lt_of_le_of_lt (mul_nonneg (by positivity) (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hlt
    let t := Real.sqrt N2; have ht2 : t ^ 2 = N2 := Real.sq_sqrt hN2_pos.le
    let v (n : ℤ) : ℂ := ((t⁻¹ : ℝ) : ℂ) * v₀ n
    have ht_inv : ∀ z : ℂ, ‖((t⁻¹ : ℝ) : ℂ) * z‖ ^ 2 = N2⁻¹ * ‖z‖ ^ 2 := fun z ↦ by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_pos.mpr hN2_pos).le), mul_pow, inv_pow, ht2]
    have h1 : ∀ n : ℤ, ‖-v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n‖ ^ 2 =
        N2⁻¹ * ‖-v₀ (n + 1) - v₀ (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v₀ n‖ ^ 2 := fun n ↦ by
      rw [show -v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n = ((t⁻¹ : ℝ) : ℂ) *
        (-v₀ (n + 1) - v₀ (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v₀ n) by dsimp [v]; ring, ht_inv]
    refine ⟨S, lam, v, hS_sub, hS_gcd, hlam,
      by simp_rw [v, ht_inv, ← Finset.mul_sum]; exact inv_mul_cancel₀ hN2_pos.ne', ?_⟩
    simp_rw [h1, v, ht_inv, ← Finset.mul_sum, ← mul_add]
    rw [inv_mul_lt_iff₀ hN2_pos, one_div, mul_comm, ← div_eq_inv_mul,
      lt_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]; linarith
  choose S₀ lam v hS_sub hS_gcd hlam hv_norm hv_rhs using hex
  have hI_sub : ∀ k ∈ I, k ∈ Iext ∧ k + 1 ∈ Iext ∧ k - 1 ∈ Iext := fun k hk ↦ by
    simp only [I, Iext, Finset.mem_Icc] at hk ⊢; omega
  let B := 4 + |c| + K
  have hv_bdd : ∀ j : ℕ, ∀ n ∈ Iext, ‖v j n‖ ≤ B := fun j n hn ↦ by
    have hvI : ∀ m ∈ I, ‖v j m‖ ≤ 1 := fun m hm ↦ by
      have : ‖v j m‖ ^ 2 ≤ 1 := (hv_norm j) ▸
        Finset.single_le_sum (f := fun k ↦ ‖v j k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hm
      nlinarith [norm_nonneg (v j m)]
    have herr : ∀ m ∈ I,
        ‖-v j (m + 1) - v j (m - 1) + ((2 + c - lam j : ℝ) : ℂ) * v j m‖ ≤ 1 := fun m hm ↦ by
      have h1 := (Finset.single_le_sum (f := fun k ↦ ‖-v j (k + 1) - v j (k - 1) +
        ((2 + c - lam j : ℝ) : ℂ) * v j k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hm).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hv_rhs j).le)
      have h2 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      nlinarith [norm_nonneg (-v j (m + 1) - v j (m - 1) + ((2 + c - lam j : ℝ) : ℂ) * v j m)]
    have ha_bd : ‖((2 + c - lam j : ℝ) : ℂ)‖ ≤ 2 + |c| + K := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_sub (2 + c) (lam j),
        abs_add_le (2 : ℝ) c, abs_of_pos (by norm_num : (0 : ℝ) < 2), hlam j]
    rw [Finset.mem_Icc] at hn; by_cases hnI : n ∈ I
    · exact (hvI n hnI).trans (by dsimp [B]; linarith [abs_nonneg c])
    · have step_bd : ∀ (u w z err : ℂ), -u - w + ((2 + c - lam j : ℝ) : ℂ) * z = err →
          ‖err‖ ≤ 1 → ‖w‖ ≤ 1 → ‖z‖ ≤ 1 → ‖u‖ ≤ B := fun u w z err h he hw hz ↦ by
        let ac : ℂ := ((2 + c - lam j : ℝ) : ℂ)
        rw [show u = -err - w + ac * z by linear_combination -h]
        have hm := (mul_le_mul ha_bd hz (norm_nonneg z) (by positivity)).trans_eq (mul_one _)
        rw [← norm_mul] at hm; dsimp [B]
        linarith [norm_add_le (-err - w) (ac * z), norm_sub_le (-err) w, norm_neg err]
      rcases (by simp only [I, Finset.mem_Icc, not_and, not_le] at hnI; omega :
          n = (L : ℤ) + 1 ∨ n = -(L : ℤ) - 1) with rfl | rfl
      · exact step_bd _ _ _ _ rfl (herr L (Finset.mem_Icc.mpr (by omega)))
          (hvI ((L : ℤ) - 1) (Finset.mem_Icc.mpr (by omega)))
          (hvI L (Finset.mem_Icc.mpr (by omega)))
      · exact step_bd _ _ _ _ (by ring) (herr (-L) (Finset.mem_Icc.mpr (by omega)))
          (hvI (-(L : ℤ) + 1) (Finset.mem_Icc.mpr (by omega)))
          (hvI (-L) (Finset.mem_Icc.mpr (by omega)))
  obtain ⟨⟨S, _⟩, hS_inf⟩ := Finite.exists_infinite_fiber
    (fun j : ℕ ↦ (⟨S₀ j, Finset.mem_powerset.mpr (hS_sub j)⟩ : ↥I.powerset))
  have hS_inf' : {j : ℕ | S₀ j = S}.Infinite :=
    (Set.infinite_coe_iff.mp hS_inf).mono fun j hj ↦ congrArg Subtype.val hj
  let φ₀ := Nat.nth (fun j ↦ S₀ j = S)
  let seq : ℕ → ℝ × (↥Iext → ℂ) := fun j ↦ (lam (φ₀ j), fun n ↦ v (φ₀ j) n.1)
  obtain ⟨⟨lam_inf, w_inf⟩, _, φ₁, hφ₁_mono, htend⟩ :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) B)).tendsto_subseq
      (s := (Set.Icc (-K) K) ×ˢ Set.pi Set.univ (fun _ ↦ Metric.closedBall (0 : ℂ) B))
      (x := seq) fun j ↦ ⟨abs_le.mp (hlam (φ₀ j)), fun n _ ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv_bdd (φ₀ j) n.1 n.2⟩
  let φ := φ₀ ∘ φ₁; have hφ_mono : StrictMono φ := (Nat.nth_strictMono hS_inf').comp hφ₁_mono
  have hS_const' : ∀ j : ℕ, S₀ (φ j) = S := fun j ↦ Nat.nth_mem_of_infinite hS_inf' (φ₁ j)
  let v_inf (n : ℤ) : ℂ := if hn : n ∈ Iext then w_inf ⟨n, hn⟩ else 0
  have htend_v : ∀ n ∈ Iext, Tendsto (fun j ↦ v (φ j) n) atTop (𝓝 (v_inf n)) := fun n hn ↦ by
    simpa [v_inf, hn, seq, φ] using
      (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp htend)) ⟨n, hn⟩
  have hv_inf_norm : ∑ n ∈ I, ‖v_inf n‖ ^ 2 = 1 := by
    have ht_sum : ∀ s : Finset ℤ, s ⊆ I →
        Tendsto (fun j ↦ ∑ n ∈ s, ‖v (φ j) n‖ ^ 2) atTop (𝓝 (∑ n ∈ s, ‖v_inf n‖ ^ 2)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs; simpa only [Finset.sum_insert ha] using
          (((htend_v a (hI_sub a (hs (Finset.mem_insert_self a s))).1).norm).pow 2).add
            (ih fun x hx ↦ hs (Finset.mem_insert_of_mem hx))
    exact tendsto_nhds_unique (by
      have ht := ht_sum I subset_rfl
      rwa [show (fun j ↦ ∑ n ∈ I, ‖v (φ j) n‖ ^ 2) = fun _ ↦ (1 : ℝ) from
        funext fun j ↦ hv_norm (φ j)] at ht) tendsto_const_nhds
  have h_inv_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hsq0 : ∀ {f : ℕ → ℂ} {z : ℂ}, Tendsto f atTop (𝓝 z) →
      (∀ j, ‖f j‖ ^ 2 ≤ 1 / ((φ j : ℝ) + 1)) → z = 0 := fun ht hle ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (le_of_tendsto_of_tendsto' (ht.norm.pow 2) h_inv_tend hle) (sq_nonneg _)))
  have hv_inf_rec : ∀ n ∈ I,
      -v_inf (n + 1) - v_inf (n - 1) + ((2 + c - lam_inf : ℝ) : ℂ) * v_inf n = 0 := fun n hn ↦
    hsq0 ((((htend_v (n + 1) (hI_sub n hn).2.1).neg).sub (htend_v (n - 1) (hI_sub n hn).2.2)).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((continuous_fst.tendsto _).comp htend))).mul
        (htend_v n (hI_sub n hn).1))) fun j ↦
      (Finset.single_le_sum (f := fun k ↦ ‖-v (φ j) (k + 1) - v (φ j) (k - 1) +
        ((2 + c - lam (φ j) : ℝ) : ℂ) * v (φ j) k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hn).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hv_rhs (φ j)).le)
  have hS_sub : S ⊆ I := by simpa [hS_const' 0] using hS_sub (φ 0)
  have hv_inf_van : ∀ s ∈ S, v_inf s = 0 := fun s hs ↦
    hsq0 (htend_v s (hI_sub s (hS_sub hs)).1) fun j ↦
      (Finset.single_le_sum (f := fun k ↦ ‖v (φ j) k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (by rw [hS_const' j]; exact hs)).trans
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hv_rhs (φ j)).le)
  let u := extendRec ((2 + c - lam_inf : ℝ) : ℂ) (v_inf 0) (v_inf 1)
  have hu_eq : ∀ n ∈ I, u n = v_inf n :=
    eq_of_rec_eq_on_Icc L rfl rfl (fun n _ ↦ extendRec_eq_zero _ _ _ n) hv_inf_rec
  have hu_zero : ∀ n : ℤ, u n = 0 :=
    vanish_of_rec_vanish_on_localGcd_eq_one (fun n ↦ extendRec_eq_zero _ _ _ n)
      (by simpa [hS_const' 0] using hS_gcd (φ 0))
      fun s hs ↦ by rw [hu_eq s (hS_sub hs), hv_inf_van s hs]
  linarith [hv_inf_norm, show ∑ n ∈ I, ‖v_inf n‖ ^ 2 = 0 from
    Finset.sum_eq_zero fun n hn ↦ by rw [← hu_eq n hn, hu_zero n, norm_zero, sq, mul_zero]]

/-! ### 3. Absence of hidden eigenfunctions (`lem:no-hidden-eigenfunctions-asymptotic-c`) -/

private lemma localGcd_shift_window {E : Set ℤ} {m : ℤ} {L : ℕ}
    (h : localGcd (localWindow E m L) = 1) :
    localGcd ((localWindow E m L).image (· - m)) = 1 :=
  (Nat.dvd_antisymm (dvd_localGcd fun x hx y hy ↦ by
      have := localGcd_dvd_sub (Finset.mem_image_of_mem (· - m) hx)
        (Finset.mem_image_of_mem (· - m) hy); rwa [sub_sub_sub_cancel_right] at this)
    (dvd_localGcd fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      rw [sub_sub_sub_cancel_right]; exact localGcd_dvd_sub hx hy)).trans h

/-- Under `SatisfiesLAC E` and `V(n) → c` as `|n| → ∞`, the Schrödinger operator
`H = -Δ_disc + V` on `ℤ` has no nonzero `ℓ²` eigenfunctions vanishing on `E`. -/
theorem no_hidden_eigenfunctions_asymptotic_c {E : Set ℤ} (hE : SatisfiesLAC E)
    {V_pot : ℤ → ℝ} {c : ℝ} (hV_tend : Tendsto V_pot cofinite (𝓝 c))
    {hV : ∃ M : ℝ, ∀ n : ℤ, |V_pot n| ≤ M} (lam : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (heig : schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV ψ = (lam : ℂ) • ψ)
    (hobs : obsProj E ψ = 0) : ψ = 0 := by
  classical
  by_contra hψ; let H := schrodingerOp lattice1Graph boundedDegree_lattice1Graph V_pot hV
  have hlam_le : |lam| ≤ ‖H‖ := by
    have hbd := H.le_opNorm ψ; rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hbd
    exact le_of_mul_le_mul_right hbd (norm_pos_iff.mpr hψ)
  obtain ⟨L, hL, hLAC⟩ := hE
  obtain ⟨C, hCpos, hC⟩ := localEstimate_H0_c L hL (‖H‖ + 1) (by positivity) c
  obtain ⟨R₀, hR₀⟩ := (tendsto_cofinite_iff_abs_ge.mp hV_tend) _
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 / (2 * C)))
  let R := max R₀ 0
  have hpde : ∀ k : ℤ, -ψ (k + 1) - ψ (k - 1) + ((2 + c - lam : ℝ) : ℂ) * ψ k =
      -((V_pot k - c : ℝ) : ℂ) * ψ k := fun k ↦ by
    have hk := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f k) heig
    change H ψ k = ((lam : ℂ) • ψ) k at hk
    rw [schrodingerOp_apply, graphLaplacianFun_lattice1Graph, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hk; push_cast; linear_combination hk
  have hψ_tail : ∀ m : ℤ, R + (L : ℤ) ≤ |m| → ψ m = 0 := fun m hm ↦ by
    let I := Finset.Icc (-L : ℤ) L; let S := (localWindow E m L).image (· - m); let v n := ψ (m + n)
    have hsum_S : ∑ s ∈ S, ‖v s‖ ^ 2 = 0 := Finset.sum_eq_zero fun s hs ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs; rw [mem_localWindow] at hx
      have h0 := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f x) hobs
      rw [obsProj_apply_mem hx.2.2, lp.coeFn_zero, Pi.zero_apply] at h0
      simp [v, show m + (x - m) = x by omega, h0]
    have hest := hC S (fun s hs ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs; rw [mem_localWindow] at hx
      exact Finset.mem_Icc.mpr (by omega)) (localGcd_shift_window (hLAC m)) lam
      (hlam_le.trans (by linarith)) v
    rw [hsum_S, add_zero] at hest
    have hbound : ∑ n ∈ I, ‖-v (n + 1) - v (n - 1) + ((2 + c - lam : ℝ) : ℂ) * v n‖ ^ 2 ≤
        (1 / (2 * C)) * ∑ n ∈ I, ‖v n‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_; rw [Finset.mem_Icc] at hn
      have hmn_abs : R ≤ |m + n| := by
        have := abs_add_le (m + n) (-n); have : |n| ≤ (L : ℤ) := abs_le.mpr ⟨hn.1, hn.2⟩
        simp only [add_neg_cancel_right, abs_neg] at *; omega
      have hV_sq : |V_pot (m + n) - c| ^ 2 ≤ 1 / (2 * C) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (hR₀ (m + n) ((le_max_left R₀ 0).trans hmn_abs)).le 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      dsimp [v]; rw [show m + (n + 1) = m + n + 1 by omega, show m + (n - 1) = m + n - 1 by omega,
        hpde (m + n), norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right hV_sq (sq_nonneg _)
    have hle_half : ∑ n ∈ I, ‖v n‖ ^ 2 ≤ (1 / 2 : ℝ) * ∑ n ∈ I, ‖v n‖ ^ 2 :=
      (hest.trans (mul_le_mul_of_nonneg_left hbound hCpos.le)).trans_eq (by field_simp [hCpos.ne'])
    have h0_sq : ‖v 0‖ ^ 2 ≤ 0 := (Finset.single_le_sum (s := I) (f := fun n ↦ ‖v n‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (by linarith)
    simpa [v] using norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0_sq (sq_nonneg _)))
  let R' := R + (L : ℤ); let F := (Finset.Icc (-R') R').filter (fun n ↦ ψ n ≠ 0)
  have hF_ne : F.Nonempty := by
    by_contra hF; rw [Finset.not_nonempty_iff_eq_empty] at hF; apply hψ; ext n
    rw [lp.coeFn_zero, Pi.zero_apply]; by_cases hn : R' ≤ |n|
    · exact hψ_tail n hn
    · exact by_contra fun hnz ↦ Finset.notMem_empty n (hF ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ((abs_lt.mp (not_le.mp hn)).imp le_of_lt le_of_lt), hnz⟩)
  let N := F.max' hF_ne
  have hN_above : ∀ k : ℤ, N < k → ψ k = 0 := fun k hk ↦ by_contra fun hknz ↦ by
    have hk_abs : |k| < R' := by_contra fun hge ↦ hknz (hψ_tail k (not_lt.mp hge))
    have hle := F.le_max' k (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ((abs_lt.mp hk_abs).imp le_of_lt le_of_lt), hknz⟩); omega
  have hpde_N := hpde (N + 1)
  rw [show N + 1 + 1 = N + 2 by omega, show N + 1 - 1 = N by omega,
    hN_above (N + 1) (by omega), hN_above (N + 2) (by omega)] at hpde_N
  simp only [neg_zero, zero_sub, mul_zero, add_zero, neg_eq_zero] at hpde_N
  exact (Finset.mem_filter.mp (F.max'_mem hF_ne)).2 hpde_N

/-! ### 4. Arithmetic quasimodes for `H₀` when LAC fails (`lem:arithmetic-quasimodes-H0`) -/

private lemma sum_sq_ge_cube_div_three (M : ℕ) :
    (M : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.range (M + 1), (k : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; push_cast at ih ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sum_cos_two_pi_div_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∑ k ∈ Finset.range d, Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) = 0 := by
  let ω := Complex.exp ((2 * Real.pi / (d : ℝ) : ℝ) * I)
  have hω_ne : ω ≠ 1 := fun h ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have him : 2 * Real.pi / (d : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    have hmz : m * (d : ℤ) = 1 := by
      exact_mod_cast (show (m : ℝ) * (d : ℝ) = 1 by
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)] at him
        nlinarith [Real.pi_pos])
    have := Int.le_of_dvd one_pos ⟨m, by rw [← hmz, mul_comm]⟩; omega
  have hω_pow : ω ^ d = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul, show (d : ℂ) * (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * I)
      = (1 : ℤ) * (2 * Real.pi * I) by
        push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℂ) ≠ 0)],
      Complex.exp_eq_one_iff]; exact ⟨1, rfl⟩
  have hre := congrArg Complex.re (show ∑ k ∈ Finset.range d, ω ^ k = 0 by
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div])
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hre; dsimp [ω]
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * I) =
    ((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma sum_sin_sq_period {d : ℕ} (hd : 2 ≤ d) (a : ℤ) :
    ∑ k ∈ Finset.range d,
      Real.sin (Real.pi * ((a + (k : ℤ) : ℤ) : ℝ) / (d : ℝ)) ^ 2 = (d : ℝ) / 2 := by
  let F (n : ℤ) : ℝ := Real.sin (Real.pi * (n : ℝ) / (d : ℝ)) ^ 2
  have hstep : ∀ x : ℤ, ∑ k ∈ Finset.range d, F (x + 1 + (k : ℤ)) =
      ∑ k ∈ Finset.range d, F (x + (k : ℤ)) := fun x ↦ by
    have hper : F (x + (d : ℤ)) = F x := by
      dsimp [F]; rw [show Real.pi * ((x + (d : ℤ) : ℤ) : ℝ) / (d : ℝ) =
        Real.pi * (x : ℝ) / (d : ℝ) + Real.pi by
          push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)],
        Real.sin_add_pi]; ring
    have h1 := Finset.sum_range_succ (fun k : ℕ ↦ F (x + (k : ℤ))) d
    have h2 := Finset.sum_range_succ' (fun k : ℕ ↦ F (x + (k : ℤ))) d
    have h3 : (∑ k ∈ Finset.range d, F (x + ((k + 1 : ℕ) : ℤ))) =
        ∑ k ∈ Finset.range d, F (x + 1 + (k : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    simp only [Nat.cast_zero, add_zero] at h2; rw [hper] at h1; linarith
  have hshift : ∑ k ∈ Finset.range d, F (a + (k : ℤ)) = ∑ k ∈ Finset.range d, F (k : ℤ) := by
    induction a using Int.induction_on with
    | zero => simp
    | succ x ih => rw [← ih]; simpa [add_assoc] using hstep x
    | pred x ih =>
      have := hstep (-(x : ℤ) - 1); rw [show -(x : ℤ) - 1 + 1 = -(x : ℤ) by omega] at this
      linarith [ih]
  change ∑ k ∈ Finset.range d, F (a + (k : ℤ)) = (d : ℝ) / 2; rw [hshift]
  have hsin : ∑ k ∈ Finset.range d, F (k : ℤ) =
      ∑ k ∈ Finset.range d, (1 - Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ))) / 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [F]; simp only [Int.cast_natCast]
      rw [show 2 * Real.pi * (j : ℝ) / (d : ℝ) = 2 * (Real.pi * (j : ℝ) / (d : ℝ)) by ring]
      linarith [Real.cos_two_mul (Real.pi * (j : ℝ) / (d : ℝ)),
        Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) / (d : ℝ))]
  rw [hsin]; simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, sum_cos_two_pi_div_eq_zero hd, zero_div, sub_zero]; ring

private lemma sum_sin_sq_blocks {d : ℕ} (hd : 2 ≤ d) (a r : ℤ) :
    ∀ q : ℕ, ∑ k ∈ Finset.range (q * d),
      Real.sin (Real.pi / (d : ℝ) * ((a + (k : ℤ) - r : ℤ) : ℝ)) ^ 2 = (q : ℝ) * ((d : ℝ) / 2)
  | 0 => by simp
  | q + 1 => by
    rw [Nat.add_mul, one_mul, Finset.sum_range_add, sum_sin_sq_blocks hd a r q,
      (Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring).trans
        (sum_sin_sq_period hd (a + (q * d : ℕ) - r))]
    push_cast; ring

private lemma quasimode_normalize_bounds {E : Set ℤ} {c μ : ℝ} (N : ℕ) (a b : ℤ) (g0 : ℤ → ℂ)
    (hμ : μ ∈ Set.Icc c (c + 4)) (hg_E : ∀ n ∈ Finset.Icc a b, n ∈ E → g0 n = 0)
    (hg_int : ∀ n ∈ Finset.Icc (a + 1) (b - 1),
      -g0 (n + 1) - g0 (n - 1) + ((2 + c - μ : ℝ) : ℂ) * g0 n = 0)
    (M_bd C_low : ℝ) (hM_nn : 0 ≤ M_bd) (hC_pos : 0 < C_low)
    (hg_bd : ∀ n ∈ Finset.Icc a b, ‖g0 n‖ ≤ M_bd)
    (hg_low : C_low ≤ ∑ n ∈ Finset.Icc a b, ‖g0 n‖ ^ 2)
    (hR_lim : 4 * (4 * M_bd) ^ 2 * ((N : ℝ) + 1) ≤ 768 * C_low)
    (hL_lim : M_bd ^ 2 * ((N : ℝ) + 1) ≤ 12 * C_low) :
    ∃ (fN : lp (fun _ : ℤ ↦ ℂ) 2) (μN : ℝ),
      μN ∈ Set.Icc c (c + 4) ∧ ‖fN‖ = 1 ∧ obsProj E fN = 0 ∧
      ‖(-graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph +
          ((c : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))) fN -
        (μN : ℂ) • fN‖ ^ 2 ≤ 768 / ((N : ℝ) + 1) ∧
      ∀ n : ℤ, ‖fN n‖ ^ 2 ≤ 12 / ((N : ℝ) + 1) := by
  let I := Finset.Icc a b; let g (n : ℤ) : ℂ := if n ∈ I then g0 n else 0
  have hg_supp : ∀ n ∉ I, g n = 0 := fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  have hg_bd_all : ∀ n : ℤ, ‖g n‖ ≤ M_bd := fun n ↦ by
    by_cases hn : n ∈ I <;> [simpa [g, hn] using hg_bd n hn; simp [g, hn, hM_nn]]
  have hmem : Memℓp g 2 := by
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_ne_finset_zero (s := I) fun n hn ↦ by simp [hg_supp n hn]
  let G : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨g, hmem⟩
  have hG_sq : C_low ≤ ‖G‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum G, tsum_eq_sum (s := I) fun n hn ↦ by change ‖g n‖ ^ 2 = 0; simp [g, hn]]
    exact hg_low.trans_eq (Finset.sum_congr rfl fun n hn ↦ by
      change ‖g0 n‖ ^ 2 = ‖g n‖ ^ 2; simp [g, hn])
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr fun h ↦ by
    have : 0 < ‖G‖ ^ 2 := lt_of_lt_of_le hC_pos hG_sq; simp [h] at this
  let fN : lp (fun _ : ℤ ↦ ℂ) 2 := ((‖G‖⁻¹ : ℝ) : ℂ) • G
  have hni : ‖((‖G‖⁻¹ : ℝ) : ℂ)‖ = ‖G‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le)]
  let H0 := -graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph +
    ((c : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))
  let res (n : ℤ) : ℂ := -g (n + 1) - g (n - 1) + ((2 + c - μ : ℝ) : ℂ) * g n
  let bdry : Finset ℤ := {a - 1, a, b, b + 1}
  have hres_G : ‖H0 G - (μ : ℂ) • G‖ ^ 2 ≤ 4 * (4 * M_bd) ^ 2 := by
    have hpt : ∀ n : ℤ, (H0 G - (μ : ℂ) • G) n = res n := fun n ↦ by
      change -(graphLaplacianFun lattice1Graph g n) + (c : ℂ) * g n - (μ : ℂ) * g n = res n
      rw [graphLaplacianFun_lattice1Graph]; dsimp [res]; push_cast; ring
    have hsupp : ∀ n ∉ bdry, res n = 0 := fun n hn ↦ by
      simp only [bdry, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      by_cases h_in : n ∈ Finset.Icc (a + 1) (b - 1)
      · have hm := Finset.mem_Icc.mp h_in
        have h1 : n + 1 ∈ I := Finset.mem_Icc.mpr (by omega)
        have h2 : n - 1 ∈ I := Finset.mem_Icc.mpr (by omega)
        have h3 : n ∈ I := Finset.mem_Icc.mpr (by omega)
        simpa only [res, g, h1, h2, h3, ↓reduceIte] using hg_int n h_in
      · rw [Finset.mem_Icc, not_and, not_le] at h_in
        simp [res, hg_supp (n + 1) (by rw [Finset.mem_Icc]; omega),
          hg_supp (n - 1) (by rw [Finset.mem_Icc]; omega),
          hg_supp n (by rw [Finset.mem_Icc]; omega)]
    rw [lp_norm_sq_eq_tsum (H0 G - (μ : ℂ) • G)]; simp_rw [hpt]
    rw [tsum_eq_sum (s := bdry) fun n hn ↦ by simp [hsupp n hn]]
    have hpt_bd : ∀ n : ℤ, ‖res n‖ ≤ 4 * M_bd := fun n ↦ by
      have hm : ‖((2 + c - μ : ℝ) : ℂ) * g n‖ ≤ 2 * M_bd := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (abs_le.mpr ⟨by linarith [hμ.2], by linarith [hμ.1]⟩)
          (hg_bd_all n) (norm_nonneg _) (by norm_num)
      linarith [norm_add_le (-g (n + 1) - g (n - 1)) (((2 + c - μ : ℝ) : ℂ) * g n),
        norm_sub_le (-g (n + 1)) (g (n - 1)), norm_neg (g (n + 1)),
        hg_bd_all (n + 1), hg_bd_all (n - 1)]
    have hcard : bdry.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    exact (Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt_bd n) 2).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))
  have hscale : ∀ {x y K : ℝ}, 0 ≤ x → x ≤ y → y * ((N : ℝ) + 1) ≤ K * C_low →
      (‖G‖ ^ 2)⁻¹ * x ≤ K / ((N : ℝ) + 1) := fun hx hxy hK ↦
    (mul_le_mul (by
      rw [inv_eq_one_div, inv_eq_one_div, one_div_le_one_div (pow_pos hG_pos 2) hC_pos]
      exact hG_sq) hxy hx (inv_nonneg.mpr hC_pos.le)).trans
      (by rw [← div_eq_inv_mul]; exact (div_le_div_iff₀ hC_pos (by positivity)).mpr hK)
  refine ⟨fN, μ, hμ, by rw [norm_smul, hni, inv_mul_cancel₀ hG_pos.ne'], ?_, ?_, fun n ↦ ?_⟩
  · ext n; rw [lp.coeFn_zero, Pi.zero_apply]; by_cases hn : n ∈ E
    · rw [obsProj_apply_mem hn]; change ((‖G‖⁻¹ : ℝ) : ℂ) * g n = 0
      by_cases hI : n ∈ I <;> [simp [g, hI, hg_E n hI hn]; simp [g, hI]]
    · exact obsProj_apply_not_mem hn fN
  · have hlin : H0 fN - (μ : ℂ) • fN = ((‖G‖⁻¹ : ℝ) : ℂ) • (H0 G - (μ : ℂ) • G) := by
      ext n; change (H0 (((‖G‖⁻¹ : ℝ) : ℂ) • G) - (μ : ℂ) • (((‖G‖⁻¹ : ℝ) : ℂ) • G)) n =
        (((‖G‖⁻¹ : ℝ) : ℂ) • (H0 G - (μ : ℂ) • G)) n; rw [H0.map_smul, smul_comm, ← smul_sub]
    rw [hlin, norm_smul, hni, mul_pow, inv_pow]; exact hscale (sq_nonneg _) hres_G hR_lim
  · change ‖((‖G‖⁻¹ : ℝ) : ℂ) * g n‖ ^ 2 ≤ 12 / ((N : ℝ) + 1)
    rw [norm_mul, hni, mul_pow, inv_pow]
    exact hscale (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hg_bd_all n) 2) hL_lim

/-- When `E ⊂ ℤ` fails LAC, there exists a sequence of normalized `ℓ²` quasimodes for
`H₀ = -Δ_disc + c` supported off `E` whose residuals and `ℓ∞`-norms vanish as `N → ∞`. -/
theorem arithmetic_quasimodes_H0 {E : Set ℤ} (hE : ¬ SatisfiesLAC E) (c : ℝ) :
    ∃ (f : ℕ → lp (fun _ : ℤ ↦ ℂ) 2) (μ : ℕ → ℝ),
      (∀ N : ℕ, μ N ∈ Set.Icc c (c + 4)) ∧ (∀ N : ℕ, ‖f N‖ = 1) ∧ (∀ N : ℕ, obsProj E (f N) = 0) ∧
      Tendsto (fun N ↦ ‖(-graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph +
        ((c : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))) (f N) -
          (μ N : ℂ) • f N‖) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, ‖f N n‖ < ε) := by
  have hfail : ∀ N : ℕ, ∃ m : ℤ, localGcd (localWindow E m (N + 1)) ≠ 1 := fun N ↦ by
    by_contra hall; push Not at hall; exact hE ⟨N + 1, Nat.succ_pos N, hall⟩
  choose m hgcd using hfail
  let H0 := -graphLaplacianCLM lattice1Graph boundedDegree_lattice1Graph +
    ((c : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))
  have hbuild : ∀ N : ℕ, ∃ (fN : lp (fun _ : ℤ ↦ ℂ) 2) (μN : ℝ),
      μN ∈ Set.Icc c (c + 4) ∧ ‖fN‖ = 1 ∧ obsProj E fN = 0 ∧
      ‖H0 fN - (μN : ℂ) • fN‖ ^ 2 ≤ 768 / ((N : ℝ) + 1) ∧
      ∀ n : ℤ, ‖fN n‖ ^ 2 ≤ 12 / ((N : ℝ) + 1) := fun N ↦ by
    let M := N + 1; let a := m N - (M : ℤ); let b := m N + (M : ℤ); let I := Finset.Icc a b
    let S := localWindow E (m N) M
    have hM_real : (M : ℝ) = (N : ℝ) + 1 := by dsimp [M]; push_cast; ring
    have hS_sub : S ⊆ I := fun s hs ↦ Finset.mem_Icc.mpr
      ⟨(mem_localWindow.mp hs).1, (mem_localWindow.mp hs).2.1⟩
    have hmemS : ∀ {n : ℤ}, n ∈ I → n ∈ E → n ∈ S := fun {n} hnI hn ↦
      mem_localWindow.mpr ⟨(Finset.mem_Icc.mp hnI).1, (Finset.mem_Icc.mp hnI).2, hn⟩
    by_cases hS0 : S = ∅
    · exact quasimode_normalize_bounds N a b (fun _ ↦ 1) ⟨le_rfl, by linarith⟩
        (fun n hnI hn ↦ (Finset.notMem_empty n (hS0 ▸ hmemS hnI hn)).elim)
        (fun _ _ ↦ by norm_num) 1 (2 * (M : ℝ) + 1) zero_le_one (by positivity)
        (fun _ _ ↦ by norm_num) (by
          rw [Finset.sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one,
            show I.card = 2 * M + 1 by dsimp [I, a, b]; rw [Int.card_Icc]; omega]
          push_cast; ring_nf; exact le_rfl)
        (by rw [← hM_real]; nlinarith) (by rw [← hM_real]; nlinarith)
    · have hS_ne := Finset.nonempty_iff_ne_empty.mpr hS0
      by_cases hS1 : S.card = 1
      · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hS1
        have hr_mem := Finset.mem_Icc.mp (hS_sub (hr_eq ▸ Finset.mem_singleton_self r))
        exact quasimode_normalize_bounds N a b (fun n ↦ ((n - r : ℤ) : ℂ)) ⟨le_rfl, by linarith⟩
          (fun n hnI hn ↦ by
            have := hmemS hnI hn; rw [hr_eq, Finset.mem_singleton] at this; simp [this])
          (fun _ _ ↦ by push_cast; ring) (2 * (M : ℝ)) ((M : ℝ) ^ 3 / 3) (by positivity)
          (by positivity) (fun n hn ↦ by
            have := Finset.mem_Icc.mp hn; rw [Complex.norm_intCast]
            exact_mod_cast (abs_le.mpr ⟨by dsimp [a, b] at *; omega, by dsimp [a, b] at *; omega⟩))
          (by
            let sgn : ℤ := if r ≤ m N then 1 else -1; let emb (k : ℕ) : ℤ := m N + sgn * (k : ℤ)
            refine (sum_sq_ge_cube_div_three M).trans ((Finset.sum_le_sum_of_subset_of_nonneg
              (s := (Finset.range (M + 1)).image emb) (fun x hx ↦ by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hk
                rw [Finset.mem_Icc]; dsimp [a, b, emb, sgn]; split_ifs <;> omega)
              (fun _ _ _ ↦ sq_nonneg _)).trans' ?_)
            rw [Finset.sum_image fun _ _ _ _ h ↦ by dsimp [emb, sgn] at h; split_ifs at h <;> omega]
            refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Complex.norm_intCast]
            refine pow_le_pow_left₀ (Nat.cast_nonneg k) ?_ 2
            exact_mod_cast (show (k : ℤ) ≤ |emb k - r| by
              dsimp [emb, sgn]; split_ifs
              · exact (by omega : (k : ℤ) ≤ m N + 1 * ↑k - r).trans (le_abs_self _)
              · exact (by omega : (k : ℤ) ≤ -(m N + (-1) * ↑k - r)).trans (neg_le_abs _)))
          (by rw [← hM_real]; nlinarith) (by rw [← hM_real]; nlinarith)
      · have hS_two : 2 ≤ S.card := by have := Finset.card_pos.mpr hS_ne; omega
        let d := localGcd S; have hd_pos := localGcd_pos_of_two_le_card hS_two
        have hd_two : 2 ≤ d := by have : d ≠ 1 := hgcd N; omega
        obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hd_le : d ≤ 2 * M := (Nat.le_of_dvd (Nat.pos_of_ne_zero
          (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))) (localGcd_dvd_natAbs hs₁ hs₂)).trans
          (by have := Finset.mem_Icc.mp (hS_sub hs₁); have := Finset.mem_Icc.mp (hS_sub hs₂)
              dsimp [a, b] at *; omega)
        obtain ⟨r, hr⟩ := hS_ne; let θ := Real.pi / (d : ℝ); let μN := c + 2 - 2 * Real.cos θ
        exact quasimode_normalize_bounds (μ := μN) N a b
          (fun n ↦ ((Real.sin (θ * ((n - r : ℤ) : ℝ)) : ℝ) : ℂ))
          ⟨by dsimp [μN]; linarith [Real.cos_le_one θ],
            by dsimp [μN]; linarith [Real.neg_one_le_cos θ]⟩
          (fun n hnI hn ↦ by
            obtain ⟨k, hk⟩ := localGcd_dvd_sub (hmemS hnI hn) hr
            rw [Complex.ofReal_eq_zero, show θ * ((n - r : ℤ) : ℝ) = (k : ℝ) * Real.pi by
              rw [show ((n - r : ℤ) : ℝ) = (d : ℝ) * (k : ℝ) from by exact_mod_cast hk]
              dsimp [θ]; field_simp [(Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0)]]
            exact Real.sin_int_mul_pi k)
          (fun n _ ↦ by
            exact_mod_cast show -Real.sin (θ * ((n + 1 - r : ℤ) : ℝ)) -
                Real.sin (θ * ((n - 1 - r : ℤ) : ℝ)) +
                (2 + c - μN) * Real.sin (θ * ((n - r : ℤ) : ℝ)) = 0 by
              rw [show θ * ((n + 1 - r : ℤ) : ℝ) = θ * ((n - r : ℤ) : ℝ) + θ by push_cast; ring,
                show θ * ((n - 1 - r : ℤ) : ℝ) = θ * ((n - r : ℤ) : ℝ) - θ by push_cast; ring,
                Real.sin_add, Real.sin_sub]; dsimp [μN]; ring)
          1 ((2 * (M : ℝ) + 1) / 4) zero_le_one (by positivity)
          (fun _ _ ↦ by
            simp only [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
          (by
            let q := (2 * M + 1) / d; have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hd_pos
            have h2M_le : (2 * (M : ℝ) + 1) / 4 ≤ (q : ℝ) * ((d : ℝ) / 2) := by
              have hdiv : d * q + (2 * M + 1) % d = 2 * M + 1 := Nat.div_add_mod (2 * M + 1) d
              have hmod : (2 * M + 1) % d < d := Nat.mod_lt (2 * M + 1) hd_pos
              have h1 : 2 * M + 1 ≤ 2 * q * d := by
                have := Nat.mul_le_mul_right d (by omega : q + 1 ≤ 2 * q)
                rw [Nat.add_mul, one_mul, Nat.mul_comm q d] at this; omega
              linarith [show (2 * (M : ℝ) + 1) ≤ 2 * (q : ℝ) * (d : ℝ) from by exact_mod_cast h1]
            have hqd_le : q * d ≤ 2 * M + 1 := Nat.div_mul_le_self _ _
            refine h2M_le.trans ((Finset.sum_le_sum_of_subset_of_nonneg
              (s := (Finset.range (q * d)).image (fun k : ℕ ↦ a + (k : ℤ))) (fun x hx ↦ by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hk
                rw [Finset.mem_Icc]; dsimp [a, b] at *; omega) fun _ _ _ ↦ sq_nonneg _).trans' ?_)
            rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
            exact (sum_sin_sq_blocks hd_two a r q).symm.trans_le (Finset.sum_le_sum fun k _ ↦ by
              simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, θ]; exact le_rfl))
          (by rw [← hM_real]; nlinarith) (by rw [← hM_real]; nlinarith)
  choose f μ hμ hf_norm hf_obs hf_res hf_linf using hbuild
  have ht_div : ∀ C : ℝ, Tendsto (fun N : ℕ ↦ C / ((N : ℝ) + 1)) atTop (𝓝 0) := fun C ↦
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨f, μ, hμ, hf_norm, hf_obs, ?_, fun ε hε ↦ ?_⟩
  · change Tendsto (fun N ↦ ‖H0 (f N) - (μ N : ℂ) • f N‖) atTop (𝓝 0)
    simpa [Real.sqrt_sq (norm_nonneg _)] using (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (ht_div 768) (fun N ↦ sq_nonneg (‖H0 (f N) - (μ N : ℂ) • f N‖))
      hf_res).sqrt
  · filter_upwards [(Metric.tendsto_nhds.mp (ht_div 12)) (ε ^ 2) (sq_pos_of_pos hε)] with N hN n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    have : ‖f N n‖ ^ 2 < ε ^ 2 := (hf_linf N n).trans_lt hN; nlinarith [norm_nonneg (f N n)]

end Papers.arxiv_2511_10358

end
