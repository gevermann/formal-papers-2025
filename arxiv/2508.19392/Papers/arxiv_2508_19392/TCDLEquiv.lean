module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.ACDLEquiv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of `TCDL`, `TCDL*`, `TCDL1*`, and Clote–Takeuti's `𝒯𝒞₀`

Proves unconditionally under standard Lean axioms:
- `HasACDLCore.weightedBitSum_of_bcount` and `HasACDLCore.mul_of_bcount`: any `HasACDLCore`
  algebra containing `bcount` computes weighted bit-sums and binary multiplication `×`;
- `bcount_mem_TCDLStar`, `bcount_mem_TCDL1Star`, and `bcount_mem_TCDL` (via spaced-bit
  multiplication `X * U`);
- Closure of `TCDL` under `ℓ-ODE₂*` and `ℓ-ODE₁*`;
- `TCDLStar = TCDL`, `TCDL1Star = TCDL`, `TCDLStar = CloteTC0`, and `TCDL1Star = CloteTC0`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

private theorem geom_sum_nat (b n : ℕ) (hb : 1 ≤ b) :
    (b - 1) * ∑ i ∈ range n, b ^ i = b ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    have h1 : 1 ≤ b ^ n := Nat.one_le_pow n b hb
    have h2 : (b - 1) * b ^ n + b ^ n = b * b ^ n := by
      have : (b - 1 + 1) * b ^ n = b * b ^ n := by rw [Nat.sub_add_cancel hb]
      linarith
    omega

private theorem div_pow_two_mod_pow_two (a b c m : ℕ) (hb : b < 2 ^ m) (hc : c < 2 ^ m) :
    ((a * 2 ^ m + b) * 2 ^ m + c) % 2 ^ m = c ∧
    (((a * 2 ^ m + b) * 2 ^ m + c) / 2 ^ m) % 2 ^ m = b ∧
    ((a * 2 ^ m + b) * 2 ^ m + c) / 2 ^ (2 * m) = a := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : ((a * 2 ^ m + b) * 2 ^ m + c) % 2 ^ m = c := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  have h2 : ((a * 2 ^ m + b) * 2 ^ m + c) / 2 ^ m = a * 2 ^ m + b := by
    rw [mul_comm (a * 2 ^ m + b), Nat.mul_add_div hp, Nat.div_eq_of_lt hc, add_zero]
  have h3 : (((a * 2 ^ m + b) * 2 ^ m + c) / 2 ^ m) % 2 ^ m = b := by
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have h4 : ((a * 2 ^ m + b) * 2 ^ m + c) / 2 ^ (2 * m) = a := by
    rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul, h2, mul_comm a, Nat.mul_add_div hp,
      Nat.div_eq_of_lt hb, add_zero]
  exact ⟨h1, h3, h4⟩

private theorem sum_blocks_even_odd (W m : ℕ) (S : ℕ → ℕ) :
    (∑ q ∈ range (2 * (W + 1)), S q * 2 ^ (q * m)) =
      (∑ t ∈ range (W + 1), S (2 * t) * 2 ^ (2 * t * m)) +
      (∑ t ∈ range (W + 1), S (2 * t + 1) * 2 ^ ((2 * t + 1) * m)) := by
  induction W with
  | zero => simp [Finset.sum_range_succ]
  | succ W ih =>
    rw [show 2 * (W + 1 + 1) = 2 * (W + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := W + 1), Finset.sum_range_succ (n := W + 1)]
    ring

private theorem sum_disjoint_blocks_eq_bits (Q w off : ℕ) (B : ℕ → ℕ)
    (hw : 0 < w) (hB : ∀ t < Q, B t < 2 ^ w) :
    ∑ t ∈ range Q, B t * 2 ^ (t * w + off) =
      ∑ j ∈ range (Q * w + off),
        (if (∃ t < Q, t * w + off ≤ j ∧ j < (t + 1) * w + off ∧
            bitFun (B t) (j - (t * w + off)) = 1) then 1 else 0) * 2 ^ j := by
  classical
  have h1 : ∀ t ∈ range Q,
      B t * 2 ^ (t * w + off) =
        ∑ r ∈ range w, bitFun (B t) r * 2 ^ (t * w + off + r) := by
    intro t ht
    have hlt : B t < 2 ^ w := hB t (Finset.mem_range.mp ht)
    have hell : ell (B t) ≤ w := ell_le_iff.mpr hlt
    have hsum : ∑ r ∈ range w, bitFun (B t) r * 2 ^ r = B t := by
      conv_rhs => rw [← sum_bitFun_mul_two_pow (B t)]
      exact (Finset.sum_subset (Finset.range_mono hell) fun r _ hr => by
        have hge : ell (B t) ≤ r := by simp only [Finset.mem_range] at hr; omega
        simp [bitFun_eq_zero_of_ell_le hge]).symm
    conv_lhs => rw [← hsum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl h1]
  have hterm : ∀ j ∈ range (Q * w + off),
      (if (∃ t < Q, t * w + off ≤ j ∧ j < (t + 1) * w + off ∧
          bitFun (B t) (j - (t * w + off)) = 1) then 1 else 0) * 2 ^ j =
      ∑ t ∈ range Q, ∑ r ∈ range w,
        if j = t * w + off + r then bitFun (B t) r * 2 ^ (t * w + off + r) else 0 := by
    intro j hj
    have hjlt : j < Q * w + off := Finset.mem_range.mp hj
    by_cases hjoff : off ≤ j
    · set t₀ := (j - off) / w
      set r₀ := (j - off) % w
      have ht₀ : t₀ < Q := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      have hr₀ : r₀ < w := Nat.mod_lt _ hw
      have hdecomp : j = t₀ * w + off + r₀ := by
        have hdm : w * t₀ + r₀ = j - off := Nat.div_add_mod (j - off) w
        rw [mul_comm] at hdm; omega
      have huniq : ∀ t < Q, ∀ r < w, j = t * w + off + r ↔ t = t₀ ∧ r = r₀ := by
        intro t _ r hr
        constructor
        · intro heq
          have hsub : j - off = w * t + r := by rw [mul_comm w t]; omega
          have hd : (w * t + r) / w = t := by
            rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero]
          have ht' : t = t₀ := by dsimp only [t₀]; rw [hsub, hd]
          subst ht'
          exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, rfl⟩; exact hdecomp
      rw [Finset.sum_eq_single t₀]
      · rw [Finset.sum_eq_single r₀]
        · rw [ite_eq_left hdecomp]
          have hbit01 := bitFun_le_one (B t₀) r₀
          interval_cases hbv : bitFun (B t₀) r₀
          · rw [zero_mul, ite_eq_right]
            · simp
            · rintro ⟨t, htQ, hlo, hhi, hbt⟩
              have hsub_lt : j - (t * w + off) < w := by
                have : (t + 1) * w = t * w + w := by ring
                omega
              have heq := (huniq t htQ (j - (t * w + off)) hsub_lt).mp (by omega)
              rcases heq with ⟨rfl, hr⟩
              rw [hr] at hbt; omega
          · rw [one_mul, ite_eq_left]
            · rw [one_mul, hdecomp]
            · exact ⟨t₀, ht₀, by omega, by nlinarith,
                by rw [show j - (t₀ * w + off) = r₀ by omega]; exact hbv⟩
        · intro r hr hne
          exact ite_eq_right fun h => hne ((huniq t₀ ht₀ r (Finset.mem_range.mp hr)).mp h).2
        · intro hnot; exact absurd (Finset.mem_range.mpr hr₀) hnot
      · intro t ht hne
        refine Finset.sum_eq_zero fun r hr => ?_
        exact ite_eq_right fun h =>
          hne ((huniq t (Finset.mem_range.mp ht) r (Finset.mem_range.mp hr)).mp h).1
      · intro hnot; exact absurd (Finset.mem_range.mpr ht₀) hnot
    · have hsum0 : ∑ t ∈ range Q, ∑ r ∈ range w,
          (if j = t * w + off + r then bitFun (B t) r * 2 ^ (t * w + off + r) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun r _ => ite_eq_right (by omega)
      rw [hsum0, ite_eq_right]
      · simp
      · rintro ⟨t, _, hlo, _, _⟩; omega
  conv_rhs => rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hmem : t * w + off + r ∈ range (Q * w + off) := by
    rw [Finset.mem_range]
    have htlt : t < Q := Finset.mem_range.mp ht
    have hrlt : r < w := Finset.mem_range.mp hr
    nlinarith
  rw [Finset.sum_eq_single (t * w + off + r)]
  · simp
  · intro j _ hne; exact ite_eq_right hne
  · intro hnot; exact absurd hmem hnot

private theorem bcount_sum_bits (L : ℕ) (f : ℕ → ℕ) (hf01 : ∀ j < L, f j ≤ 1) :
    bcount (∑ j ∈ range L, f j * 2 ^ j) = ∑ j ∈ range L, f j := by
  set V := ∑ j ∈ range L, f j * 2 ^ j
  have hVlt : V < 2 ^ L := sum_bit_lt_two_pow L f hf01
  have hVell : ell V ≤ L := ell_le_iff.mpr hVlt
  have hbitV : ∀ j < L, bitFun V j = f j := by
    intro j hj
    have hVeq : V = (∑ i ∈ range j, f i * 2 ^ i) +
        f j * 2 ^ j + (∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i)) := by
      have h1 : L = j + 1 + (L - j - 1) := by omega
      dsimp only [V]
      conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
    have hlow_lt : ∑ i ∈ range j, f i * 2 ^ i < 2 ^ j :=
      sum_bit_lt_two_pow j f (fun i hi => hf01 i (by omega))
    have hhi_mul : ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i) =
        2 ^ j * (2 * ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_add, pow_one]; ring
    rw [bitFun, hVeq, hhi_mul]
    set low := ∑ i ∈ range j, f i * 2 ^ i
    set hi := ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i
    have hdiv : (low + f j * 2 ^ j + 2 ^ j * (2 * hi)) / 2 ^ j = f j + 2 * hi := by
      have : low + f j * 2 ^ j + 2 ^ j * (2 * hi) = low + 2 ^ j * (f j + 2 * hi) := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt hlow_lt, zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left]
    have := hf01 j hj; omega
  simp only [bcount_eq_sum]
  have hsub : ∑ u ∈ range (ell V), bitFun V u = ∑ u ∈ range L, bitFun V u :=
    Finset.sum_subset (Finset.range_mono hVell) fun u _ hu =>
      bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hu; omega)
  rw [hsub]
  exact Finset.sum_congr rfl fun j hj => hbitV j (Finset.mem_range.mp hj)

private theorem sum_range_mul_eq_double (A B : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ range (A * B), g k = ∑ a ∈ range A, ∑ b ∈ range B, g (a * B + b) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Core `TC⁰` aggregation theorem: in any `HasACDLCore` algebra containing `bcount`, any
polynomially bounded weighted bit-sum `∑_{u < N(x)} b(u, x) * 2^(w(u, x))` is in the algebra. -/
theorem weightedBitSum_of_bcount {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S)
    (hBcount : Generated base S (fun v : Fin 1 → ℕ => bcount (v 0)))
    {p : ℕ} {MN MW N W : (Fin p → ℕ) → ℕ} {b w : (Fin (p + 1) → ℕ) → ℕ}
    (hMN : Generated base S MN) (hMW : Generated base S MW)
    (hN : Generated base S N) (hW : Generated base S W)
    (hb : Generated base S b) (hw : Generated base S w)
    (hNM : ∀ x, N x ≤ ell (MN x)) (hWM : ∀ x, W x ≤ ell (MW x))
    (hb01 : ∀ u x, b (Fin.cons u x) ≤ 1)
    (hwW : ∀ u x, u < N x → w (Fin.cons u x) ≤ W x) :
    Generated base S (fun x =>
      ∑ u ∈ range (N x), b (Fin.cons u x) * 2 ^ w (Fin.cons u x)) := by
  have hbcount1 : ∀ {q : ℕ} {f : (Fin q → ℕ) → ℕ}, Generated base S f →
      Generated base S (fun x => bcount (f x)) := fun hf =>
    (Generated.comp1 hBcount hf).of_eq fun _ => rfl
  let K : (Fin p → ℕ) → ℕ := fun x => N x + W x + 1
  have hK : Generated base S K := H.add (H.add hN hW) (H.one p)
  let m : (Fin p → ℕ) → ℕ := fun x => ell (K x)
  have hm : Generated base S m := H.ell hK
  let M0 : (Fin p → ℕ) → ℕ := fun x => smash (2 ^ ell (MN x)) (2 ^ ell (MW x))
  have hM0 : Generated base S M0 := H.smash (H.twoPowEll hMN) (H.twoPowEll hMW)
  have hKM0 : ∀ x, K x ≤ ell (M0 x) := fun x => by
    have h1 := hNM x; have h2 := hWM x
    simp only [K, M0, smash, ell_two_pow]; nlinarith
  let MC : (Fin p → ℕ) → ℕ := fun x => polyClock 5 (2 * M0 x + 1)
  have hMC : Generated base S MC := H.polyClock_gen 5 (H.binSucc1 hM0)
  have htwoPow_m_le : ∀ x, 2 ^ m x ≤ 2 * K x := fun x => by
    have hKpos : 0 < K x := by dsimp only [K]; omega
    have hge := two_pow_ell_sub_one_le hKpos
    have hmpos : 0 < m x := ell_pos_iff.mpr hKpos
    have hpow : 2 ^ m x = 2 * 2 ^ (m x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hmpos, pow_succ']
    dsimp only [m] at hpow ⊢; omega
  have h3m_le_MC : ∀ x, 2 ^ (3 * m x) ≤ ell (MC x) := fun x => by
    have h1 := htwoPow_m_le x
    have h2 := hKM0 x
    have h3 : ell (M0 x) + 1 ≤ ell (2 * M0 x + 1) := by rw [ell_two_mul_add_one]
    have h4 := ell_polyClock_ge 5 (2 * M0 x + 1)
    have hpow3 : 2 ^ (3 * m x) = (2 ^ m x) ^ 3 := by rw [mul_comm, pow_mul]
    have hM0ge1 : 1 ≤ ell (M0 x) := by dsimp only [K] at h2; omega
    have hcube : (2 ^ m x) ^ 3 ≤ 8 * ell (M0 x) ^ 3 := by
      calc (2 ^ m x) ^ 3 ≤ (2 * ell (M0 x)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * ell (M0 x) ^ 3 := by ring
    have h5 : 8 * ell (M0 x) ^ 3 ≤ (ell (2 * M0 x + 1) + 1) ^ 5 := by
      have hle : ell (M0 x) + 2 ≤ ell (2 * M0 x + 1) + 1 := by omega
      have hpow5 : (ell (M0 x) + 2) ^ 5 ≤ (ell (2 * M0 x + 1) + 1) ^ 5 :=
        Nat.pow_le_pow_left hle 5
      have hexp : 8 * ell (M0 x) ^ 3 ≤ (ell (M0 x) + 2) ^ 5 := by
        set a := ell (M0 x)
        calc 8 * a ^ 3 ≤ 9 * a ^ 3 := by omega
          _ ≤ (a + 2) ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
          _ ≤ (a + 2) ^ 2 * (a + 2) ^ 3 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
          _ = (a + 2) ^ 5 := by ring
      exact hexp.trans hpow5
    rw [hpow3]
    exact (hcube.trans h5).trans h4
  have hm_le_M0 : ∀ x, m x ≤ ell (M0 x) := fun x =>
    (ell_le_iff.mpr Nat.lt_two_pow_self).trans (hKM0 x)
  have h2m : Generated base S (fun x => 2 ^ m x) :=
    (H.bexp_gen hM0 hm).of_eq fun x => bexp_eq_of_le (hm_le_M0 x)
  let Xbit : (Fin (p + 2) → ℕ) → ℕ := fun z =>
    let idx := z 0
    let q := z 1
    let x : Fin p → ℕ := fun i => z i.succ.succ
    let bm := 2 ^ m x
    let v := idx % bm
    let r := (idx / bm) % bm
    let u := idx / (bm * bm)
    if u < N x ∧ r < m x ∧ v < 2 ^ r ∧
        b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 1 else 0
  have hXbit : Generated base S Xbit := by
    have hm2 : Generated base S (fun z : Fin (p + 2) → ℕ => m (fun i => z i.succ.succ)) :=
      Generated.reindex hm (fun i => i.succ.succ)
    have hM02 : Generated base S (fun z : Fin (p + 2) → ℕ => M0 (fun i => z i.succ.succ)) :=
      Generated.reindex hM0 (fun i => i.succ.succ)
    have h2m2 : Generated base S (fun z : Fin (p + 2) → ℕ => 2 ^ m (fun i => z i.succ.succ)) :=
      Generated.reindex h2m (fun i => i.succ.succ)
    have hdiv1 : Generated base S (fun z : Fin (p + 2) → ℕ =>
        z 0 / 2 ^ m (fun i => z i.succ.succ)) :=
      (H.msp (H.sub h2m2 (H.one (p + 2))) (.proj 0)).of_eq fun z => by
        rw [msp, show 2 ^ m (fun i => z i.succ.succ) - 1 = alpha _ from rfl, ell_alpha]
    have hdiv2 : Generated base S (fun z : Fin (p + 2) → ℕ =>
        z 0 / (2 ^ m (fun i => z i.succ.succ) * 2 ^ m (fun i => z i.succ.succ))) :=
      (H.msp (H.sub h2m2 (H.one (p + 2))) hdiv1).of_eq fun z => by
        rw [msp, show 2 ^ m (fun i => z i.succ.succ) - 1 = alpha _ from rfl, ell_alpha,
          Nat.div_div_eq_div_mul]
    have hv : Generated base S (fun z : Fin (p + 2) → ℕ =>
        z 0 % 2 ^ m (fun i => z i.succ.succ)) :=
      (H.sub (.proj 0) (H.twoPowEllMul (H.sub h2m2 (H.one (p + 2))) hdiv1)).of_eq fun z => by
        rw [show 2 ^ m (fun i => z i.succ.succ) - 1 = alpha _ from rfl, ell_alpha]
        exact (Nat.mod_def _ _).symm
    have hr : Generated base S (fun z : Fin (p + 2) → ℕ =>
        (z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ)) :=
      (H.sub hdiv1 (H.twoPowEllMul (H.sub h2m2 (H.one (p + 2))) hdiv2)).of_eq fun z => by
        rw [show 2 ^ m (fun i => z i.succ.succ) - 1 = alpha _ from rfl, ell_alpha,
          ← Nat.div_div_eq_div_mul]
        exact (Nat.mod_def _ _).symm
    have hc1 := H.ltInd hdiv2 (Generated.reindex hN (fun i => i.succ.succ))
    have hc2 := H.ltInd hr hm2
    have hc3 := H.ltInd hv (H.bexp_gen hM02 hr)
    have hbu := Generated.apply_cons hb hdiv2 (fun i => .proj i.succ.succ)
    have hwu := Generated.apply_cons hw hdiv2 (fun i => .proj i.succ.succ)
    have hc4 := H.eqInd hbu (H.one (p + 2))
    have hqLe := H.leInd (.proj 1) (H.add (Generated.reindex hW (fun i => i.succ.succ))
      (H.one (p + 2)))
    have hqBound := H.ifNat hqLe (H.zero (p + 2)) (.proj 1)
    have hqm := H.smallMul hM02 hqBound hm2
      (fun z => by
        dsimp only [ifNat]
        by_cases h : z 1 ≤ W (fun i => z i.succ.succ) + 1
        · simp only [h, ↓reduceIte, Nat.one_ne_zero]
          have h1 := hKM0 (fun i => z i.succ.succ); dsimp only [K] at h1; omega
        · simp [h])
      (fun z => hm_le_M0 (fun i => z i.succ.succ))
    have hc5 := H.eqInd hwu (H.add hqm hr)
    have hand := fun {f₁ f₂ : (Fin (p + 2) → ℕ) → ℕ} (hf₁ : Generated base S f₁)
        (hf₂ : Generated base S f₂) => H.ifNat hf₁ (H.zero (p + 2)) hf₂
    refine (hand hc1 (hand hc2 (hand hc3 (hand hc4 (hand hqLe hc5))))).of_eq fun z => ?_
    dsimp only [Xbit, ifNat]
    have hmp : 0 < m (fun i => z i.succ.succ) := by
      dsimp only [m, K]; exact ell_pos_iff.mpr (by omega)
    by_cases h1 : z 0 / (2 ^ m (fun i => z i.succ.succ) * 2 ^ m (fun i => z i.succ.succ)) <
        N (fun i => z i.succ.succ)
    · by_cases h2 : (z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ) <
          m (fun i => z i.succ.succ)
      · have hr_le_M0 : (z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ) ≤
            ell (M0 (fun i => z i.succ.succ)) :=
          h2.le.trans (hm_le_M0 (fun i => z i.succ.succ))
        rw [bexp_eq_of_le hr_le_M0]
        by_cases h3 : z 0 % 2 ^ m (fun i => z i.succ.succ) <
            2 ^ ((z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ))
        · by_cases h4 : b (Fin.cons
              (z 0 / (2 ^ m (fun i => z i.succ.succ) * 2 ^ m (fun i => z i.succ.succ)))
              (fun i => z i.succ.succ)) = 1
          · by_cases hq : z 1 ≤ W (fun i => z i.succ.succ) + 1
            · by_cases h5 : w (Fin.cons
                  (z 0 / (2 ^ m (fun i => z i.succ.succ) * 2 ^ m (fun i => z i.succ.succ)))
                  (fun i => z i.succ.succ)) =
                  z 1 * m (fun i => z i.succ.succ) +
                    (z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ)
              · simp [h1, h2, h3, h4, hq, h5]
              · simp [h1, h2, h3, h4, hq, h5]
            · have h5false : w (Fin.cons
                  (z 0 / (2 ^ m (fun i => z i.succ.succ) * 2 ^ m (fun i => z i.succ.succ)))
                  (fun i => z i.succ.succ)) ≠
                  z 1 * m (fun i => z i.succ.succ) +
                    (z 0 / 2 ^ m (fun i => z i.succ.succ)) % 2 ^ m (fun i => z i.succ.succ) := by
                have hwle := hwW _ (fun i => z i.succ.succ) h1
                have hqm_gt : W (fun i => z i.succ.succ) < z 1 * m (fun i => z i.succ.succ) := by
                  nlinarith
                omega
              simp [h1, h2, h3, h4, hq, h5false]
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  have hXbit01 : ∀ idx (qx : Fin (p + 1) → ℕ), Xbit (Fin.cons idx qx) ≤ 1 := fun _ _ => by
    dsimp only [Xbit]; split_ifs <;> omega
  have hX := H.bitReconstruct (Generated.reindex hMC Fin.succ) hXbit hXbit01
  have hSblock := hbcount1 hX
  let Sval : ℕ → (Fin p → ℕ) → ℕ := fun q x =>
    ∑ r ∈ range (m x), ∑ u ∈ range (N x),
      if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 2 ^ r else 0
  have hSblock_eq : ∀ q x,
      bcount (∑ idx ∈ range (ell (MC x)), Xbit (Fin.cons idx (Fin.cons q x)) * 2 ^ idx) =
        Sval q x := by
    intro q x
    rw [bcount_sum_bits _ _ (fun j _ => hXbit01 j (Fin.cons q x))]
    have htrunc : ∑ idx ∈ range (ell (MC x)), Xbit (Fin.cons idx (Fin.cons q x)) =
        ∑ idx ∈ range (2 ^ (3 * m x)), Xbit (Fin.cons idx (Fin.cons q x)) := by
      refine (Finset.sum_subset (Finset.range_mono (h3m_le_MC x)) fun idx _ hidx => ?_).symm
      have hge : 2 ^ (3 * m x) ≤ idx := by simp only [Finset.mem_range] at hidx; omega
      have hNlt : N x < 2 ^ m x := by
        have : K x < 2 ^ m x := lt_two_pow_ell (K x); dsimp only [K] at this; omega
      have huge : 2 ^ m x ≤ idx / (2 ^ m x * 2 ^ m x) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))]
        have : 2 ^ (3 * m x) = 2 ^ m x * (2 ^ m x * 2 ^ m x) := by
          rw [show 3 * m x = m x + (m x + m x) by omega, pow_add, pow_add]
        omega
      dsimp only [Xbit]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (fun i => x i) = x from rfl]
      exact ite_eq_right (by omega)
    rw [htrunc]
    have hpow3 : 2 ^ (3 * m x) = 2 ^ m x * (2 ^ m x * 2 ^ m x) := by
      rw [show 3 * m x = m x + (m x + m x) by omega, pow_add, pow_add]
    have hsplit3 : ∑ idx ∈ range (2 ^ (3 * m x)), Xbit (Fin.cons idx (Fin.cons q x)) =
        ∑ u ∈ range (2 ^ m x), ∑ r ∈ range (2 ^ m x), ∑ v ∈ range (2 ^ m x),
          Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x)) := by
      rw [hpow3, sum_range_mul_eq_double]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sum_range_mul_eq_double]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
      congr 2; ring
    rw [hsplit3, Finset.sum_comm]
    have hNlt : N x < 2 ^ m x := by
      have : K x < 2 ^ m x := lt_two_pow_ell (K x); dsimp only [K] at this; omega
    have hmlt : m x < 2 ^ m x := Nat.lt_two_pow_self
    have hcut_r : ∑ r ∈ range (2 ^ m x), ∑ u ∈ range (2 ^ m x), ∑ v ∈ range (2 ^ m x),
          Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x)) =
        ∑ r ∈ range (m x), ∑ u ∈ range (N x), ∑ v ∈ range (2 ^ m x),
          Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x)) := by
      have hr_sub : ∑ r ∈ range (2 ^ m x), (fun r => ∑ u ∈ range (2 ^ m x), ∑ v ∈ range (2 ^ m x),
            Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x))) r =
          ∑ r ∈ range (m x), ∑ u ∈ range (2 ^ m x), ∑ v ∈ range (2 ^ m x),
            Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x)) := by
        refine (Finset.sum_subset (Finset.range_mono hmlt.le) fun r hr hr' => ?_).symm
        have hrge : m x ≤ r := by simp only [Finset.mem_range] at hr'; omega
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_
        have hdec := div_pow_two_mod_pow_two u r v (m x)
          (Finset.mem_range.mp hr) (Finset.mem_range.mp hv)
        dsimp only [Xbit]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show (fun i => x i) = x from rfl,
          show 2 ^ m x * 2 ^ m x = 2 ^ (2 * m x) by rw [two_mul, pow_add], hdec.2.1]
        exact ite_eq_right (by omega)
      rw [hr_sub]
      refine Finset.sum_congr rfl fun r hr => ?_
      refine (Finset.sum_subset (Finset.range_mono hNlt.le) fun u hu hu' => ?_).symm
      have huge : N x ≤ u := by simp only [Finset.mem_range] at hu'; omega
      refine Finset.sum_eq_zero fun v hv => ?_
      have hdec := div_pow_two_mod_pow_two u r v (m x)
        ((Finset.mem_range.mp hr).trans hmlt) (Finset.mem_range.mp hv)
      dsimp only [Xbit]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (fun i => x i) = x from rfl,
        show 2 ^ m x * 2 ^ m x = 2 ^ (2 * m x) by rw [two_mul, pow_add], hdec.2.2]
      exact ite_eq_right (by omega)
    rw [hcut_r]
    dsimp only [Sval]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun u hu => ?_
    have hrlt : r < m x := Finset.mem_range.mp hr
    have hult : u < N x := Finset.mem_range.mp hu
    have h2r_le : 2 ^ r ≤ 2 ^ m x := Nat.pow_le_pow_right (by decide) hrlt.le
    have hinner : ∀ v ∈ range (2 ^ m x),
        Xbit (Fin.cons ((u * 2 ^ m x + r) * 2 ^ m x + v) (Fin.cons q x)) =
          if v < 2 ^ r ∧ b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 1 else 0 := by
      intro v hv
      have hdec := div_pow_two_mod_pow_two u r v (m x) (hrlt.trans hmlt) (Finset.mem_range.mp hv)
      dsimp only [Xbit]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h2m_sq : 2 ^ m x * 2 ^ m x = 2 ^ (2 * m x) := by rw [two_mul, pow_add]
      rw [h2m_sq, hdec.1, hdec.2.1, hdec.2.2]
      by_cases hcond : v < 2 ^ r ∧ b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r
      · rw [ite_eq_left hcond, ite_eq_left ⟨hult, hrlt, hcond⟩]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2.2)]
    rw [Finset.sum_congr rfl hinner]
    by_cases hbw : b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r
    · rw [ite_eq_left hbw]
      have hcut_v : ∑ v ∈ range (2 ^ m x),
            (if v < 2 ^ r ∧ b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 1 else 0) =
          ∑ v ∈ range (2 ^ r), 1 := by
        rw [← Finset.sum_subset (Finset.range_mono h2r_le)]
        · refine Finset.sum_congr rfl fun v hv => ite_eq_left ⟨Finset.mem_range.mp hv, hbw⟩
        · intro v _ hv'; exact ite_eq_right (fun h => hv' (Finset.mem_range.mpr h.1))
      simp [hcut_v]
    · rw [ite_eq_right hbw]
      exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hbw h.2)
  have hSval_lt : ∀ q x, Sval q x < 2 ^ (2 * m x) := by
    intro q x
    have hNlt : N x < 2 ^ m x := by
      have : K x < 2 ^ m x := lt_two_pow_ell (K x); dsimp only [K] at this; omega
    have hbound : Sval q x ≤ ∑ r ∈ range (m x), N x * 2 ^ r := by
      dsimp only [Sval]
      refine Finset.sum_le_sum fun r _ => ?_
      calc ∑ u ∈ range (N x),
            (if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 2 ^ r else 0)
          ≤ ∑ _u ∈ range (N x), 2 ^ r :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        _ = N x * 2 ^ r := by simp
    have hgeom : ∑ r ∈ range (m x), 2 ^ r = 2 ^ m x - 1 := by
      simpa using geom_sum_nat 2 (m x) (by decide)
    rw [← Finset.mul_sum, hgeom] at hbound
    have hpow2 : 2 ^ (2 * m x) = 2 ^ m x * 2 ^ m x := by rw [two_mul, pow_add]
    have h1 : N x ≤ 2 ^ m x - 1 := by omega
    have h2 : N x * (2 ^ m x - 1) < 2 ^ m x * 2 ^ m x := by
      have hpos := Nat.two_pow_pos (m x)
      calc N x * (2 ^ m x - 1) ≤ (2 ^ m x - 1) * (2 ^ m x - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ (2 ^ m x - 1) * 2 ^ m x := Nat.mul_le_mul_left _ (by omega)
        _ < 2 ^ m x * 2 ^ m x := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega
  have hBlockLen_le : ∀ x, (W x + 1) * (2 * m x) + m x ≤ ell (MC x) := fun x => by
    have h1 := h3m_le_MC x
    have hWlt : W x + 1 ≤ 2 ^ m x := by
      have : K x < 2 ^ m x := lt_two_pow_ell (K x); dsimp only [K] at this; omega
    have hmlt : m x < 2 ^ m x := Nat.lt_two_pow_self
    have hpow3 : 2 ^ (3 * m x) = 2 ^ m x * 2 ^ m x * 2 ^ m x := by
      rw [show 3 * m x = m x + m x + m x by omega, pow_add, pow_add]
    have h2m_le : 2 * m x + 1 ≤ 2 ^ m x * 2 ^ m x := by nlinarith
    have hbound : (W x + 1) * (2 * m x) + m x ≤ 2 ^ m x * (2 * m x + 1) := by nlinarith
    have hbound2 : 2 ^ m x * (2 * m x + 1) ≤ 2 ^ m x * (2 ^ m x * 2 ^ m x) :=
      Nat.mul_le_mul_left _ h2m_le
    nlinarith
  have hHalf : ∀ par : ℕ, par ≤ 1 →
      Generated base S (fun x =>
        ∑ t ∈ range (W x + 1), Sval (2 * t + par) x * 2 ^ ((2 * t + par) * m x)) := by
    intro par hpar
    have hMC2 : Generated base S (fun z : Fin (p + 2) → ℕ => MC (fun i => z i.succ.succ)) :=
      Generated.reindex hMC (fun i => i.succ.succ)
    have hm2 : Generated base S (fun z : Fin (p + 2) → ℕ => m (fun i => z i.succ.succ)) :=
      Generated.reindex hm (fun i => i.succ.succ)
    have hW2 : Generated base S (fun z : Fin (p + 2) → ℕ => W (fun i => z i.succ.succ)) :=
      Generated.reindex hW (fun i => i.succ.succ)
    have htLe := H.leInd (.proj 0) hW2
    have htClamp := H.ifNat htLe (H.zero (p + 2)) (.proj 0)
    have hq := H.add (H.twoMul htClamp) (H.const (p + 2) par)
    have hlo := H.smallMul hMC2 hq hm2
      (fun z => by
        dsimp only [ifNat]
        have h1 := hBlockLen_le (fun i => z i.succ.succ)
        have hmp : 1 ≤ m (fun i => z i.succ.succ) := by
          dsimp only [m, K]; exact ell_pos_iff.mpr (by omega)
        by_cases h : z 0 ≤ W (fun i => z i.succ.succ) <;> simp [h] <;> nlinarith)
      (fun z => by
        have h3 := h3m_le_MC (fun i => z i.succ.succ)
        have hle : m (fun i => z i.succ.succ) ≤ 2 ^ (3 * m (fun i => z i.succ.succ)) :=
          Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        omega)
    have hhi := H.add hlo (H.twoMul hm2)
    have hSval_q : Generated base S (fun z : Fin (p + 2) → ℕ =>
        Sval (2 * ifNat (if z 0 ≤ W (fun i => z i.succ.succ) then 1 else 0) 0 (z 0) + par)
          (fun i => z i.succ.succ)) :=
      (Generated.apply_cons hSblock hq (fun i => .proj i.succ.succ)).of_eq fun z => by
        simp only [Fin.cons_succ]
        change bcount (∑ idx ∈ range (ell (MC (fun i => z i.succ.succ))),
          Xbit (Fin.cons idx (Fin.cons _ (fun i => z i.succ.succ))) * 2 ^ idx) = _
        exact hSblock_eq _ (fun i => z i.succ.succ)
    have hbitS := H.bitFun_gen hSval_q (H.sub (.proj 1) hlo)
    have hand := fun {f₁ f₂ : (Fin (p + 2) → ℕ) → ℕ} (hf₁ : Generated base S f₁)
        (hf₂ : Generated base S f₂) => H.ifNat hf₁ (H.zero (p + 2)) hf₂
    let Pbody : (Fin (p + 2) → ℕ) → ℕ := fun z =>
      let t := z 0; let j := z 1; let x := fun i => z i.succ.succ
      if t ≤ W x ∧ (2 * t + par) * m x ≤ j ∧ j < (2 * t + par) * m x + 2 * m x ∧
          bitFun (Sval (2 * t + par) x) (j - (2 * t + par) * m x) = 1 then 1 else 0
    have hPred : Generated base S Pbody :=
      (hand htLe (hand (H.leInd hlo (.proj 1)) (hand (H.ltInd (.proj 1) hhi) hbitS))).of_eq
        fun z => by
          dsimp only [Pbody, ifNat]
          by_cases htw : z 0 ≤ W (fun i => z i.succ.succ)
          · simp only [htw, ↓reduceIte, Nat.one_ne_zero, true_and]
            by_cases h1 : (2 * z 0 + par) * m (fun i => z i.succ.succ) ≤ z 1
            · simp only [h1, ↓reduceIte, Nat.one_ne_zero, true_and]
              by_cases h2 : z 1 < (2 * z 0 + par) * m (fun i => z i.succ.succ) +
                  2 * m (fun i => z i.succ.succ)
              · simp only [h2, ↓reduceIte, Nat.one_ne_zero, true_and]
                have hb01 := bitFun_le_one (Sval (2 * z 0 + par) (fun i => z i.succ.succ))
                  (z 1 - (2 * z 0 + par) * m (fun i => z i.succ.succ))
                interval_cases bitFun (Sval (2 * z 0 + par) (fun i => z i.succ.succ))
                  (z 1 - (2 * z 0 + par) * m (fun i => z i.succ.succ)) <;> simp
              · simp [h2]
            · simp [h1]
          · simp [htw]
    have hBitJ := H.boundedExists (Generated.reindex hM0 Fin.succ) hPred (fun t jx => by
      dsimp only [Pbody]; split_ifs <;> omega)
    refine (H.bitReconstruct hMC hBitJ (fun _ _ => by classical split_ifs <;> omega)).of_eq
      fun x => ?_
    classical
    have hWleM0 : W x ≤ ell (M0 x) := by have := hKM0 x; dsimp only [K] at this; omega
    have hmp : 0 < m x := by dsimp only [m, K]; exact ell_pos_iff.mpr (by omega)
    have hdisj := sum_disjoint_blocks_eq_bits (W x + 1) (2 * m x) (par * m x)
      (fun t => Sval (2 * t + par) x) (by omega) (fun t _ => hSval_lt (2 * t + par) x)
    have hlhs : ∑ t ∈ range (W x + 1), Sval (2 * t + par) x * 2 ^ ((2 * t + par) * m x) =
        ∑ t ∈ range (W x + 1), Sval (2 * t + par) x * 2 ^ (t * (2 * m x) + par * m x) :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    rw [hlhs, hdisj]
    have hlen_le : (W x + 1) * (2 * m x) + par * m x ≤ ell (MC x) := by
      have := hBlockLen_le x; nlinarith
    have hbit_match : ∀ j < ell (MC x),
        (if (∃ t ≤ ell (M0 x), Pbody (Fin.cons t (Fin.cons j x)) = 1) then 1 else 0) =
        if (∃ t < W x + 1, t * (2 * m x) + par * m x ≤ j ∧
            j < (t + 1) * (2 * m x) + par * m x ∧
            bitFun (Sval (2 * t + par) x) (j - (t * (2 * m x) + par * m x)) = 1)
          then 1 else 0 := by
      intro j _
      have heq : (∃ t ≤ ell (M0 x), Pbody (Fin.cons t (Fin.cons j x)) = 1) ↔
          ∃ t < W x + 1, t * (2 * m x) + par * m x ≤ j ∧
            j < (t + 1) * (2 * m x) + par * m x ∧
            bitFun (Sval (2 * t + par) x) (j - (t * (2 * m x) + par * m x)) = 1 := by
        constructor
        · rintro ⟨t, _, ht⟩
          dsimp only [Pbody] at ht
          have h1 : (Fin.cons t (Fin.cons j x) : Fin (p + 2) → ℕ) 1 = j := rfl
          simp only [Fin.cons_zero, Fin.cons_succ, h1] at ht
          rw [show (fun i => x i) = x from rfl] at ht
          split_ifs at ht with hc
          have hmul_eq : (2 * t + par) * m x = t * (2 * m x) + par * m x := by ring
          have hmul_eq2 : (2 * t + par) * m x + 2 * m x = (t + 1) * (2 * m x) + par * m x := by
            ring
          exact ⟨t, by omega, by omega, by omega, by rw [← hmul_eq]; exact hc.2.2.2⟩
        · rintro ⟨t, htW, hlo', hhi', hbit'⟩
          refine ⟨t, by omega, ?_⟩
          dsimp only [Pbody]
          have h1 : (Fin.cons t (Fin.cons j x) : Fin (p + 2) → ℕ) 1 = j := rfl
          simp only [Fin.cons_zero, Fin.cons_succ, h1]
          rw [show (fun i => x i) = x from rfl]
          have hmul_eq : (2 * t + par) * m x = t * (2 * m x) + par * m x := by ring
          have hmul_eq2 : (2 * t + par) * m x + 2 * m x = (t + 1) * (2 * m x) + par * m x := by
            ring
          exact ite_eq_left ⟨by omega, by omega, by omega, by rwa [hmul_eq]⟩
      exact if_congr heq rfl rfl
    have h1 : ∑ j ∈ range (ell (MC x)),
          (if (∃ t ≤ ell (M0 x), Pbody (Fin.cons t (Fin.cons j x)) = 1) then 1 else 0) * 2 ^ j =
        ∑ j ∈ range (ell (MC x)),
          (if (∃ t < W x + 1, t * (2 * m x) + par * m x ≤ j ∧
              j < (t + 1) * (2 * m x) + par * m x ∧
              bitFun (Sval (2 * t + par) x) (j - (t * (2 * m x) + par * m x)) = 1)
            then 1 else 0) * 2 ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [hbit_match j (Finset.mem_range.mp hj)]
    change (∑ j ∈ range (ell (MC x)),
      (if (∃ t ≤ ell (M0 x), Pbody (Fin.cons t (Fin.cons j x)) = 1) then 1 else 0) * 2 ^ j) = _
    rw [h1]
    refine (Finset.sum_subset (Finset.range_mono hlen_le) fun j _ hj' => ?_).symm
    have hjge : (W x + 1) * (2 * m x) + par * m x ≤ j := by
      simp only [Finset.mem_range] at hj'; omega
    rw [ite_eq_right]
    · simp
    · rintro ⟨t, htW, _, hhi', _⟩
      have : (t + 1) * (2 * m x) ≤ (W x + 1) * (2 * m x) := Nat.mul_le_mul_right _ (by omega)
      omega
  refine (H.add (hHalf 0 (by decide)) (hHalf 1 le_rfl)).of_eq fun x => ?_
  simp only [add_zero]
  rw [← sum_blocks_even_odd (W x) (m x) (fun q => Sval q x)]
  dsimp only [Sval]
  have hmp : 0 < m x := by dsimp only [m, K]; exact ell_pos_iff.mpr (by omega)
  have hexp : ∑ q ∈ range (2 * (W x + 1)),
        (∑ r ∈ range (m x), ∑ u ∈ range (N x),
          if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 2 ^ r else 0) *
        2 ^ (q * m x) =
      ∑ u ∈ range (N x), ∑ q ∈ range (2 * (W x + 1)), ∑ r ∈ range (m x),
        if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then
          2 ^ (q * m x + r) else 0 := by
    have h1 : ∀ q ∈ range (2 * (W x + 1)),
        (∑ r ∈ range (m x), ∑ u ∈ range (N x),
          if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then 2 ^ r else 0) *
        2 ^ (q * m x) =
        ∑ r ∈ range (m x), ∑ u ∈ range (N x),
          if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then
            2 ^ (q * m x + r) else 0 := by
      intro q _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> [rw [pow_add, mul_comm]; rw [zero_mul]]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∀ q ∈ range (2 * (W x + 1)),
        ∑ r ∈ range (m x), ∑ u ∈ range (N x),
          (if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then
            2 ^ (q * m x + r) else 0) =
        ∑ u ∈ range (N x), ∑ r ∈ range (m x),
          (if b (Fin.cons u x) = 1 ∧ w (Fin.cons u x) = q * m x + r then
            2 ^ (q * m x + r) else 0) := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  rw [hexp]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hult : u < N x := Finset.mem_range.mp hu
  have hwle : w (Fin.cons u x) ≤ W x := hwW u x hult
  set q₀ := w (Fin.cons u x) / m x
  set r₀ := w (Fin.cons u x) % m x
  have hq₀ : q₀ < 2 * (W x + 1) := by have : q₀ ≤ W x := (Nat.div_le_self _ _).trans hwle; omega
  have hr₀ : r₀ < m x := Nat.mod_lt _ hmp
  have hdecomp : w (Fin.cons u x) = q₀ * m x + r₀ := by
    have hdm : m x * q₀ + r₀ = w (Fin.cons u x) := Nat.div_add_mod (w (Fin.cons u x)) (m x)
    rw [mul_comm] at hdm; omega
  have huniq : ∀ q r, r < m x → w (Fin.cons u x) = q * m x + r → q = q₀ ∧ r = r₀ := by
    intro q r hr heq
    have hq' : (m x * q + r) / m x = q := by
      rw [Nat.mul_add_div hmp, Nat.div_eq_of_lt hr, add_zero]
    have : q = q₀ := by dsimp only [q₀]; rw [heq, mul_comm]; exact hq'.symm
    subst this
    exact ⟨rfl, by omega⟩
  rw [Finset.sum_eq_single q₀]
  · rw [Finset.sum_eq_single r₀]
    · have hb_le := hb01 u x
      interval_cases hbv : b (Fin.cons u x)
      · simp
      · simp [hdecomp]
    · intro r hr hne
      exact ite_eq_right fun h => hne (huniq q₀ r (Finset.mem_range.mp hr) h.2).2
    · intro hnot; exact absurd (Finset.mem_range.mpr hr₀) hnot
  · intro q _ hne
    refine Finset.sum_eq_zero fun r hr => ?_
    exact ite_eq_right fun h => hne (huniq q r (Finset.mem_range.mp hr) h.2).1
  · intro hnot; exact absurd (Finset.mem_range.mpr hq₀) hnot

/-- Multiplication `a * b` derived from `HasACDLCore` + `bcount` via `weightedBitSum_of_bcount`. -/
theorem mul_of_bcount {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S)
    (hBcount : Generated base S (fun v : Fin 1 → ℕ => bcount (v 0))) :
    Generated base S (fun v : Fin 2 → ℕ => v 0 * v 1) := by
  let L : (Fin 2 → ℕ) → ℕ := fun v => ell (v 0) + ell (v 1) + 1
  have hL : Generated base S L := H.add (H.add (H.ell (.proj 0)) (H.ell (.proj 1))) (H.one 2)
  let M0 : (Fin 2 → ℕ) → ℕ := fun v => smash (2 ^ ell (v 0)) (2 ^ ell (v 1))
  have hM0 : Generated base S M0 := H.smash (H.twoPowEll (.proj 0)) (H.twoPowEll (.proj 1))
  have hLM0 : ∀ v, L v ≤ ell (M0 v) := fun v => by
    simp only [L, M0, smash, ell_two_pow]; nlinarith
  let k : (Fin 2 → ℕ) → ℕ := fun v => ell (L v)
  have hk : Generated base S k := H.ell hL
  have hkM0 : ∀ v, k v ≤ ell (M0 v) := fun v =>
    (ell_le_iff.mpr Nat.lt_two_pow_self).trans (hLM0 v)
  have h2k : Generated base S (fun v => 2 ^ k v) :=
    (H.bexp_gen hM0 hk).of_eq fun v => bexp_eq_of_le (hkM0 v)
  let N : (Fin 2 → ℕ) → ℕ := fun v => 2 ^ k v * 2 ^ k v
  have hMN : Generated base S (fun v : Fin 2 → ℕ => polyClock 3 (2 * M0 v + 1)) :=
    H.polyClock_gen 3 (H.binSucc1 hM0)
  have h2k_le : ∀ v, 2 ^ k v ≤ 2 * ell (M0 v) := fun v => by
    have hLpos : 0 < L v := by dsimp only [L]; omega
    have hge := two_pow_ell_sub_one_le hLpos
    have hkpos : 0 < k v := ell_pos_iff.mpr hLpos
    have hpow : 2 ^ k v = 2 * 2 ^ (k v - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
    have := hLM0 v
    dsimp only [k] at hpow ⊢; omega
  have hN_le : ∀ v, N v ≤ ell (polyClock 3 (2 * M0 v + 1)) := fun v => by
    have h1 := h2k_le v
    have h2 : ell (M0 v) + 1 ≤ ell (2 * M0 v + 1) := by rw [ell_two_mul_add_one]
    have h3 := ell_polyClock_ge 3 (2 * M0 v + 1)
    have hM1 : 1 ≤ ell (M0 v) := by have := hLM0 v; dsimp only [L] at this; omega
    have hsq : 2 ^ k v * 2 ^ k v ≤ 4 * ell (M0 v) ^ 2 := by
      calc 2 ^ k v * 2 ^ k v ≤ (2 * ell (M0 v)) * (2 * ell (M0 v)) := Nat.mul_le_mul h1 h1
        _ = 4 * ell (M0 v) ^ 2 := by ring
    have hcub : 4 * ell (M0 v) ^ 2 ≤ (ell (2 * M0 v + 1) + 1) ^ 3 := by
      set a := ell (M0 v)
      have hle : a + 2 ≤ ell (2 * M0 v + 1) + 1 := by omega
      have hcube : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
      calc 4 * a ^ 2 ≤ (a + 2) ^ 3 := by omega
        _ ≤ (ell (2 * M0 v + 1) + 1) ^ 3 := Nat.pow_le_pow_left hle 3
    exact (hsq.trans hcub).trans h3
  have hN : Generated base S N :=
    H.smallMul hMN h2k h2k
      (fun v => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hN_le v))
      (fun v => (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (hN_le v))
  let W : (Fin 2 → ℕ) → ℕ := fun v => 4 * L v
  have hW : Generated base S W := (H.twoMul (H.twoMul hL)).of_eq fun v => by dsimp only [W]; ring
  have hW_le : ∀ v, W v ≤ ell (polyClock 3 (2 * M0 v + 1)) := fun v => by
    have h1 := hLM0 v
    have h2 : ell (M0 v) + 1 ≤ ell (2 * M0 v + 1) := by rw [ell_two_mul_add_one]
    have h3 := ell_polyClock_ge 3 (2 * M0 v + 1)
    have hM1 : 1 ≤ ell (M0 v) := by dsimp only [L] at h1; omega
    have hle : ell (M0 v) + 2 ≤ ell (2 * M0 v + 1) + 1 := by omega
    have hp := Nat.pow_le_pow_left hle 3
    have hcube : (ell (M0 v) + 2) ^ 3 =
        ell (M0 v) ^ 3 + 6 * ell (M0 v) ^ 2 + 12 * ell (M0 v) + 8 := by ring
    dsimp only [W]; omega
  have h2k3 : Generated base S (fun z : Fin 3 → ℕ => 2 ^ k (Fin.tail z)) :=
    Generated.reindex h2k Fin.succ
  have hi_u : Generated base S (fun z : Fin 3 → ℕ => z 0 / 2 ^ k (Fin.tail z)) :=
    (H.msp (H.sub h2k3 (H.one 3)) (.proj 0)).of_eq fun z => by
      rw [msp, show 2 ^ k (Fin.tail z) - 1 = alpha _ from rfl, ell_alpha]
  have hj_u : Generated base S (fun z : Fin 3 → ℕ => z 0 % 2 ^ k (Fin.tail z)) :=
    (H.sub (.proj 0) (H.twoPowEllMul (H.sub h2k3 (H.one 3)) hi_u)).of_eq fun z => by
      rw [show 2 ^ k (Fin.tail z) - 1 = alpha _ from rfl, ell_alpha]
      exact (Nat.mod_def _ _).symm
  let bPair : (Fin 3 → ℕ) → ℕ := fun z =>
    let i := z 0 / 2 ^ k (Fin.tail z)
    let j := z 0 % 2 ^ k (Fin.tail z)
    if bitFun (z 1) i = 1 ∧ bitFun (z 2) j = 1 then 1 else 0
  have hbPair : Generated base S bPair := by
    have hba := H.bitFun_gen (.proj 1) hi_u
    have hbb := H.bitFun_gen (.proj 2) hj_u
    exact (H.ifNat hba (H.zero 3) hbb).of_eq fun z => by
      dsimp only [bPair, ifNat]
      have h1 := bitFun_le_one (z 1) (z 0 / 2 ^ k (Fin.tail z))
      have h2 := bitFun_le_one (z 2) (z 0 % 2 ^ k (Fin.tail z))
      interval_cases bitFun (z 1) (z 0 / 2 ^ k (Fin.tail z)) <;>
        interval_cases bitFun (z 2) (z 0 % 2 ^ k (Fin.tail z)) <;> simp
  let wPair : (Fin 3 → ℕ) → ℕ := fun z =>
    z 0 / 2 ^ k (Fin.tail z) + z 0 % 2 ^ k (Fin.tail z)
  have hwPair : Generated base S wPair := H.add hi_u hj_u
  have hws := weightedBitSum_of_bcount H hBcount hMN hMN hN hW hbPair hwPair hN_le hW_le
    (fun _ _ => by dsimp only [bPair]; split_ifs <;> omega)
    (fun u v hu => by
      simp only [wPair, Fin.cons_zero, Fin.tail_cons]
      have hi_lt : u / 2 ^ k v < 2 ^ k v := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hu
      have hj_lt : u % 2 ^ k v < 2 ^ k v := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2kl : 2 ^ k v ≤ 2 * L v := by
        have hLpos : 0 < L v := by dsimp only [L]; omega
        have hge := two_pow_ell_sub_one_le hLpos
        have hkpos : 0 < k v := ell_pos_iff.mpr hLpos
        have hpow : 2 ^ k v = 2 * 2 ^ (k v - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
        dsimp only [k] at hpow ⊢; omega
      dsimp only [W]; omega)
  refine hws.of_eq fun v => ?_
  dsimp only [N]
  rw [sum_range_mul_eq_double]
  have hterm : ∀ i ∈ range (2 ^ k v), ∀ j ∈ range (2 ^ k v),
      bPair (Fin.cons (i * 2 ^ k v + j) v) * 2 ^ wPair (Fin.cons (i * 2 ^ k v + j) v) =
        (bitFun (v 0) i * 2 ^ i) * (bitFun (v 1) j * 2 ^ j) := by
    intro i _ j hj
    have hjlt : j < 2 ^ k v := Finset.mem_range.mp hj
    have hdiv : (i * 2 ^ k v + j) / 2 ^ k v = i := by
      rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hjlt, add_zero]
    have hmod : (i * 2 ^ k v + j) % 2 ^ k v = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjlt]
    have hv1 : (Fin.cons (i * 2 ^ k v + j) v : Fin 3 → ℕ) 1 = v 0 := rfl
    have hv2 : (Fin.cons (i * 2 ^ k v + j) v : Fin 3 → ℕ) 2 = v 1 := rfl
    dsimp only [bPair, wPair]
    rw [Fin.cons_zero, Fin.tail_cons, hv1, hv2, hdiv, hmod, pow_add]
    have h1 := bitFun_le_one (v 0) i
    have h2 := bitFun_le_one (v 1) j
    interval_cases bitFun (v 0) i <;> interval_cases bitFun (v 1) j <;> simp
  have hsum : ∑ i ∈ range (2 ^ k v), ∑ j ∈ range (2 ^ k v),
        bPair (Fin.cons (i * 2 ^ k v + j) v) * 2 ^ wPair (Fin.cons (i * 2 ^ k v + j) v) =
      (∑ i ∈ range (2 ^ k v), bitFun (v 0) i * 2 ^ i) *
      (∑ j ∈ range (2 ^ k v), bitFun (v 1) j * 2 ^ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hterm i hi j hj
  rw [hsum]
  have hle0 : ell (v 0) ≤ 2 ^ k v := by
    have : L v < 2 ^ k v := lt_two_pow_ell (L v); dsimp only [L] at this; omega
  have hle1 : ell (v 1) ≤ 2 ^ k v := by
    have : L v < 2 ^ k v := lt_two_pow_ell (L v); dsimp only [L] at this; omega
  have hs0 : ∑ i ∈ range (2 ^ k v), bitFun (v 0) i * 2 ^ i = v 0 := by
    conv_rhs => rw [← sum_bitFun_mul_two_pow (v 0)]
    exact (Finset.sum_subset (Finset.range_mono hle0) fun i _ hi => by
      rw [bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hi; omega),
        zero_mul]).symm
  have hs1 : ∑ j ∈ range (2 ^ k v), bitFun (v 1) j * 2 ^ j = v 1 := by
    conv_rhs => rw [← sum_bitFun_mul_two_pow (v 1)]
    exact (Finset.sum_subset (Finset.range_mono hle1) fun j _ hj => by
      rw [bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hj; omega),
        zero_mul]).symm
  rw [hs0, hs1]

/-- `bcount` belongs to `TCDLStar` via `ℓ-ODE₂*` (`bcount_eq_lenODE2Star`). -/
theorem bcount_mem_TCDLStar :
    Generated acdlBase { hasODE2Star := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => bcount (v 0)) := by
  have H := hasACDLCore_TCDLStar
  have hh : Generated acdlBase { hasODE2Star := true, hasODE3 := true }
      (fun w : Fin 2 → ℕ => bitFun (w 1) (ell (w 0))) :=
    H.bitFun_gen (.proj 1) (H.ell (.proj 0))
  have hode := Generated.ode2Star (p := 1) rfl (H.zero 1) (H.zero 1) hh
    (isLenODE2Star_lenODE2 (g := fun _ => 0) (k := fun _ => 0)
      (h := fun t y => bitFun (y 0) (ell t)) (fun _ _ => bitFun_le_one _ _))
  exact (Generated.comp2 hode (.proj 0) (.proj 0)).of_eq fun v => by
    simpa [Fin.tail] using bcount_eq_lenODE2Star (v 0)

/-- `bcount` belongs to `TCDL1Star` via `ℓ-ODE₁*` with `k = 0`. -/
theorem bcount_mem_TCDL1Star :
    Generated acdlSmashBase { hasODE1Star := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => bcount (v 0)) := by
  have H := hasACDLCore_TCDL1Star
  have hh : Generated acdlSmashBase { hasODE1Star := true, hasODE3 := true }
      (fun w : Fin 2 → ℕ => bitFun (w 1) (ell (w 0))) :=
    H.bitFun_gen (.proj 1) (H.ell (.proj 0))
  have hode := Generated.ode1Star (p := 1) rfl (H.zero 1) hh (H.zero 2)
    (isLenODE1Star_lenODE1Star (g := fun _ => 0)
      (h := fun t y => bitFun (y 0) (ell t)) (k := fun _ _ => 0)
      (fun _ _ => bitFun_le_one _ _) (fun _ _ => Nat.zero_le 1))
  exact (Generated.comp2 hode (.proj 0) (.proj 0)).of_eq fun v => by
    simp only [lenODE1Star_eq_sum, Fin.tail, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, add_zero, Finset.prod_const_one, one_mul,
      ell_alpha, bcount_eq_sum]

/-- Arithmetic identity for the `X * U` popcount construction. -/
private theorem bcount_eq_spaced_mul_slice (x : ℕ) (hx : 0 < x) :
    let m := ell x
    let B := ell m + 1
    let X := ∑ u ∈ range m, bitFun x u * 2 ^ (u * B)
    let U := ∑ v ∈ range m, 2 ^ (v * B)
    ((X * U) / 2 ^ ((m - 1) * B)) % 2 ^ B = bcount x := by
  intro m B X U
  have hmpos : 0 < m := ell_pos_iff.mpr hx
  have hm_lt_B : m < 2 ^ B := by
    have h1 : m < 2 ^ ell m := lt_two_pow_ell m
    have h2 : 2 ^ ell m ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by dsimp only [B]; omega)
    omega
  set C : ℕ → ℕ := fun w => ∑ u ∈ range m, if u ≤ w ∧ w - u < m then bitFun x u else 0
  have hC_lt : ∀ w, C w < 2 ^ B := fun w => by
    have hle : C w ≤ m := by
      calc C w ≤ ∑ _u ∈ range m, 1 := Finset.sum_le_sum fun u _ => by
            split_ifs
            · exact bitFun_le_one x u
            · omega
        _ = m := by simp
    omega
  have hC_mid : C (m - 1) = bcount x := by
    dsimp only [C, bcount_eq_sum, m]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hult : u < ell x := Finset.mem_range.mp hu
    exact ite_eq_left ⟨by omega, by omega⟩
  have hXU_eq : X * U = ∑ w ∈ range (2 * m - 1), C w * 2 ^ (w * B) := by
    dsimp only [X, U]
    rw [Finset.sum_mul]
    have h1 : ∑ u ∈ range m, (bitFun x u * 2 ^ (u * B)) * ∑ v ∈ range m, 2 ^ (v * B) =
        ∑ u ∈ range m, ∑ v ∈ range m, bitFun x u * 2 ^ ((u + v) * B) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [add_mul, pow_add]; ring
    rw [h1]
    have h2 : ∀ u ∈ range m, ∀ v ∈ range m,
        bitFun x u * 2 ^ ((u + v) * B) =
          ∑ w ∈ range (2 * m - 1), if w = u + v then bitFun x u * 2 ^ (w * B) else 0 := by
      intro u hu v hv
      have hmem : u + v ∈ range (2 * m - 1) := by
        rw [Finset.mem_range]
        have := Finset.mem_range.mp hu; have := Finset.mem_range.mp hv; omega
      rw [Finset.sum_eq_single (u + v)]
      · simp
      · intro w _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hmem hnot
    have h3 : ∑ u ∈ range m, ∑ v ∈ range m, bitFun x u * 2 ^ ((u + v) * B) =
        ∑ w ∈ range (2 * m - 1), ∑ u ∈ range m, ∑ v ∈ range m,
          if w = u + v then bitFun x u * 2 ^ (w * B) else 0 := by
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h2 u hu v hv]
      have hswap : ∀ u ∈ range m,
          ∑ v ∈ range m, ∑ w ∈ range (2 * m - 1),
            (if w = u + v then bitFun x u * 2 ^ (w * B) else 0) =
          ∑ w ∈ range (2 * m - 1), ∑ v ∈ range m,
            (if w = u + v then bitFun x u * 2 ^ (w * B) else 0) := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [h3]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [C]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hcond : u ≤ w ∧ w - u < m
    · rw [ite_eq_left hcond]
      have hmem : w - u ∈ range m := Finset.mem_range.mpr hcond.2
      rw [Finset.sum_eq_single (w - u)]
      · rw [ite_eq_left (by omega)]
      · intro v _ hne; exact ite_eq_right (by omega)
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hcond, zero_mul]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvlt : v < m := Finset.mem_range.mp hv
      exact ite_eq_right (by omega)
  -- Split `∑_{w < 2m - 1}` into `low (< m - 1)`, `w = m - 1`, and `hi (≥ m)`.
  have hsplit : X * U = (∑ w ∈ range (m - 1), C w * 2 ^ (w * B)) +
      C (m - 1) * 2 ^ ((m - 1) * B) +
      2 ^ (m * B) * (∑ k ∈ range (m - 1), C (m + k) * 2 ^ (k * B)) := by
    rw [hXU_eq, show 2 * m - 1 = m + (m - 1) by omega, Finset.sum_range_add]
    have hm_succ : m = (m - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hm_succ, Finset.sum_range_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, pow_add]; ring
  have hlow_lt : ∑ w ∈ range (m - 1), C w * 2 ^ (w * B) < 2 ^ ((m - 1) * B) := by
    have hle : ∑ w ∈ range (m - 1), C w * 2 ^ (w * B) ≤
        ∑ w ∈ range (m - 1), (2 ^ B - 1) * (2 ^ B) ^ w := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← pow_mul, mul_comm B w]
      exact Nat.mul_le_mul_right _ (by have := hC_lt w; omega)
    have hBge2 : 2 ≤ 2 ^ B := by
      have : 1 ≤ B := by dsimp only [B]; omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) this
    have hgeom : (2 ^ B - 1) * ∑ w ∈ range (m - 1), (2 ^ B) ^ w = (2 ^ B) ^ (m - 1) - 1 :=
      geom_sum_nat (2 ^ B) (m - 1) (Nat.one_le_two_pow)
    rw [← Finset.mul_sum, hgeom, ← pow_mul, mul_comm B (m - 1)] at hle
    have := Nat.two_pow_pos ((m - 1) * B)
    omega
  rw [hsplit]
  set low := ∑ w ∈ range (m - 1), C w * 2 ^ (w * B)
  set hi := ∑ k ∈ range (m - 1), C (m + k) * 2 ^ (k * B)
  have hpowm : 2 ^ (m * B) = 2 ^ ((m - 1) * B) * 2 ^ B := by
    rw [← pow_add, show (m - 1) * B + B = m * B by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, add_mul, one_mul]]
  have hdiv : (low + C (m - 1) * 2 ^ ((m - 1) * B) + 2 ^ (m * B) * hi) / 2 ^ ((m - 1) * B) =
      C (m - 1) + 2 ^ B * hi := by
    have hrew : low + C (m - 1) * 2 ^ ((m - 1) * B) + 2 ^ (m * B) * hi =
        low + 2 ^ ((m - 1) * B) * (C (m - 1) + 2 ^ B * hi) := by
      rw [hpowm]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hC_lt (m - 1)), hC_mid]

/-- `bcount` belongs to `TCDL` via the `X * U` spaced-bit multiplication construction. -/
theorem bcount_mem_TCDL :
    Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => bcount (v 0)) := by
  have H := hasACDLCore_TCDL
  have hmul : ∀ {q : ℕ} {f g : (Fin q → ℕ) → ℕ},
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } f →
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } g →
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun x => f x * g x) :=
    fun hf hg => (Generated.comp2 (.basic (f := fun v => v 0 * v 1) (Or.inr rfl)) hf hg).of_eq
      fun _ => rfl
  let m : (Fin 1 → ℕ) → ℕ := fun v => ell (v 0)
  have hm : Generated tcdlBase { hasODE2 := true, hasODE3 := true } m := H.ell (.proj 0)
  let B : (Fin 1 → ℕ) → ℕ := fun v => ell (m v) + 1
  have hB : Generated tcdlBase { hasODE2 := true, hasODE3 := true } B := H.add (H.ell hm) (H.one 1)
  let M : (Fin 1 → ℕ) → ℕ := fun v => polyClock 3 (2 * v 0 + 1)
  have hM : Generated tcdlBase { hasODE2 := true, hasODE3 := true } M :=
    H.polyClock_gen 3 (H.binSucc1 (.proj 0))
  have hmB_le : ∀ v, m v * B v ≤ ell (M v) ∧ B v ≤ ell (M v) := fun v => by
    have h1 := ell_polyClock_ge 3 (2 * v 0 + 1)
    have h2 : ell (2 * v 0 + 1) = ell (v 0) + 1 := ell_two_mul_add_one _
    have h3 : ell (m v) ≤ m v := ell_le_iff.mpr Nat.lt_two_pow_self
    dsimp only [B, M, m] at h1 h2 h3 ⊢
    rw [h2] at h1
    have hcube : (ell (v 0) + 1 + 1) ^ 3 =
        (ell (v 0) + 2) * (ell (v 0) + 2) * (ell (v 0) + 2) := by ring
    constructor <;> nlinarith
  have hXbit : Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun z : Fin 2 → ℕ => by
      classical
      exact if (∃ u ≤ ell (z 1),
        (if u < ell (z 1) ∧ z 0 = u * (ell (ell (z 1)) + 1) ∧ bitFun (z 1) u = 1
          then 1 else 0) = 1) then 1 else 0) := by
    have hB3 := H.add (H.ell (H.ell (.proj (p := 3) 2))) (H.one 3)
    have huB := hmul (.proj (p := 3) 0) hB3
    have hc1 := H.ltInd (.proj (p := 3) 0) (H.ell (.proj (p := 3) 2))
    have hc2 := H.eqInd (.proj (p := 3) 1) huB
    have hc3 := H.bitFun_gen (.proj (p := 3) 2) (.proj (p := 3) 0)
    have hP : Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun z : Fin 3 → ℕ =>
        if z 0 < ell (z 2) ∧ z 1 = z 0 * (ell (ell (z 2)) + 1) ∧ bitFun (z 2) (z 0) = 1
          then 1 else 0) :=
      (H.ifNat hc1 (H.zero 3) (H.ifNat hc2 (H.zero 3) hc3)).of_eq fun z => by
        dsimp only [ifNat]
        have hbit := bitFun_le_one (z 2) (z 0)
        by_cases h1 : z 0 < ell (z 2) <;> by_cases h2 : z 1 = z 0 * (ell (ell (z 2)) + 1) <;>
          interval_cases bitFun (z 2) (z 0) <;> simp [h1, h2]
    exact H.boundedExists (.proj 1) hP (fun _ _ => by split_ifs <;> omega)
  have hUbit : Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun z : Fin 2 → ℕ => by
      classical
      exact if (∃ u ≤ ell (z 1),
        (if u < ell (z 1) ∧ z 0 = u * (ell (ell (z 1)) + 1) then 1 else 0) = 1)
        then 1 else 0) := by
    have hB3 := H.add (H.ell (H.ell (.proj (p := 3) 2))) (H.one 3)
    have huB := hmul (.proj (p := 3) 0) hB3
    have hc1 := H.ltInd (.proj (p := 3) 0) (H.ell (.proj (p := 3) 2))
    have hc2 := H.eqInd (.proj (p := 3) 1) huB
    have hP : Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun z : Fin 3 → ℕ =>
        if z 0 < ell (z 2) ∧ z 1 = z 0 * (ell (ell (z 2)) + 1) then 1 else 0) :=
      (H.ifNat hc1 (H.zero 3) hc2).of_eq fun z => by
        dsimp only [ifNat]
        by_cases h1 : z 0 < ell (z 2) <;> by_cases h2 : z 1 = z 0 * (ell (ell (z 2)) + 1) <;>
          simp [h1, h2]
    exact H.boundedExists (.proj 1) hP (fun _ _ => by split_ifs <;> omega)
  have hX := (H.bitReconstruct hM hXbit (fun _ _ => by classical split_ifs <;> omega)).of_eq
    fun v => by
      classical
      change ∑ j ∈ range (ell (M v)),
          (if (∃ u ≤ ell (v 0), (if u < ell (v 0) ∧ j = u * B v ∧ bitFun (v 0) u = 1
            then 1 else 0) = 1) then 1 else 0) * 2 ^ j =
        ∑ u ∈ range (ell (v 0)), bitFun (v 0) u * 2 ^ (u * B v)
      have hBpos : 0 < B v := by dsimp only [B]; omega
      have hterm : ∀ j ∈ range (ell (M v)),
          (if (∃ u ≤ ell (v 0), (if u < ell (v 0) ∧ j = u * B v ∧ bitFun (v 0) u = 1
            then 1 else 0) = 1) then 1 else 0) * 2 ^ j =
          ∑ u ∈ range (ell (v 0)), if j = u * B v then bitFun (v 0) u * 2 ^ (u * B v) else 0 := by
        intro j _
        by_cases hex : ∃ u < ell (v 0), j = u * B v
        · rcases hex with ⟨u₀, hu₀, hju₀⟩
          have huniq : ∀ u, j = u * B v → u = u₀ := fun u heq =>
            Nat.eq_of_mul_eq_mul_right hBpos (heq.symm.trans hju₀)
          rw [Finset.sum_eq_single u₀]
          · rw [ite_eq_left hju₀]
            have hbl := bitFun_le_one (v 0) u₀
            interval_cases hbv : bitFun (v 0) u₀
            · rw [zero_mul, ite_eq_right]
              · simp
              · rintro ⟨u, _, hw⟩
                split_ifs at hw with hc
                have := huniq u hc.2.1; subst this; omega
            · rw [one_mul, ite_eq_left]
              · rw [one_mul, hju₀]
              · exact ⟨u₀, hu₀.le, by simp [hu₀, hju₀, hbv]⟩
          · intro u _ hne; exact ite_eq_right fun h => hne (huniq u h)
          · intro hnot; exact absurd (Finset.mem_range.mpr hu₀) hnot
        · rw [Finset.sum_eq_zero fun u hu => ite_eq_right fun h =>
              hex ⟨u, Finset.mem_range.mp hu, h⟩, ite_eq_right]
          · simp
          · rintro ⟨u, _, hw⟩
            split_ifs at hw with hc
            exact hex ⟨u, hc.1, hc.2.1⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hult : u < ell (v 0) := Finset.mem_range.mp hu
      have hmem : u * B v ∈ range (ell (M v)) := by
        rw [Finset.mem_range]
        have h1 := (hmB_le v).1
        have : u * B v + B v ≤ ell (v 0) * B v := by
          have : (u + 1) * B v ≤ ell (v 0) * B v := Nat.mul_le_mul_right _ hult
          linarith
        dsimp only [m] at h1; omega
      rw [Finset.sum_eq_single (u * B v)]
      · simp
      · intro j _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hmem hnot
  have hU := (H.bitReconstruct hM hUbit (fun _ _ => by classical split_ifs <;> omega)).of_eq
    fun v => by
      classical
      change ∑ j ∈ range (ell (M v)),
          (if (∃ u ≤ ell (v 0), (if u < ell (v 0) ∧ j = u * B v then 1 else 0) = 1)
            then 1 else 0) * 2 ^ j =
        ∑ u ∈ range (ell (v 0)), 2 ^ (u * B v)
      have hBpos : 0 < B v := by dsimp only [B]; omega
      have hterm : ∀ j ∈ range (ell (M v)),
          (if (∃ u ≤ ell (v 0), (if u < ell (v 0) ∧ j = u * B v then 1 else 0) = 1)
            then 1 else 0) * 2 ^ j =
          ∑ u ∈ range (ell (v 0)), if j = u * B v then 2 ^ (u * B v) else 0 := by
        intro j _
        by_cases hex : ∃ u < ell (v 0), j = u * B v
        · rcases hex with ⟨u₀, hu₀, hju₀⟩
          have huniq : ∀ u, j = u * B v → u = u₀ := fun u heq =>
            Nat.eq_of_mul_eq_mul_right hBpos (heq.symm.trans hju₀)
          rw [Finset.sum_eq_single u₀]
          · rw [ite_eq_left hju₀, ite_eq_left]
            · rw [one_mul, hju₀]
            · exact ⟨u₀, hu₀.le, by simp [hu₀, hju₀]⟩
          · intro u _ hne; exact ite_eq_right fun h => hne (huniq u h)
          · intro hnot; exact absurd (Finset.mem_range.mpr hu₀) hnot
        · rw [Finset.sum_eq_zero fun u hu => ite_eq_right fun h =>
              hex ⟨u, Finset.mem_range.mp hu, h⟩, ite_eq_right]
          · simp
          · rintro ⟨u, _, hw⟩
            split_ifs at hw with hc
            exact hex ⟨u, hc.1, hc.2⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hult : u < ell (v 0) := Finset.mem_range.mp hu
      have hmem : u * B v ∈ range (ell (M v)) := by
        rw [Finset.mem_range]
        have h1 := (hmB_le v).1
        have : u * B v + B v ≤ ell (v 0) * B v := by
          have : (u + 1) * B v ≤ ell (v 0) * B v := Nat.mul_le_mul_right _ hult
          linarith
        dsimp only [m] at h1; omega
      rw [Finset.sum_eq_single (u * B v)]
      · simp
      · intro j _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hmem hnot
  have hXU := hmul hX hU
  have hoff := hmul (H.sub hm (H.one 1)) hB
  have hOutBit := H.ifNat (H.ltInd (.proj 0) (Generated.reindex hB Fin.succ)) (H.zero 2)
    (H.bitFun_gen (Generated.reindex hXU Fin.succ)
      (H.add (Generated.reindex hoff Fin.succ) (.proj 0)))
  have hSlice := H.bitReconstruct hM hOutBit (fun j v => by
    dsimp only [ifNat]; split_ifs <;> first | exact Nat.zero_le 1 | exact bitFun_le_one _ _)
  refine (H.ifNat (.proj 0) (H.zero 1) hSlice).of_eq fun v => ?_
  dsimp only [ifNat]
  by_cases hv0 : v 0 = 0
  · rw [ite_eq_left hv0, hv0]; simp [bcount_eq_sum]
  · rw [ite_eq_right hv0]
    have hpos : 0 < v 0 := Nat.pos_of_ne_zero hv0
    have hmain := bcount_eq_spaced_mul_slice (v 0) hpos
    dsimp only at hmain
    set V := (∑ u ∈ range (ell (v 0)), bitFun (v 0) u * 2 ^ (u * B v)) *
      (∑ u ∈ range (ell (v 0)), 2 ^ (u * B v))
    set s := (ell (v 0) - 1) * B v
    have hcut : ∑ j ∈ range (ell (M v)),
        (if (if j < B v then 1 else 0) = 0 then 0 else bitFun V (s + j)) * 2 ^ j =
        ∑ j ∈ range (B v), bitFun (V / 2 ^ s) j * 2 ^ j := by
      have hsub := Finset.sum_subset (Finset.range_mono (hmB_le v).2) (f := fun j =>
        (if (if j < B v then 1 else 0) = 0 then 0 else bitFun V (s + j)) * 2 ^ j)
        (fun j _ hj => by
          have hjge : B v ≤ j := by simp only [Finset.mem_range] at hj; omega
          simp [show ¬j < B v by omega])
      rw [← hsub]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < B v := Finset.mem_range.mp hj
      simp only [hjlt, ↓reduceIte, Nat.one_ne_zero]
      congr 1
      simp only [bitFun, Nat.div_div_eq_div_mul, pow_add]
    have hmod_eq : ∑ j ∈ range (B v), bitFun (V / 2 ^ s) j * 2 ^ j = (V / 2 ^ s) % 2 ^ B v := by
      have hbit_mod : ∀ j ∈ range (B v),
          bitFun (V / 2 ^ s) j = bitFun ((V / 2 ^ s) % 2 ^ B v) j := fun j hj => by
        have hjlt : j < B v := Finset.mem_range.mp hj
        have hdecomp : V / 2 ^ s = (V / 2 ^ s) % 2 ^ B v + 2 ^ B v * (V / 2 ^ s / 2 ^ B v) := by
          have := Nat.div_add_mod (V / 2 ^ s) (2 ^ B v); linarith
        have hpow : 2 ^ B v = 2 ^ j * (2 * 2 ^ (B v - j - 1)) := by
          rw [← pow_succ', ← pow_add, show j + (B v - j - 1 + 1) = B v by omega]
        have hstep : V / 2 ^ s = (V / 2 ^ s) % 2 ^ B v +
            2 ^ j * (2 * (2 ^ (B v - j - 1) * (V / 2 ^ s / 2 ^ B v))) := by
          conv_lhs => rw [hdecomp]
          congr 1
          rw [hpow]; ring
        rw [bitFun, bitFun]
        conv_lhs => rw [hstep]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]
      rw [Finset.sum_congr rfl fun j hj => by rw [hbit_mod j hj]]
      have hlt : (V / 2 ^ s) % 2 ^ B v < 2 ^ B v := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hell : ell ((V / 2 ^ s) % 2 ^ B v) ≤ B v := ell_le_iff.mpr hlt
      conv_rhs => rw [← sum_bitFun_mul_two_pow ((V / 2 ^ s) % 2 ^ B v)]
      exact (Finset.sum_subset (Finset.range_mono hell) fun j _ hj => by
        rw [bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hj; omega),
          zero_mul]).symm
    change ∑ j ∈ range (ell (M v)),
        (if (if j < B v then 1 else 0) = 0 then 0 else bitFun V (s + j)) * 2 ^ j = bcount (v 0)
    rw [hcut, hmod_eq]
    exact hmain

/-- Closure of `TCDL` under `ℓ-ODE₂*`. -/
theorem of_lenODE2Star_TCDL {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated tcdlBase { hasODE2 := true, hasODE3 := true } g)
    (hk : Generated tcdlBase { hasODE2 := true, hasODE3 := true } k)
    (hh : Generated tcdlBase { hasODE2 := true, hasODE3 := true } h)
    (hf : IsLenODE2Star g k (fun x y => h (Fin.cons x y)) f) :
    Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  have H := hasACDLCore_TCDL
  have hk' : Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin (p + 1) → ℕ => k (Fin.tail v)) := Generated.reindex hk Fin.succ
  -- Positive-`k` branch via `ℓ-ODE₂` with masked `h'(t, y) = if k y = 0 then 0 else h(t, y)`.
  have hhMask : Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin (p + 1) → ℕ => if k (Fin.tail v) = 0 then 0 else h v) :=
    H.ifNat hk' (H.zero (p + 1)) hh
  have his2 : IsLenODE2 g k (fun t y => if k y = 0 then 0 else h (Fin.cons t y))
      (lenODE2 g k (fun t y => if k y = 0 then 0 else h (Fin.cons t y))) :=
    ⟨isLenODE2Star_lenODE2 fun t y => by split_ifs <;> [exact Nat.zero_le 1; exact hf.1 t y],
     fun t y h1 hk0 => by
       dsimp only at h1; rw [ite_eq_left hk0] at h1; exact absurd h1 Nat.zero_ne_one⟩
  have hPos := Generated.ode2 rfl hg hk hhMask his2
  -- Zero-`k` branch: `g(y) + bcount(∑_{u < ell x} h(alpha u, y) * 2^u)`.
  have hα : Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun w : Fin (p + 2) → ℕ => alpha (min (w 0) (ell (w 1)))) :=
    (H.sub (H.bexp_gen (.proj 1) (.proj 0)) (H.one (p + 2))).of_eq fun w => by
      by_cases hle : w 0 ≤ ell (w 1)
      · rw [bexp_eq_of_le hle, min_eq_left hle]; rfl
      · rw [bexp_eq_of_lt (by omega), min_eq_right (by omega)]; rfl
  have hhu := Generated.apply_cons hh hα (fun i => .proj i.succ.succ)
  have hvec := H.bitReconstruct (.proj 0) hhu (fun _ _ => hf.1 _ _)
  have hsum := (Generated.comp1 bcount_mem_TCDL hvec).of_eq fun _ => rfl
  have hZero := H.add (Generated.reindex hg Fin.succ) hsum
  refine (H.ifNat hk' hZero hPos).of_eq fun v => ?_
  dsimp only [ifNat]
  rw [hf.eq_lenODE2]
  by_cases hk0 : k (Fin.tail v) = 0
  · rw [ite_eq_left hk0, lenODE2_eq_of_k_zero _ _ _ _ hk0]
    congr 1
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ]
    change bcount (∑ j ∈ range (ell (v 0)),
      h (Fin.cons (alpha (min j (ell (v 0)))) (Fin.tail v)) * 2 ^ j) = _
    rw [bcount_sum_bits _ _ (fun _ _ => hf.1 _ _)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hult : u < ell (v 0) := Finset.mem_range.mp hu
    simp [min_eq_left hult.le]
  · rw [ite_eq_right hk0]
    simp only [lenODE2_eq_sum, hk0, ↓reduceIte]

/-- Closure of `TCDL` under `ℓ-ODE₁*`. -/
theorem of_lenODE1Star_TCDL {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h k : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : Generated tcdlBase { hasODE2 := true, hasODE3 := true } g)
    (hh : Generated tcdlBase { hasODE2 := true, hasODE3 := true } h)
    (hk : Generated tcdlBase { hasODE2 := true, hasODE3 := true } k)
    (hf : IsLenODE1Star g (fun x y => h (Fin.cons x y)) (fun x y => k (Fin.cons x y)) f) :
    Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  have H := hasACDLCore_TCDL
  have hmul : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } a →
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } b →
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun x => a x * b x) :=
    fun ha hb => (Generated.comp2 (.basic (f := fun v => v 0 * v 1) (Or.inr rfl)) ha hb).of_eq
      fun _ => rfl
  have hbcount1 : ∀ {q : ℕ} {a : (Fin q → ℕ) → ℕ},
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } a →
      Generated tcdlBase { hasODE2 := true, hasODE3 := true } (fun x => bcount (a x)) :=
    fun ha => (Generated.comp1 bcount_mem_TCDL ha).of_eq fun _ => rfl
  -- Total exponent `S_tot(x, y) = ∑_{t < ell x} k(α(t), y)`.
  have hα2 : Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun w : Fin (p + 2) → ℕ => alpha (min (w 0) (ell (w 1)))) :=
    (H.sub (H.bexp_gen (.proj 1) (.proj 0)) (H.one (p + 2))).of_eq fun w => by
      by_cases hle : w 0 ≤ ell (w 1)
      · rw [bexp_eq_of_le hle, min_eq_left hle]; rfl
      · rw [bexp_eq_of_lt (by omega), min_eq_right (by omega)]; rfl
  have hkt := Generated.apply_cons hk hα2 (fun i => .proj i.succ.succ)
  have hStot := hbcount1 (H.bitReconstruct (.proj 0) hkt (fun _ _ => hf.2.1 _ _))
  have hStot_eq : ∀ v : Fin (p + 1) → ℕ,
      bcount (∑ t ∈ range (ell (v 0)),
        k (Fin.cons (alpha (min t (ell (v 0)))) (Fin.tail v)) * 2 ^ t) =
      ∑ t ∈ range (ell (v 0)), k (Fin.cons (alpha t) (Fin.tail v)) := fun v => by
    rw [bcount_sum_bits _ _ (fun _ _ => hf.2.1 _ _)]
    exact Finset.sum_congr rfl fun t ht => by
      simp [min_eq_left (Finset.mem_range.mp ht).le]
  have hTerm1 := hmul (H.bexp_gen (.proj 0) hStot) (Generated.reindex hg Fin.succ)
  -- Suffix exponent `S_suf(u, x, y) = ∑_{t ∈ Ico (u + 1) (ell x)} k(α(t), y)`.
  have hα3 : Generated tcdlBase { hasODE2 := true, hasODE3 := true }
      (fun w : Fin (p + 3) → ℕ => alpha (min (w 0) (ell (w 2)))) :=
    (H.sub (H.bexp_gen (.proj 2) (.proj 0)) (H.one (p + 3))).of_eq fun w => by
      by_cases hle : w 0 ≤ ell (w 2)
      · rw [bexp_eq_of_le hle, min_eq_left hle]; rfl
      · rw [bexp_eq_of_lt (by omega), min_eq_right (by omega)]; rfl
  have hkt3 := Generated.apply_cons hk hα3 (fun i => .proj i.succ.succ.succ)
  have hktMask := H.ifNat (H.ltInd (.proj 1) (.proj 0)) (H.zero (p + 3)) hkt3
  have hSsuf := hbcount1 (H.bitReconstruct (.proj 1) hktMask (fun t ux => by
    dsimp only [ifNat]; split_ifs <;> first | exact Nat.zero_le 1 | exact hf.2.1 _ _))
  have hSsuf_eq : ∀ u (v : Fin (p + 1) → ℕ),
      bcount (∑ t ∈ range (ell (v 0)),
        (if (if u < t then 1 else 0) = 0 then 0 else
          k (Fin.cons (alpha (min t (ell (v 0)))) (Fin.tail v))) * 2 ^ t) =
      ∑ t ∈ Ico (u + 1) (ell (v 0)), k (Fin.cons (alpha t) (Fin.tail v)) := fun u v => by
    rw [bcount_sum_bits _ _ (fun _ _ => by
      split_ifs <;> first | exact Nat.zero_le 1 | exact hf.2.1 _ _)]
    have hsub : Ico (u + 1) (ell (v 0)) ⊆ range (ell (v 0)) := fun t ht =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have h1 := Finset.mem_Ico.mp ht
      simp [show u < t by omega, min_eq_left h1.2.le]
    · intro t ht hnot
      have htlt : t < ell (v 0) := Finset.mem_range.mp ht
      have hle : ¬u < t := fun h => hnot (Finset.mem_Ico.mpr ⟨by omega, htlt⟩)
      simp [hle]
  have hhu := Generated.apply_cons hh hα2 (fun i => .proj i.succ.succ)
  have hTerm2 := weightedBitSum_of_bcount H bcount_mem_TCDL (.proj 0) (.proj 0)
    (H.ell (.proj 0)) (H.ell (.proj 0)) hhu hSsuf (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => hf.1 _ _)
    (fun u v _ => by
      simp only [ifNat, Fin.cons_zero, Fin.cons_succ]
      change bcount (∑ t ∈ range (ell (v 0)),
        (if (if u < t then 1 else 0) = 0 then 0 else
          k (Fin.cons (alpha (min t (ell (v 0)))) (Fin.tail v))) * 2 ^ t) ≤ ell (v 0)
      rw [hSsuf_eq u v]
      calc ∑ t ∈ Ico (u + 1) (ell (v 0)), k (Fin.cons (alpha t) (Fin.tail v))
          ≤ ∑ _t ∈ Ico (u + 1) (ell (v 0)), 1 := Finset.sum_le_sum fun t _ => hf.2.1 _ _
        _ ≤ ell (v 0) := by simp)
  refine (H.add hTerm1 hTerm2).of_eq fun v => ?_
  rw [hf.eq_lenODE1Star, lenODE1Star_eq_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Fin.cons_zero, Fin.cons_succ]
    change bexp (v 0) (bcount (∑ t ∈ range (ell (v 0)),
      k (Fin.cons (alpha (min t (ell (v 0)))) (Fin.tail v)) * 2 ^ t)) * g (Fin.tail v) = _
    rw [hStot_eq v]
    have hle : ∑ t ∈ range (ell (v 0)), k (Fin.cons (alpha t) (Fin.tail v)) ≤ ell (v 0) := by
      calc ∑ t ∈ range (ell (v 0)), k (Fin.cons (alpha t) (Fin.tail v))
          ≤ ∑ _t ∈ range (ell (v 0)), 1 := Finset.sum_le_sum fun t _ => hf.2.1 _ _
        _ = ell (v 0) := by simp
    rw [bexp_eq_of_le hle, prod_one_add_eq_two_pow_sum _ _ (fun t _ => hf.2.1 _ _)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hult : u < ell (v 0) := Finset.mem_range.mp hu
    simp only [ifNat, Fin.cons_zero, Fin.cons_succ]
    change h (Fin.cons (alpha (min u (ell (v 0)))) (Fin.tail v)) *
        2 ^ bcount (∑ t ∈ range (ell (v 0)),
          (if (if u < t then 1 else 0) = 0 then 0 else
            k (Fin.cons (alpha (min t (ell (v 0)))) (Fin.tail v))) * 2 ^ t) = _
    rw [min_eq_left hult.le, hSsuf_eq u v,
      prod_one_add_eq_two_pow_sum _ _ (fun t _ => hf.2.1 _ _), mul_comm]

/-! ### Exact equalities `TCDL = TCDLStar = TCDL1Star = CloteTC0` -/

theorem tcdlStar_eq_tcdl : TCDLStar = TCDL := by
  refine funcClass_ext ?_ ?_
  · intro p f hf
    induction hf with
    | @basic p f h => exact .basic (hasACDLCore_TCDL.hasBase p h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact Generated.ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star _ _ _ _ his ihg ihk ihh => exact of_lenODE2Star_TCDL ihg ihk ihh his
    | ode1Star h => simp at h
  · rw [tcdl_eq_cloteTC0]
    intro p f hf
    induction hf with
    | @basic p f h =>
      match p with
      | 0 | 1 => exact hasACDLCore_TCDLStar.cloteA0_subset _ (.basic h)
      | 2 =>
        rcases h with h0 | rfl
        · exact hasACDLCore_TCDLStar.cloteA0_subset 2 (.basic h0)
        · exact mul_of_bcount hasACDLCore_TCDLStar bcount_mem_TCDLStar
      | _ + 3 => exact hasACDLCore_TCDLStar.cloteA0_subset _ (.basic h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn _ _ _ _ his ihg ih0 ih1 => exact hasACDLCore_TCDLStar.of_crn ihg ih0 ih1 his
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 h => simp at h
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h

theorem tcdl1Star_eq_tcdl : TCDL1Star = TCDL := by
  refine funcClass_ext ?_ ?_
  · intro p f hf
    induction hf with
    | @basic p f h =>
      match p with
      | 0 | 1 => exact .basic (hasACDLCore_TCDL.hasBase _ h)
      | 2 =>
        rcases h with h0 | rfl
        · exact .basic (hasACDLCore_TCDL.hasBase 2 h0)
        · exact hasACDLCore_TCDL.smash_base
      | _ + 3 => exact .basic (hasACDLCore_TCDL.hasBase _ h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact Generated.ode3 rfl ihg his
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star _ _ _ _ his ihg ihh ihk => exact of_lenODE1Star_TCDL ihg ihh ihk his
  · rw [tcdl_eq_cloteTC0]
    intro p f hf
    induction hf with
    | @basic p f h =>
      match p with
      | 0 | 1 => exact hasACDLCore_TCDL1Star.cloteA0_subset _ (.basic h)
      | 2 =>
        rcases h with h0 | rfl
        · exact hasACDLCore_TCDL1Star.cloteA0_subset 2 (.basic h0)
        · exact mul_of_bcount hasACDLCore_TCDL1Star bcount_mem_TCDL1Star
      | _ + 3 => exact hasACDLCore_TCDL1Star.cloteA0_subset _ (.basic h)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn _ _ _ _ his ihg ih0 ih1 => exact hasACDLCore_TCDL1Star.of_crn ihg ih0 ih1 his
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 h => simp at h
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h

theorem tcdlStar_eq_cloteTC0 : TCDLStar = CloteTC0 :=
  tcdlStar_eq_tcdl.trans tcdl_eq_cloteTC0

theorem tcdl1Star_eq_cloteTC0 : TCDL1Star = CloteTC0 :=
  tcdl1Star_eq_tcdl.trans tcdl_eq_cloteTC0

end Papers.arxiv_2508_19392
