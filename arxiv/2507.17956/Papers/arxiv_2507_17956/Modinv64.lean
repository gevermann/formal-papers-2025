module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell O'Connor, Andrew Poelstra, "Formal
   Verification of the Safegcd Implementation", arXiv:2507.17956,
   https://arxiv.org/abs/2507.17956. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Heap
public import Mathlib.Algebra.Prime.Defs
public import Papers.arxiv_2507_17956.Defs
public import Papers.arxiv_2507_17956.Divsteps62
public import Papers.arxiv_2507_17956.Safegcd
public import Papers.arxiv_2507_17956.Signed62
public import Papers.arxiv_2507_17956.Termination

import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Verification of `secp256k1_modinv64_var`

This module formalizes and verifies the top-level variable-time modular inversion function
`secp256k1_modinv64_var` from Section 7 (Figure 10, Footnote 4), Section 7.1 (Figure 11),
Section 8, and Appendix B (Figure 14) of *Formal Verification of the Safegcd Implementation*
(`arXiv:2507.17956`).

## Main definitions

* `Modinv64LoopState`: mutable loop state `(d, e, f, g, len, eta, batches)` of Figure 14.
* `modinv64VarLoop`, `modinv64Var`: faithful model of `secp256k1_modinv64_var` (Figure 14).
* `signed62Assertion`, `modinfoAssertion`, `modinv64VarMem`: finite-footprint separation-logic
  memory predicates and heap transition for `secp256k1_modinv64_var` using
  `Cslib.WordRAM.HeapAssertion`.
* `secp256k1Prime`: the secp256k1 field prime `2^256 - 2^32 - 977`.

## Main results

* `modinv64Var_correct_coprime`: functional correctness for any odd modulus `1 < m < 2^256` and
  `0 ≤ x < m` with `Int.gcd x m = 1 ∨ x = 0`, including termination in at most `12` batches
  (`VERIFY_CHECK(++i < 12)`) and all Figure 14 `VERIFY_CHECK` range/post-loop invariants
  (Footnote 4).
* `modinv64Var_correct_prime`: functional correctness for any odd prime modulus `m < 2^256` and
  `0 ≤ x < m`, derived directly from `modinv64Var_correct_coprime` (Figure 10, Footnote 4).
* `modinv64Var_sep_spec_coprime`, `modinv64Var_sep_spec_prime`: framed separation-logic Hoare
  specifications over `Cslib.WordRAM.HeapAssertion` matching Figure 10.
* `secp256k1Prime_in_domain`, `divsteps62Var_spec_witness`, `modinv64Var_sep_spec_prime_witness`:
  non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2507_17956

/-! ### Top-Level `secp256k1_modinv64_var` Model (Figure 14) -/

/-- Mutable loop state of `secp256k1_modinv64_var` (Figure 14, lines 617–627). -/
@[ext]
structure Modinv64LoopState where
  /-- Current Bézout coefficient `d` (5 limbs). -/
  d : Signed62
  /-- Current Bézout coefficient `e` (5 limbs). -/
  e : Signed62
  /-- Current odd value `f` (`len` active limbs). -/
  f : Signed62
  /-- Current value `g` (`len` active limbs). -/
  g : Signed62
  /-- Active limb count `len` (`1 ≤ len ≤ 5`). -/
  len : ℕ
  /-- Negated transition counter `eta = -delta`. -/
  eta : BitVec 64
  /-- Completed batch counter `i` (`VERIFY_CHECK(++i < 12)`). -/
  batches : ℕ

/-- Bounded-fuel main loop of `secp256k1_modinv64_var` (Figure 14, lines 629–672). -/
def modinv64VarLoop : ℕ → Modinfo → Modinv64LoopState → Modinv64LoopState
  | 0, _, s => s
  | fuel + 1, modinfo, s =>
    let res62 := divsteps62Var s.eta (s.f.v 0) (s.g.v 0)
    let eta' := res62.1
    let t := res62.2
    let de' := updateDe62 s.d s.e t modinfo
    let fg' := updateFg62Var s.len s.f s.g t
    if isZeroSigned62 s.len fg'.2 then
      { d := de'.1, e := de'.2, f := fg'.1, g := fg'.2,
        len := s.len, eta := eta', batches := s.batches }
    else
      let shrunk := shrinkSigned62Step s.len fg'.1 fg'.2
      modinv64VarLoop fuel modinfo
        { d := de'.1, e := de'.2, f := shrunk.2.1, g := shrunk.2.2,
          len := shrunk.1, eta := eta', batches := s.batches + 1 }

/-- Faithful model of `secp256k1_modinv64_var` (Figure 14, lines 615–689), running at most `12`
batches of `62` divsteps (`744` total) and normalizing `d` into `[0, m)`. -/
def modinv64Var (x : Signed62) (modinfo : Modinfo) : Signed62 :=
  let s0 : Modinv64LoopState :=
    { d := signed62Zero, e := signed62One, f := modinfo.modulus, g := x,
      len := 5, eta := BitVec.ofInt 64 (-1), batches := 0 }
  let sOut := modinv64VarLoop 12 modinfo s0
  let sign : BitVec 64 :=
    if h : 1 ≤ sOut.len ∧ sOut.len ≤ 5 then sOut.f.v ⟨sOut.len - 1, by omega⟩ else 0#64
  normalize62 sOut.d sign modinfo

/-! ### Loop Invariant and Verification of Figure 14 -/

private theorem pow256_lt_pow311' : (2 ^ 256 : ℤ) < (2 ^ (63 + 62 * 4) : ℤ) :=
  pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem cancel_pow62_modEq {m a b : ℤ} (hm_odd : Odd m)
    (h : (2 ^ 62 : ℤ) * a ≡ (2 ^ 62 : ℤ) * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have hdvd : m ∣ (2 ^ 62 : ℤ) * (b - a) := by
    convert h using 1; ring
  have hnat : m.natAbs ∣ 2 ^ 62 * (b - a).natAbs := by
    have h1 : m.natAbs ∣ ((2 ^ 62 : ℤ) * (b - a)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime m.natAbs (2 ^ 62) := by
    have hmod2 : m.natAbs % 2 = 1 := by rcases hm_odd with ⟨k, rfl⟩; omega
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hmod2)).pow_right 62
  exact Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_left hnat)

/-- Loop invariant at entry to iteration `s.batches` of `secp256k1_modinv64_var` (Figure 14). -/
structure Modinv64LoopInv (m x : ℤ) (s : Modinv64LoopState) : Prop where
  /-- Fewer than `12` batches have completed so far. -/
  batches_lt : s.batches < 12
  /-- `d` is canonical of length `5`. -/
  d_can : s.d.IsCanonical 5
  /-- `e` is canonical of length `5`. -/
  e_can : s.e.IsCanonical 5
  /-- `f` is canonical of length `s.len`. -/
  f_can : s.f.IsCanonical s.len
  /-- `g` is canonical of length `s.len`. -/
  g_can : s.g.IsCanonical s.len
  /-- `eta` matches the abstract `62 * s.batches`-step divstep state. -/
  eta_eq : s.eta = BitVec.ofInt 64 (divstepN (62 * s.batches) ⟨1, m, x⟩).eta
  /-- `f` matches the abstract `62 * s.batches`-step divstep state. -/
  f_eq : evalSigned62 s.len s.f = (divstepN (62 * s.batches) ⟨1, m, x⟩).f
  /-- `g` matches the abstract `62 * s.batches`-step divstep state. -/
  g_eq : evalSigned62 s.len s.g = (divstepN (62 * s.batches) ⟨1, m, x⟩).g
  /-- Range `-2m < d < m`. -/
  d_lo : -2 * m < evalSigned62 5 s.d
  /-- Upper range `d < m`. -/
  d_hi : evalSigned62 5 s.d < m
  /-- Range `-2m < e < m`. -/
  e_lo : -2 * m < evalSigned62 5 s.e
  /-- Upper range `e < m`. -/
  e_hi : evalSigned62 5 s.e < m
  /-- Modular invariant `d * x ≡ f [ZMOD m]`. -/
  d_mod : evalSigned62 5 s.d * x ≡ evalSigned62 s.len s.f [ZMOD m]
  /-- Modular invariant `e * x ≡ g [ZMOD m]`. -/
  e_mod : evalSigned62 5 s.e * x ≡ evalSigned62 s.len s.g [ZMOD m]
  /-- Zero-input preservation: `x = 0 → d = 0`. -/
  d_zero_of_x_zero : x = 0 → evalSigned62 5 s.d = 0
  /-- Figure 14 `VERIFY_CHECK`: `-m < f ≤ m`. -/
  f_lo : -m < evalSigned62 s.len s.f
  /-- Figure 14 `VERIFY_CHECK`: `f ≤ m`. -/
  f_hi : evalSigned62 s.len s.f ≤ m
  /-- Figure 14 `VERIFY_CHECK`: `-m < g < m`. -/
  g_lo : -m < evalSigned62 s.len s.g
  /-- Figure 14 `VERIFY_CHECK`: `g < m`. -/
  g_hi : evalSigned62 s.len s.g < m

private theorem modinv64VarLoop_correct :
    ∀ (fuel : ℕ) {m x : ℤ} {s : Modinv64LoopState},
      Odd m → 1 < m → m < 2 ^ 256 → 0 ≤ x → x < m →
      Modinv64LoopInv m x s → s.batches + fuel = 12 →
      let sOut := modinv64VarLoop fuel (makeModinfo m) s
      sOut.batches < 12 ∧
      sOut.d.IsCanonical 5 ∧ sOut.f.IsCanonical sOut.len ∧ sOut.g.IsCanonical sOut.len ∧
      evalSigned62 sOut.len sOut.g = 0 ∧
      evalSigned62 sOut.len sOut.f = (divstepN (62 * (sOut.batches + 1)) ⟨1, m, x⟩).f ∧
      evalSigned62 sOut.len sOut.g = (divstepN (62 * (sOut.batches + 1)) ⟨1, m, x⟩).g ∧
      -2 * m < evalSigned62 5 sOut.d ∧ evalSigned62 5 sOut.d < m ∧
      evalSigned62 5 sOut.d * x ≡ evalSigned62 sOut.len sOut.f [ZMOD m] ∧
      (x = 0 → evalSigned62 5 sOut.d = 0)
  | 0, _, _, _, _, _, _, _, _, hinv, hfuel => by
    have := hinv.batches_lt
    omega
  | fuel + 1, m, x, s, hm_odd, hm1, hm256, hx0, hxm, hinv, hfuel => by
    set st : DivstepState := divstepN (62 * s.batches) ⟨1, m, x⟩
    have hm0 : 0 < m := by linarith
    have hf_odd : Odd st.f := divstepN_odd_f (62 * s.batches) hm_odd
    have heta_bnd : |st.eta| ≤ 683 := by
      have h := divstepN_eta_abs_le (62 * s.batches) ⟨1, m, x⟩
      have h1 : |({ delta := 1, f := m, g := x } : DivstepState).eta| = 1 := by
        simp [DivstepState.eta_eq]
      rw [h1] at h
      have hblt : s.batches ≤ 11 := by have := hinv.batches_lt; omega
      have hcast : ((62 * s.batches : ℕ) : ℤ) ≤ 682 := by omega
      linarith
    -- Link bottom 62-bit limbs `(s.f.v 0, s.g.v 0)` to full state `st` via locality theorem.
    set st0 : DivstepState := ⟨st.delta, (s.f.v 0).toInt, (s.g.v 0).toInt⟩
    have hf0_mod : st0.f ≡ st.f [ZMOD (2 ^ 62 : ℤ)] := by
      dsimp only [st0]
      rw [← hinv.f_eq]
      exact signed62_v0_modEq hinv.f_can.one_le hinv.f_can.le_five s.f
    have hg0_mod : st0.g ≡ st.g [ZMOD (2 ^ 62 : ℤ)] := by
      dsimp only [st0]
      rw [← hinv.g_eq]
      exact signed62_v0_modEq hinv.g_can.one_le hinv.g_can.le_five s.g
    have hf0_odd : Odd st0.f := by
      have h2dvd : (2 : ℤ) ∣ (2 ^ 62 : ℤ) := ⟨2 ^ 61, by ring⟩
      have h2 : st0.f ≡ st.f [ZMOD 2] := Int.ModEq.of_dvd h2dvd hf0_mod
      rw [Int.odd_iff] at hf_odd ⊢
      have : st0.f % 2 = st.f % 2 := h2
      omega
    have hloc := transN_congr_mod_pow (n := 62) (k := 62) le_rfl (s₁ := st0) (s₂ := st)
      rfl hf0_odd hf0_mod hg0_mod
    have hspec62 := divsteps62Var_spec (st := st0) hf0_odd (by simpa [st0] using heta_bnd)
    have hfv0 : BitVec.ofInt 64 st0.f = s.f.v 0 := BitVec.ofInt_toInt
    have hgv0 : BitVec.ofInt 64 st0.g = s.g.v 0 := BitVec.ofInt_toInt
    have heta_eq0 : BitVec.ofInt 64 st0.eta = s.eta := by
      rw [hinv.eta_eq, DivstepState.eta_eq, DivstepState.eta_eq]
    rw [heta_eq0, hfv0, hgv0] at hspec62
    set res62 := divsteps62Var s.eta (s.f.v 0) (s.g.v 0)
    have ht_eq : res62.2 = transN 62 st := hspec62.2.2.1.trans hloc.1
    have heta'_eq : res62.1 = BitVec.ofInt 64 (divstepN (62 * (s.batches + 1)) ⟨1, m, x⟩).eta := by
      have h1 : res62.1 = BitVec.ofInt 64 (divstepN 62 st0).eta := hspec62.1
      have h2 : (divstepN 62 st0).eta = (divstepN 62 st).eta := by
        rw [DivstepState.eta_eq, DivstepState.eta_eq, hloc.2.1]
      have h3 : divstepN 62 st = divstepN (62 * (s.batches + 1)) ⟨1, m, x⟩ := by
        dsimp only [st]
        rw [← divstepN_add]
        congr 1
      rw [h1, h2, h3]
    -- Apply `updateDe62_spec` and `updateFg62Var_spec`.
    obtain ⟨hl1_uv, hl1_qr, _⟩ := transN_l1_bounds 62 st
    have hde := updateDe62_spec hm_odd hm0 hm256 hinv.d_can hinv.e_can
      (ht_eq ▸ hl1_uv) (ht_eq ▸ hl1_qr) hinv.d_lo hinv.d_hi hinv.e_lo hinv.e_hi
    set de' := updateDe62 s.d s.e res62.2 (makeModinfo m)
    obtain ⟨hd'_can, he'_can, hd'_lo, hd'_hi, he'_lo, he'_hi, hd'_mod_raw, he'_mod_raw,
      hd'_zero⟩ := hde
    have hfg := updateFg62Var_spec hinv.f_can hinv.g_can hinv.f_eq.symm hinv.g_eq.symm hf_odd
    set fg' := updateFg62Var s.len s.f s.g res62.2
    have hfg_eq : fg' = updateFg62Var s.len s.f s.g (transN 62 st) := by
      dsimp only [fg']; rw [ht_eq]
    rw [← hfg_eq] at hfg
    obtain ⟨hf'_can, hg'_can, hf'_ev0, hg'_ev0⟩ := hfg
    have hst_next : divstepN 62 st = divstepN (62 * (s.batches + 1)) ⟨1, m, x⟩ := by
      dsimp only [st]; rw [← divstepN_add]; congr 1
    have hf'_ev : evalSigned62 s.len fg'.1 = (divstepN (62 * (s.batches + 1)) ⟨1, m, x⟩).f :=
      hf'_ev0.trans (congrArg DivstepState.f hst_next)
    have hg'_ev : evalSigned62 s.len fg'.2 = (divstepN (62 * (s.batches + 1)) ⟨1, m, x⟩).g :=
      hg'_ev0.trans (congrArg DivstepState.g hst_next)
    -- Modular invariants `d' * x ≡ f' [ZMOD m]` and `e' * x ≡ g' [ZMOD m]`.
    obtain ⟨happ_f, happ_g⟩ := transN_apply 62 hf_odd
    have hd'_mod : evalSigned62 5 de'.1 * x ≡ evalSigned62 s.len fg'.1 [ZMOD m] := by
      apply cancel_pow62_modEq hm_odd
      rw [← mul_assoc]
      have h1 : (2 ^ 62 : ℤ) * evalSigned62 5 de'.1 * x ≡
          (res62.2.u * evalSigned62 5 s.d + res62.2.v * evalSigned62 5 s.e) * x [ZMOD m] :=
        Int.ModEq.mul_right x hd'_mod_raw
      have h2 : (res62.2.u * evalSigned62 5 s.d + res62.2.v * evalSigned62 5 s.e) * x ≡
          res62.2.u * evalSigned62 s.len s.f + res62.2.v * evalSigned62 s.len s.g [ZMOD m] := by
        have ha : res62.2.u * (evalSigned62 5 s.d * x) ≡
            res62.2.u * evalSigned62 s.len s.f [ZMOD m] := Int.ModEq.mul_left _ hinv.d_mod
        have hb : res62.2.v * (evalSigned62 5 s.e * x) ≡
            res62.2.v * evalSigned62 s.len s.g [ZMOD m] := Int.ModEq.mul_left _ hinv.e_mod
        convert ha.add hb using 1; ring
      have h3 : res62.2.u * evalSigned62 s.len s.f + res62.2.v * evalSigned62 s.len s.g =
          (2 ^ 62 : ℤ) * evalSigned62 s.len fg'.1 := by
        rw [ht_eq, hinv.f_eq, hinv.g_eq, happ_f, hf'_ev0]
      exact (h1.trans h2).trans (by rw [h3])
    have he'_mod : evalSigned62 5 de'.2 * x ≡ evalSigned62 s.len fg'.2 [ZMOD m] := by
      apply cancel_pow62_modEq hm_odd
      rw [← mul_assoc]
      have h1 : (2 ^ 62 : ℤ) * evalSigned62 5 de'.2 * x ≡
          (res62.2.q * evalSigned62 5 s.d + res62.2.r * evalSigned62 5 s.e) * x [ZMOD m] :=
        Int.ModEq.mul_right x he'_mod_raw
      have h2 : (res62.2.q * evalSigned62 5 s.d + res62.2.r * evalSigned62 5 s.e) * x ≡
          res62.2.q * evalSigned62 s.len s.f + res62.2.r * evalSigned62 s.len s.g [ZMOD m] := by
        have ha : res62.2.q * (evalSigned62 5 s.d * x) ≡
            res62.2.q * evalSigned62 s.len s.f [ZMOD m] := Int.ModEq.mul_left _ hinv.d_mod
        have hb : res62.2.r * (evalSigned62 5 s.e * x) ≡
            res62.2.r * evalSigned62 s.len s.g [ZMOD m] := Int.ModEq.mul_left _ hinv.e_mod
        convert ha.add hb using 1; ring
      have h3 : res62.2.q * evalSigned62 s.len s.f + res62.2.r * evalSigned62 s.len s.g =
          (2 ^ 62 : ℤ) * evalSigned62 s.len fg'.2 := by
        rw [ht_eq, hinv.f_eq, hinv.g_eq, happ_g, hg'_ev0]
      exact (h1.trans h2).trans (by rw [h3])
    have hd'_zero_x : x = 0 → evalSigned62 5 de'.1 = 0 := by
      intro hx
      have hstg : st.g = 0 := by
        dsimp only [st]
        rw [hx]
        exact congrArg DivstepState.g (divstepN_of_g_eq_zero (62 * s.batches) (s := ⟨1, m, 0⟩) rfl)
      have htr0 : transN 62 st = ⟨2 ^ 62, 0, 0, 1⟩ :=
        (divstepN_of_dvd_g 62 (by rw [hstg]; exact dvd_zero _)).2
      have hv0 : res62.2.v = 0 := by rw [ht_eq, htr0]
      exact hd'_zero (hinv.d_zero_of_x_zero hx) hv0
    -- Modular range invariant (Figure 14 lines 667–670).
    obtain ⟨hf'_lo, hf'_hi, hg'_lo, hg'_hi⟩ :=
      divstepN_preserves_mod_range 62 hm0 hf_odd
        (hinv.f_eq ▸ hinv.f_lo) (hinv.f_eq ▸ hinv.f_hi)
        (hinv.g_eq ▸ hinv.g_lo) (hinv.g_eq ▸ hinv.g_hi)
    -- Step the `modinv64VarLoop` definition.
    dsimp only [modinv64VarLoop]
    split_ifs with hzero
    · have hg_zero : evalSigned62 s.len fg'.2 = 0 := (isZeroSigned62_iff hg'_can).mp hzero
      exact ⟨hinv.batches_lt, hd'_can, hf'_can, hg'_can, hg_zero, hf'_ev, hg'_ev,
        hd'_lo, hd'_hi, hd'_mod, hd'_zero_x⟩
    · have hg_ne : evalSigned62 s.len fg'.2 ≠ 0 := by
        intro h0
        exact hzero ((isZeroSigned62_iff hg'_can).mpr h0)
      have hbatches_lt : s.batches + 1 < 12 := by
        by_contra hge
        have heq12 : s.batches + 1 = 12 := by have := hinv.batches_lt; omega
        have h744 : 62 * (s.batches + 1) = 744 := by omega
        have hm_abs : |m| < 2 ^ 256 := abs_lt.mpr ⟨by linarith, hm256⟩
        have hx_abs : |x| < 2 ^ 256 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hterm := divstep_terminates_744 hm_odd hm_abs hx_abs
        rw [← h744, ← hg'_ev] at hterm
        exact hg_ne hterm
      obtain ⟨_, _, _, hf''_can, hg''_can, hf''_ev, hg''_ev, _, _, _, _⟩ :=
        shrinkSigned62Step_spec hf'_can hg'_can
      set shrunk := shrinkSigned62Step s.len fg'.1 fg'.2
      have hinv_next : Modinv64LoopInv m x
          { d := de'.1, e := de'.2, f := shrunk.2.1, g := shrunk.2.2,
            len := shrunk.1, eta := res62.1, batches := s.batches + 1 } :=
        { batches_lt := hbatches_lt
          d_can := hd'_can
          e_can := he'_can
          f_can := hf''_can
          g_can := hg''_can
          eta_eq := heta'_eq
          f_eq := hf''_ev.trans hf'_ev
          g_eq := hg''_ev.trans hg'_ev
          d_lo := hd'_lo
          d_hi := hd'_hi
          e_lo := he'_lo
          e_hi := he'_hi
          d_mod := by rw [hf''_ev]; exact hd'_mod
          e_mod := by rw [hg''_ev]; exact he'_mod
          d_zero_of_x_zero := hd'_zero_x
          f_lo := by rw [hf''_ev, hf'_ev0]; exact hf'_lo
          f_hi := by rw [hf''_ev, hf'_ev0]; exact hf'_hi
          g_lo := by rw [hg''_ev, hg'_ev0]; exact hg'_lo
          g_hi := by rw [hg''_ev, hg'_ev0]; exact hg'_hi }
      exact modinv64VarLoop_correct fuel hm_odd hm1 hm256 hx0 hxm hinv_next
        (show s.batches + 1 + fuel = 12 by omega)

/-- Functional correctness of `secp256k1_modinv64_var` under the general coprime-or-zero
precondition (Footnote 4, Figure 14): for every odd modulus `1 < m < 2^256` and every `0 ≤ x < m`
with `Int.gcd x m = 1 ∨ x = 0`, `modinv64Var (Signed62.ofInt 5 x) (makeModinfo m)` returns the
exact canonical 5-limb `Signed62` encoding of `modInv x m`. -/
theorem modinv64Var_correct_coprime {m x : ℤ}
    (hm_odd : Odd m) (hm1 : 1 < m) (hm256 : m < 2 ^ 256)
    (hx0 : 0 ≤ x) (hxm : x < m) (hcop : Int.gcd x m = 1 ∨ x = 0) :
    modinv64Var (Signed62.ofInt 5 x) (makeModinfo m) = Signed62.ofInt 5 (modInv x m) := by
  have hm0 : 0 < m := by linarith
  have hm_lo311 : -(2 ^ (63 + 62 * (5 - 1)) : ℤ) ≤ m :=
    le_trans (neg_le_neg (le_of_lt pow256_lt_pow311')) (by linarith)
  have hm_hi311 : m < (2 ^ (63 + 62 * (5 - 1)) : ℤ) := lt_trans hm256 pow256_lt_pow311'
  have hx_lo311 : -(2 ^ (63 + 62 * (5 - 1)) : ℤ) ≤ x :=
    le_trans (neg_le_neg (le_of_lt pow256_lt_pow311')) (by linarith)
  have hx_hi311 : x < (2 ^ (63 + 62 * (5 - 1)) : ℤ) :=
    lt_trans (lt_trans hxm hm256) pow256_lt_pow311'
  have hm_ev : evalSigned62 5 (makeModinfo m).modulus = m := by
    rw [makeModinfo_modulus]
    exact evalSigned62_ofInt (by norm_num) le_rfl hm_lo311 hm_hi311
  have hx_ev : evalSigned62 5 (Signed62.ofInt 5 x) = x :=
    evalSigned62_ofInt (by norm_num) le_rfl hx_lo311 hx_hi311
  have hinit : Modinv64LoopInv m x
      { d := signed62Zero, e := signed62One, f := (makeModinfo m).modulus,
        g := Signed62.ofInt 5 x, len := 5, eta := BitVec.ofInt 64 (-1), batches := 0 } :=
    { batches_lt := by norm_num
      d_can := signed62Zero_spec.1
      e_can := signed62One_spec.1
      f_can := by rw [makeModinfo_modulus]; exact isCanonical_ofInt (by norm_num) le_rfl m
      g_can := isCanonical_ofInt (by norm_num) le_rfl x
      eta_eq := by simp [DivstepState.eta_eq]
      f_eq := by simpa using hm_ev
      g_eq := by simpa using hx_ev
      d_lo := by rw [signed62Zero_spec.2]; linarith
      d_hi := by rw [signed62Zero_spec.2]; linarith
      e_lo := by rw [signed62One_spec.2]; linarith
      e_hi := by rw [signed62One_spec.2]; linarith
      d_mod := by
        rw [signed62Zero_spec.2, hm_ev, zero_mul]
        exact (Int.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      e_mod := by rw [signed62One_spec.2, hx_ev, one_mul]
      d_zero_of_x_zero := fun _ => signed62Zero_spec.2
      f_lo := by rw [hm_ev]; linarith
      f_hi := by rw [hm_ev]
      g_lo := by rw [hx_ev]; linarith
      g_hi := by rw [hx_ev]; exact hxm }
  set s0 : Modinv64LoopState :=
    { d := signed62Zero, e := signed62One, f := (makeModinfo m).modulus,
      g := Signed62.ofInt 5 x, len := 5, eta := BitVec.ofInt 64 (-1), batches := 0 }
  set sOut := modinv64VarLoop 12 (makeModinfo m) s0
  obtain ⟨_, hd_can, hf_can, _, hg_zero, hf_ev, hg_ev, hd_lo, hd_hi, hd_mod, hd_zero⟩ :=
    modinv64VarLoop_correct 12 hm_odd hm1 hm256 hx0 hxm hinit rfl
  have hlen_ok : 1 ≤ sOut.len ∧ sOut.len ≤ 5 := ⟨hf_can.one_le, hf_can.le_five⟩
  set sign : BitVec 64 := sOut.f.v ⟨sOut.len - 1, by omega⟩
  have hmodinv_eq : modinv64Var (Signed62.ofInt 5 x) (makeModinfo m) =
      normalize62 sOut.d sign (makeModinfo m) := by
    change normalize62 sOut.d
      (if h : 1 ≤ sOut.len ∧ sOut.len ≤ 5 then sOut.f.v ⟨sOut.len - 1, by omega⟩ else 0#64)
      (makeModinfo m) = _
    split_ifs
    rfl
  obtain ⟨hout_can, hout0, houtm, hout_mod, hout_zero⟩ :=
    normalize62_spec hm0 hm256 hd_lo hd_hi (sign := sign)
  rw [hmodinv_eq, signed62_eq_ofInt_of_canonical hout_can]
  congr 1
  rcases hcop with hgcd | rfl
  · -- Coprime case: `|f| = gcd(m, x) = 1`, so `normalize62` outputs `modInv x m`.
    have hnatAbs_f : (divstepN (62 * (sOut.batches + 1)) ⟨1, m, x⟩).f.natAbs = Int.gcd m x :=
      divstepN_natAbs_f_eq_gcd (k := 62 * (sOut.batches + 1)) hm_odd (hg_ev.symm.trans hg_zero)
    have hf_abs1 : (evalSigned62 sOut.len sOut.f).natAbs = 1 := by
      rw [hf_ev, hnatAbs_f, Int.gcd_comm, hgcd]
    have hsign_iff : evalSigned62 sOut.len sOut.f < 0 ↔ sign.toInt < 0 :=
      evalSigned62_neg_iff_top_neg hf_can
    have hmul_inv : evalSigned62 5 (normalize62 sOut.d sign (makeModinfo m)) * x ≡ 1 [ZMOD m] := by
      have h1 : evalSigned62 5 (normalize62 sOut.d sign (makeModinfo m)) * x ≡
          (if sign.toInt < 0 then -evalSigned62 5 sOut.d else evalSigned62 5 sOut.d) * x [ZMOD m] :=
        Int.ModEq.mul_right x hout_mod
      by_cases hneg : sign.toInt < 0
      · have hf_neg : evalSigned62 sOut.len sOut.f < 0 := hsign_iff.mpr hneg
        have hf_eq : evalSigned62 sOut.len sOut.f = -1 := by omega
        simp only [hneg, ↓reduceIte, neg_mul] at h1
        have hneg_mod := hd_mod.neg
        rw [hf_eq, neg_neg] at hneg_mod
        exact h1.trans hneg_mod
      · have hf_nn : 0 ≤ evalSigned62 sOut.len sOut.f := by
          have : ¬ (evalSigned62 sOut.len sOut.f < 0) := fun h => hneg (hsign_iff.mp h)
          omega
        have hf_eq : evalSigned62 sOut.len sOut.f = 1 := by omega
        simp only [hneg, ↓reduceIte] at h1
        exact h1.trans (hf_eq ▸ hd_mod)
    exact eq_modInv_of_modEq hm1 hgcd hout0 houtm hmul_inv
  · -- Zero input case (Footnote 5): `modInv 0 m = 0`.
    rw [modInv_zero]
    exact hout_zero (hd_zero rfl)

private theorem gcd_eq_one_or_zero_of_prime {m x : ℤ} (hm : Prime m) (hm0 : 0 < m)
    (hx0 : 0 ≤ x) (hxm : x < m) : Int.gcd x m = 1 ∨ x = 0 := by
  by_cases h0 : x = 0
  · exact Or.inr h0
  · left
    have hnatp : Nat.Prime m.natAbs := Int.prime_iff_natAbs_prime.mp hm
    have hnotdvd : ¬ (m.natAbs ∣ x.natAbs) := by
      intro hd
      have hpos : 0 < x.natAbs := by omega
      have hle : m.natAbs ≤ x.natAbs := Nat.le_of_dvd hpos hd
      omega
    have hcop : Nat.Coprime m.natAbs x.natAbs := hnatp.coprime_iff_not_dvd.mpr hnotdvd
    rw [Int.gcd, Nat.gcd_comm]
    exact hcop.gcd_eq_one

/-- Functional correctness of `secp256k1_modinv64_var` for any odd prime modulus `m < 2^256` and
any `0 ≤ x < m`, derived directly from `modinv64Var_correct_coprime` (Figure 10, Footnote 4). -/
theorem modinv64Var_correct_prime {m x : ℤ}
    (hm_odd : Odd m) (hm_prime : Prime m) (hm0 : 0 < m) (hm256 : m < 2 ^ 256)
    (hx0 : 0 ≤ x) (hxm : x < m) :
    modinv64Var (Signed62.ofInt 5 x) (makeModinfo m) = Signed62.ofInt 5 (modInv x m) := by
  have hnatp : Nat.Prime m.natAbs := Int.prime_iff_natAbs_prime.mp hm_prime
  have hm1 : 1 < m := by have := hnatp.two_le; omega
  exact modinv64Var_correct_coprime hm_odd hm1 hm256 hx0 hxm
    (gcd_eq_one_or_zero_of_prime hm_prime hm0 hx0 hxm)

/-! ### Separation-Logic Heap Specification (Section 7, Figure 10) -/

/-- Separation-logic assertion that the 5 consecutive heap cells at `ptr` store the 5 limbs of
`x : Signed62` (`data_at sh t_secp256k1_modinv64_signed62`, Figure 10). -/
def signed62Assertion (ptr : ℕ) (x : Signed62) : Cslib.WordRAM.HeapAssertion :=
  Cslib.WordRAM.HeapAssertion.array ptr 5 (fun i => (x.v i).toNat)

/-- Separation-logic assertion that the 6 consecutive heap cells at `ptr` store `mi : Modinfo`
(`data_at sh_modinfo t_secp256k1_modinv64_modinfo`, Figure 10). -/
def modinfoAssertion (ptr : ℕ) (mi : Modinfo) : Cslib.WordRAM.HeapAssertion :=
  (signed62Assertion ptr mi.modulus).sep
    (Cslib.WordRAM.HeapAssertion.pointsto (ptr + 5) mi.modulusInv62.toNat)

/-- Read a 5-limb `Signed62` from RAM starting at `ptr`. -/
def readSigned62Mem (ptr : ℕ) (mem : ℕ → ℕ) : Signed62 :=
  ⟨fun i => BitVec.ofNat 64 (mem (ptr + i.1))⟩

/-- Read a `Modinfo` record from RAM starting at `ptr`. -/
def readModinfoMem (ptr : ℕ) (mem : ℕ → ℕ) : Modinfo :=
  ⟨readSigned62Mem ptr mem, BitVec.ofNat 64 (mem (ptr + 5))⟩

/-- Write a 5-limb `Signed62` into RAM starting at `ptr`, leaving all other cells unchanged. -/
def writeSigned62Mem (ptr : ℕ) (x : Signed62) (mem : ℕ → ℕ) : ℕ → ℕ :=
  fun a => if h : ptr ≤ a ∧ a < ptr + 5 then (x.v ⟨a - ptr, by omega⟩).toNat else mem a

/-- In-place memory-effecting model of `secp256k1_modinv64_var(ptrx, modinfoPtr)` (Figure 10). -/
def modinv64VarMem (ptrx modinfoPtr : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  writeSigned62Mem ptrx (modinv64Var (readSigned62Mem ptrx mem) (readModinfoMem modinfoPtr mem)) mem

private theorem bv_ofNat_toNat (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem readSigned62Mem_of_holds {ptr : ℕ} {x : Signed62} {mem : ℕ → ℕ}
    (h : (signed62Assertion ptr x).holds mem) : readSigned62Mem ptr mem = x := by
  apply Signed62.ext
  funext i
  have hi : mem (ptr + i.1) = (x.v i).toNat := h i
  change BitVec.ofNat 64 (mem (ptr + i.1)) = x.v i
  rw [hi]
  exact bv_ofNat_toNat (x.v i)

private theorem readModinfoMem_of_holds {ptr : ℕ} {mi : Modinfo} {mem : ℕ → ℕ}
    (h : (modinfoAssertion ptr mi).holds mem) : readModinfoMem ptr mem = mi := by
  obtain ⟨_, hmod, hinv⟩ := h
  apply Modinfo.ext
  · exact readSigned62Mem_of_holds hmod
  · change BitVec.ofNat 64 (mem (ptr + 5)) = mi.modulusInv62
    have hi : mem (ptr + 5) = mi.modulusInv62.toNat := hinv
    rw [hi]
    exact bv_ofNat_toNat mi.modulusInv62

private theorem writeSigned62Mem_holds (ptr : ℕ) (x : Signed62) (mem : ℕ → ℕ) :
    (signed62Assertion ptr x).holds (writeSigned62Mem ptr x mem) := by
  intro i
  have hi5 : i.1 < 5 := i.isLt
  change writeSigned62Mem ptr x mem (ptr + i.1) = (x.v i).toNat
  unfold writeSigned62Mem
  have h : ptr ≤ ptr + i.1 ∧ ptr + i.1 < ptr + 5 := ⟨Nat.le_add_right _ _, by omega⟩
  split_ifs
  have hfin : (⟨ptr + i.1 - ptr, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
  rw [hfin]

private theorem writeSigned62Mem_modifies (ptr : ℕ) (x : Signed62) (mem : ℕ → ℕ) :
    Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk ptr 5).footprint mem
      (writeSigned62Mem ptr x mem) := by
  rw [Cslib.WordRAM.Modifies.block_iff]
  intro a ha
  dsimp only at ha
  unfold writeSigned62Mem
  have hnot : ¬ (ptr ≤ a ∧ a < ptr + 5) := by omega
  simp only [hnot, ↓reduceDIte]

/-- Framed separation-logic Hoare triple for `secp256k1_modinv64_var` under the general
coprime-or-zero precondition (Footnote 4, Figure 10): replaces the 5-limb array at `ptrx` with
`Signed62.ofInt 5 (modInv x m)` while preserving `modinfo`, `SECP256K1_SIGNED62_ONE`, and any
disjoint heap frame `F`. -/
theorem modinv64Var_sep_spec_coprime {m x : ℤ} {ptrx modinfoPtr onePtr : ℕ}
    {F : Cslib.WordRAM.HeapAssertion} {mem : ℕ → ℕ}
    (hm_odd : Odd m) (hm1 : 1 < m) (hm256 : m < 2 ^ 256)
    (hx0 : 0 ≤ x) (hxm : x < m) (hcop : Int.gcd x m = 1 ∨ x = 0)
    (hpre : ((signed62Assertion ptrx (Signed62.ofInt 5 x)).sep
      ((modinfoAssertion modinfoPtr (makeModinfo m)).sep
        ((signed62Assertion onePtr signed62One).sep F))).holds mem) :
    let mem' := modinv64VarMem ptrx modinfoPtr mem
    ((signed62Assertion ptrx (Signed62.ofInt 5 (modInv x m))).sep
      ((modinfoAssertion modinfoPtr (makeModinfo m)).sep
        ((signed62Assertion onePtr signed62One).sep F))).holds mem' ∧
    Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk ptrx 5).footprint mem mem' := by
  obtain ⟨hdisj, hx_holds, hrest_holds⟩ := hpre
  have hmi_holds := hrest_holds.2.1
  have hrx : readSigned62Mem ptrx mem = Signed62.ofInt 5 x := readSigned62Mem_of_holds hx_holds
  have hrmi : readModinfoMem modinfoPtr mem = makeModinfo m := readModinfoMem_of_holds hmi_holds
  have hval : modinv64Var (readSigned62Mem ptrx mem) (readModinfoMem modinfoPtr mem) =
      Signed62.ofInt 5 (modInv x m) := by
    rw [hrx, hrmi]
    exact modinv64Var_correct_coprime hm_odd hm1 hm256 hx0 hxm hcop
  have hmem_eq : modinv64VarMem ptrx modinfoPtr mem =
      writeSigned62Mem ptrx (Signed62.ofInt 5 (modInv x m)) mem := by
    unfold modinv64VarMem; rw [hval]
  have hmod : Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk ptrx 5).footprint mem
      (modinv64VarMem ptrx modinfoPtr mem) := by
    rw [hmem_eq]; exact writeSigned62Mem_modifies ptrx _ mem
  refine ⟨⟨hdisj, ?_, ?_⟩, hmod⟩
  · rw [hmem_eq]; exact writeSigned62Mem_holds ptrx _ mem
  · exact Cslib.WordRAM.HeapAssertion.frame hrest_holds hdisj.symm hmod

/-- Framed separation-logic Hoare triple for `secp256k1_modinv64_var` for any odd prime modulus
`m < 2^256` and `0 ≤ x < m` (Figure 10), derived directly from `modinv64Var_sep_spec_coprime`
(Footnote 4). -/
theorem modinv64Var_sep_spec_prime {m x : ℤ} {ptrx modinfoPtr onePtr : ℕ}
    {F : Cslib.WordRAM.HeapAssertion} {mem : ℕ → ℕ}
    (hm_odd : Odd m) (hm_prime : Prime m) (hm0 : 0 < m) (hm256 : m < 2 ^ 256)
    (hx0 : 0 ≤ x) (hxm : x < m)
    (hpre : ((signed62Assertion ptrx (Signed62.ofInt 5 x)).sep
      ((modinfoAssertion modinfoPtr (makeModinfo m)).sep
        ((signed62Assertion onePtr signed62One).sep F))).holds mem) :
    let mem' := modinv64VarMem ptrx modinfoPtr mem
    ((signed62Assertion ptrx (Signed62.ofInt 5 (modInv x m))).sep
      ((modinfoAssertion modinfoPtr (makeModinfo m)).sep
        ((signed62Assertion onePtr signed62One).sep F))).holds mem' ∧
    Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk ptrx 5).footprint mem mem' := by
  have hnatp : Nat.Prime m.natAbs := Int.prime_iff_natAbs_prime.mp hm_prime
  have hm1 : 1 < m := by have := hnatp.two_le; omega
  exact modinv64Var_sep_spec_coprime hm_odd hm1 hm256 hx0 hxm
    (gcd_eq_one_or_zero_of_prime hm_prime hm0 hx0 hxm) hpre

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- The secp256k1 field prime `2^256 - 2^32 - 977` (Section 1, [4]). -/
def secp256k1Prime : ℤ := 2 ^ 256 - 2 ^ 32 - 977

/-- `secp256k1Prime` lies strictly inside the verified odd 256-bit modulus domain. -/
theorem secp256k1Prime_in_domain :
    Odd secp256k1Prime ∧ 1 < secp256k1Prime ∧ secp256k1Prime < 2 ^ 256 := by
  unfold secp256k1Prime
  refine ⟨⟨2 ^ 255 - 2 ^ 31 - 489, by norm_num⟩, by norm_num, by norm_num⟩

/-- Non-degenerate witness exercising `divsteps62Var_spec` on `st = ⟨1, 65537, 12345⟩`. -/
theorem divsteps62Var_spec_witness :
    let st : DivstepState := ⟨1, 65537, 12345⟩
    let res := divsteps62Var (BitVec.ofInt 64 st.eta) (BitVec.ofInt 64 st.f) (BitVec.ofInt 64 st.g)
    res.1 = BitVec.ofInt 64 (divstepN 62 st).eta ∧
    res.1.toInt = (divstepN 62 st).eta ∧
    res.2 = transN 62 st ∧
    res.2.det = 2 ^ 62 :=
  divsteps62Var_spec (st := ⟨1, 65537, 12345⟩) ⟨32768, by norm_num⟩
    (by simp [DivstepState.eta_eq])

/-- Non-degenerate witness exercising `modinv64Var_sep_spec_prime` on the odd prime `m = 257`,
nontrivial input `x = 17` (`modInv 17 257 = 121`, since `17 * 121 = 2057 = 8 * 257 + 1`),
disjoint memory blocks for `ptrx`, `modinfo`, `SECP256K1_SIGNED62_ONE`, and an arbitrary frame. -/
theorem modinv64Var_sep_spec_prime_witness :
    let m : ℤ := 257
    let x : ℤ := 17
    let F := Cslib.WordRAM.HeapAssertion.pointsto 30 99
    let mem : ℕ → ℕ := fun a =>
      if h0 : a < 5 then ((Signed62.ofInt 5 x).v ⟨a, h0⟩).toNat
      else if h1 : 10 ≤ a ∧ a < 15 then (((makeModinfo m).modulus).v ⟨a - 10, by omega⟩).toNat
      else if a = 15 then (makeModinfo m).modulusInv62.toNat
      else if h2 : 20 ≤ a ∧ a < 25 then (signed62One.v ⟨a - 20, by omega⟩).toNat
      else if a = 30 then 99
      else 0
    let mem' := modinv64VarMem 0 10 mem
    ((signed62Assertion 0 (Signed62.ofInt 5 (modInv x m))).sep
      ((modinfoAssertion 10 (makeModinfo m)).sep
        ((signed62Assertion 20 signed62One).sep F))).holds mem' ∧
    Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk 0 5).footprint mem mem' := by
  have hm_prime : Prime (257 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  apply modinv64Var_sep_spec_prime (m := 257) (x := 17) (ptrx := 0) (modinfoPtr := 10)
    (onePtr := 20) ⟨128, by norm_num⟩ hm_prime (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjointness of `ptrx` block `[0..4]` from rest `[10..15] ∪ [20..24] ∪ {30}`.
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [signed62Assertion, modinfoAssertion, Cslib.WordRAM.HeapAssertion.sep,
      Cslib.WordRAM.HeapAssertion.array, Cslib.WordRAM.HeapAssertion.pointsto,
      Finset.mem_union, Cslib.WordRAM.Block.mem_footprint, Cslib.WordRAM.Block.Owns,
      Finset.mem_singleton] at ha1 ha2
    omega
  · -- `ptrx` holds `Signed62.ofInt 5 17`.
    intro i
    have hi5 : i.1 < 5 := i.isLt
    change (if h0 : 0 + i.1 < 5 then _ else _) = _
    have hi : 0 + i.1 < 5 := by omega
    simp only [hi, ↓reduceDIte]
    have hfin : (⟨0 + i.1, hi⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
    rw [hfin]
  · -- Disjointness of `modinfo` `[10..15]` from `[20..24] ∪ {30}`.
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [signed62Assertion, modinfoAssertion, Cslib.WordRAM.HeapAssertion.sep,
      Cslib.WordRAM.HeapAssertion.array, Cslib.WordRAM.HeapAssertion.pointsto,
      Finset.mem_union, Cslib.WordRAM.Block.mem_footprint, Cslib.WordRAM.Block.Owns,
      Finset.mem_singleton] at ha1 ha2
    omega
  · -- `modinfo` holds `makeModinfo 257`.
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [signed62Assertion, Cslib.WordRAM.HeapAssertion.array,
        Cslib.WordRAM.HeapAssertion.pointsto, Cslib.WordRAM.Block.mem_footprint,
        Cslib.WordRAM.Block.Owns, Finset.mem_singleton] at ha1 ha2
      omega
    · intro i
      have hi5 : i.1 < 5 := i.isLt
      change (if h0 : 10 + i.1 < 5 then _
        else if h1 : 10 ≤ 10 + i.1 ∧ 10 + i.1 < 15 then _ else _) = _
      have h0 : ¬ (10 + i.1 < 5) := by omega
      have h1 : 10 ≤ 10 + i.1 ∧ 10 + i.1 < 15 := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [h0, ↓reduceDIte]
      split_ifs with hc
      · have hfin : (⟨10 + i.1 - 10, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
        rw [hfin]
      · exact False.elim (hc h1)
    · change (if h0 : 15 < 5 then _
        else if h1 : 10 ≤ 15 ∧ 15 < 15 then _
        else if 15 = 15 then _ else _) = _
      simp
  · -- Disjointness of `onePtr` `[20..24]` from `{30}`.
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [signed62Assertion, Cslib.WordRAM.HeapAssertion.array,
      Cslib.WordRAM.HeapAssertion.pointsto, Cslib.WordRAM.Block.mem_footprint,
      Cslib.WordRAM.Block.Owns, Finset.mem_singleton] at ha1 ha2
    omega
  · -- `onePtr` holds `signed62One`.
    intro i
    have hi5 : i.1 < 5 := i.isLt
    change (if h0 : 20 + i.1 < 5 then _ else if h1 : 10 ≤ 20 + i.1 ∧ 20 + i.1 < 15 then _
      else if 20 + i.1 = 15 then _ else if h2 : 20 ≤ 20 + i.1 ∧ 20 + i.1 < 25 then _ else _) = _
    have h0 : ¬ (20 + i.1 < 5) := by omega
    have h1 : ¬ (10 ≤ 20 + i.1 ∧ 20 + i.1 < 15) := by omega
    have h15 : 20 + i.1 ≠ 15 := by omega
    have h2 : 20 ≤ 20 + i.1 ∧ 20 + i.1 < 25 := ⟨Nat.le_add_right _ _, by omega⟩
    simp only [h0, ↓reduceDIte, h1, h15, ↓reduceIte]
    split_ifs with hc
    · have hfin : (⟨20 + i.1 - 20, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp only; omega)
      rw [hfin]
    · exact False.elim (hc h2)
  · -- Frame `F` holds `mem 30 = 99`.
    change (if h0 : 30 < 5 then _ else if h1 : 10 ≤ 30 ∧ 30 < 15 then _
      else if 30 = 15 then _ else if h2 : 20 ≤ 30 ∧ 30 < 25 then _
      else if 30 = 30 then _ else _) = _
    simp

end Papers.arxiv_2507_17956
