module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "More Efficient Stealth Address Protocol", arXiv:2504.06744,
   https://arxiv.org/abs/2504.06744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Security
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Languages.Probabilistic.CenteredBinomial
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sections 4.1–4.2: Modular Reduction, Centered Binomial, Compression, and Kyber

This module formalizes the background definitions and Kyber properties in Sections 4.1 and 4.2 of
Marija Mikić, Mihajlo Srbakoski, and Strahinja Praška,
*More Efficient Stealth Address Protocol* (`arXiv:2504.06744`,
`main.tex`, lines 165–246), directly reusing
`Mathlib.Data.ZMod.ValMinAbs` and the `CslibFrontier` ML-KEM and Fujisaki–Okamoto libraries:

- **Definition 9** (`main.tex:169-171`): `modRed`, `modRedNat`, and uniqueness in `[0, q)`.
- **Definition 10** (`main.tex:173-185`): `symModRed` (`ZMod.valMinAbs`), piecewise equivalence,
  exact even-`q` and odd-`q` ranges, plus compiling formalization-note witnesses
  `literalUnreducedSymModRed_outside_range_witness` (`main.tex:173-182`) and
  `literal_odd_symModRed_range_empty` (`main.tex:184`).
- **Infinity norms & rounding** (`main.tex:188, 193-195`): `zmodInfNorm`, `polyInfNorm`,
  `vecInfNorm`, and tie-down rounding `roundHalfDown`.
- **Definition 11** (`main.tex:197-209`): `centeredBinomial` (`B_η`), exact support `[-η, η]`,
  and equivalence with a sum of `η` independent `Ber(1/2)` differences.
- **§4.2.1 Compression and decompression** (`main.tex:222-230`): reuse of
  `Cslib.Crypto.MLKEM.{compress,decompress,compressPoly,decompressPoly}`, vector extensions, and
  both tie-up and tie-down compression error bounds `|(x' - x) mod^+ q| ≤ ⌈q / 2^(d+1)⌋`.
- **§4.2.2 Kyber PKE & KEM** (`main.tex:232-246`): `kyber512`, `kyber768`, `kyber1024`, the full
  decryption noise equation with public-key compression error `c_t` (`main.tex:239`), the
  `q = 3329` threshold equivalence `kyber_noise_lt_quarter_iff_margin` and correctness under
  `‖noise‖_∞ < ⌊q / 4⌋`, IND-CPA and FO IND-CCA recalls, and a compiling witness
  `literal_kem_correctness_ge_delta_counterexample` for the `≥ δ` vs `≥ 1 - δ` KEM correctness
  display typo (`main.tex:244`).
-/

public section

namespace Papers.arxiv_2504_06744

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### §4.1 Modular Reduction, Symmetric Modular Reduction, and Infinity Norms -/

/-- Canonical modular reduction `r mod q` as an element of `ℤ_q` (Definition 9,
`main.tex:169-171`). -/
@[expose] def modRed (q : ℕ) (r : ℤ) : ZMod q :=
  (r : ZMod q)

/-- Canonical modular reduction representative `r' ∈ {0, …, q - 1}` (Definition 9,
`main.tex:169-171`). -/
@[expose] def modRedNat (q : ℕ) (r : ℤ) : ℕ :=
  (modRed q r).val

/-- For any positive integer `q` and `r ∈ ℤ`, `modRedNat q r` is congruent to `r` modulo `q` and
satisfies `0 ≤ modRedNat q r < q` (Definition 9, `main.tex:170`). -/
theorem modRedNat_spec {q : ℕ} [NeZero q] (r : ℤ) :
    (modRedNat q r : ZMod q) = (r : ZMod q) ∧ modRedNat q r < q :=
  ⟨ZMod.natCast_zmod_val _, ZMod.val_lt _⟩

/-- Uniqueness of the canonical representative in `[0, q)` (Definition 9, `main.tex:170`). -/
theorem modRedNat_unique {q : ℕ} (r : ℤ) {r' : ℕ}
    (hmod : (r' : ZMod q) = (r : ZMod q)) (hlt : r' < q) :
    r' = modRedNat q r := by
  rw [modRedNat, modRed, ← hmod, ZMod.val_natCast_of_lt hlt]

/-- Symmetric modular reduction `r mod^+ q` on `ℤ_q`, directly reusing Mathlib's `ZMod.valMinAbs`
(Definition 10, `main.tex:173-185`). -/
@[expose] def symModRed {q : ℕ} (r : ZMod q) : ℤ :=
  r.valMinAbs

/-- Symmetric modular reduction `r mod^+ q` of an arbitrary integer `r ∈ ℤ`, first reducing `r`
modulo `q` (repaired Definition 10, `main.tex:173-185`). -/
@[expose] def symModRedInt (q : ℕ) (r : ℤ) : ℤ :=
  symModRed (modRed q r)

/-- For any positive `q`, `symModRed r` matches the piecewise formula of Definition 10 on the
canonical representative `r.val ∈ [0, q)` (`main.tex:176-180`). -/
theorem symModRed_eq_piecewise {q : ℕ} [NeZero q] (r : ZMod q) :
    symModRed r = if r.val ≤ q / 2 then (r.val : ℤ) else (r.val : ℤ) - q :=
  ZMod.valMinAbs_def_pos r

/-- Casting `symModRed r` back to `ℤ_q` recovers `r` (`main.tex:185`). -/
theorem symModRed_cast {q : ℕ} (r : ZMod q) : (symModRed r : ZMod q) = r :=
  ZMod.coe_valMinAbs r

/-- For an even positive integer `q`, `symModRed r` lies in `(-q / 2, q / 2]` (Definition 10,
`main.tex:173-182`). -/
theorem symModRed_range_even {q : ℕ} [NeZero q] (heven : Even q) (r : ZMod q) :
    -((q / 2 : ℕ) : ℤ) < symModRed r ∧ symModRed r ≤ ((q / 2 : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := heven
  have hmem := ZMod.valMinAbs_mem_Ioc r
  simp only [Set.mem_Ioc] at hmem
  have hdiv : q / 2 = k := by omega
  rw [symModRed, hdiv]
  omega

/-- For an odd positive integer `q`, `symModRed r` lies in `[-(q - 1) / 2, (q - 1) / 2]`
(repaired odd-`q` range of `main.tex:184`). -/
theorem symModRed_range_odd {q : ℕ} [NeZero q] (hodd : Odd q) (r : ZMod q) :
    -(((q - 1) / 2 : ℕ) : ℤ) ≤ symModRed r ∧ symModRed r ≤ (((q - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := hodd
  have hmem := ZMod.valMinAbs_mem_Ioc r
  simp only [Set.mem_Ioc] at hmem
  have hdiv : (q - 1) / 2 = k := by omega
  rw [symModRed, hdiv]
  omega

/-- Literal unreduced piecewise expression written in Definition 10 (`main.tex:176-180`) for
arbitrary `r ∈ ℤ` without a prior `mod q` reduction. -/
def literalUnreducedSymModRed (q : ℕ) (r : ℤ) : ℤ :=
  if r ≤ ((q / 2 : ℕ) : ℤ) then r else r - q

/-- **Formalization note witness (`main.tex:173-182`)**: applying Definition 10's literal piecewise
formula directly to arbitrary `r ∈ ℤ` without prior reduction modulo `q` produces values outside
`(-q / 2, q / 2]`; e.g., for even `q = 4`, `r = 10` gives `6 > 2` and `r = -5` gives `-5 ≤ -2`. -/
theorem literalUnreducedSymModRed_outside_range_witness :
    Even (4 : ℕ) ∧ (0 : ℕ) < 4 ∧
      ¬ (-((4 / 2 : ℕ) : ℤ) < literalUnreducedSymModRed 4 10 ∧
          literalUnreducedSymModRed 4 10 ≤ ((4 / 2 : ℕ) : ℤ)) ∧
      ¬ (-((4 / 2 : ℕ) : ℤ) < literalUnreducedSymModRed 4 (-5) ∧
          literalUnreducedSymModRed 4 (-5) ≤ ((4 / 2 : ℕ) : ℤ)) := by
  refine ⟨⟨2, rfl⟩, by omega, ?_, ?_⟩ <;> simp [literalUnreducedSymModRed]

/-- **Formalization note witness (`main.tex:184`)**: the literal odd-`q` interval condition
`(q - 1) / 2 ≤ r' < (q - 1) / 2` written in `main.tex:184` is unsatisfiable for every `q` and `r'`
(missing the leading minus sign on the lower bound and using `<` on the upper bound). -/
theorem literal_odd_symModRed_range_empty (q r' : ℤ) :
    ¬ ((q - 1) / 2 ≤ r' ∧ r' < (q - 1) / 2) := by
  omega

/-- Infinity norm `‖r‖_∞ := |r mod^+ q|` on `ℤ_q` (`main.tex:188`). -/
@[expose] def zmodInfNorm {q : ℕ} (r : ZMod q) : ℕ :=
  r.valMinAbs.natAbs

/-- Infinity norm `‖r‖_∞ := max_i ‖r_i‖_∞` on polynomials `r ∈ R_q` (`main.tex:188`). -/
@[expose] def polyInfNorm {n q : ℕ} (r : Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun i => zmodInfNorm (r i)

/-- Infinity norm `‖r‖_∞ := max_j ‖r_j‖_∞` on polynomial vectors `r ∈ R_q^k` (`main.tex:188`). -/
@[expose] def vecInfNorm {k n q : ℕ} (r : Fin k → Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun j => polyInfNorm (r j)

/-- `zmodInfNorm r` equals `|symModRed r|` as an integer (`main.tex:188`). -/
theorem zmodInfNorm_cast_eq_abs {q : ℕ} (r : ZMod q) :
    (zmodInfNorm r : ℤ) = |symModRed r| := by
  rw [zmodInfNorm, symModRed, Int.abs_eq_natAbs]

/-- `polyInfNorm r ≤ B` iff every coefficient has `zmodInfNorm ≤ B`. -/
theorem polyInfNorm_le_iff {n q B : ℕ} (r : Fin n → ZMod q) :
    polyInfNorm r ≤ B ↔ ∀ i : Fin n, zmodInfNorm (r i) ≤ B := by
  simp [polyInfNorm, Finset.sup_le_iff]

/-- `vecInfNorm r ≤ B` iff every polynomial coordinate and coefficient has `zmodInfNorm ≤ B`. -/
theorem vecInfNorm_le_iff {k n q B : ℕ} (r : Fin k → Fin n → ZMod q) :
    vecInfNorm r ≤ B ↔ ∀ (j : Fin k) (i : Fin n), zmodInfNorm (r j i) ≤ B := by
  simp [vecInfNorm, polyInfNorm_le_iff, Finset.sup_le_iff]

/-- Equivalence between `vecInfNorm r ≤ B` and `Cslib.Crypto.ModuleSIS.inInfNormBound B r`. -/
theorem vecInfNorm_le_iff_moduleSIS_inInfNormBound {k n q B : ℕ}
    (r : Fin k → Fin n → ZMod q) :
    vecInfNorm r ≤ B ↔ ModuleSIS.inInfNormBound B r := by
  rw [vecInfNorm_le_iff]
  simp only [ModuleSIS.inInfNormBound, zmodInfNorm]
  constructor
  · intro h j i
    have hi := h j i
    rw [abs_le]
    omega
  · intro h j i
    have hi := abs_le.mp (h j i)
    omega

/-- Negation invariance of `zmodInfNorm`. -/
theorem zmodInfNorm_neg {q : ℕ} (r : ZMod q) : zmodInfNorm (-r) = zmodInfNorm r :=
  ZMod.natAbs_valMinAbs_neg r

/-- Triangle inequality for `zmodInfNorm`. -/
theorem zmodInfNorm_add_le {q : ℕ} (a b : ZMod q) :
    zmodInfNorm (a + b) ≤ zmodInfNorm a + zmodInfNorm b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

/-- Triangle inequality for `polyInfNorm`. -/
theorem polyInfNorm_add_le {n q : ℕ} (a b : Fin n → ZMod q) :
    polyInfNorm (a + b) ≤ polyInfNorm a + polyInfNorm b := by
  rw [polyInfNorm_le_iff]
  intro i
  exact (zmodInfNorm_add_le (a i) (b i)).trans
    (Nat.add_le_add ((polyInfNorm_le_iff a).mp le_rfl i) ((polyInfNorm_le_iff b).mp le_rfl i))

/-- Nearest-integer rounding `⌈a / b⌋` of a nonnegative ratio `a / b`, rounding down on ties
(`main.tex:193-195`). -/
@[expose] def roundHalfDown (a b : ℕ) : ℕ :=
  (2 * a + b - 1) / (2 * b)

/-- Defining inequalities of `roundHalfDown`: for `b > 0`, `roundHalfDown a b` is the unique
natural number `c` with `c - 1/2 ≤ a / b < c + 1/2` (ties at `c + 1/2` round down to `c`,
`main.tex:194-195`). -/
theorem roundHalfDown_spec {a b : ℕ} (hb : 0 < b) :
    2 * b * roundHalfDown a b < 2 * a + b ∧ 2 * a ≤ 2 * b * roundHalfDown a b + b := by
  have hdiv := Nat.div_add_mod (2 * a + b - 1) (2 * b)
  have hlt := Nat.mod_lt (2 * a + b - 1) (show 0 < 2 * b by omega)
  unfold roundHalfDown
  omega

/-- `roundHalfDown a b` is always at most tie-up rounding `Cslib.Crypto.MLKEM.roundDiv a b`. -/
theorem roundHalfDown_le_roundDiv (a b : ℕ) : roundHalfDown a b ≤ roundDiv a b :=
  Nat.div_le_div_right (by omega)

/-- For odd modulus `q` and any bit-width `d ≥ 1` (in particular all Kyber parameters with
`q = 3329`), `q / 2^(d+1)` is never a half-integer, so tie-down rounding `roundHalfDown` and
FIPS 203 tie-up rounding `roundDiv` coincide. -/
theorem roundHalfDown_eq_roundDiv_of_odd {q d : ℕ} (hq : Odd q) (hd : 1 ≤ d) :
    roundHalfDown q (2 ^ (d + 1)) = roundDiv q (2 ^ (d + 1)) := by
  obtain ⟨h1, h2⟩ := roundHalfDown_spec (a := q) (b := 2 ^ (d + 1)) (Nat.two_pow_pos _)
  refine (roundDiv_eq_of_le_of_lt (c := roundHalfDown q (2 ^ (d + 1))) (by omega) ?_).symm
  have hne : 2 * q + 2 ^ (d + 1) ≠ 2 * 2 ^ (d + 1) * roundHalfDown q (2 ^ (d + 1)) +
      2 * 2 ^ (d + 1) := by
    intro heq
    obtain ⟨m, rfl⟩ := hq
    have h4 : 4 ∣ 2 ^ (d + 1) := by
      have h2 : 2 ≤ d + 1 := by omega
      have hpow : 2 ^ 2 ∣ 2 ^ (d + 1) := Nat.pow_dvd_pow 2 h2
      simpa using hpow
    obtain ⟨t, ht⟩ := h4
    set c := roundHalfDown (2 * m + 1) (2 ^ (d + 1))
    rw [ht] at heq
    have heq' : 4 * m + 2 + 4 * t = 4 * (2 * t * c + 2 * t) := by linarith
    omega
  omega

/-! ### §4.1 Centered Binomial Distribution `B_η` -/

/-- The centered binomial distribution `B_η` on `ℤ` (Definition 11, `main.tex:197-203`), directly
reusing `Cslib.ProbComp.sampleCenteredBinomial`. -/
noncomputable def centeredBinomial (η : ℕ) : PMF ℤ :=
  ProbComp.eval (ProbComp.sampleCenteredBinomial η)

/-- Support of `B_η`: `x` has nonzero probability iff `x ∈ {-η, -η + 1, …, η}` (`main.tex:205`). -/
theorem mem_support_centeredBinomial_iff (η : ℕ) (x : ℤ) :
    x ∈ (centeredBinomial η).support ↔ -(η : ℤ) ≤ x ∧ x ≤ η := by
  rw [centeredBinomial, ProbComp.mem_support_sampleCenteredBinomial_iff]
  omega

private theorem list_count_ofFn_eq_sum {η : ℕ} (f : Fin η → Bool) :
    (List.ofFn f).count true = ∑ i : Fin η, if f i then 1 else 0 := by
  induction η with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]
    cases f 0 <;> simp [add_comm]

/-- Equivalence of `centeredBinomial η` with the sum `∑ i : Fin η, (a_i - b_i)` of `η`
independent `Ber(0.5)` differences (Definition 11, `main.tex:200-202`). -/
theorem centeredBinomial_eq_sum_bernoulli (η : ℕ) :
    centeredBinomial η =
      (PMF.uniformOfFintype (Fin η → Bool)).bind fun a =>
        (PMF.uniformOfFintype (Fin η → Bool)).map fun b =>
          ∑ i : Fin η, ((if a i then (1 : ℤ) else 0) - (if b i then (1 : ℤ) else 0)) := by
  rw [centeredBinomial, ProbComp.eval_sampleCenteredBinomial]
  have hbit : BitString.uniformList η =
      (PMF.uniformOfFintype (Fin η → Bool)).map List.ofFn := by
    ext xs
    simp only [BitString.uniformList, PMF.map_apply]
  have hcount : ∀ f : Fin η → Bool,
      ((List.ofFn f).count true : ℤ) = ∑ i : Fin η, if f i then (1 : ℤ) else 0 := by
    intro f
    rw [list_count_ofFn_eq_sum f, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> simp
  simp only [hbit, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  change (PMF.uniformOfFintype (Fin η → Bool)).bind
      (fun b => PMF.pure (((List.ofFn a).count true : ℤ) - ((List.ofFn b).count true : ℤ))) =
    (PMF.uniformOfFintype (Fin η → Bool)).bind
      (fun b => PMF.pure (∑ i : Fin η,
        ((if a i then (1 : ℤ) else 0) - (if b i then (1 : ℤ) else 0))))
  refine congrArg _ (funext fun b => ?_)
  rw [hcount a, hcount b, Finset.sum_sub_distrib]

/-- Centered binomial distribution `B_η^k` on polynomial vectors in `R_q^k` (`main.tex:209`),
directly recalling `Cslib.Crypto.MLKEM.cbdLaw`. -/
noncomputable abbrev cbdVecLaw (k n q η : ℕ) [NeZero q] :
    PMF (Fin k → Fin n → ZMod q) :=
  cbdLaw k n q η

/-! ### §4.2.1 Compression and Decompression -/

/-- Coefficientwise compression extended to vectors in `R_q^k` (`main.tex:230`). -/
@[expose] def compressVec {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod q) :
    Fin k → Fin n → ZMod (2 ^ d) :=
  fun j => compressPoly q d (v j)

/-- Coefficientwise decompression extended to vectors in `R_q^k` (`main.tex:230`). -/
@[expose] def decompressVec {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod (2 ^ d)) :
    Fin k → Fin n → ZMod q :=
  fun j => decompressPoly q d (v j)

/-- **Kyber compression-decompression error bound (tie-up rounding)** (`main.tex:228`):
`|(Decompress_d(Compress_d(x)) - x) mod^+ q| ≤ ⌈q / 2^(d+1)⌋`, directly recalling
`Cslib.Crypto.MLKEM.natAbs_valMinAbs_decompress_compress_sub_le`. -/
theorem kyber_compress_decompress_error_le {q : ℕ} [NeZero q] (d : ℕ) (x : ZMod q) :
    zmodInfNorm (decompress q d (compress q d x) - x) ≤ roundDiv q (2 ^ (d + 1)) :=
  natAbs_valMinAbs_decompress_compress_sub_le d x

/-- **Sharper Kyber compression-decompression error bound (tie-down rounding)**
(`main.tex:195, 228`): for every positive modulus `q`, width `d`, and `x ∈ ℤ_q`,
`|(Decompress_d(Compress_d(x)) - x) mod^+ q| ≤ roundHalfDown q (2^(d+1))`. -/
theorem kyber_compress_decompress_error_le_roundHalfDown {q : ℕ} [NeZero q] (d : ℕ) (x : ZMod q) :
    zmodInfNorm (decompress q d (compress q d x) - x) ≤ roundHalfDown q (2 ^ (d + 1)) := by
  have hup := kyber_compress_decompress_error_le d x
  have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  by_cases htie : 2 * 2 ^ (d + 1) ∣ 2 * q + 2 ^ (d + 1)
  · -- Half-integer case: `q = 2^d * (2 * m + 1)` with `m = roundHalfDown q (2^(d+1))`.
    obtain ⟨r, hr⟩ := htie
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hr_pos : 1 ≤ r := by nlinarith
    set m := r - 1 with hm_def
    have hq_eq : q = 2 ^ d * (2 * m + 1) := by
      have hr' : r = m + 1 := by omega
      rw [hpow, hr'] at hr
      nlinarith
    have hdown : roundHalfDown q (2 ^ (d + 1)) = m := by
      unfold roundHalfDown
      rw [hpow, hq_eq]
      have hnum : 2 * (2 ^ d * (2 * m + 1)) + 2 * 2 ^ d - 1 =
          (4 * 2 ^ d) * m + (4 * 2 ^ d - 1) := by
        have h4d : 1 ≤ 4 * 2 ^ d := by omega
        have hl : 2 * (2 ^ d * (2 * m + 1)) + 2 * 2 ^ d = (4 * 2 ^ d) * m + 4 * 2 ^ d := by ring
        omega
      have hden : 2 * (2 * 2 ^ d) = 4 * 2 ^ d := by ring
      have hsub : 4 * 2 ^ d - 1 < 4 * 2 ^ d := by omega
      have hmul1 : m * (4 * 2 ^ d) = 4 * 2 ^ d * m := by ring
      have hmul2 : (m + 1) * (4 * 2 ^ d) = 4 * 2 ^ d * m + 4 * 2 ^ d := by ring
      rw [hnum, hden]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdown]
    obtain ⟨h1, h2⟩ := roundDiv_spec (a := 2 ^ d * x.val) hq_pos
    set c := roundDiv (2 ^ d * x.val) q with hc_def
    have hxlt : x.val < q := ZMod.val_lt x
    have hcle : c ≤ 2 ^ d := by
      by_contra hcon
      have := Nat.mul_le_mul_left (2 * q) (show 2 ^ d + 1 ≤ c by omega)
      nlinarith
    have hxv : (x.val : ZMod q) = x := ZMod.natCast_zmod_val x
    suffices h : ∃ t : ℕ, t ≤ m ∧
        (((t : ℤ) : ZMod q) = decompress q d (compress q d x) - x ∨
          ((-(t : ℤ) : ℤ) : ZMod q) = decompress q d (compress q d x) - x) by
      obtain ⟨t, ht, hz⟩ := h
      refine le_trans ?_ ht
      rcases hz with hz | hz <;>
        exact le_trans (ZMod.natAbs_min_of_le_div_two q _ _ ((ZMod.coe_valMinAbs _).trans hz.symm)
          (ZMod.natAbs_valMinAbs_le _)) (by simp)
    rcases Nat.lt_or_ge c (2 ^ d) with hlt | hge
    · have hcval : (compress q d x).val = c := ZMod.val_natCast_of_lt hlt
      have hx' : roundDiv (q * c) (2 ^ d) = (2 * m + 1) * c := by
        apply roundDiv_eq_of_le_of_lt <;> nlinarith
      have hdec : decompress q d (compress q d x) = (((2 * m + 1) * c : ℕ) : ZMod q) := by
        rw [decompress, hcval, hx']
      rcases le_or_gt x.val ((2 * m + 1) * c) with hvx | hvx
      · refine ⟨(2 * m + 1) * c - x.val, ?_, Or.inl ?_⟩
        · have he : 2 * 2 ^ d * ((2 * m + 1) * c - x.val) + 2 * 2 ^ d * x.val =
              2 * 2 ^ d * ((2 * m + 1) * c) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hvx]
          have hlt_m : (2 * m + 1) * c - x.val < m + 1 := by nlinarith
          omega
        · rw [hdec, Int.cast_natCast, Nat.cast_sub hvx, hxv]
      · refine ⟨x.val - (2 * m + 1) * c, ?_, Or.inr ?_⟩
        · have he : 2 * 2 ^ d * (x.val - (2 * m + 1) * c) + 2 * 2 ^ d * ((2 * m + 1) * c) =
              2 * 2 ^ d * x.val := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hvx.le]
          have hlt_m : x.val - (2 * m + 1) * c < m + 1 := by nlinarith
          omega
        · rw [hdec, Int.cast_neg, Int.cast_natCast, Nat.cast_sub hvx.le, hxv, neg_sub]
    · have hceq : c = 2 ^ d := le_antisymm hcle hge
      have hcval : (compress q d x).val = 0 := by
        change ((c : ℕ) : ZMod (2 ^ d)).val = 0
        rw [hceq, ZMod.natCast_self, ZMod.val_zero]
      have hdec : decompress q d (compress q d x) = 0 := by
        rw [decompress, hcval, Nat.mul_zero, roundDiv, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
      refine ⟨q - x.val, ?_, Or.inl ?_⟩
      · have he : 2 * 2 ^ d * (q - x.val) + 2 * 2 ^ d * x.val = 2 * 2 ^ d * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [hceq] at h1
        have hlt_m : q - x.val < m + 1 := by nlinarith
        omega
      · rw [hdec, Int.cast_natCast, Nat.cast_sub (by omega), hxv, ZMod.natCast_self]
  · -- Non-tie case: `roundHalfDown` and `roundDiv` are equal.
    have heq : roundHalfDown q (2 ^ (d + 1)) = roundDiv q (2 ^ (d + 1)) := by
      unfold roundHalfDown roundDiv
      set D := 2 * 2 ^ (d + 1)
      have hpos : 0 < D := by positivity
      have hmod_ne : (2 * q + 2 ^ (d + 1)) % D ≠ 0 := by
        intro hz
        exact htie (Nat.dvd_of_mod_eq_zero hz)
      have hdiv_eq := Nat.div_add_mod (2 * q + 2 ^ (d + 1)) D
      have hlt := Nat.mod_lt (2 * q + 2 ^ (d + 1)) hpos
      have hmul_comm : (2 * q + 2 ^ (d + 1)) / D * D = D * ((2 * q + 2 ^ (d + 1)) / D) :=
        Nat.mul_comm _ _
      have hmul_succ : ((2 * q + 2 ^ (d + 1)) / D + 1) * D =
          D * ((2 * q + 2 ^ (d + 1)) / D) + D := by ring
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [heq]
    exact hup

/-- Coefficientwise compression-decompression error bound on `R_q` (`main.tex:228-230`). -/
theorem kyber_compressPoly_decompressPoly_error_le {n q : ℕ} [NeZero q] (d : ℕ)
    (f : Fin n → ZMod q) :
    polyInfNorm (decompressPoly q d (compressPoly q d f) - f) ≤
      roundHalfDown q (2 ^ (d + 1)) := by
  rw [polyInfNorm_le_iff]
  intro i
  exact kyber_compress_decompress_error_le_roundHalfDown d (f i)

/-- Coefficientwise compression-decompression error bound on `R_q^k` (`main.tex:228-230`). -/
theorem kyber_compressVec_decompressVec_error_le {k n q : ℕ} [NeZero q] (d : ℕ)
    (v : Fin k → Fin n → ZMod q) :
    vecInfNorm (decompressVec q d (compressVec q d v) - v) ≤
      roundHalfDown q (2 ^ (d + 1)) := by
  rw [vecInfNorm_le_iff]
  intro j i
  exact kyber_compress_decompress_error_le_roundHalfDown d (v j i)

/-! ### §4.2.2 Kyber Parameter Sets, Decryption Noise, Correctness, and Security -/

/-- Kyber512 parameter set (`n = 256, q = 3329, k = 2`, `main.tex:218, 235`), recalling
`Cslib.Crypto.MLKEM.mlkem512`. -/
abbrev kyber512 : Params := mlkem512

/-- Kyber768 parameter set (`n = 256, q = 3329, k = 3`, `main.tex:218, 235`), recalling
`Cslib.Crypto.MLKEM.mlkem768`. -/
abbrev kyber768 : Params := mlkem768

/-- Kyber1024 parameter set (`n = 256, q = 3329, k = 4`, `main.tex:218, 235`), recalling
`Cslib.Crypto.MLKEM.mlkem1024`. -/
abbrev kyber1024 : Params := mlkem1024

/-- Verification of the Kyber parameter values `n = 256`, `q = 3329`, and `k ∈ {2, 3, 4}`
(`main.tex:235`). -/
theorem kyber_standard_params_spec :
    (kyber512.n = 256 ∧ kyber512.q = 3329 ∧ kyber512.k = 2) ∧
    (kyber768.n = 256 ∧ kyber768.q = 3329 ∧ kyber768.k = 3) ∧
    (kyber1024.n = 256 ∧ kyber1024.q = 3329 ∧ kyber1024.k = 4) := by
  decide

/-- Full Kyber PKE decryption noise polynomial including public-key compression error `c_t`:
`eᵀ r + e₂ + c_v - sᵀ e₁ + c_tᵀ r - sᵀ c_u` (`main.tex:239`). -/
@[expose] def kyberDecryptionNoiseWithCt {k n q : ℕ}
    (s e r e₁ ct cu : Fin k → Fin n → ZMod q) (e₂ cv : Fin n → ZMod q) : Fin n → ZMod q :=
  innerPoly e r + e₂ + cv - innerPoly s e₁ + innerPoly ct r - innerPoly s cu

/-- Exact decryption phase identity with public-key compression error `c_t` (`main.tex:239`):
if the decompressed ciphertext is `u' = Aᵀ r + e₁ + c_u` and
`v' = (A s + e + c_t)ᵀ r + e₂ + Decompress_1(m) + c_v`, then
`v' - sᵀ u' = Decompress_1(m) + kyberDecryptionNoiseWithCt s e r e₁ ct cu e₂ cv`. -/
theorem kyber_decrypt_phase_with_ct (P : Params)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ ct cu : Fin P.k → Fin P.n → ZMod P.q) (e₂ cv : Fin P.n → ZMod P.q)
    (m : Fin P.n → Bool) :
    let t' := moduleSISMap A s + e + ct
    let u' := moduleSISMap A.transpose r + e₁ + cu
    let v' := innerPoly t' r + e₂ + messagePoly P m + cv
    v' - innerPoly s u' =
      messagePoly P m + kyberDecryptionNoiseWithCt s e r e₁ ct cu e₂ cv := by
  intro t' u' v'
  have hAt : innerPoly s (moduleSISMap A.transpose r) = innerPoly (moduleSISMap A s) r := by
    simp only [innerPoly, moduleSISMap, Matrix.transpose_apply, negacyclicMul_sum,
      sum_negacyclicMul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [negacyclicMul_comm (s j), negacyclicMul_assoc, negacyclicMul_comm (r i) (s j),
      ← negacyclicMul_assoc]
  simp only [t', u', v', innerPoly_add_left, innerPoly_add_right, hAt, kyberDecryptionNoiseWithCt]
  abel_nf

/-- When public-key compression error `c_t = 0` (as in Kyber v3 / FIPS 203),
`kyberDecryptionNoiseWithCt` equals `Cslib.Crypto.MLKEM.decryptionNoise` (`main.tex:239`). -/
theorem kyberDecryptionNoiseWithCt_zero_eq_decryptionNoise (P : Params)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : Fin P.n → Bool) :
    let raw := encryptRaw P (moduleLWEKeyGen A s e) r e₁ e₂ m
    let cu := (decompressCiphertext P (compressCiphertext P raw)).1 - raw.1
    let cv := (decompressCiphertext P (compressCiphertext P raw)).2 - raw.2
    kyberDecryptionNoiseWithCt s e r e₁ 0 cu e₂ cv =
      decryptionNoise P A s e r e₁ e₂ m := by
  intro raw cu cv
  simp only [kyberDecryptionNoiseWithCt, decryptionNoise, innerPoly_zero_left, add_zero,
    innerPoly_comm s e₁, innerPoly_comm s cu, raw, cu, cv]
  abel

/-- For Kyber's modulus `q = 3329`, the noise threshold `B < ⌊q / 4⌋` (complement of the failure
event in `main.tex:239`) is equivalent to the exact one-bit decoding margin `4 * B + 2 < q`. -/
theorem kyber_noise_lt_quarter_iff_margin (B : ℕ) :
    B < 3329 / 4 ↔ 4 * B + 2 < 3329 := by
  omega

/-- **Kyber PKE decryption correctness under the `⌊q / 4⌋` threshold (`main.tex:239`)**: for any
Kyber parameter set with `P.q = 3329`, if `‖decryptionNoise‖_∞ < ⌊q / 4⌋`, then K-PKE decryption
recovers `m` exactly. -/
theorem kyber_pke_decrypt_eq_of_noise_lt_quarter (P : Params) (hq : P.q = 3329)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : Fin P.n → Bool)
    (hnoise : polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) < P.q / 4) :
    decrypt P s (encrypt P (moduleLWEKeyGen A s e) m (r, e₁, e₂)) = m := by
  have hmargin : 4 * polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) + 2 < P.q := by omega
  exact decrypt_encrypt_eq_of_noise_le P hmargin A s e r e₁ e₂ m
    (fun i => (polyInfNorm_le_iff _).mp le_rfl i)

/-- **Kyber KEM decapsulation correctness under the `⌊q / 4⌋` threshold (`main.tex:239, 243`)**:
for any Kyber parameter set with `P.q = 3329`, if `‖decryptionNoise‖_∞ < ⌊q / 4⌋`, then ML-KEM
decapsulation returns the encapsulated shared secret `(G (m, H pk)).1`. -/
theorem kyber_kem_decaps_eq_of_noise_lt_quarter (P : Params) [NeZero P.q] (hq : P.q = 3329)
    (G : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P)
    (H : PublicKey P → Fin 256 → Bool)
    (J : (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (s e : Fin P.k → Fin P.n → ZMod P.q)
    (z : Fin 256 → Bool) (m : Fin P.n → Bool)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q)
    (hG : (G (m, H (moduleLWEKeyGen A s e))).2 = (r, e₁, e₂))
    (hnoise : polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) < P.q / 4) :
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := H pk, seed := z }
    kemDecaps P G J dk (encrypt P pk m (G (m, H pk)).2) = (G (m, H pk)).1 := by
  have hmargin : 4 * polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) + 2 < P.q := by omega
  exact kemDecaps_encrypt_of_noise_le P hmargin G H J A s e z m r e₁ e₂ hG
    (fun i => (polyInfNorm_le_iff _).mp le_rfl i)

/-- **Concrete IND-CPA bound for Kyber PKE from Module-LWE** (`main.tex:235`), directly recalling
`Cslib.Crypto.MLKEM.cpaAdvantage_le`. -/
theorem kyber_pke_cpaAdvantage_le (P : Params) [NeZero P.q] {σ : Type} (A : CpaAdversary P σ) :
    (toExplicitCoinPKE P).cpaAdvantage A ≤
      (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P A false) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P A false)) +
      (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P A true) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P A true)) :=
  cpaAdvantage_le P A

/-- **Asymptotic IND-CPA security of Kyber PKE from Decision Module-LWE** (`main.tex:235`),
directly recalling `Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`. -/
theorem kyber_pke_indCPA_of_decisionModuleLWEWith {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂)) :
    (kpke P).INDCPA :=
  indCPA_kpkeIdealCoins_of_decisionModuleLWEWith hP hkey hct

/-- **Fujisaki–Okamoto IND-CPA to ROM IND-CCA lift** (`main.tex:243`), directly recalling
`Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.INDCPA.romINDCCA`. -/
theorem kyber_fujisakiOkamoto_romINDCCA
    {P : Protocols.FujisakiOkamoto.WordPKE} {keyLen : ℕ → ℕ}
    (hcpa : P.INDCPA) (hP : P.IsEfficient)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hfit : P.CiphertextFits) {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ) (hδneg : Negligible δ)
    (hmsg : Negligible fun n => ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) :
    P.ROMINDCCA keyLen :=
  hcpa.romINDCCA hP hkeyLen hfit hδ hδneg hmsg

/-- Decapsulation correctness experiment for any KEM `(keyGen, encaps, decaps)`: draw
`(pk, dk) ← keyGen` and `(c, k) ← encaps pk`, and check `decaps dk c = k`. -/
noncomputable def kemCorrectnessExp {PK DK CT K : Type} [DecidableEq K]
    (keyGen : ProbComp (PK × DK)) (encaps : PK → ProbComp (CT × K))
    (decaps : DK → CT → K) : PMF Bool :=
  (ProbComp.eval keyGen).bind fun keys =>
    (ProbComp.eval (encaps keys.1)).map fun ck => decide (decaps keys.2 ck.1 = ck.2)

/-- Decapsulation success probability `Pr[Decaps(sk, c) = K]` (`main.tex:244`). -/
noncomputable def kemSuccessProb {PK DK CT K : Type} [DecidableEq K]
    (keyGen : ProbComp (PK × DK)) (encaps : PK → ProbComp (CT × K))
    (decaps : DK → CT → K) : ℝ :=
  ((kemCorrectnessExp keyGen encaps decaps) true).toReal

/-- Characterization of `kemSuccessProb` as the real probability of `true` in the correctness
experiment. -/
theorem kemSuccessProb_eq {PK DK CT K : Type} [DecidableEq K]
    (keyGen : ProbComp (PK × DK)) (encaps : PK → ProbComp (CT × K))
    (decaps : DK → CT → K) :
    kemSuccessProb keyGen encaps decaps =
      (((ProbComp.eval keyGen).bind fun keys =>
        (ProbComp.eval (encaps keys.1)).map fun ck =>
          decide (decaps keys.2 ck.1 = ck.2)) true).toReal := by
  rfl

/-- True `(1 - δ)`-correctness of a KEM (repaired `main.tex:244`):
`Pr[Decaps(sk, c) = K] ≥ 1 - δ`. -/
def IsOneMinusDeltaCorrect {PK DK CT K : Type} [DecidableEq K]
    (keyGen : ProbComp (PK × DK)) (encaps : PK → ProbComp (CT × K))
    (decaps : DK → CT → K) (δ : ℝ) : Prop :=
  1 - δ ≤ kemSuccessProb keyGen encaps decaps

/-- Characterization of `(1 - δ)`-correctness. -/
theorem isOneMinusDeltaCorrect_iff {PK DK CT K : Type} [DecidableEq K]
    (keyGen : ProbComp (PK × DK)) (encaps : PK → ProbComp (CT × K))
    (decaps : DK → CT → K) (δ : ℝ) :
    IsOneMinusDeltaCorrect keyGen encaps decaps δ ↔
      1 - δ ≤ kemSuccessProb keyGen encaps decaps := by
  rfl

/-- **Formalization note witness (`main.tex:244`)**: the literal inequality
`Pr[Decaps(sk, c) = K] ≥ δ` in `main.tex:244` (missing `1 -`) is satisfied even by a broken KEM
whose decapsulation succeeds only with probability `1/2` (for `δ = 2⁻¹³⁹`, Kyber512's failure
bound), which fails true `(1 - δ)`-correctness `Pr[Decaps(sk, c) = K] ≥ 1 - δ`. -/
theorem literal_kem_correctness_ge_delta_counterexample :
    let keyGen : ProbComp (Unit × Unit) := pure ((), ())
    let encaps : Unit → ProbComp (Unit × Bool) := fun _ => do
      let b ← ProbComp.uniform Bool
      return ((), b)
    let decaps : Unit → Unit → Bool := fun _ _ => false
    let δ : ℝ := (2 : ℝ)⁻¹ ^ (139 : ℕ)
    δ ≤ kemSuccessProb keyGen encaps decaps ∧
      ¬ IsOneMinusDeltaCorrect keyGen encaps decaps δ := by
  intro keyGen encaps decaps δ
  have hprob : kemSuccessProb keyGen encaps decaps = 1 / 2 := by
    simp only [kemSuccessProb, kemCorrectnessExp, keyGen, encaps, decaps,
      ProbComp.eval_pure, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.pure_bind,
      PMF.map_bind, PMF.bind_apply]
    have hsum :
        (∑' a : Bool, (PMF.uniformOfFintype Bool) a *
          (PMF.map (fun ck : Unit × Bool => decide (false = ck.2)) (PMF.pure ((), a))) true) =
        (2 : ENNReal)⁻¹ := by
      rw [tsum_fintype, Fintype.sum_bool]
      simp [PMF.uniformOfFintype_apply]
    rw [hsum, ENNReal.toReal_inv]
    norm_num
  have hδ_lt : δ < 1 / 2 := by
    have hpow : (2 : ℝ)⁻¹ ^ (139 : ℕ) ≤ (2 : ℝ)⁻¹ ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
    have h2 : (2 : ℝ)⁻¹ ^ (2 : ℕ) < 1 / 2 := by norm_num
    exact lt_of_le_of_lt hpow h2
  refine ⟨?_, ?_⟩
  · rw [hprob]
    exact hδ_lt.le
  · rw [IsOneMinusDeltaCorrect, hprob]
    linarith

end Papers.arxiv_2504_06744
