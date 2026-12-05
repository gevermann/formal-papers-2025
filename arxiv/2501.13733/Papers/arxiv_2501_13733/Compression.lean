module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "Post-Quantum Stealth Address Protocols", arXiv:2501.13733,
   https://arxiv.org/abs/2501.13733. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Languages.Probabilistic.CenteredBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Modular Reduction, Rounding, Centered Binomial Distribution, and Compression

Formalization of Section 5.1 (`main.tex:256-335`, Definitions 15–21 and Theorem 1) of
*Post-Quantum Stealth Address Protocols* (`arXiv:2501.13733`), connecting the paper's definitions
directly to `Mathlib.Data.ZMod.ValMinAbs`, `Cslib.ProbComp.sampleCenteredBinomial`, and
`Cslib.Crypto.MLKEM`.

## Main definitions

* `modReduction`, `modReductionVal`: modular reduction `r mod q` (Definition 15,
  `main.tex:260-262`).
* `symMod`: symmetric modular reduction `r mod^+ q` via `ZMod.valMinAbs` (Definition 16,
  `main.tex:264-276`).
* `zmodInfNorm`, `polyInfNorm`, `polyVecInfNorm`: infinity norms on `ℤ_q`, `R_q`, and `R_q^k`
  (`main.tex:279`).
* `ceilRat`, `roundNearest`: ceiling function `⌈x⌉` and round-to-nearest-integer `⌈x⌋`
  (Definitions 17–18, `main.tex:283-293`).
* `centeredBinomial`, `centeredBinomialPoly`, `centeredBinomialVec`: centered binomial
  distributions `B_η` on `ℤ`, `R_q`, and `R_q^k` (Definition 19, `main.tex:295-307`).
* `compress`, `decompress`, `compressPoly`, `decompressPoly`, `compressVec`, `decompressVec`:
  compression and decompression maps on `ℤ_q`, `R_q`, and `R_q^k` (Definitions 20–21,
  `main.tex:313-325, 334`).

## Main results

* `isLeast_ceilRat`, `isLeast_roundNearest`, `roundNearest_natDiv_eq_roundDiv`: equivalence
  between the paper's rational rounding definitions and `Cslib.Crypto.MLKEM.roundDiv`.
* `theorem_1_compress_decompress_error_le`: **Theorem 1** (`main.tex:329-332`),
  `|(Decompress_q(Compress_q(x, d), d) - x) mod^+ q| ≤ ⌈q / 2^{d + 1}⌋`, generalized to all
  `q > 0` and `d : ℕ`, with extensions to `R_q` and `R_q^k`.
* `compress_one_decompress_one_add_of_lt_div_four`: 1-bit decoding correctness for any centered
  error with `‖w‖_∞ < ⌊q / 4⌋`.
* `symMod_literal_unreduced_counterexample`, `symMod_odd_prose_range_empty`: compiling witnesses
  for the formalization notes on Definition 16 (`main.tex:264-275`).
-/

public section

namespace Papers.arxiv_2501_13733

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Modular Reduction and Symmetric Modular Reduction (Defs. 15–16, `main.tex:260-276`) -/

/-- **Definition 15 (Modular reduction)** (`main.tex:260-262`): the residue class
`r mod q ∈ ℤ_q`. -/
def modReduction (q : ℕ) (r : ℤ) : ZMod q :=
  (r : ZMod q)

/-- The canonical representative `r' ∈ {0, …, q - 1}` of `r mod q` (Definition 15,
`main.tex:261`). -/
def modReductionVal (q : ℕ) (r : ℤ) : ℕ :=
  (modReduction q r).val

/-- For positive `q`, `modReductionVal q r < q`. -/
theorem modReductionVal_lt {q : ℕ} [NeZero q] (r : ℤ) : modReductionVal q r < q :=
  ZMod.val_lt (modReduction q r)

/-- Uniqueness of the canonical modular representative in `[0, q)` (Definition 15,
`main.tex:261`). -/
theorem modReductionVal_unique {q : ℕ} {r : ℤ} {r' : ℕ} (hr' : r' < q)
    (heq : (r' : ZMod q) = modReduction q r) : r' = modReductionVal q r := by
  rw [modReductionVal, ← heq, ZMod.val_natCast_of_lt hr']

/-- **Definition 16 (Symmetric modular reduction)** (`main.tex:264-276`): `r mod^+ q`, the unique
representative of `r mod q` in `(-q/2, q/2]` (equivalently `[-(q-1)/2, (q-1)/2]` for odd `q`). -/
def symMod (q : ℕ) (r : ℤ) : ℤ :=
  (r : ZMod q).valMinAbs

/-- `symMod q r` is congruent to `r` modulo `q`. -/
@[simp] theorem symMod_cast_zmod (q : ℕ) (r : ℤ) : (symMod q r : ZMod q) = (r : ZMod q) :=
  ZMod.coe_valMinAbs (r : ZMod q)

/-- `symMod q r` lies in `(-q/2, q/2]` for every positive modulus `q`. -/
theorem symMod_mem_Ioc {q : ℕ} [NeZero q] (r : ℤ) :
    -(q : ℤ) < 2 * symMod q r ∧ 2 * symMod q r ≤ q := by
  have h := ZMod.valMinAbs_mem_Ioc (r : ZMod q)
  rw [Set.mem_Ioc] at h
  rw [symMod]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For canonical representatives `0 ≤ r < q`, `symMod q r` agrees with the piecewise formula of
Definition 16 (`main.tex:267-272`). -/
theorem symMod_eq_piecewise_of_mem_range {q : ℕ} [NeZero q] {r : ℤ} (h0 : 0 ≤ r) (hr : r < q) :
    symMod q r = if r ≤ (q / 2 : ℕ) then r else r - q := by
  rw [symMod, ZMod.valMinAbs_def_pos]
  have hv : ((r : ZMod q).val : ℤ) = r := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 hr]
  have hiff : (r : ZMod q).val ≤ q / 2 ↔ r ≤ (q / 2 : ℕ) := by
    omega
  simp only [hiff]
  split_ifs
  · exact hv
  · omega

/-- For odd positive `q`, `symMod q r` lies in `[-(q-1)/2, (q-1)/2]`. -/
theorem symMod_odd_bounds {q : ℕ} (hq : 0 < q) (hodd : Odd q) (r : ℤ) :
    -(((q - 1) / 2 : ℕ) : ℤ) ≤ symMod q r ∧ symMod q r ≤ (((q - 1) / 2 : ℕ) : ℤ) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨m, rfl⟩ := hodd
  have ⟨h1, h2⟩ := symMod_mem_Ioc (q := 2 * m + 1) r
  omega

/-- Formalization note witness (`main.tex:264-273`): applying the literal unreduced piecewise
formula `if r ≤ q / 2 then r else r - q` to arbitrary `r : ℤ` fails to land in `(-q/2, q/2]` at
`q = 4` for `r = 8` and `r = -4`. -/
theorem symMod_literal_unreduced_counterexample :
    let lit (q : ℕ) (r : ℤ) : ℤ := if r ≤ (q / 2 : ℕ) then r else r - q
    ¬ (-(4 : ℤ) < 2 * lit 4 8 ∧ 2 * lit 4 8 ≤ 4) ∧
    ¬ (-(4 : ℤ) < 2 * lit 4 (-4) ∧ 2 * lit 4 (-4) ≤ 4) := by
  norm_num

/-- Formalization note witness (`main.tex:275`): the literal prose range
`(q - 1)/2 ≤ r' < (q - 1)/2` for odd `q` is empty for every `q : ℕ`. -/
theorem symMod_odd_prose_range_empty (q : ℕ) :
    ¬ ∃ r' : ℚ, ((q - 1 : ℤ) : ℚ) / 2 ≤ r' ∧ r' < ((q - 1 : ℤ) : ℚ) / 2 := by
  rintro ⟨r', h1, h2⟩
  linarith

/-! ### Infinity Norms on `ℤ_q`, `R_q`, and `R_q^k` (`main.tex:279`) -/

/-- The infinity norm `‖r‖_∞ := |r mod^+ q|` on `ℤ_q` (`main.tex:279`). -/
def zmodInfNorm {q : ℕ} (r : ZMod q) : ℕ :=
  r.valMinAbs.natAbs

/-- Characterization of `zmodInfNorm` via `ZMod.valMinAbs.natAbs`. -/
theorem zmodInfNorm_eq_natAbs_valMinAbs {q : ℕ} (r : ZMod q) :
    zmodInfNorm r = r.valMinAbs.natAbs := by
  rfl

@[simp] theorem zmodInfNorm_zero (q : ℕ) : zmodInfNorm (0 : ZMod q) = 0 := by
  simp [zmodInfNorm]

@[simp] theorem zmodInfNorm_neg {q : ℕ} (r : ZMod q) : zmodInfNorm (-r) = zmodInfNorm r :=
  ZMod.natAbs_valMinAbs_neg r

/-- Triangle inequality for `zmodInfNorm` on `ℤ_q`. -/
theorem zmodInfNorm_add_le {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodInfNorm (a + b) ≤ zmodInfNorm a + zmodInfNorm b := by
  have hcast : ((a.valMinAbs + b.valMinAbs : ℤ) : ZMod q) = a + b := by
    simp
  have hmin : (a + b).valMinAbs.natAbs ≤ (a.valMinAbs + b.valMinAbs).natAbs :=
    ZMod.natAbs_min_of_le_div_two q (a + b).valMinAbs (a.valMinAbs + b.valMinAbs)
      ((ZMod.coe_valMinAbs (a + b)).trans hcast.symm) (ZMod.natAbs_valMinAbs_le (a + b))
  exact hmin.trans (Int.natAbs_add_le a.valMinAbs b.valMinAbs)

/-- `zmodInfNorm` of an integer cast is bounded by its absolute value. -/
theorem zmodInfNorm_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    zmodInfNorm (z : ZMod q) ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two q (z : ZMod q).valMinAbs z (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)

/-- The infinity norm `‖r‖_∞ := max_i ‖r_i‖_∞` on `R_q` (`main.tex:279`). -/
def polyInfNorm {n q : ℕ} (r : Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun i => zmodInfNorm (r i)

/-- Characterization of `polyInfNorm r ≤ B`. -/
theorem polyInfNorm_le_iff {n q B : ℕ} (r : Fin n → ZMod q) :
    polyInfNorm r ≤ B ↔ ∀ i : Fin n, zmodInfNorm (r i) ≤ B := by
  simp [polyInfNorm, Finset.sup_le_iff]

/-- Strict upper bound characterization for `polyInfNorm r < B` (when `0 < B`). -/
theorem polyInfNorm_lt_iff {n q B : ℕ} (hB : 0 < B) (r : Fin n → ZMod q) :
    polyInfNorm r < B ↔ ∀ i : Fin n, zmodInfNorm (r i) < B := by
  constructor
  · intro h i
    exact lt_of_le_of_lt (Finset.le_sup (f := fun j => zmodInfNorm (r j)) (Finset.mem_univ i)) h
  · intro h
    have hle : polyInfNorm r ≤ B - 1 := (polyInfNorm_le_iff r).2 fun i => by
      have hi := h i
      omega
    omega

/-- Negation invariance of `polyInfNorm`. -/
@[simp] theorem polyInfNorm_neg {n q : ℕ} (r : Fin n → ZMod q) :
    polyInfNorm (-r) = polyInfNorm r := by
  simp [polyInfNorm]

/-- Triangle inequality for `polyInfNorm`. -/
theorem polyInfNorm_add_le {n q : ℕ} [NeZero q] (a b : Fin n → ZMod q) :
    polyInfNorm (a + b) ≤ polyInfNorm a + polyInfNorm b := by
  rw [polyInfNorm_le_iff]
  intro i
  calc zmodInfNorm ((a + b) i)
      ≤ zmodInfNorm (a i) + zmodInfNorm (b i) := zmodInfNorm_add_le (a i) (b i)
    _ ≤ polyInfNorm a + polyInfNorm b :=
        Nat.add_le_add
          (Finset.le_sup (f := fun j => zmodInfNorm (a j)) (Finset.mem_univ i))
          (Finset.le_sup (f := fun j => zmodInfNorm (b j)) (Finset.mem_univ i))

/-- The infinity norm `‖r‖_∞ := max_j ‖r_j‖_∞` on `R_q^k` (`main.tex:279`). -/
def polyVecInfNorm {k n q : ℕ} (r : Fin k → Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun j => polyInfNorm (r j)

/-- Characterization of `polyVecInfNorm r ≤ B`. -/
theorem polyVecInfNorm_le_iff {k n q B : ℕ} (r : Fin k → Fin n → ZMod q) :
    polyVecInfNorm r ≤ B ↔ ∀ j i, zmodInfNorm (r j i) ≤ B := by
  simp [polyVecInfNorm, polyInfNorm_le_iff, Finset.sup_le_iff]

/-- Equivalence between `polyVecInfNorm r ≤ B` and `Cslib.Crypto.ModuleSIS.inInfNormBound B r`. -/
theorem polyVecInfNorm_le_iff_inInfNormBound {k n q B : ℕ} (r : Fin k → Fin n → ZMod q) :
    polyVecInfNorm r ≤ B ↔ ModuleSIS.inInfNormBound B r := by
  rw [polyVecInfNorm_le_iff, ModuleSIS.inInfNormBound]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [zmodInfNorm, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

/-- Negation invariance of `polyVecInfNorm`. -/
@[simp] theorem polyVecInfNorm_neg {k n q : ℕ} (r : Fin k → Fin n → ZMod q) :
    polyVecInfNorm (-r) = polyVecInfNorm r := by
  simp [polyVecInfNorm]

/-- Triangle inequality for `polyVecInfNorm`. -/
theorem polyVecInfNorm_add_le {k n q : ℕ} [NeZero q] (a b : Fin k → Fin n → ZMod q) :
    polyVecInfNorm (a + b) ≤ polyVecInfNorm a + polyVecInfNorm b := by
  rw [polyVecInfNorm_le_iff]
  intro j i
  calc zmodInfNorm ((a + b) j i)
      ≤ zmodInfNorm (a j i) + zmodInfNorm (b j i) := zmodInfNorm_add_le (a j i) (b j i)
    _ ≤ polyInfNorm (a j) + polyInfNorm (b j) :=
        Nat.add_le_add
          (Finset.le_sup (f := fun s => zmodInfNorm (a j s)) (Finset.mem_univ i))
          (Finset.le_sup (f := fun s => zmodInfNorm (b j s)) (Finset.mem_univ i))
    _ ≤ polyVecInfNorm a + polyVecInfNorm b :=
        Nat.add_le_add
          (Finset.le_sup (f := fun l => polyInfNorm (a l)) (Finset.mem_univ j))
          (Finset.le_sup (f := fun l => polyInfNorm (b l)) (Finset.mem_univ j))

/-! ### Ceiling and Rounding to Nearest Integer (Definitions 17–18, `main.tex:283-293`) -/

/-- **Definition 17 (Ceiling function)** (`main.tex:283-288`): `⌈x⌉ := min {z ∈ ℤ | z ≥ x}` for
`x ∈ ℚ`. -/
abbrev ceilRat (x : ℚ) : ℤ :=
  ⌈x⌉

/-- `ceilRat x` is the least element of `{z : ℤ | x ≤ z}` (`main.tex:286`). -/
theorem isLeast_ceilRat (x : ℚ) : IsLeast {z : ℤ | x ≤ z} (ceilRat x) :=
  ⟨Int.le_ceil x, fun _ hz => Int.ceil_le.2 hz⟩

/-- **Definition 18 (Rounding to the nearest integer)** (`main.tex:290-293`):
`⌈x⌋ := min {z ∈ ℤ | z > x - 1/2}` (ties rounded up), implemented as `⌊x + 1/2⌋`. -/
def roundNearest (x : ℚ) : ℤ :=
  ⌊x + (1 / 2 : ℚ)⌋

/-- `roundNearest x` is the least element of `{z : ℤ | x - 1/2 < z}` (`main.tex:292`). -/
theorem isLeast_roundNearest (x : ℚ) :
    IsLeast {z : ℤ | x - (1 / 2 : ℚ) < z} (roundNearest x) := by
  rw [roundNearest]
  refine ⟨?_, ?_⟩
  · change x - (1 / 2 : ℚ) < (⌊x + (1 / 2 : ℚ)⌋ : ℚ)
    have h : x + (1 / 2 : ℚ) < (⌊x + (1 / 2 : ℚ)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    linarith [h]
  · intro z hz
    change x - (1 / 2 : ℚ) < (z : ℚ) at hz
    have hlt : x + (1 / 2 : ℚ) < ((z + 1 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hle : ⌊x + (1 / 2 : ℚ)⌋ < z + 1 := Int.floor_lt.2 hlt
    omega

/-- On nonnegative rationals `a / b` (`0 < b`), `roundNearest` agrees with
`Cslib.Crypto.MLKEM.roundDiv a b`. -/
theorem roundNearest_natDiv_eq_roundDiv {a b : ℕ} (hb : 0 < b) :
    roundNearest ((a : ℚ) / b) = (MLKEM.roundDiv a b : ℤ) := by
  have hbQ : (0 : ℚ) < b := Nat.cast_pos.2 hb
  obtain ⟨h₁, h₂⟩ := MLKEM.roundDiv_spec (a := a) hb
  rw [roundNearest, Int.floor_eq_iff]
  have h1Q : (2 * b * MLKEM.roundDiv a b : ℚ) ≤ 2 * a + b := by exact_mod_cast h₁
  have h2Q : (2 * a + b : ℚ) < 2 * b * MLKEM.roundDiv a b + 2 * b := by exact_mod_cast h₂
  have hrew : (a : ℚ) / b + 1 / 2 = (2 * a + b : ℚ) / (2 * b) := by
    field_simp
  rw [hrew]
  constructor
  · have hmul : ((MLKEM.roundDiv a b : ℕ) : ℚ) * (2 * b) ≤ (2 * a + b : ℚ) := by linarith
    exact (le_div_iff₀ (by positivity)).2 hmul
  · have hmul : (2 * a + b : ℚ) < (((MLKEM.roundDiv a b : ℕ) : ℚ) + 1) * (2 * b) := by linarith
    exact (div_lt_iff₀ (by positivity)).2 hmul

/-- `⌈q / 2⌋ = (q + 1) / 2` for every natural number `q`. -/
theorem roundNearest_half_eq (q : ℕ) : roundNearest ((q : ℚ) / 2) = (((q + 1) / 2 : ℕ) : ℤ) := by
  have h := roundNearest_natDiv_eq_roundDiv (a := q) (b := 2) (by norm_num)
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, h]
  congr 1
  unfold MLKEM.roundDiv
  omega

/-! ### Centered Binomial Distribution (Definition 19, `main.tex:295-307`) -/

/-- **Definition 19 (Centered binomial distribution `B_η`)** (`main.tex:295-301`):
`∑_{i=1}^η (a_i - b_i)` for independent `a_i, b_i ~ Ber(1/2)` (recalled from
`Cslib.ProbComp.sampleCenteredBinomial`). -/
noncomputable abbrev centeredBinomial (η : ℕ) : ProbComp ℤ :=
  Cslib.ProbComp.sampleCenteredBinomial η

/-- Polynomial sampled coefficientwise from `B_η` modulo `q` (`main.tex:307`). -/
noncomputable abbrev centeredBinomialPoly (n q η : ℕ) : ProbComp (Fin n → ZMod q) :=
  MLKEM.samplePolyCBD n q η

/-- Module vector of `k` polynomials sampled from `B_η^k` modulo `q` (`main.tex:307`). -/
noncomputable abbrev centeredBinomialVec (k n q η : ℕ) : ProbComp (Fin k → Fin n → ZMod q) :=
  MLKEM.sampleVecCBD k n q η

/-- Support characterization (`main.tex:303`): `B_η` is supported exactly on `{-η, …, η}`. -/
theorem mem_support_centeredBinomial_iff (η : ℕ) (z : ℤ) :
    z ∈ (ProbComp.eval (centeredBinomial η)).support ↔ -(η : ℤ) ≤ z ∧ z ≤ η := by
  rw [centeredBinomial, ProbComp.mem_support_sampleCenteredBinomial_iff]
  omega

/-- Symmetry of `B_η`: negating a `B_η` sample preserves its distribution. -/
theorem map_neg_eval_centeredBinomial (η : ℕ) :
    (ProbComp.eval (centeredBinomial η)).map Neg.neg = ProbComp.eval (centeredBinomial η) :=
  ProbComp.map_neg_eval_sampleCenteredBinomial η

/-- Every polynomial in the support of `centeredBinomialPoly n q η` satisfies `‖f‖_∞ ≤ η`. -/
theorem polyInfNorm_le_of_mem_support_centeredBinomialPoly {n q η : ℕ} [NeZero q]
    {f : Fin n → ZMod q} (hf : f ∈ (ProbComp.eval (centeredBinomialPoly n q η)).support) :
    polyInfNorm f ≤ η := by
  rw [polyInfNorm_le_iff]
  simp only [centeredBinomialPoly, MLKEM.samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
  obtain ⟨coeffs, hcoeffs, rfl⟩ := hf
  intro i
  have hi : coeffs i ∈ (ProbComp.eval (ProbComp.sampleCenteredBinomial η)).support :=
    (ProbComp.mem_support_pi_iff (fun _ : Fin n => ProbComp.sampleCenteredBinomial η) coeffs).mp
      hcoeffs i
  rw [ProbComp.mem_support_sampleCenteredBinomial_iff] at hi
  exact (zmodInfNorm_intCast_le (coeffs i)).trans hi

/-- Every module vector in the support of `centeredBinomialVec k n q η` satisfies `‖v‖_∞ ≤ η`. -/
theorem polyVecInfNorm_le_of_mem_support_centeredBinomialVec {k n q η : ℕ} [NeZero q]
    {v : Fin k → Fin n → ZMod q}
    (hv : v ∈ (ProbComp.eval (centeredBinomialVec k n q η)).support) :
    polyVecInfNorm v ≤ η := by
  rw [polyVecInfNorm_le_iff]
  simp only [centeredBinomialVec, MLKEM.sampleVecCBD] at hv
  intro j i
  have hj : v j ∈ (ProbComp.eval (centeredBinomialPoly n q η)).support :=
    (ProbComp.mem_support_pi_iff (fun _ : Fin k => MLKEM.samplePolyCBD n q η) v).mp hv j
  exact (polyInfNorm_le_iff (v j)).1
    (polyInfNorm_le_of_mem_support_centeredBinomialPoly hj) i

/-! ### Compression, Decompression, and Theorem 1 (Defs. 20–21 & Thm. 1, `main.tex:313-335`) -/

/-- **Definition 20 (Compression)** (`main.tex:313-319`):
`Compress_q(x, d) := ⌈(2^d · x) / q⌋ mod 2^d` (recalled from `Cslib.Crypto.MLKEM.compress`). -/
abbrev compress (q d : ℕ) (x : ZMod q) : ZMod (2 ^ d) :=
  MLKEM.compress q d x

/-- **Definition 21 (Decompression)** (`main.tex:321-325`):
`Decompress_q(x, d) := ⌈(q · x) / 2^d⌋ mod q` (recalled from `Cslib.Crypto.MLKEM.decompress`). -/
abbrev decompress (q d : ℕ) (y : ZMod (2 ^ d)) : ZMod q :=
  MLKEM.decompress q d y

/-- Coefficientwise compression on `R_q` (`main.tex:334`). -/
abbrev compressPoly {n : ℕ} (q d : ℕ) (f : Fin n → ZMod q) : Fin n → ZMod (2 ^ d) :=
  MLKEM.compressPoly q d f

/-- Coefficientwise decompression on `R_q` (`main.tex:334`). -/
abbrev decompressPoly {n : ℕ} (q d : ℕ) (f : Fin n → ZMod (2 ^ d)) : Fin n → ZMod q :=
  MLKEM.decompressPoly q d f

/-- Entrywise compression on `R_q^k` (`main.tex:334`). -/
def compressVec {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod q) :
    Fin k → Fin n → ZMod (2 ^ d) :=
  fun j => compressPoly q d (v j)

/-- Entrywise decompression on `R_q^k` (`main.tex:334`). -/
def decompressVec {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod (2 ^ d)) :
    Fin k → Fin n → ZMod q :=
  fun j => decompressPoly q d (v j)

@[simp] theorem compressVec_apply {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod q) (j : Fin k) :
    compressVec q d v j = compressPoly q d (v j) := by
  rfl

@[simp] theorem decompressVec_apply {k n : ℕ} (q d : ℕ) (v : Fin k → Fin n → ZMod (2 ^ d))
    (j : Fin k) :
    decompressVec q d v j = decompressPoly q d (v j) := by
  rfl

/-- Exact match between `compress` and Definition 20's rational rounding formula
`⌈(2^d · x) / q⌋ mod 2^d` (`main.tex:317`). -/
theorem compress_eq_roundNearest {q : ℕ} [NeZero q] (d : ℕ) (x : ZMod q) :
    compress q d x =
      ((roundNearest (((2 ^ d * x.val : ℕ) : ℚ) / q) : ℤ) : ZMod (2 ^ d)) := by
  have hq : 0 < q := NeZero.pos q
  rw [roundNearest_natDiv_eq_roundDiv hq, Int.cast_natCast]
  rfl

/-- Exact match between `decompress` and Definition 21's rational rounding formula
`⌈(q · y) / 2^d⌋ mod q` (`main.tex:323`). -/
theorem decompress_eq_roundNearest (q d : ℕ) (y : ZMod (2 ^ d)) :
    decompress q d y =
      ((roundNearest (((q * y.val : ℕ) : ℚ) / (2 ^ d : ℕ)) : ℤ) : ZMod q) := by
  rw [roundNearest_natDiv_eq_roundDiv (Nat.two_pow_pos d), Int.cast_natCast]
  rfl

/-- For positive `q`, the condition `d < ⌈log₂ q⌉` in Definitions 20–21 and Theorem 1 is equivalent
to `2^d < q`. -/
theorem two_pow_lt_iff_lt_ceil_logb_two {q d : ℕ} (hq : 0 < q) :
    2 ^ d < q ↔ (d : ℤ) < ⌈Real.logb 2 q⌉ := by
  rw [Int.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) (Nat.cast_pos.2 hq)]
  rw [show ((d : ℤ) : ℝ) = (d : ℝ) by norm_cast, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- Compression inverts decompression whenever `d < ⌈log₂ q⌉` (i.e. `2^d < q`). -/
theorem compress_decompress_of_lt_ceil_logb {q d : ℕ} (hq : 0 < q)
    (hd : (d : ℤ) < ⌈Real.logb 2 q⌉) (y : ZMod (2 ^ d)) :
    compress q d (decompress q d y) = y :=
  MLKEM.compress_decompress ((two_pow_lt_iff_lt_ceil_logb_two hq).2 hd) y

/-- **Theorem 1** (`main.tex:329-332`): for every positive modulus `q`, every width `d`, and every
`x ∈ ℤ_q`, setting `x' := Decompress_q(Compress_q(x, d), d)` satisfies
`|(x' - x) mod^+ q| ≤ ⌈q / 2^{d + 1}⌋`.
(This strictly generalizes `main.tex:329-332`, since the proof requires neither `0 < d` nor
`d < ⌈log₂ q⌉`.) -/
theorem theorem_1_compress_decompress_error_le {q : ℕ} [NeZero q] (d : ℕ) (x : ZMod q) :
    (zmodInfNorm (decompress q d (compress q d x) - x) : ℤ) ≤
      roundNearest ((q : ℚ) / (2 ^ (d + 1) : ℕ)) := by
  rw [roundNearest_natDiv_eq_roundDiv (Nat.two_pow_pos (d + 1))]
  exact_mod_cast MLKEM.natAbs_valMinAbs_decompress_compress_sub_le d x

/-- Extension of Theorem 1 to polynomials in `R_q` (`main.tex:334`). -/
theorem polyInfNorm_decompressPoly_compressPoly_sub_le {n q : ℕ} [NeZero q] (d : ℕ)
    (f : Fin n → ZMod q) :
    (polyInfNorm (decompressPoly q d (compressPoly q d f) - f) : ℤ) ≤
      roundNearest ((q : ℚ) / (2 ^ (d + 1) : ℕ)) := by
  rw [roundNearest_natDiv_eq_roundDiv (Nat.two_pow_pos (d + 1))]
  exact_mod_cast (polyInfNorm_le_iff _).2 fun i =>
    MLKEM.natAbs_valMinAbs_decompress_compress_sub_le d (f i)

/-- Extension of Theorem 1 to module vectors in `R_q^k` (`main.tex:334`). -/
theorem polyVecInfNorm_decompressVec_compressVec_sub_le {k n q : ℕ} [NeZero q] (d : ℕ)
    (v : Fin k → Fin n → ZMod q) :
    (polyVecInfNorm (decompressVec q d (compressVec q d v) - v) : ℤ) ≤
      roundNearest ((q : ℚ) / (2 ^ (d + 1) : ℕ)) := by
  rw [roundNearest_natDiv_eq_roundDiv (Nat.two_pow_pos (d + 1))]
  exact_mod_cast (polyVecInfNorm_le_iff _).2 fun j i =>
    MLKEM.natAbs_valMinAbs_decompress_compress_sub_le d (v j i)

/-- **One-bit decoding under the `⌊q / 4⌋` threshold** (`main.tex:394, 414`): for any modulus `q`,
bit `y ∈ ℤ_2`, and error `w ∈ ℤ_q` with `‖w‖_∞ < ⌊q / 4⌋`,
`Compress_q(Decompress_q(y, 1) + w, 1) = y`. -/
theorem compress_one_decompress_one_add_of_lt_div_four {q : ℕ} (y : ZMod (2 ^ 1)) {w : ZMod q}
    (hw : zmodInfNorm w < q / 4) :
    compress q 1 (decompress q 1 y + w) = y := by
  have hB : 4 * zmodInfNorm w + 2 < q := by omega
  exact MLKEM.compress_one_decompress_one_add hB y le_rfl

/-- Concrete Kyber parameter verification (`q = 3329`, `d_t = d_u = 10`, `d_v = 4`):
`⌈3329 / 2^{11}⌉ = 2` and `⌈3329 / 2^5⌉ = 104`, with non-degenerate error witness. -/
theorem witness_kyber_compression_bounds :
    roundNearest (((3329 : ℕ) : ℚ) / ((2 ^ (10 + 1) : ℕ) : ℚ)) = 2 ∧
    roundNearest (((3329 : ℕ) : ℚ) / ((2 ^ (4 + 1) : ℕ) : ℚ)) = 104 ∧
    (zmodInfNorm (decompress 3329 4 (compress 3329 4 (100 : ZMod 3329)) - (100 : ZMod 3329)) : ℤ)
      ≤ 104 := by
  have h10 : roundNearest (((3329 : ℕ) : ℚ) / ((2 ^ (10 + 1) : ℕ) : ℚ)) = 2 := by
    rw [roundNearest_natDiv_eq_roundDiv (by norm_num)]
    norm_num [MLKEM.roundDiv]
  have h4 : roundNearest (((3329 : ℕ) : ℚ) / ((2 ^ (4 + 1) : ℕ) : ℚ)) = 104 := by
    rw [roundNearest_natDiv_eq_roundDiv (by norm_num)]
    norm_num [MLKEM.roundDiv]
  refine ⟨h10, h4, ?_⟩
  have h := theorem_1_compress_decompress_error_le (q := 3329) 4 (100 : ZMod 3329)
  exact h4 ▸ h

end Papers.arxiv_2501_13733
