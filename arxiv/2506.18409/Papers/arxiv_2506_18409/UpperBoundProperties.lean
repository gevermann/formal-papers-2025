module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2506_18409.UpperBounds

import Mathlib.Data.EReal.Basic

/-!
# Properties of the Upper Bound Functional, Truncation Formula, and Maximization Algorithms

This module formalizes Proposition `prop:simpleFuprop` (Subsection 3.1), Subsection 3.3.2
(Properties of `fuFun` as an upper bound of `ksInf u`, formula optimality), and Subsection 3.4
(Finite truncation theorem and maximization algorithms) of Assalé Adjé, *On the Maximization of
Real Sequences* (`arXiv:2506.18409v2`).

## Main declarations

* `Papers.arxiv_2506_18409.fuFunReal`, `Papers.arxiv_2506_18409.enatToEReal` — real-valued
  projection of `fuFun` and order embedding `ℕ∞ → EReal`.
* `Papers.arxiv_2506_18409.fuFun_lt_top`, `fuFun_pos_of_ne_zero`, `fuFun_zero_eq_zero_iff`,
  `floor_fuFun_succ_eq_sInf_apply`, `floor_fuFun_succ_eq_sInf_invFun`, `natCast_le_fuFun` —
  well-definedness, hitting-time, and lower-bound properties (`prop:simpleFuprop`).
* `Papers.arxiv_2506_18409.lt_of_fuFun_lt`, `fuFun_antitone_of_evDec`,
  `fuFun_antitone_of_evCst` — tail-domination and antitonicity properties (`mainprop`).
* `Papers.arxiv_2506_18409.lt_of_fuFun_lt_zeroDec`, `fuFun_antitone_zeroDec`,
  `fuFun_antitone_zeroCst` — monotone specialization (`mainpropmon`).
* `Papers.arxiv_2506_18409.ksInf_le_fuFun`, `ksNat_le_fuFun_of_usefullyDec`,
  `fuFun_ksNat_le_of_usefullyDec`, `iInf_fuFun_eq_ksNat_of_evCst`,
  `ksNat_le_fuFun_zeroDec`, `fuFun_ksNat_le_zeroDec`, `iInf_fuFun_eq_ksNat_of_zeroCst` —
  upper bounds on `ksInf u` and `ksNat u` and attainment of the minimum (`inter`, `intercst`).
* `Papers.arxiv_2506_18409.formula_optimality`, `formula_optimality_attained` — exact infimum
  characterization of `ksInf u` (`formulaopt`).
* `Papers.arxiv_2506_18409.seqSupReal_eq_finset_sup_of_usefullyDec`,
  `seqSupReal_eq_finset_sup_of_zeroCst` — finite-prefix maximization theorems (`summary3`).
* `Papers.arxiv_2506_18409.algEvDecRun`, `algZeroDecRun`, `algCstRun`,
  `algEvDecRunMax`, `algZeroDecRunMax`, `algCstRunMax` (with `*_correct` theorems) —
  maximization algorithms for eventually decreasing (`algomaingen`), its `monIndex = 0`
  specialization, and constant (`algomaincst`) upper bounds.

## Source correspondence

* `prop:simpleFuprop` (1–3) — `fuFun_lt_top`, `fuFun_pos_of_ne_zero`, `fuFun_zero_eq_zero_iff`,
  `floor_fuFun_succ_eq_sInf_apply`, `floor_fuFun_succ_eq_sInf_invFun`, `natCast_le_fuFun`.
* `mainprop` (1–3) — `lt_of_fuFun_lt`, `fuFun_antitone_of_evDec`, `fuFun_antitone_of_evCst`.
* `mainpropmon` (1–2) — `lt_of_fuFun_lt_zeroDec`, `fuFun_antitone_zeroDec`,
  `fuFun_antitone_zeroCst`.
* `inter` (1–3) — `ksInf_le_fuFun`, `ksNat_le_fuFun_of_usefullyDec`,
  `fuFun_ksNat_le_of_usefullyDec`, `iInf_fuFun_eq_ksNat_of_evCst`.
* `intercst` (1–3) — `ksNat_le_fuFun_zeroDec`, `fuFun_ksNat_le_zeroDec`,
  `iInf_fuFun_eq_ksNat_of_zeroCst`.
* `formulaopt` — `formula_optimality`, `formula_optimality_attained`.
* `summary3` (1–2) — `seqSupReal_eq_finset_sup_of_usefullyDec`,
  `seqSupReal_eq_finset_sup_of_zeroCst`.
* `algomaingen` (including the `monIndex = 0` specialization) and `algomaincst` — `algEvDecRun`,
  `algZeroDecRun`, `algCstRun` and their `Max` variants returning `ksNat u`.

## Formalization notes

* In `algomaingen`, placing `if vmax < u_k` inside `if k ∈ res(u, h)` can skip the maximizer when
  `Argmax(u)` lies outside `res(u, h)` (witnessed in `Papers.arxiv_2506_18409.ErrataWitnesses`);
  `algEvDecRun` and its `monIndex = 0` specialization `algZeroDecRun` perform the maximum update
  unconditionally at each visited index `k`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open Filter Set

/-! ### Auxiliary projections, order embeddings, and argmax index characterizations -/

/-- Real-valued projection `(fuFun u k h β).toReal` of the upper bound functional. -/
def fuFunReal (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ :=
  (fuFun u k h β).toReal

/-- Definition lemma for `fuFunReal`. -/
theorem fuFunReal_def (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    fuFunReal u k h β = (fuFun u k h β).toReal :=
  rfl

/-- Evaluation of `fuFunReal` when `(h, β) ∈ gammaSet u` and `k ∈ resSet u h`. -/
theorem fuFunReal_of_mem {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    fuFunReal u k h β = Real.log ((h k).invFun (u k)) / Real.log (β k).1 := by
  rw [fuFunReal_def, fuFun_of_mem hmem hk, EReal.toReal_coe]

/-- Lifting `fuFunReal` back to `EReal` when `(h, β) ∈ gammaSet u` and `k ∈ resSet u h`. -/
@[simp]
theorem coe_fuFunReal {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    (fuFunReal u k h β : EReal) = fuFun u k h β := by
  rw [fuFunReal_of_mem hmem hk, fuFun_of_mem hmem hk]

/-- `fuFunReal` is always nonnegative. -/
theorem fuFunReal_nonneg (u : ℕ → ℝ) (k : ℕ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) :
    0 ≤ fuFunReal u k h β :=
  EReal.toReal_nonneg (fuFun_nonneg u k h β)

/-- Order-preserving embedding from `ℕ∞` into `EReal`. -/
def enatToEReal : ℕ∞ → EReal
  | ⊤ => ⊤
  | (m : ℕ) => ((m : ℝ) : EReal)

/-- Value of `enatToEReal` at `⊤`. -/
@[simp, grind =]
theorem enatToEReal_top : enatToEReal ⊤ = ⊤ :=
  rfl

/-- Value of `enatToEReal` at a natural number `(m : ℕ∞)`. -/
@[simp, grind =]
theorem enatToEReal_coe (m : ℕ) : enatToEReal (m : ℕ∞) = ((m : ℝ) : EReal) :=
  rfl

/-- Value of `enatToEReal` at `0`. -/
@[simp]
theorem enatToEReal_zero : enatToEReal 0 = 0 := by
  rw [← Nat.cast_zero, enatToEReal_coe]
  simp

/-- `enatToEReal` reflects and preserves `≤`. -/
@[simp]
theorem enatToEReal_le_iff {a b : ℕ∞} : enatToEReal a ≤ enatToEReal b ↔ a ≤ b := by
  cases a with
  | top =>
    cases b with
    | top => simp
    | coe n =>
      rw [enatToEReal_top, enatToEReal_coe]
      simp
  | coe m =>
    cases b with
    | top => simp
    | coe n =>
      simp [enatToEReal_coe]

/-- `enatToEReal` is monotone. -/
theorem enatToEReal_mono : Monotone enatToEReal :=
  fun _ _ h ↦ enatToEReal_le_iff.mpr h

/-- `enatToEReal` reflects and preserves `<`. -/
@[simp]
theorem enatToEReal_lt_iff {a b : ℕ∞} : enatToEReal a < enatToEReal b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, enatToEReal_le_iff, enatToEReal_le_iff]

/-- `enatToEReal a = ⊤` iff `a = ⊤`. -/
@[simp]
theorem enatToEReal_eq_top_iff {a : ℕ∞} : enatToEReal a = ⊤ ↔ a = ⊤ := by
  cases a <;> simp

/-- `kNat u` is the least element of `argmaxSet u` when `u ∈ LambdaSet` and `rStrictSet u` is
nonempty. -/
private theorem kNat_eq_least_argmaxSet {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    kNat u ∈ argmaxSet u ∧
      (∀ k ∈ argmaxSet u, kNat u ≤ k) ∧
      u (kNat u) = seqSupReal u ∧
      ∀ i < kNat u, u i < u (kNat u) := by
  have hdelta : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr
  obtain ⟨hks_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  have harg_ne : (argmaxSet u).Nonempty := ⟨ksNat u, hks_arg⟩
  have hd_ne : (deltaSet u).Nonempty := (argmaxSet_nonempty_iff_deltaSet_nonempty hu).mp harg_ne
  have hinf := kInf_eq_sInf_argmaxSet hu
  rw [← coe_kNat_eq_kInf hd_ne, sInf_image, ← ENat.natCast_sInf harg_ne] at hinf
  have hk_eq : kNat u = sInf (argmaxSet u) := Nat.cast_injective hinf
  have hk_mem : kNat u ∈ argmaxSet u := hk_eq ▸ Nat.sInf_mem harg_ne
  have hk_le : ∀ k ∈ argmaxSet u, kNat u ≤ k := fun k hk ↦ hk_eq ▸ Nat.sInf_le hk
  have hk_val : u (kNat u) = seqSupReal u := by
    have hE : (u (kNat u) : EReal) = (seqSupReal u : EReal) :=
      (mem_argmaxSet_iff.mp hk_mem).trans (coe_seqSupReal hu).symm
    exact EReal.coe_eq_coe_iff.mp hE
  have hk_strict : ∀ i < kNat u, u i < u (kNat u) := by
    intro i hi
    refine lt_of_le_of_ne (mem_argmaxSet_iff_forall_le.mp hk_mem i) fun heq ↦ ?_
    have hi_arg : i ∈ argmaxSet u := by
      rw [mem_argmaxSet_iff, heq]
      exact mem_argmaxSet_iff.mp hk_mem
    exact (not_le_of_gt hi) (hk_le i hi_arg)
  exact ⟨hk_mem, hk_le, hk_val, hk_strict⟩

/-- `ksNat u` is the greatest element of `argmaxSet u` when `u ∈ LambdaSet` and `rStrictSet u` is
nonempty. -/
private theorem ksNat_eq_greatest_argmaxSet {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    ksNat u ∈ argmaxSet u ∧
      (∀ k ∈ argmaxSet u, k ≤ ksNat u) ∧
      u (ksNat u) = seqSupReal u ∧
      ∀ i, ksNat u < i → u i < u (ksNat u) := by
  have hdelta : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr
  obtain ⟨hks_arg, hks_max, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  have hks_val : u (ksNat u) = seqSupReal u := by
    have hE : (u (ksNat u) : EReal) = (seqSupReal u : EReal) :=
      (mem_argmaxSet_iff.mp hks_arg).trans (coe_seqSupReal hu).symm
    exact EReal.coe_eq_coe_iff.mp hE
  have hks_strict : ∀ i, ksNat u < i → u i < u (ksNat u) := by
    intro i hi
    refine lt_of_le_of_ne (mem_argmaxSet_iff_forall_le.mp hks_arg i) fun heq ↦ ?_
    have hi_arg : i ∈ argmaxSet u := by
      rw [mem_argmaxSet_iff, heq]
      exact mem_argmaxSet_iff.mp hks_arg
    exact (not_le_of_gt hi) (hks_max i hi_arg)
  exact ⟨hks_arg, hks_max, hks_val, hks_strict⟩

/-! ### Basic and main properties of `fuFun` (`prop:simpleFuprop`, `mainprop`, `mainpropmon`) -/

/-- Proposition (`prop:simpleFuprop`, 1a): `fuFun u k h β < ⊤` whenever `(h, β) ∈ gammaSet u` and
`k ∈ resSet u h`. -/
theorem fuFun_lt_top {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) : fuFun u k h β < ⊤ :=
  fuFun_lt_top_iff.mpr ⟨hmem, hk⟩

/-- Proposition (`prop:simpleFuprop`, 1b): `0 < fuFunReal u k h β` for `k ≠ 0`. -/
theorem fuFunReal_pos_of_ne_zero {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) (hk0 : k ≠ 0) :
    0 < fuFunReal u k h β := by
  rw [fuFunReal_of_mem hmem hk]
  have hpos_k : 0 < k := Nat.pos_of_ne_zero hk0
  have h1 : u k < (h k).atOne := lt_atOne_of_mem_gammaSet_of_pos hmem hpos_k
  have hinv_pos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hk h1.le
  have hinv_lt1 : (h k).invFun (u k) < 1 := (h k).invFun_lt_one_of_lt hk.le h1
  have hnum : Real.log ((h k).invFun (u k)) < 0 := Real.log_neg hinv_pos hinv_lt1
  have hden : Real.log (β k).1 < 0 := Real.log_neg (β k).2.1 (β k).2.2
  exact div_pos_of_neg_of_neg hnum hden

/-- Proposition (`prop:simpleFuprop`, 1b): `0 < fuFun u k h β` whenever `k ≠ 0`,
`(h, β) ∈ gammaSet u`, and `k ∈ resSet u h`. -/
theorem fuFun_pos_of_ne_zero {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) (hk0 : k ≠ 0) :
    0 < fuFun u k h β := by
  rw [← coe_fuFunReal hmem hk, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact fuFunReal_pos_of_ne_zero hmem hk hk0

/-- Proposition (`prop:simpleFuprop`, 1c): `fuFun u 0 h β = 0 ↔ u 0 = (h 0).atOne` whenever
`(h, β) ∈ gammaSet u` and `0 ∈ resSet u h`. -/
theorem fuFun_zero_eq_zero_iff {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (h0 : 0 ∈ resSet u h) :
    fuFun u 0 h β = 0 ↔ u 0 = (h 0).atOne := by
  rw [fuFun_of_mem hmem h0, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  have hden_neg : Real.log (β 0).1 < 0 := Real.log_neg (β 0).2.1 (β 0).2.2
  have h1 : u 0 ≤ (h 0).atOne := le_atOne_zero_of_mem_gammaSet hmem
  have hy : u 0 ∈ Set.Icc (h 0).atZero (h 0).atOne := ⟨h0.le, h1⟩
  have hinv_pos : 0 < (h 0).invFun (u 0) := (h 0).invFun_pos_of_gt h0 h1
  have hinv_le1 : (h 0).invFun (u 0) ≤ 1 := (OmegaUnit.invFun_mem_Icc hy).2
  constructor
  · intro hdiv
    have hlog : Real.log ((h 0).invFun (u 0)) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right
      hden_neg.ne
    have hinv_eq : (h 0).invFun (u 0) = 1 := by
      by_contra hne
      have hlt : (h 0).invFun (u 0) < 1 := lt_of_le_of_ne hinv_le1 hne
      exact (Real.log_neg hinv_pos hlt).ne hlog
    have happly := congrArg (fun x : ℝ ↦
      if hx : x ∈ Set.Icc (0 : ℝ) 1 then (h 0) ⟨x, hx⟩ else 0) hinv_eq
    have hx0 : (h 0).invFun (u 0) ∈ Set.Icc (0 : ℝ) 1 := OmegaUnit.invFun_mem_Icc hy
    have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    simp only [hx0, hx1, ↓reduceDIte, OmegaUnit.apply_invFun hy] at happly
    exact happly
  · intro heq
    rw [heq, (h 0).invFun_atOne, Real.log_one, zero_div]

/-- Equality of the two hitting-time index sets in Proposition (`prop:simpleFuprop`, 2). -/
theorem apply_lt_set_eq_invFun_lt_set {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    {j : ℕ | (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ < u k} =
      {j : ℕ | (β k).1 ^ j < (h k).invFun (u k)} := by
  have hy : u k ∈ Set.Icc (h k).atZero (h k).atOne :=
    ⟨hk.le, le_atOne_of_mem_gammaFSet ⟨β, hmem⟩ k⟩
  ext j
  simp only [Set.mem_ofPred_eq]
  rw [← not_le, ← not_le]
  exact (OmegaUnit.invFun_le_iff_le hy).not.symm

/-- Equivalence between `(β k).1 ^ j < (h k).invFun (u k)` and
`Nat.floor (fuFun u k h β).toReal + 1 ≤ j`. -/
private theorem pow_lt_invFun_iff_floor_succ_le {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) (j : ℕ) :
    (β k).1 ^ j < (h k).invFun (u k) ↔ Nat.floor (fuFun u k h β).toReal + 1 ≤ j := by
  have h1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hmem⟩ k
  have hinv_pos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hk h1
  have hpow_pos : 0 < (β k).1 ^ j := unitOpen_pow_pos (β k) j
  have hden : Real.log (β k).1 < 0 := Real.log_neg (β k).2.1 (β k).2.2
  have hf_eq : (fuFun u k h β).toReal =
      Real.log ((h k).invFun (u k)) / Real.log (β k).1 :=
    fuFunReal_of_mem hmem hk
  have hf_nonneg : 0 ≤ (fuFun u k h β).toReal := fuFunReal_nonneg u k h β
  calc
    (β k).1 ^ j < (h k).invFun (u k)
      ↔ Real.log ((β k).1 ^ j) < Real.log ((h k).invFun (u k)) :=
        (Real.log_lt_log_iff hpow_pos hinv_pos).symm
    _ ↔ (j : ℝ) * Real.log (β k).1 < Real.log ((h k).invFun (u k)) := by
        rw [Real.log_pow]
    _ ↔ Real.log ((h k).invFun (u k)) / Real.log (β k).1 < (j : ℝ) := by
        rw [div_lt_iff_of_neg hden, mul_comm]
    _ ↔ (fuFun u k h β).toReal < (j : ℝ) := by
        rw [hf_eq]
    _ ↔ Nat.floor (fuFun u k h β).toReal < j :=
        (Nat.floor_lt hf_nonneg).symm
    _ ↔ Nat.floor (fuFun u k h β).toReal + 1 ≤ j :=
        Nat.succ_le_iff.symm

/-- Membership of `Nat.floor (fuFun u k h β).toReal + 1` in
`{j | (β k).1 ^ j < (h k).invFun (u k)}`. -/
theorem floor_fuFun_succ_mem_invFun_set {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    Nat.floor (fuFun u k h β).toReal + 1 ∈ {j : ℕ | (β k).1 ^ j < (h k).invFun (u k)} :=
  (pow_lt_invFun_iff_floor_succ_le hmem hk _).mpr le_rfl

/-- Membership of `Nat.floor (fuFun u k h β).toReal + 1` in the `OmegaUnit`-evaluation set. -/
theorem floor_fuFun_succ_mem_apply_set {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    Nat.floor (fuFun u k h β).toReal + 1 ∈
      {j : ℕ | (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ < u k} := by
  rw [apply_lt_set_eq_invFun_lt_set hmem hk]
  exact floor_fuFun_succ_mem_invFun_set hmem hk

/-- Nonemptiness of `{j : ℕ | (β k).1 ^ j < (h k).invFun (u k)}`. -/
theorem invFun_lt_set_nonempty {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    {j : ℕ | (β k).1 ^ j < (h k).invFun (u k)}.Nonempty :=
  ⟨_, floor_fuFun_succ_mem_invFun_set hmem hk⟩

/-- Nonemptiness of `{j : ℕ | (h k) ⟨(β k).1 ^ j, ...⟩ < u k}`. -/
theorem apply_lt_set_nonempty {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    {j : ℕ | (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ < u k}.Nonempty :=
  ⟨_, floor_fuFun_succ_mem_apply_set hmem hk⟩

/-- Proposition (`prop:simpleFuprop`, 2b): `Nat.floor (fuFun u k h β).toReal + 1` equals the
minimum of `{j : ℕ | (β k).1 ^ j < (h k).invFun (u k)}`. -/
theorem floor_fuFun_succ_eq_sInf_invFun {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    Nat.floor (fuFun u k h β).toReal + 1 = sInf {j : ℕ | (β k).1 ^ j < (h k).invFun (u k)} := by
  apply le_antisymm
  · exact le_csInf (invFun_lt_set_nonempty hmem hk) fun j hj ↦
      (pow_lt_invFun_iff_floor_succ_le hmem hk j).mp hj
  · exact Nat.sInf_le (floor_fuFun_succ_mem_invFun_set hmem hk)

/-- Proposition (`prop:simpleFuprop`, 2a): `Nat.floor (fuFun u k h β).toReal + 1` equals the
minimum of `{j : ℕ | (h k) ⟨(β k).1 ^ j, ...⟩ < u k}`. -/
theorem floor_fuFun_succ_eq_sInf_apply {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    Nat.floor (fuFun u k h β).toReal + 1 =
      sInf {j : ℕ | (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ < u k} := by
  rw [apply_lt_set_eq_invFun_lt_set hmem hk]
  exact floor_fuFun_succ_eq_sInf_invFun hmem hk

/-- Proposition (`prop:simpleFuprop`, 3, real version): `(k : ℝ) ≤ (fuFun u k h β).toReal`. -/
theorem natCast_le_fuFun_toReal {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    (k : ℝ) ≤ (fuFun u k h β).toReal := by
  have h1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hmem⟩ k
  have hinv_pos : 0 < (h k).invFun (u k) := (h k).invFun_pos_of_gt hk h1
  have hinv_le : (h k).invFun (u k) ≤ (β k).1 ^ k :=
    ((h k).invFun_le_iff_le ⟨hk.le, h1⟩).mpr (hmem k)
  have hlog_le : Real.log ((h k).invFun (u k)) ≤ Real.log ((β k).1 ^ k) :=
    Real.log_le_log hinv_pos hinv_le
  rw [Real.log_pow] at hlog_le
  have hden : Real.log (β k).1 < 0 := Real.log_neg (β k).2.1 (β k).2.2
  rw [← fuFunReal_def, fuFunReal_of_mem hmem hk]
  exact (le_div_iff_of_neg hden).mpr hlog_le

/-- Proposition (`prop:simpleFuprop`, 3): `(k : EReal) ≤ fuFun u k h β` whenever
`(h, β) ∈ gammaSet u` and `k ∈ resSet u h`. -/
theorem natCast_le_fuFun {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) (hk : k ∈ resSet u h) :
    (k : EReal) ≤ fuFun u k h β := by
  rw [← coe_fuFunReal hmem hk, ← EReal.coe_natCast, EReal.coe_le_coe_iff]
  exact natCast_le_fuFun_toReal hmem hk

/-- Theorem (`mainprop`, 1): if `(h, β) ∈ gammaEvDec u` and `monIndex h β ≤ k`, then every
index `j > fuFun u k h β` satisfies `u j < u k`. -/
theorem lt_of_fuFun_lt {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hdec : (h, β) ∈ gammaEvDec u) (hk_mon : monIndex h β ≤ k) (j : ℕ)
    (hj : fuFun u k h β < (j : EReal)) : u j < u k := by
  have hlt_top : fuFun u k h β < ⊤ := hj.trans (EReal.coe_lt_top j)
  obtain ⟨hmem, hk_res⟩ := fuFun_lt_top_iff.mp hlt_top
  rw [← coe_fuFunReal hmem hk_res, ← EReal.coe_natCast, EReal.coe_lt_coe_iff] at hj
  have hkj : k < j := Nat.cast_lt.mp ((natCast_le_fuFun_toReal hmem hk_res).trans_lt hj)
  have hfloor_le : Nat.floor (fuFun u k h β).toReal + 1 ≤ j :=
    Nat.succ_le_of_lt ((Nat.floor_lt (fuFunReal_nonneg u k h β)).mpr hj)
  have hpow_lt : (β k).1 ^ j < (h k).invFun (u k) :=
    (pow_lt_invFun_iff_floor_succ_le hmem hk_res j).mpr hfloor_le
  have happly_lt : (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ < u k := by
    change j ∈ {i : ℕ | (h k) ⟨(β k).1 ^ i, unitOpen_pow_mem_Icc (β k) i⟩ < u k}
    rw [apply_lt_set_eq_invFun_lt_set hmem hk_res]
    exact hpow_lt
  obtain ⟨hh_le, hβ_le⟩ := antitone_from_monIndex hdec hk_mon hkj.le
  have hpow_le : (⟨(β j).1 ^ j, unitOpen_pow_mem_Icc (β j) j⟩ : Set.Icc (0 : ℝ) 1) ≤
      ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ :=
    Subtype.mk_le_mk.mpr (pow_le_pow_left₀ (β j).2.1.le hβ_le j)
  calc
    u j ≤ (h j) ⟨(β j).1 ^ j, unitOpen_pow_mem_Icc (β j) j⟩ := hmem j
    _ ≤ (h k) ⟨(β j).1 ^ j, unitOpen_pow_mem_Icc (β j) j⟩ := hh_le _
    _ ≤ (h k) ⟨(β k).1 ^ j, unitOpen_pow_mem_Icc (β k) j⟩ := (h k).strictMono.monotone hpow_le
    _ < u k := happly_lt

/-- Theorem (`mainprop`, 2): for `(h, β) ∈ gammaEvDec u` and `monIndex h β ≤ j ≤ k`, if
`u j ≤ u k` then `fuFun u k h β ≤ fuFun u j h β`. -/
theorem fuFun_antitone_of_evDec {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hdec : (h, β) ∈ gammaEvDec u) (_hk_mon : monIndex h β ≤ k) (j : ℕ)
    (hj_mon : monIndex h β ≤ j) (hjk : j ≤ k) (hu : u j ≤ u k) :
    fuFun u k h β ≤ fuFun u j h β := by
  by_cases hj_res : j ∈ resSet u h
  · obtain ⟨hh_le, hβ_le⟩ := antitone_from_monIndex hdec hj_mon hjk
    have hk_res : k ∈ resSet u h :=
      ((OmegaUnit.atZero_le_of_le hh_le).trans_lt hj_res).trans_le hu
    rw [fuFun_of_mem hdec.1 hk_res, fuFun_of_mem hdec.1 hj_res, EReal.coe_le_coe_iff]
    have hj1 : u j ≤ (h j).atOne := le_atOne_of_mem_gammaFSet ⟨β, hdec.1⟩ j
    have hk1 : u k ≤ (h k).atOne := le_atOne_of_mem_gammaFSet ⟨β, hdec.1⟩ k
    have hyj_k : u j ∈ Set.Icc (h k).atZero (h k).atOne :=
      ⟨((OmegaUnit.atZero_le_of_le hh_le).trans_lt hj_res).le, hu.trans hk1⟩
    have hypair : u j ∈ imfPair (h k) (h j) := ⟨hyj_k, ⟨hj_res.le, hj1⟩⟩
    have hinv1 : (h j).invFun (u j) ≤ (h k).invFun (u j) :=
      (le_iff_invFun_le_of_imfPair_nonempty ⟨u j, hypair⟩).mp hh_le (u j) hypair
    have hinv2 : (h k).invFun (u j) ≤ (h k).invFun (u k) :=
      (h k).invFun_strictMonoOn.monotoneOn hyj_k ⟨hk_res.le, hk1⟩ hu
    have hinv_le : (h j).invFun (u j) ≤ (h k).invFun (u k) := hinv1.trans hinv2
    have hj_pos : 0 < (h j).invFun (u j) := (h j).invFun_pos_of_gt hj_res hj1
    have hk_le_pow : (h k).invFun (u k) ≤ (β k).1 ^ k :=
      ((h k).invFun_le_iff_le ⟨hk_res.le, hk1⟩).mpr (hdec.1 k)
    have hk_le1 : (h k).invFun (u k) ≤ 1 := hk_le_pow.trans (unitOpen_pow_mem_Icc (β k) k).2
    have hlog_le : Real.log ((h j).invFun (u j)) ≤ Real.log ((h k).invFun (u k)) :=
      Real.log_le_log hj_pos hinv_le
    have hk_log_nonpos : Real.log ((h k).invFun (u k)) ≤ 0 :=
      Real.log_nonpos (hj_pos.trans_le hinv_le).le hk_le1
    have hβ_log_le : Real.log (β k).1 ≤ Real.log (β j).1 := Real.log_le_log (β k).2.1 hβ_le
    have hj_den : Real.log (β j).1 < 0 := Real.log_neg (β j).2.1 (β j).2.2
    have hdiv1 := div_le_div_of_nonneg_left (neg_nonneg.mpr hk_log_nonpos)
      (neg_pos.mpr hj_den) (neg_le_neg hβ_log_le)
    have hdiv2 := div_le_div_of_nonneg_right (neg_le_neg hlog_le) (neg_pos.mpr hj_den).le
    simpa [neg_div_neg_eq] using hdiv1.trans hdiv2
  · rw [fuFun_of_not_mem (fun hc ↦ hj_res hc.2)]
    exact le_top

/-- Theorem (`mainprop`, 3): for `(h, β) ∈ gammaEvCst u` and `j, k ≥ cstIndex h β`, if
`u j ≤ u k` then `fuFun u k h β ≤ fuFun u j h β` (without requiring `j ≤ k`). -/
theorem fuFun_antitone_of_evCst {u : ℕ → ℝ} {k : ℕ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaEvCst u) (hk_cst : cstIndex h β ≤ k) (j : ℕ)
    (hj_cst : cstIndex h β ≤ j) (hu : u j ≤ u k) :
    fuFun u k h β ≤ fuFun u j h β := by
  by_cases hj_res : j ∈ resSet u h
  · have hk_eq := cstIndex_spec hcst k hk_cst
    have hj_eq := cstIndex_spec hcst j hj_cst
    have hhkj : h k = h j := hk_eq.1.trans hj_eq.1.symm
    have hβkj : β k = β j := hk_eq.2.trans hj_eq.2.symm
    have hk_res : k ∈ resSet u h := by
      rw [mem_resSet_iff, hhkj]
      exact hj_res.trans_le hu
    rw [fuFun_of_mem hcst.1 hk_res, fuFun_of_mem hcst.1 hj_res, EReal.coe_le_coe_iff]
    have hj1 : u j ≤ (h j).atOne := le_atOne_of_mem_gammaFSet ⟨β, hcst.1⟩ j
    have hk1 : u k ≤ (h j).atOne := hhkj ▸ le_atOne_of_mem_gammaFSet ⟨β, hcst.1⟩ k
    have hinv_le : (h j).invFun (u j) ≤ (h j).invFun (u k) :=
      (h j).invFun_strictMonoOn.monotoneOn ⟨hj_res.le, hj1⟩ ⟨hj_res.le.trans hu, hk1⟩ hu
    have hj_pos : 0 < (h j).invFun (u j) := (h j).invFun_pos_of_gt hj_res hj1
    have hlog_le : Real.log ((h j).invFun (u j)) ≤ Real.log ((h j).invFun (u k)) :=
      Real.log_le_log hj_pos hinv_le
    have hden_neg : Real.log (β j).1 < 0 := Real.log_neg (β j).2.1 (β j).2.2
    rw [hhkj, hβkj]
    exact div_le_div_of_nonpos_of_le hden_neg.le hlog_le
  · rw [fuFun_of_not_mem (fun hc ↦ hj_res hc.2)]
    exact le_top

/-- Corollary (`mainpropmon`, 1): for `(h, β) ∈ gammaZeroDec u` useful, every `j > fuFun u k h β`
satisfies `u j < u k`. -/
theorem lt_of_fuFun_lt_zeroDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (_hu : u ∈ LambdaSet) (_hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (_huse : IsUseful u h β) :
    ∀ k j : ℕ, fuFun u k h β < (j : EReal) → u j < u k := by
  intro k j hj
  exact lt_of_fuFun_lt (gammaZeroDec_subset_gammaEvDec u h0)
    ((monIndex_eq_zero_of_mem h0).le.trans (Nat.zero_le k)) j hj

/-- Corollary (`mainpropmon`, 2a): for `(h, β) ∈ gammaZeroDec u` useful, if `j ∈ resSet u h`,
`j ≤ k`, and `u j ≤ u k`, then `fuFun u k h β ≤ fuFun u j h β`. -/
theorem fuFun_antitone_zeroDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (_hu : u ∈ LambdaSet) (_hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (_huse : IsUseful u h β) :
    ∀ {j k : ℕ}, j ∈ resSet u h → j ≤ k → u j ≤ u k → fuFun u k h β ≤ fuFun u j h β := by
  intro j k _ hjk hle
  have hm := monIndex_eq_zero_of_mem h0
  exact fuFun_antitone_of_evDec (gammaZeroDec_subset_gammaEvDec u h0)
    (hm.le.trans (Nat.zero_le k)) j (hm.le.trans (Nat.zero_le j)) hjk hle

/-- Corollary (`mainpropmon`, 2b): for `(h, β) ∈ gammaZeroCst u` useful, if `j ∈ resSet u h` and
`u j ≤ u k`, then `fuFun u k h β ≤ fuFun u j h β`. -/
theorem fuFun_antitone_zeroCst {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (_hu : u ∈ LambdaSet) (_hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (_huse : IsUseful u h β) :
    ∀ {j k : ℕ}, j ∈ resSet u h → u j ≤ u k → fuFun u k h β ≤ fuFun u j h β := by
  intro j k _ hle
  have hc := cstIndex_eq_zero hcst
  exact fuFun_antitone_of_evCst (gammaZeroCst_subset_gammaEvCst u hcst)
    (hc.le.trans (Nat.zero_le k)) j (hc.le.trans (Nat.zero_le j)) hle

/-! ### Bounds on `ksInf` / `ksNat` and formula optimality (`inter`, `intercst`, `formulaopt`) -/

/-- Proposition (`inter`, 1): for any `u`, `(h, β) ∈ gammaSet u`, and `j ≥ ksInf u`, we have
`enatToEReal (ksInf u) ≤ fuFun u j h β`. -/
theorem ksInf_le_fuFun {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hmem : (h, β) ∈ gammaSet u) {j : ℕ} (hj : ksInf u ≤ (j : ℕ∞)) :
    enatToEReal (ksInf u) ≤ fuFun u j h β := by
  by_cases hj_res : j ∈ resSet u h
  · exact (enatToEReal_mono hj).trans (natCast_le_fuFun hmem hj_res)
  · rw [fuFun_of_not_mem (fun hc ↦ hj_res hc.2)]
    exact le_top

/-- Proposition (`inter`, 1, `ℕ` form): when `(deltaStrictSet u).Nonempty`, every `j ≥ ksNat u`
satisfies `((ksNat u : ℝ) : EReal) ≤ fuFun u j h β`. -/
theorem ksNat_le_fuFun {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hne : (deltaStrictSet u).Nonempty) (hmem : (h, β) ∈ gammaSet u) {j : ℕ}
    (hj : ksNat u ≤ j) : ((ksNat u : ℝ) : EReal) ≤ fuFun u j h β := by
  have hks_coe := coe_ksNat_eq_ksInf hne
  have hj_enat : ksInf u ≤ (j : ℕ∞) := hks_coe ▸ Nat.cast_le.mpr hj
  have hle := ksInf_le_fuFun hmem hj_enat
  rwa [← hks_coe, enatToEReal_coe] at hle

/-- Proposition (`inter`, 2a): if `IsUsefullyDec u h β`, then `u ∈ LambdaSet`,
`(deltaStrictSet u).Nonempty`, and `((ksNat u : ℝ) : EReal) ≤ fuFun u j h β` for all
`j ≥ monIndex h β`. -/
theorem ksNat_le_fuFun_of_usefullyDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (huse : IsUsefullyDec u h β) :
    u ∈ LambdaSet ∧ (deltaStrictSet u).Nonempty ∧
      ∀ j ≥ monIndex h β, ((ksNat u : ℝ) : EReal) ≤ fuFun u j h β := by
  have hu : u ∈ LambdaSet := (mem_lambdaSet_iff_gammaFEvDec_nonempty u).mpr
    ⟨h, huse.to_isUsefullyDecF.1⟩
  have hr : (rStrictSet u).Nonempty := (rStrictSet_nonempty_iff_exists_usefullyDec hu).mpr
    ⟨h, β, huse⟩
  have hdelta : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr
  obtain ⟨hks_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  refine ⟨hu, hdelta, fun j hj_mon ↦ ?_⟩
  by_contra hnot
  have hlt : fuFun u j h β < (ksNat u : EReal) := lt_of_not_ge hnot
  have hu_lt : u (ksNat u) < u j := lt_of_fuFun_lt huse.1 hj_mon (ksNat u) hlt
  have hu_le : u j ≤ u (ksNat u) := mem_argmaxSet_iff_forall_le.mp hks_arg j
  exact (lt_of_le_of_lt hu_le hu_lt).false

/-- Proposition (`inter`, 2b): if `IsUsefullyDec u h β` and `monIndex h β ≤ ksNat u`, then
`fuFun u (ksNat u) h β ≤ fuFun u j h β` for all `j ∈ [monIndex h β, ksNat u]`. -/
theorem fuFun_ksNat_le_of_usefullyDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (huse : IsUsefullyDec u h β) (hmon_ks : monIndex h β ≤ ksNat u) :
    ∀ j : ℕ, monIndex h β ≤ j → j ≤ ksNat u → fuFun u (ksNat u) h β ≤ fuFun u j h β := by
  obtain ⟨hu, hdelta, _⟩ := ksNat_le_fuFun_of_usefullyDec huse
  obtain ⟨hks_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  intro j hj_mon hj_le
  exact fuFun_antitone_of_evDec huse.1 hmon_ks j hj_mon hj_le
    (mem_argmaxSet_iff_forall_le.mp hks_arg j)

/-- Proposition (`inter`, 3): if `(h, β) ∈ gammaEvCst u`, `IsUsefullyDec u h β`, and
`cstIndex h β ≤ ksNat u`, then `ksNat u ∈ resSet u h`, `ksNat u` minimizes `fuFun u · h β` on
`resSet u h ∩ Set.Ici (monIndex h β)`, and the infimum equals `fuFun u (ksNat u) h β`. -/
theorem iInf_fuFun_eq_ksNat_of_evCst {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaEvCst u) (huse : IsUsefullyDec u h β)
    (hcst_ks : cstIndex h β ≤ ksNat u) :
    ksNat u ∈ resSet u h ∧ monIndex h β ≤ ksNat u ∧
      (∀ k ∈ resSet u h, monIndex h β ≤ k → fuFun u (ksNat u) h β ≤ fuFun u k h β) ∧
      (⨅ k ∈ resSet u h ∩ Set.Ici (monIndex h β), fuFun u k h β) = fuFun u (ksNat u) h β := by
  have hmon_ks : monIndex h β ≤ ksNat u := (monIndex_le_cstIndex hcst).trans hcst_ks
  obtain ⟨hu, hdelta, _⟩ := ksNat_le_fuFun_of_usefullyDec huse
  obtain ⟨hks_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu hdelta
  have hks_max : ∀ k : ℕ, u k ≤ u (ksNat u) := mem_argmaxSet_iff_forall_le.mp hks_arg
  obtain ⟨j0, hj0_res, hj0_mon⟩ := huse.2
  have hks_res : ksNat u ∈ resSet u h := by
    rw [mem_resSet_iff]
    rcases le_or_gt j0 (ksNat u) with hj0_le | hj0_gt
    · have hh_le : h (ksNat u) ≤ h j0 := (antitone_from_monIndex huse.1 hj0_mon hj0_le).1
      exact ((OmegaUnit.atZero_le_of_le hh_le).trans_lt hj0_res).trans_le (hks_max j0)
    · have hks_eq := (cstIndex_spec hcst (ksNat u) hcst_ks).1
      have hj0_eq := (cstIndex_spec hcst j0 (hcst_ks.trans hj0_gt.le)).1
      have hheq : h (ksNat u) = h j0 := hks_eq.trans hj0_eq.symm
      rw [hheq]
      exact hj0_res.trans_le (hks_max j0)
  have hmin : ∀ k ∈ resSet u h, monIndex h β ≤ k → fuFun u (ksNat u) h β ≤ fuFun u k h β := by
    intro k hk_res hk_mon
    rcases le_or_gt k (ksNat u) with hk_le | hk_gt
    · exact fuFun_ksNat_le_of_usefullyDec huse hmon_ks k hk_mon hk_le
    · exact fuFun_antitone_of_evCst hcst hcst_ks k (hcst_ks.trans hk_gt.le) (hks_max k)
  have hiInf : (⨅ k ∈ resSet u h ∩ Set.Ici (monIndex h β), fuFun u k h β) =
      fuFun u (ksNat u) h β := by
    apply le_antisymm
    · exact iInf₂_le (ksNat u) ⟨hks_res, hmon_ks⟩
    · exact le_iInf₂ fun k hk ↦ hmin k hk.1 hk.2
  exact ⟨hks_res, hmon_ks, hmin, hiInf⟩

/-- Corollary (`intercst`, 1): for `(h, β) ∈ gammaZeroDec u` useful,
`((ksNat u : ℝ) : EReal) ≤ fuFun u j h β` for all `j`. -/
theorem ksNat_le_fuFun_zeroDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (huse : IsUseful u h β) :
    ∀ j : ℕ, ((ksNat u : ℝ) : EReal) ≤ fuFun u j h β := by
  obtain ⟨hks_arg, _, _, _⟩ := ksNat_eq_greatest_argmaxSet hu hr
  intro j
  by_contra hnot
  have hlt : fuFun u j h β < (ksNat u : EReal) := lt_of_not_ge hnot
  have hu_lt : u (ksNat u) < u j := lt_of_fuFun_lt_zeroDec hu hr h0 huse j (ksNat u) hlt
  have hu_le : u j ≤ u (ksNat u) := mem_argmaxSet_iff_forall_le.mp hks_arg j
  exact (lt_of_le_of_lt hu_le hu_lt).false

/-- Corollary (`intercst`, 2): for `(h, β) ∈ gammaZeroDec u` useful,
`fuFun u (ksNat u) h β ≤ fuFun u j h β` for all `j ≤ ksNat u`. -/
theorem fuFun_ksNat_le_zeroDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (huse : IsUseful u h β) :
    ∀ j ≤ ksNat u, fuFun u (ksNat u) h β ≤ fuFun u j h β := by
  obtain ⟨hks_arg, _, _, _⟩ := ksNat_eq_greatest_argmaxSet hu hr
  intro j hj
  by_cases hj_res : j ∈ resSet u h
  · exact fuFun_antitone_zeroDec hu hr h0 huse hj_res hj
      (mem_argmaxSet_iff_forall_le.mp hks_arg j)
  · rw [fuFun_of_not_mem (fun hc ↦ hj_res hc.2)]
    exact le_top

/-- Corollary (`intercst`, 3): for `(h, β) ∈ gammaZeroCst u` useful, `ksNat u ∈ resSet u h`,
`ksNat u` minimizes `fuFun u · h β` on `resSet u h`, and the infimum equals
`fuFun u (ksNat u) h β`. -/
theorem iInf_fuFun_eq_ksNat_of_zeroCst {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (huse : IsUseful u h β) :
    ksNat u ∈ resSet u h ∧ (∀ k ∈ resSet u h, fuFun u (ksNat u) h β ≤ fuFun u k h β) ∧
      (⨅ k ∈ resSet u h, fuFun u k h β) = fuFun u (ksNat u) h β := by
  have h0 := gammaZeroCst_subset_gammaZeroDec u hcst
  obtain ⟨hks_arg, _, _, _⟩ := ksNat_eq_greatest_argmaxSet hu hr
  obtain ⟨j0, hj0_res⟩ := huse.2
  have hks_res : ksNat u ∈ resSet u h := by
    have heq := (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) (ksNat u)
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le _))).1.trans
      (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) j0
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le _))).1.symm
    rw [mem_resSet_iff, heq]
    exact hj0_res.trans_le (mem_argmaxSet_iff_forall_le.mp hks_arg j0)
  have hmin : ∀ k ∈ resSet u h, fuFun u (ksNat u) h β ≤ fuFun u k h β := fun k hk_res ↦
    fuFun_antitone_zeroCst hu hr hcst huse hk_res (mem_argmaxSet_iff_forall_le.mp hks_arg k)
  refine ⟨hks_res, hmin, le_antisymm (iInf₂_le (ksNat u) hks_res) (le_iInf₂ fun k hk ↦ hmin k hk)⟩

/-- Attainment part of Theorem (`formulaopt`): when `u ∈ LambdaSet` and `rStrictSet u` is nonempty,
there exist `(h, β) ∈ gammaEvDec u` and `k ∈ resSet u h ∩ Set.Ici (monIndex h β)` such that
`fuFun u k h β = ((ksNat u : ℝ) : EReal)`. -/
theorem formula_optimality_attained {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) :
    ∃ h β, (h, β) ∈ gammaEvDec u ∧ ∃ k ∈ resSet u h ∩ Set.Ici (monIndex h β),
      fuFun u k h β = ((ksNat u : ℝ) : EReal) := by
  obtain ⟨h, β, hcst, huse, hatt⟩ := exists_optimal_gammaEvDec hu hr
  have h0 := gammaZeroCst_subset_gammaZeroDec u hcst
  have hdec := gammaZeroDec_subset_gammaEvDec u h0
  obtain ⟨hks_arg, _, _, _⟩ := ksInf_eq_greatest_argmaxSet hu
    ((deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr)
  obtain ⟨j0, hj0_res⟩ := huse.2
  have hks_res : ksNat u ∈ resSet u h := by
    have heq := (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) (ksNat u)
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le _))).1.trans
      (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) j0
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le _))).1.symm
    rw [mem_resSet_iff, heq]
    exact hj0_res.trans_le (mem_argmaxSet_iff_forall_le.mp hks_arg j0)
  have hmon_le : monIndex h β ≤ ksNat u :=
    (monIndex_eq_zero_of_mem h0).le.trans (Nat.zero_le _)
  refine ⟨h, β, hdec, ksNat u, ⟨hks_res, hmon_le⟩, ?_⟩
  rw [fuFun_of_mem hcst.1 hks_res, hatt, OmegaUnit.invFun_apply,
    Real.log_pow, mul_div_cancel_right₀ _ (Real.log_neg (β (ksNat u)).2.1 (β (ksNat u)).2.2).ne]

/-- Theorem (`formulaopt`): complete infimum characterization of `ksInf u` via `fuFun`. -/
theorem formula_optimality (u : ℕ → ℝ) :
    enatToEReal (ksInf u) =
      ⨅ p ∈ gammaEvDec u, ⨅ k ∈ resSet u p.1 ∩ Set.Ici (monIndex p.1 p.2),
        fuFun u k p.1 p.2 := by
  by_cases hu : u ∈ LambdaSet
  · by_cases hdelta : (deltaStrictSet u).Nonempty
    · have hr : (rStrictSet u).Nonempty :=
        (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mp hdelta
      rw [← coe_ksNat_eq_ksInf hdelta, enatToEReal_coe]
      apply le_antisymm
      · refine le_iInf₂ fun p hp ↦ le_iInf₂ fun k hk ↦ ?_
        have huse : IsUsefullyDec u p.1 p.2 := ⟨hp, k, hk.1, hk.2⟩
        exact (ksNat_le_fuFun_of_usefullyDec huse).2.2 k hk.2
      · obtain ⟨h, β, hp, k, hk, heq⟩ := formula_optimality_attained hu hr
        exact ((iInf₂_le (h, β) hp).trans (iInf₂_le k hk)).trans heq.le
    · have hdelta_empty : deltaStrictSet u = ∅ := Set.not_nonempty_iff_eq_empty.mp hdelta
      have hks_top : ksInf u = ⊤ := by simp [ksInf_def, hdelta_empty]
      rw [hks_top, enatToEReal_top]
      symm
      apply le_antisymm le_top
      refine le_iInf₂ fun p hp ↦ le_iInf₂ fun k hk ↦ ?_
      exfalso
      have hr : (rStrictSet u).Nonempty :=
        (rStrictSet_nonempty_iff_exists_usefullyDec hu).mpr ⟨p.1, p.2, hp, k, hk.1, hk.2⟩
      exact hdelta ((deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hr)
  · have hdelta_empty : deltaStrictSet u = ∅ := (notin_lambdaSet_eq_empty u hu).2.2.1
    have hks_top : ksInf u = ⊤ := by simp [ksInf_def, hdelta_empty]
    rw [hks_top, enatToEReal_top]
    symm
    apply le_antisymm le_top
    refine le_iInf₂ fun p hp ↦ ?_
    exfalso
    exact hu ((mem_lambdaSet_iff_gammaFEvDec_nonempty u).mpr
      ⟨p.1, gammaEvDec_fst_mem_gammaFEvDec hp⟩)

/-- Logarithmic form of Theorem (`formulaopt`). -/
theorem formula_optimality_log (u : ℕ → ℝ) :
    enatToEReal (ksInf u) =
      ⨅ p ∈ gammaEvDec u, ⨅ k ∈ resSet u p.1 ∩ Set.Ici (monIndex p.1 p.2),
        ((Real.log ((p.1 k).invFun (u k)) / Real.log (p.2 k).1 : ℝ) : EReal) := by
  rw [formula_optimality u]
  refine iInf_congr fun p ↦ iInf_congr fun hp ↦ iInf_congr fun k ↦ iInf_congr fun hk ↦ ?_
  exact fuFun_of_mem hp.1 hk.1

/-! ### Finite truncation of sequence maximization (`summary3`) -/

/-- Helper: whenever `ksNat u ≤ K`, the supremum `seqSupReal u` equals the finite prefix maximum
over `Finset.range (K + 1)`. -/
private theorem seqSupReal_eq_finset_sup_of_ksNat_le {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) {K : ℕ} (hK : ksNat u ≤ K) :
    seqSupReal u = (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one u := by
  obtain ⟨_, _, hks_val, _⟩ := ksNat_eq_greatest_argmaxSet hu hr
  apply le_antisymm
  · rw [← hks_val]
    exact Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))
  · exact Finset.sup'_le Finset.nonempty_range_add_one u fun n _ ↦ le_seqSupReal hu n

/-- For `IsUsefullyDec u h β` and any `k ∈ resSet u h ∩ Set.Ici (monIndex h β)`,
`ksNat u ≤ Nat.floor (fuFun u k h β).toReal`. -/
theorem ksNat_le_floor_fuFun_of_usefullyDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (huse : IsUsefullyDec u h β) {k : ℕ} (hk : k ∈ resSet u h ∩ Set.Ici (monIndex h β)) :
    ksNat u ≤ Nat.floor (fuFun u k h β).toReal := by
  have hle := (ksNat_le_fuFun_of_usefullyDec huse).2.2 k hk.2
  rw [← coe_fuFunReal huse.1.1 hk.1, EReal.coe_le_coe_iff] at hle
  exact Nat.le_floor hle

/-- Individual-index form of Theorem (`summary3`, 1): for any
`k ∈ resSet u h ∩ Set.Ici (monIndex h β)`, `seqSupReal u` equals the maximum of `u` over
`0 .. Nat.floor (fuFun u k h β).toReal`. -/
theorem seqSupReal_eq_finset_sup_of_usefullyDec_at {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (huse : IsUsefullyDec u h β) {k : ℕ} (hk : k ∈ resSet u h ∩ Set.Ici (monIndex h β)) :
    ksNat u ≤ Nat.floor (fuFun u k h β).toReal ∧
      seqSupReal u =
        (Finset.range (Nat.floor (fuFun u k h β).toReal + 1)).sup'
          Finset.nonempty_range_add_one u := by
  have hle := ksNat_le_floor_fuFun_of_usefullyDec huse hk
  exact ⟨hle, seqSupReal_eq_finset_sup_of_ksNat_le hu hr hle⟩

/-- Theorem (`summary3`, 1): finite truncation bound for a usefully decreasing pair
`(h, β) ∈ gammaEvDec u`. -/
theorem seqSupReal_eq_finset_sup_of_usefullyDec {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (huse : IsUsefullyDec u h β) :
    let K : ℕ :=
      sInf {m : ℕ | ∃ k ∈ resSet u h ∩ Set.Ici (monIndex h β),
        m = Nat.floor (fuFun u k h β).toReal}
    ksNat u ≤ K ∧
      seqSupReal u = (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one u := by
  intro K
  have hne : {m : ℕ | ∃ k ∈ resSet u h ∩ Set.Ici (monIndex h β),
      m = Nat.floor (fuFun u k h β).toReal}.Nonempty := by
    obtain ⟨k, hk_res, hk_mon⟩ := huse.2
    exact ⟨_, k, ⟨hk_res, hk_mon⟩, rfl⟩
  have hK : ksNat u ≤ K := by
    refine le_csInf hne ?_
    rintro m ⟨k, hk, rfl⟩
    exact ksNat_le_floor_fuFun_of_usefullyDec huse hk
  exact ⟨hK, seqSupReal_eq_finset_sup_of_ksNat_le hu hr hK⟩

/-- Helper specialization of Theorem (`summary3`, 1) for `monIndex = 0`: for
`(h, β) ∈ gammaZeroDec u` useful and any `k ∈ resSet u h`, `seqSupReal u` equals the maximum over
`0 .. Nat.floor (fuFun u k h β).toReal`. -/
theorem seqSupReal_eq_finset_sup_of_zeroDec_at {u : ℕ → ℝ} {h : ℕ → OmegaUnit}
    {β : ℕ → UnitOpen} (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (huse : IsUseful u h β) {k : ℕ} (hk : k ∈ resSet u h) :
    ksNat u ≤ Nat.floor (fuFun u k h β).toReal ∧
      seqSupReal u =
        (Finset.range (Nat.floor (fuFun u k h β).toReal + 1)).sup'
          Finset.nonempty_range_add_one u := by
  exact seqSupReal_eq_finset_sup_of_usefullyDec_at hu hr (isUsefullyDec_of_zeroDec h0 huse)
    ⟨hk, (monIndex_eq_zero_of_mem h0).le.trans (Nat.zero_le k)⟩

/-- Theorem (`summary3`, 2): finite truncation bound at `ksNat u` for a useful constant pair
`(h, β) ∈ gammaZeroCst u`. -/
theorem seqSupReal_eq_finset_sup_of_zeroCst {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (huse : IsUseful u h β) :
    ksNat u ≤ Nat.floor (fuFun u (ksNat u) h β).toReal ∧
      seqSupReal u =
        (Finset.range (Nat.floor (fuFun u (ksNat u) h β).toReal + 1)).sup'
          Finset.nonempty_range_add_one u := by
  have hks_res := (iInf_fuFun_eq_ksNat_of_zeroCst hu hr hcst huse).1
  exact seqSupReal_eq_finset_sup_of_zeroDec_at hu hr (gammaZeroCst_subset_gammaZeroDec u hcst)
    huse hks_res

/-! ### Maximization algorithms (`algomaingen` and `algomaincst`) -/

/-- State `(k, K, vmax, kmax)` of the sequence maximization while-loops. -/
@[ext]
structure AlgState where
  /-- Current iteration index `k`. -/
  k : ℕ
  /-- Current truncation bound `K` in `ℕ∞`. -/
  K : ℕ∞
  /-- Current running maximum (`none` represents `-∞`). -/
  vmax : Option ℝ
  /-- Index achieving `vmax`. -/
  kmax : ℕ

/-- Comparison predicate between `vmax` (`none` representing `-∞`) and `x`: strict `<` when
`strict = true` (yielding `kNat u`), non-strict `≤` when `strict = false` (yielding `ksNat u`). -/
def optCmp (strict : Bool) (vmax : Option ℝ) (x : ℝ) : Prop :=
  match vmax with
  | none => True
  | some v => if strict then v < x else v ≤ x

/-- Evaluation of `optCmp` at `none`. -/
@[simp, grind =]
theorem optCmp_none (strict : Bool) (x : ℝ) : optCmp strict none x ↔ True :=
  Iff.rfl

/-- Evaluation of `optCmp true` at `some v`. -/
@[simp, grind =]
theorem optCmp_some_true (v x : ℝ) : optCmp true (some v) x ↔ v < x :=
  Iff.rfl

/-- Evaluation of `optCmp false` at `some v`. -/
@[simp, grind =]
theorem optCmp_some_false (v x : ℝ) : optCmp false (some v) x ↔ v ≤ x :=
  Iff.rfl

/-- Phase 1 transition step for `k < monIndex h β` in Algorithm 1 (`algomaingen`). -/
def algPhase1Step (u : ℕ → ℝ) (strict : Bool) (s : AlgState) : AlgState :=
  @ite AlgState (optCmp strict s.vmax (u s.k)) (Classical.propDecidable _)
    ⟨s.k + 1, s.K, some (u s.k), s.k⟩
    ⟨s.k + 1, s.K, s.vmax, s.kmax⟩

/-- Phase 2 transition step for Algorithm 1 (`algomaingen`, `k ≥ monIndex h β`, including its
`monIndex = 0` specialization). Unlike the literal source pseudocode, the maximum update is
executed unconditionally at every visited index `k` (outside `k ∈ resSet u h`) so maximizers
outside `resSet u h` are never skipped. -/
def algDecStep (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) (strict : Bool)
    (s : AlgState) : AlgState :=
  let K' : ℕ∞ :=
    @ite ℕ∞ (s.k ∈ resSet u h) (Classical.propDecidable _)
      (min s.K (Nat.floor (fuFun u s.k h β).toReal : ℕ∞)) s.K
  @ite AlgState (optCmp strict s.vmax (u s.k)) (Classical.propDecidable _)
    ⟨s.k + 1, K', some (u s.k), s.k⟩
    ⟨s.k + 1, K', s.vmax, s.kmax⟩

/-- Transition step for Algorithm 2 (`algomaincst`, `(h, β) ∈ gammaZeroCst u` useful), matching
the literal algorithm by updating `K`, `vmax`, and `kmax` inside `k ∈ resSet u h`. -/
def algCstStep (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) (strict : Bool)
    (s : AlgState) : AlgState :=
  @ite AlgState (s.k ∈ resSet u h) (Classical.propDecidable _)
    (@ite AlgState (optCmp strict s.vmax (u s.k)) (Classical.propDecidable _)
      ⟨s.k + 1, (Nat.floor (fuFun u s.k h β).toReal : ℕ∞), some (u s.k), s.k⟩
      ⟨s.k + 1, s.K, s.vmax, s.kmax⟩)
    ⟨s.k + 1, s.K, s.vmax, s.kmax⟩

/-- While-loop executor iterating `step` from `s0` until `s.K < (s.k : ℕ∞)` via `Nat.find` on the
unbounded trace. -/
def algLoop (step : AlgState → AlgState) (s0 : AlgState) : ℝ × ℕ :=
  @dite (ℝ × ℕ) (∃ t : ℕ, (step^[t] s0).K < ((step^[t] s0).k : ℕ∞))
    (Classical.propDecidable _)
    (fun hex ↦
      let sf := step^[Nat.find hex] s0
      (sf.vmax.getD 0, sf.kmax))
    (fun _ ↦ (0, 0))

/-- Evaluation of `algLoop` when a termination step exists. -/
private theorem algLoop_of_exists {step : AlgState → AlgState} {s0 : AlgState}
    (hex : ∃ t : ℕ, (step^[t] s0).K < ((step^[t] s0).k : ℕ∞)) :
    algLoop step s0 =
      ((step^[Nat.find hex] s0).vmax.getD 0, (step^[Nat.find hex] s0).kmax) := by
  dsimp only [algLoop]
  split_ifs
  rfl

/-- Algorithm 1 (`algomaingen`, repaired): computes `(seqSupReal u, kNat u)` using an eventually
and usefully decreasing pair `(h, β)`. -/
def algEvDecRun (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algDecStep u h β true) ((algPhase1Step u true)^[monIndex h β] ⟨0, ⊤, none, 0⟩)

/-- Algorithm 1 (`≤` variant): computes `(seqSupReal u, ksNat u)` using an eventually and usefully
decreasing pair `(h, β)`. -/
def algEvDecRunMax (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algDecStep u h β false) ((algPhase1Step u false)^[monIndex h β] ⟨0, ⊤, none, 0⟩)

/-- Algorithm 1 (`algomaingen`, `monIndex = 0` specialization, repaired): computes
`(seqSupReal u, kNat u)` using a useful decreasing pair `(h, β) ∈ gammaZeroDec u`. -/
def algZeroDecRun (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algDecStep u h β true) ⟨0, ⊤, none, 0⟩

/-- Algorithm 1 (`monIndex = 0`, `≤` variant): computes `(seqSupReal u, ksNat u)` using a useful
decreasing pair `(h, β) ∈ gammaZeroDec u`. -/
def algZeroDecRunMax (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algDecStep u h β false) ⟨0, ⊤, none, 0⟩

/-- Algorithm 2 (`algomaincst`): computes `(seqSupReal u, kNat u)` using a useful constant pair
`(h, β) ∈ gammaZeroCst u`. -/
def algCstRun (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algCstStep u h β true) ⟨0, ⊤, none, 0⟩

/-- Algorithm 2 (`algomaincst`, `≤` variant): computes `(seqSupReal u, ksNat u)` using a useful
constant pair `(h, β) ∈ gammaZeroCst u`. -/
def algCstRunMax (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen) : ℝ × ℕ :=
  algLoop (algCstStep u h β false) ⟨0, ⊤, none, 0⟩

/-- Helper invariant for `AlgState` over prefix `[0, k)`. -/
private def PrefixMaxInv (u : ℕ → ℝ) (strict : Bool) (s : AlgState) : Prop :=
  if s.k = 0 then s.vmax = none ∧ s.kmax = 0
  else
    s.vmax = some (u s.kmax) ∧ s.kmax < s.k ∧ (∀ i < s.k, u i ≤ u s.kmax) ∧
      (if strict then ∀ i < s.kmax, u i < u s.kmax
       else ∀ i, s.kmax < i → i < s.k → u i < u s.kmax)

/-- One-step preservation of `PrefixMaxInv` when `vmax, kmax` update unconditionally via
`optCmp`. -/
private theorem prefixMaxInv_step {u : ℕ → ℝ} {strict : Bool} {s : AlgState}
    (hinv : PrefixMaxInv u strict s) (K' : ℕ∞) :
    PrefixMaxInv u strict
      (@ite AlgState (optCmp strict s.vmax (u s.k)) (Classical.propDecidable _)
        ⟨s.k + 1, K', some (u s.k), s.k⟩
        ⟨s.k + 1, K', s.vmax, s.kmax⟩) := by
  by_cases hcmp : optCmp strict s.vmax (u s.k)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcmp)]
    dsimp only [PrefixMaxInv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _))]
    rcases Nat.eq_zero_or_pos s.k with hk0 | hkpos
    · refine ⟨rfl, Nat.lt_succ_self _, fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        rw [hi0, hk0]
      · cases strict <;> intro i hi <;> omega
    · simp only [PrefixMaxInv, hkpos.ne', ↓reduceIte] at hinv
      obtain ⟨hvmax, _, hle, _⟩ := hinv
      have hcmp_real : (if strict then u s.kmax < u s.k else u s.kmax ≤ u s.k) := by
        simpa [optCmp, hvmax] using hcmp
      refine ⟨rfl, Nat.lt_succ_self _, fun i hi ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hle_k : u s.kmax ≤ u s.k := by
            cases strict <;> simp_all only [Bool.false_eq_true, ↓reduceIte, le_of_lt]
          exact (hle i hlt).trans hle_k
        · exact le_rfl
      · cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro i hi1 hi2
          omega
        · simp only [↓reduceIte] at hcmp_real ⊢
          intro i hi
          exact (hle i hi).trans_lt hcmp_real
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcmp)]
    have hkpos : s.k ≠ 0 := by
      intro hk0
      simp only [PrefixMaxInv, hk0, ↓reduceIte] at hinv
      exact hcmp (by simp [optCmp, hinv.1])
    simp only [PrefixMaxInv, hkpos, ↓reduceIte] at hinv
    obtain ⟨hvmax, hkmax_lt, hle, htie⟩ := hinv
    have hnot : ¬ (if strict then u s.kmax < u s.k else u s.kmax ≤ u s.k) := by
      simpa [optCmp, hvmax] using hcmp
    dsimp only [PrefixMaxInv]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _))]
    refine ⟨hvmax, hkmax_lt.trans (Nat.lt_succ_self _), fun i hi ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hle i hlt
      · cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte, not_le] at hnot
          exact hnot.le
        · simp only [↓reduceIte, not_lt] at hnot
          exact hnot
    · cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, not_le] at hnot htie ⊢
        intro i hi1 hi2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | rfl
        · exact htie i hi1 hlt
        · exact hnot
      · simp only [↓reduceIte] at htie ⊢
        exact htie

/-- Phase 1 invariant after `t` iterations of `algPhase1Step`. -/
private theorem algPhase1Step_iterate_inv (u : ℕ → ℝ) (strict : Bool) (t : ℕ) :
    let s := (algPhase1Step u strict)^[t] ⟨0, ⊤, none, 0⟩
    s.k = t ∧ s.K = ⊤ ∧ PrefixMaxInv u strict s := by
  induction t with
  | zero =>
    simp [PrefixMaxInv]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set s := (algPhase1Step u strict)^[t] ⟨0, ⊤, none, 0⟩
    obtain ⟨hk, hK, hinv⟩ := ih
    have hk' : (algPhase1Step u strict s).k = t + 1 := by
      dsimp [algPhase1Step]
      split_ifs <;> simp [hk]
    have hK' : (algPhase1Step u strict s).K = ⊤ := by
      dsimp [algPhase1Step]
      split_ifs <;> simp [hK]
    exact ⟨hk', hK', prefixMaxInv_step hinv s.K⟩

/-- Phase 2 invariant after `t` iterations of `algDecStep` starting from Phase 1's output. -/
private theorem algDecStep_iterate_inv {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (huse : IsUsefullyDec u h β) (strict : Bool) (t : ℕ) :
    ((algDecStep u h β strict)^[t]
        ((algPhase1Step u strict)^[monIndex h β] ⟨0, ⊤, none, 0⟩)).k = monIndex h β + t ∧
      (ksNat u : ℕ∞) ≤ ((algDecStep u h β strict)^[t]
        ((algPhase1Step u strict)^[monIndex h β] ⟨0, ⊤, none, 0⟩)).K ∧
      PrefixMaxInv u strict ((algDecStep u h β strict)^[t]
        ((algPhase1Step u strict)^[monIndex h β] ⟨0, ⊤, none, 0⟩)) ∧
      ∀ j0 ∈ resSet u h, monIndex h β ≤ j0 → j0 < monIndex h β + t →
        ((algDecStep u h β strict)^[t]
          ((algPhase1Step u strict)^[monIndex h β] ⟨0, ⊤, none, 0⟩)).K ≤
            (Nat.floor (fuFun u j0 h β).toReal : ℕ∞) := by
  set N := monIndex h β
  set s0 := (algPhase1Step u strict)^[N] ⟨0, ⊤, none, 0⟩
  induction t with
  | zero =>
    obtain ⟨hk0, hK0, hinv0⟩ := algPhase1Step_iterate_inv u strict N
    refine ⟨hk0, ?_, hinv0, fun j0 _ hj0 hlt ↦ by omega⟩
    dsimp only [Function.iterate_zero, id_eq]
    rw [hK0]
    exact le_top
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set s := (algDecStep u h β strict)^[t] s0
    obtain ⟨hk, hksK, hinv, hj0_le⟩ := ih
    let K' : ℕ∞ := @ite ℕ∞ (s.k ∈ resSet u h) (Classical.propDecidable _)
      (min s.K (Nat.floor (fuFun u s.k h β).toReal : ℕ∞)) s.K
    have hk' : (algDecStep u h β strict s).k = N + (t + 1) := by
      dsimp only [algDecStep]
      by_cases hcmp : optCmp strict s.vmax (u s.k)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcmp)]
        simp [hk, Nat.add_assoc]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcmp)]
        simp [hk, Nat.add_assoc]
    have hK_eq : (algDecStep u h β strict s).K = K' := by
      dsimp only [algDecStep, K']
      by_cases hcmp : optCmp strict s.vmax (u s.k) <;>
        by_cases hres : s.k ∈ resSet u h <;> simp [hcmp, hres]
    have hksK' : (ksNat u : ℕ∞) ≤ (algDecStep u h β strict s).K := by
      rw [hK_eq]
      dsimp only [K']
      by_cases hres : s.k ∈ resSet u h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hres)]
        refine le_min hksK (Nat.cast_le.mpr (ksNat_le_floor_fuFun_of_usefullyDec huse ⟨hres, ?_⟩))
        rw [hk]
        exact Nat.le_add_right N t
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hres)]
        exact hksK
    have hK_mono : (algDecStep u h β strict s).K ≤ s.K := by
      rw [hK_eq]
      dsimp only [K']
      by_cases hres : s.k ∈ resSet u h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hres)]
        exact min_le_left _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hres)]
    have hinv' : PrefixMaxInv u strict (algDecStep u h β strict s) := by
      dsimp only [algDecStep]
      exact prefixMaxInv_step hinv K'
    have hj0_le' : ∀ j0 ∈ resSet u h, N ≤ j0 → j0 < N + (t + 1) →
        (algDecStep u h β strict s).K ≤ (Nat.floor (fuFun u j0 h β).toReal : ℕ∞) := by
      intro j0 hj0_res hj0_N hj0_lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j0 < (N + t) + 1) with hlt | heq
      · exact hK_mono.trans (hj0_le j0 hj0_res hj0_N hlt)
      · rw [hK_eq]
        dsimp only [K']
        have hsk_res : s.k ∈ resSet u h := by
          rw [hk, ← heq]
          exact hj0_res
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsk_res)]
        refine (min_le_right _ _).trans_eq ?_
        rw [hk, ← heq]
    exact ⟨hk', hksK', hinv', hj0_le'⟩

/-- Correctness extraction from `PrefixMaxInv` once `ksNat u < s.k`. -/
private theorem extract_from_prefixMaxInv {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hr : (rStrictSet u).Nonempty) (strict : Bool) {s : AlgState}
    (hinv : PrefixMaxInv u strict s) (hks_lt : ksNat u < s.k) :
    (s.vmax.getD 0, s.kmax) = (seqSupReal u, if strict then kNat u else ksNat u) := by
  obtain ⟨hk_arg, hk_min, hk_val, hk_strict⟩ := kNat_eq_least_argmaxSet hu hr
  obtain ⟨hks_arg, hks_max, hks_val, _⟩ := ksNat_eq_greatest_argmaxSet hu hr
  have hk_le_ks : kNat u ≤ ksNat u := hk_min (ksNat u) hks_arg
  have hsk_ne : s.k ≠ 0 := by omega
  simp only [PrefixMaxInv, hsk_ne, ↓reduceIte] at hinv
  obtain ⟨hvmax, hkmax_lt, hle, htie⟩ := hinv
  have hk_lt : kNat u < s.k := hk_le_ks.trans_lt hks_lt
  have hkmax_val : u s.kmax = seqSupReal u := by
    apply le_antisymm (le_seqSupReal hu s.kmax)
    rw [← hk_val]
    exact hle (kNat u) hk_lt
  have hkmax_arg : s.kmax ∈ argmaxSet u := by
    rw [mem_argmaxSet_iff, ← coe_seqSupReal hu, EReal.coe_eq_coe_iff]
    exact hkmax_val
  have hvmax_val : s.vmax.getD 0 = seqSupReal u := by
    simp [hvmax, hkmax_val]
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at htie ⊢
    have hle_ks : s.kmax ≤ ksNat u := hks_max s.kmax hkmax_arg
    have hge_ks : ksNat u ≤ s.kmax := by
      by_contra hlt
      have h1 : u (ksNat u) < u s.kmax := htie (ksNat u) (lt_of_not_ge hlt) hks_lt
      rw [hks_val, hkmax_val] at h1
      exact (lt_irrefl (seqSupReal u)) h1
    exact Prod.ext hvmax_val (le_antisymm hle_ks hge_ks)
  · simp only [↓reduceIte] at htie ⊢
    have hge_k : kNat u ≤ s.kmax := hk_min s.kmax hkmax_arg
    have hle_k : s.kmax ≤ kNat u := by
      by_contra hlt
      have h1 : u (kNat u) < u s.kmax := htie (kNat u) (lt_of_not_ge hlt)
      rw [hk_val, hkmax_val] at h1
      exact (lt_irrefl (seqSupReal u)) h1
    exact Prod.ext hvmax_val (le_antisymm hle_k hge_k)

/-- Shared correctness proof for Algorithm 1 (`algomaingen`, `algDecStep`). -/
private theorem algEvDecRunWith_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty) (huse : IsUsefullyDec u h β)
    (strict : Bool) :
    algLoop (algDecStep u h β strict) ((algPhase1Step u strict)^[monIndex h β] ⟨0, ⊤, none, 0⟩) =
      (seqSupReal u, if strict then kNat u else ksNat u) := by
  set N := monIndex h β
  set s0 := (algPhase1Step u strict)^[N] ⟨0, ⊤, none, 0⟩
  obtain ⟨j0, hj0_res, hj0_N⟩ := huse.2
  have hex : ∃ t : ℕ, ((algDecStep u h β strict)^[t] s0).K <
      (((algDecStep u h β strict)^[t] s0).k : ℕ∞) := by
    let T_ub := max (j0 - N + 1) (Nat.floor (fuFun u j0 h β).toReal + 1)
    refine ⟨T_ub, ?_⟩
    obtain ⟨hk, _, _, hj0_bound⟩ := algDecStep_iterate_inv huse strict T_ub
    have hj0_lt : j0 < N + T_ub := by omega
    have hK_le := hj0_bound j0 hj0_res hj0_N hj0_lt
    have hlt : (Nat.floor (fuFun u j0 h β).toReal : ℕ∞) < ((N + T_ub : ℕ) : ℕ∞) := by
      exact_mod_cast (show Nat.floor (fuFun u j0 h β).toReal < N + T_ub by omega)
    rw [hk]
    exact lt_of_le_of_lt hK_le hlt
  rw [algLoop_of_exists hex]
  set T := Nat.find hex
  set sf := (algDecStep u h β strict)^[T] s0
  have hT_spec : sf.K < (sf.k : ℕ∞) := Nat.find_spec hex
  obtain ⟨_, hksK, hinv, _⟩ := algDecStep_iterate_inv huse strict T
  have hks_lt : ksNat u < sf.k := by
    exact_mod_cast lt_of_le_of_lt hksK hT_spec
  exact extract_from_prefixMaxInv hu hr strict hinv hks_lt

/-- Correctness of Algorithm 1 (`algomaingen`, repaired):
`algEvDecRun u h β = (seqSupReal u, kNat u)` for `u ∈ LambdaSet`, `(rStrictSet u).Nonempty`, and
`IsUsefullyDec u h β`. -/
theorem algEvDecRun_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty) (huse : IsUsefullyDec u h β) :
    algEvDecRun u h β = (seqSupReal u, kNat u) := by
  simpa [algEvDecRun] using algEvDecRunWith_correct hu hr huse true

/-- Correctness of Algorithm 1 (`≤` variant): `algEvDecRunMax u h β = (seqSupReal u, ksNat u)`. -/
theorem algEvDecRunMax_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty) (huse : IsUsefullyDec u h β) :
    algEvDecRunMax u h β = (seqSupReal u, ksNat u) := by
  simpa [algEvDecRunMax] using algEvDecRunWith_correct hu hr huse false

/-- Correctness of Algorithm 1 (`algomaingen`, `monIndex = 0` specialization, repaired):
`algZeroDecRun u h β = (seqSupReal u, kNat u)` for `u ∈ LambdaSet`, `(rStrictSet u).Nonempty`,
`(h, β) ∈ gammaZeroDec u`, and `IsUseful u h β`. -/
theorem algZeroDecRun_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (huse : IsUseful u h β) :
    algZeroDecRun u h β = (seqSupReal u, kNat u) := by
  have hdec := isUsefullyDec_of_zeroDec h0 huse
  have hmon := monIndex_eq_zero_of_mem h0
  have hrun := algEvDecRun_correct hu hr hdec
  simpa [algEvDecRun, algZeroDecRun, hmon] using hrun

/-- Correctness of Algorithm 1 (`monIndex = 0`, `≤` variant):
`algZeroDecRunMax u h β = (seqSupReal u, ksNat u)`. -/
theorem algZeroDecRunMax_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (h0 : (h, β) ∈ gammaZeroDec u) (huse : IsUseful u h β) :
    algZeroDecRunMax u h β = (seqSupReal u, ksNat u) := by
  have hdec := isUsefullyDec_of_zeroDec h0 huse
  have hmon := monIndex_eq_zero_of_mem h0
  have hrun := algEvDecRunMax_correct hu hr hdec
  simpa [algEvDecRunMax, algZeroDecRunMax, hmon] using hrun

/-- Invariant for Algorithm 2 (`algCstStep`): tracks `s.k = t`, whether any index in `resSet u h`
has been seen yet, and when seen, `s.kmax ∈ resSet u h`, `s.K = ⌊fuFun u s.kmax h β⌋`, and
`PrefixMaxInv`. -/
private def CstLoopInv (u : ℕ → ℝ) (h : ℕ → OmegaUnit) (β : ℕ → UnitOpen)
    (strict : Bool) (t : ℕ) (s : AlgState) : Prop :=
  s.k = t ∧
    ((s.vmax = none ∧ s.K = ⊤ ∧ s.kmax = 0 ∧ ∀ i < t, i ∉ resSet u h) ∨
     (s.vmax = some (u s.kmax) ∧ s.kmax < t ∧ s.kmax ∈ resSet u h ∧
       s.K = (Nat.floor (fuFun u s.kmax h β).toReal : ℕ∞) ∧
       (∀ i < t, u i ≤ u s.kmax) ∧
       (if strict then ∀ i < s.kmax, u i < u s.kmax
        else ∀ i, s.kmax < i → i < t → u i < u s.kmax)))

/-- Iteration invariant for `algCstStep` when `(h, β) ∈ gammaZeroCst u`. -/
private theorem algCstStep_iterate_inv {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hcst : (h, β) ∈ gammaZeroCst u) (strict : Bool) (t : ℕ) :
    CstLoopInv u h β strict t ((algCstStep u h β strict)^[t] ⟨0, ⊤, none, 0⟩) := by
  have hconst_zero : ∀ i j : ℕ, (h i).atZero = (h j).atZero := by
    intro i j
    have hi := (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) i
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le i))).1
    have hj := (cstIndex_spec (gammaZeroCst_subset_gammaEvCst u hcst) j
      ((cstIndex_eq_zero hcst).le.trans (Nat.zero_le j))).1
    rw [hi, hj]
  induction t with
  | zero =>
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set s := (algCstStep u h β strict)^[t] ⟨0, ⊤, none, 0⟩
    obtain ⟨hk, hdisj⟩ := ih
    dsimp only [algCstStep]
    split_ifs with hres hcmp
    · refine ⟨by simp [hk], Or.inr ?_⟩
      rw [hk] at hres ⊢
      refine ⟨rfl, Nat.lt_succ_self _, hres, rfl, fun i hi ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rcases hdisj with ⟨hv, _, _, hnot⟩ | ⟨hv, _, _, _, hle, _⟩
          · have hi_not : i ∉ resSet u h := hnot i hlt
            rw [mem_resSet_iff, not_lt] at hi_not
            rw [mem_resSet_iff] at hres
            exact (hi_not.trans (hconst_zero i t).le).trans hres.le
          · have hcmp_real : (if strict then u s.kmax < u t else u s.kmax ≤ u t) := by
              simpa [optCmp, hk, hv] using hcmp
            have hle_k : u s.kmax ≤ u t := by
              cases strict <;> simp_all only [Bool.false_eq_true, ↓reduceIte, le_of_lt]
            exact (hle i hlt).trans hle_k
        · exact le_rfl
      · cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro i hi1 hi2
          omega
        · simp only [↓reduceIte]
          intro i hi
          rcases hdisj with ⟨hv, _, _, hnot⟩ | ⟨hv, _, _, _, hle, _⟩
          · have hi_not : i ∉ resSet u h := hnot i hi
            rw [mem_resSet_iff, not_lt] at hi_not
            rw [mem_resSet_iff] at hres
            exact (hi_not.trans (hconst_zero i t).le).trans_lt hres
          · simp only [optCmp, hk, hv, ↓reduceIte] at hcmp
            exact (hle i hi).trans_lt hcmp
    · rcases hdisj with ⟨hv, _, _, _⟩ | ⟨hv, hkmax_lt, hkmax_res, hK, hle, htie⟩
      · exact False.elim (hcmp (by simp [optCmp, hv]))
      · refine ⟨by simp [hk], Or.inr ⟨hv, hkmax_lt.trans (Nat.lt_succ_self _), hkmax_res, hK,
          fun i hi ↦ ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hle i hlt
          · rw [hk]
            cases strict
            · simp only [optCmp, hk, hv, Bool.false_eq_true, ↓reduceIte, not_le] at hcmp
              exact hcmp.le
            · simp only [optCmp, hk, hv, ↓reduceIte, not_lt] at hcmp
              exact hcmp
        · cases strict
          · simp only [Bool.false_eq_true, ↓reduceIte] at htie ⊢
            intro i hi1 hi2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | rfl
            · exact htie i hi1 hlt
            · simp only [optCmp, hk, hv, Bool.false_eq_true, ↓reduceIte, not_le] at hcmp
              exact hcmp
          · simp only [↓reduceIte] at htie ⊢
            exact htie
    · rcases hdisj with ⟨hv, hK, hkmax, hnot⟩ | ⟨hv, hkmax_lt, hkmax_res, hK, hle, htie⟩
      · refine ⟨by simp [hk], Or.inl ⟨hv, hK, hkmax, fun i hi ↦ ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hnot i hlt
        · exact hk ▸ hres
      · have hut_lt : u t < u s.kmax := by
          rw [← hk]
          rw [mem_resSet_iff, not_lt] at hres
          rw [mem_resSet_iff] at hkmax_res
          exact (hres.trans (hconst_zero s.k s.kmax).le).trans_lt hkmax_res
        refine ⟨by simp [hk], Or.inr ⟨hv, hkmax_lt.trans (Nat.lt_succ_self _), hkmax_res, hK,
          fun i hi ↦ ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hle i hlt
          · exact hut_lt.le
        · cases strict
          · simp only [Bool.false_eq_true, ↓reduceIte] at htie ⊢
            intro i hi1 hi2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | rfl
            · exact htie i hi1 hlt
            · exact hut_lt
          · simp only [↓reduceIte] at htie ⊢
            exact htie

/-- Shared correctness proof for Algorithm 2 (`algomaincst`, `algCstStep`). -/
private theorem algCstRunWith_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (huse : IsUseful u h β) (strict : Bool) :
    algLoop (algCstStep u h β strict) ⟨0, ⊤, none, 0⟩ =
      (seqSupReal u, if strict then kNat u else ksNat u) := by
  obtain ⟨j0, hj0_res⟩ := huse.2
  have hex : ∃ t : ℕ, ((algCstStep u h β strict)^[t] ⟨0, ⊤, none, 0⟩).K <
      (((algCstStep u h β strict)^[t] ⟨0, ⊤, none, 0⟩).k : ℕ∞) := by
    let T_ub := max (j0 + 1) (Nat.floor (fuFun u j0 h β).toReal + 1)
    refine ⟨T_ub, ?_⟩
    obtain ⟨hk, hdisj⟩ := algCstStep_iterate_inv hcst strict T_ub
    have hj0_lt : j0 < T_ub := by omega
    rcases hdisj with ⟨_, _, _, hnot⟩ | ⟨_, _, hkmax_res, hK, hle, _⟩
    · exact False.elim (hnot j0 hj0_lt hj0_res)
    · have hfu_le : fuFun u ((algCstStep u h β strict)^[T_ub] ⟨0, ⊤, none, 0⟩).kmax h β ≤
          fuFun u j0 h β :=
        fuFun_antitone_zeroCst hu hr hcst huse hj0_res (hle j0 hj0_lt)
      rw [← coe_fuFunReal hcst.1 hkmax_res, ← coe_fuFunReal hcst.1 hj0_res,
        EReal.coe_le_coe_iff] at hfu_le
      have hfl_le : Nat.floor (fuFun u ((algCstStep u h β strict)^[T_ub]
          ⟨0, ⊤, none, 0⟩).kmax h β).toReal ≤ Nat.floor (fuFun u j0 h β).toReal :=
        Nat.floor_mono hfu_le
      have hlt : Nat.floor (fuFun u ((algCstStep u h β strict)^[T_ub]
          ⟨0, ⊤, none, 0⟩).kmax h β).toReal < T_ub :=
        lt_of_le_of_lt hfl_le (by omega)
      rw [hk, hK]
      exact_mod_cast hlt
  rw [algLoop_of_exists hex]
  set T := Nat.find hex
  set sf := (algCstStep u h β strict)^[T] ⟨0, ⊤, none, 0⟩
  have hT_spec : sf.K < (sf.k : ℕ∞) := Nat.find_spec hex
  obtain ⟨hk, hdisj⟩ := algCstStep_iterate_inv hcst strict T
  rcases hdisj with ⟨_, hK, _, _⟩ | ⟨hv, hkmax_lt, hkmax_res, hK, hle, htie⟩
  · rw [hK] at hT_spec
    exact False.elim ((not_lt_of_ge (le_top : ((sf.k : ℕ∞) ≤ ⊤))) hT_spec)
  · have hks_le_fl : ksNat u ≤ Nat.floor (fuFun u sf.kmax h β).toReal :=
      (seqSupReal_eq_finset_sup_of_zeroDec_at hu hr (gammaZeroCst_subset_gammaZeroDec u hcst)
        huse hkmax_res).1
    have hks_le_K : (ksNat u : ℕ∞) ≤ sf.K := by
      rw [hK]
      exact_mod_cast hks_le_fl
    have hks_lt : ksNat u < sf.k := by
      exact_mod_cast lt_of_le_of_lt hks_le_K hT_spec
    have hsf_ne : sf.k ≠ 0 := by omega
    have hinv : PrefixMaxInv u strict sf := by
      simp only [PrefixMaxInv, hsf_ne, ↓reduceIte]
      rw [hk]
      exact ⟨hv, hkmax_lt, hle, htie⟩
    exact extract_from_prefixMaxInv hu hr strict hinv hks_lt

/-- Correctness of Algorithm 2 (`algomaincst`): `algCstRun u h β = (seqSupReal u, kNat u)` for
`u ∈ LambdaSet`, `(rStrictSet u).Nonempty`, `(h, β) ∈ gammaZeroCst u`, and `IsUseful u h β`. -/
theorem algCstRun_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (huse : IsUseful u h β) :
    algCstRun u h β = (seqSupReal u, kNat u) := by
  simpa [algCstRun] using algCstRunWith_correct hu hr hcst huse true

/-- Correctness of Algorithm 2 (`algomaincst`, `≤` variant):
`algCstRunMax u h β = (seqSupReal u, ksNat u)`. -/
theorem algCstRunMax_correct {u : ℕ → ℝ} {h : ℕ → OmegaUnit} {β : ℕ → UnitOpen}
    (hu : u ∈ LambdaSet) (hr : (rStrictSet u).Nonempty)
    (hcst : (h, β) ∈ gammaZeroCst u) (huse : IsUseful u h β) :
    algCstRunMax u h β = (seqSupReal u, ksNat u) := by
  simpa [algCstRunMax] using algCstRunWith_correct hu hr hcst huse false

end

end Papers.arxiv_2506_18409
