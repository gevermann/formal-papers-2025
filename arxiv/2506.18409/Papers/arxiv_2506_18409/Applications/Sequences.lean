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

public import PaperLib.NumberTheory.Collatz.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2506_18409.ErrataWitnesses
public import Papers.arxiv_2506_18409.UpperBoundProperties

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Applications to Real Sequences: Ratios, Logistic Maps, Fibonacci Ratios, and Syracuse Orbits

This module formalizes Subsections 4.1–4.4 of Assalé Adjé, *On the Maximization of Real Sequences*
(`arXiv:2506.18409v2`), proving all results under standard Lean axioms (zero `sorry`, zero custom
axioms) and reusing `logisticSeq`, `fibSeq`, and `Nat.collatzStep` / `Nat.CollatzConjecture` from
`ErrataWitnesses` and `PaperLib.NumberTheory.Collatz.Basic`.

## Main declarations

* Subsection 4.1 (`simpleRatioSeq`): `simpleRatioSeq`, `simpleRatioUpperH`, `simpleRatioUpperBeta`,
  `simpleRatio_mem_gammaEvDec`, `simpleRatio_fuFunReal_at_a`, `simpleRatio_max_and_ksNat`,
  `simpleRatioConstG`, `simpleRatio_constG_mem_gammaZeroCst`, `simpleRatio_fuFun_le_constG`,
  `simpleRatio_constG_fuFunReal`, `simpleRatio_constG_fuFunReal_at_a`, and floor benchmarks at
  `a = 2, 5, 10` (`3`, `31`, `168`).
* Subsection 4.2 (`logisticSeq`): `logisticSeq_mem_Ioo`, `logisticSeq_le_campbell`,
  `logisticUpperH`, `logisticUpperH_mem_gammaFZeroDec`, `logisticSeq_max_of_lt_one`,
  `logisticSeq_mem_Icc`, `logisticSeq_succ_le_quarter_mul`,
  `logisticSeq_const_affine_mem_gammaZeroCst`, `logisticSeq_const_affine_isUseful_iff`.
* Subsection 4.3 (`fibRatioSeq`): `fibRatioSeq`, `fibSeq_binet`, `fibRatioSeq_formula`,
  `tendsto_fibRatioSeq_goldenRatio`, `seqLimsup_fibRatioSeq`, `fibRatioSeq_odd_lt`,
  `goldenRatio_lt_fibRatioSeq_even`, `fibRatioUpperH`, `fibRatioUpperH_mem_gammaZeroCst`,
  `fibRatioSeq_max_of_pos`, `fibRatioRepairedH`, `fibRatioRepairedH_mem_gammaZeroCst`,
  `fibRatioRepairedH_resSet`, `fibRatioRepairedH_fuFunReal_even`,
  `fibRatioSeq_max_and_ksNat_of_zero`.
* Subsection 4.4 (Syracuse / Collatz equivalence): `syracuse_sup_and_limsup_of_one_two`,
  `collatzConjecture_iff_exists_affine_bound`, and
  `collatzConjecture_iff_exists_affine_bound_nonneg`.

## Source correspondence

* Subsection 4.1 (`applis`, `a^n / n!`) — `simpleRatioSeq` through `simpleRatio_constG_floor_ten`.
* Subsection 4.2 (`Logistic Sequences`) — `logisticSeq_mem_Ioo` through
  `logisticSeq_const_affine_isUseful_iff`.
* Subsection 4.3 (`Fibonacci ratio sequences`) — `fibRatioSeq` through
  `fibRatioSeq_max_and_ksNat_of_zero`.
* Subsection 4.4 (`Syracuse sequences`) — `syracuse_sup_and_limsup_of_one_two`,
  `collatzConjecture_iff_exists_affine_bound`, `collatzConjecture_iff_exists_affine_bound_nonneg`.

## Formalization notes

* Subsection 4.1: the closed formula for `F_x(n, {g}, {β})` prints `a!` in place of `n!`;
  `simpleRatio_constG_fuFunReal` states the exact formula with `n!`.
* Subsection 4.2: the constant upper bound `h(x) = r/4 + x` is useful at `k = 0` iff `r/4 < y0`
  (witnessed in `ErrataWitnesses.erratum_logistic_useful_at_zero` and proved generally in
  `logisticSeq_const_affine_isUseful_iff`).
* Subsection 4.3: for `u0 = 0`, the upper-bound formula has a pole at `x = 1` (witnessed in
  `ErrataWitnesses.erratum_fibonacci_u0_zero_pole`); `fibRatioRepairedH` patches the function
  linearly on `[φ^(-4), 1]`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open Filter Set
open scoped Topology

/-! ### Shared helper lemmas -/

/-- Inverse of a pure scaling map `x ↦ c * x` on `[0, 1]` for `0 < c` and `y ∈ [0, c]`. -/
private theorem invFun_of_mul_const {f : OmegaUnit} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, f x = c * x.1) {y : ℝ} (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    f.invFun y = y / c := by
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨y / c, div_nonneg hy0 hc.le, (div_le_one hc).mpr hyc⟩
  have hfx0 : f x0 = y := (hf x0).trans (mul_div_cancel₀ y hc.ne')
  calc f.invFun y = f.invFun (f x0) := by rw [hfx0]
    _ = x0.1 := f.invFun_apply x0
    _ = y / c := rfl

/-- Exact floor evaluation `Nat.floor (Real.log x / Real.log b + a) = k + a` from power bounds
`b ^ k ≤ x < b ^ (k + 1)` with `1 < b`. -/
private theorem floor_log_div_log_add_nat_eq {x b : ℝ} {k a : ℕ} (hx : 0 < x) (hb : 1 < b)
    (hlo : b ^ k ≤ x) (hhi : x < b ^ (k + 1)) :
    Nat.floor (Real.log x / Real.log b + (a : ℝ)) = k + a := by
  have hlog_b : 0 < Real.log b := Real.log_pos hb
  have h1 : (k : ℝ) * Real.log b ≤ Real.log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (zero_lt_one.trans hb) k) hlo
  have h2 : Real.log x < ((k : ℝ) + 1) * Real.log b := by
    have hpow : Real.log (b ^ (k + 1)) = ((k : ℝ) + 1) * Real.log b := by
      rw [Real.log_pow]; push_cast; ring
    exact hpow ▸ Real.log_lt_log hx hhi
  have hdiv_lo : (k : ℝ) ≤ Real.log x / Real.log b := (le_div_iff₀ hlog_b).mpr h1
  have hdiv_hi : Real.log x / Real.log b < (k : ℝ) + 1 := (div_lt_iff₀ hlog_b).mpr h2
  have hnn : 0 ≤ Real.log x / Real.log b + (a : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) a]
  rw [Nat.floor_eq_iff hnn]; push_cast; exact ⟨by linarith, by linarith⟩

/-- Strict increase over `[0, N]` from unit-step strict increase. -/
private theorem strictMono_range_of_step {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ m, m + 1 ≤ N → f m < f (m + 1)) {m n : ℕ} (hmn : m < n) (hn : n ≤ N) :
    f m < f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · exact h m (by omega)
    · exact (ih hlt (by omega)).trans (h k (by omega))

/-- Strict decrease on `[N, ∞)` from unit-step strict decrease. -/
private theorem strictAnti_from_of_step {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ m, N ≤ m → f (m + 1) < f m) {m n : ℕ} (hm : N ≤ m) (hmn : m < n) :
    f n < f m := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · exact h m hm
    · exact (h k (by omega)).trans (ih hlt)

/-- A real sequence converging to `L` in `𝓝 L` has `seqLimsup u = (L : EReal)`. -/
private theorem seqLimsup_eq_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) : seqLimsup u = (L : EReal) := by
  have hbound : ∀ ε > (0 : ℝ), ((L - ε : ℝ) : EReal) ≤ seqLimsup u ∧
      seqLimsup u ≤ ((L + ε : ℝ) : EReal) := by
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, u n ∈ Set.Ioo (L - ε) (L + ε) :=
      hu.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    refine ⟨?_, ?_⟩
    · rw [seqLimsup_def]
      exact Filter.le_limsup_of_frequently_le
        (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.1.le).frequently (by isBoundedDefault)
    · rw [seqLimsup_def]
      exact Filter.limsup_le_of_le (by isBoundedDefault)
        (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.2.le)
  obtain ⟨hlow1, hhi1⟩ := hbound 1 zero_lt_one
  have hne_top : seqLimsup u ≠ ⊤ := (lt_of_le_of_lt hhi1 (EReal.coe_lt_top _)).ne
  have hne_bot : seqLimsup u ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hlow1).ne'
  set ℓ : ℝ := (seqLimsup u).toReal
  have hcoe : seqLimsup u = (ℓ : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have hreal : ∀ ε > (0 : ℝ), L - ε ≤ ℓ ∧ ℓ ≤ L + ε := fun ε hε ↦ by
    obtain ⟨h1, h2⟩ := hbound ε hε; rw [hcoe, EReal.coe_le_coe_iff] at h1 h2; exact ⟨h1, h2⟩
  have hle_L : ℓ ≤ L := le_of_forall_pos_le_add fun ε hε ↦ (hreal ε hε).2
  have hge_L : L ≤ ℓ := le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hreal ε hε).1]
  rw [hcoe, le_antisymm hle_L hge_L]

private theorem neg_one_pow_two_mul (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

private theorem neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]; norm_num

/-! ### Subsection 4.1: The simple sequence `a^n / n!` -/

/-- The sequence `x_n = a^n / n!` analyzed in the first application. -/
def simpleRatioSeq (a : ℕ) (n : ℕ) : ℝ :=
  (a : ℝ) ^ n / (Nat.factorial n : ℝ)

/-- Definition lemma for `simpleRatioSeq`. -/
theorem simpleRatioSeq_def (a n : ℕ) :
    simpleRatioSeq a n = (a : ℝ) ^ n / (Nat.factorial n : ℝ) :=
  rfl

/-- Value of `simpleRatioSeq` at index `0`. -/
@[simp, grind =]
theorem simpleRatioSeq_zero (a : ℕ) : simpleRatioSeq a 0 = 1 := by
  simp [simpleRatioSeq_def]

/-- One-step ratio recurrence for `simpleRatioSeq`. -/
@[simp, grind =]
theorem simpleRatioSeq_succ (a n : ℕ) :
    simpleRatioSeq a (n + 1) = (a : ℝ) / ((n : ℝ) + 1) * simpleRatioSeq a n := by
  rw [simpleRatioSeq_def, simpleRatioSeq_def, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [(by positivity : (Nat.factorial n : ℝ) ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Positivity of `simpleRatioSeq a n` for `0 < a`. -/
theorem simpleRatioSeq_pos {a : ℕ} (ha : 0 < a) (n : ℕ) : 0 < simpleRatioSeq a n := by
  rw [simpleRatioSeq_def]; have : (0 : ℝ) < a := Nat.cast_pos.mpr ha; positivity

private theorem simpleRatioSeq_lt_succ_of_lt {a n : ℕ} (ha : 0 < a) (hn : n + 1 < a) :
    simpleRatioSeq a n < simpleRatioSeq a (n + 1) := by
  rw [simpleRatioSeq_succ]
  exact lt_mul_of_one_lt_left (simpleRatioSeq_pos ha n)
    ((one_lt_div (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by exact_mod_cast hn))

private theorem simpleRatioSeq_pred_eq {a : ℕ} (ha : 0 < a) :
    simpleRatioSeq a (a - 1) = simpleRatioSeq a a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [Nat.succ_sub_one, simpleRatioSeq_succ]
  push_cast; rw [div_self (by positivity : (m : ℝ) + 1 ≠ 0), one_mul]

private theorem simpleRatioSeq_succ_lt_of_ge {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) :
    simpleRatioSeq a (n + 1) < simpleRatioSeq a n := by
  rw [simpleRatioSeq_succ]
  exact mul_lt_of_lt_one_left (simpleRatioSeq_pos ha n)
    ((div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by exact_mod_cast Nat.lt_succ_of_le hn))

private def simpleRatioCoeff (a n : ℕ) : ℝ :=
  ((a : ℝ) + 1) ^ n / (Nat.factorial n : ℝ)

private theorem simpleRatioCoeff_succ (a n : ℕ) :
    simpleRatioCoeff a (n + 1) = ((a : ℝ) + 1) / ((n : ℝ) + 1) * simpleRatioCoeff a n := by
  dsimp [simpleRatioCoeff]
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(by positivity : (Nat.factorial n : ℝ) ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem simpleRatioCoeff_strict_lt_of_lt {a n : ℕ} (hn : n < a) :
    simpleRatioCoeff a n < simpleRatioCoeff a (n + 1) := by
  rw [simpleRatioCoeff_succ]
  have hpos : 0 < simpleRatioCoeff a n := by dsimp [simpleRatioCoeff]; positivity
  have hgt : (1 : ℝ) < ((a : ℝ) + 1) / ((n : ℝ) + 1) :=
    (one_lt_div (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by exact_mod_cast Nat.succ_lt_succ hn)
  exact lt_mul_of_one_lt_left hpos hgt

private theorem simpleRatioCoeff_succ_le_of_le {a n : ℕ} (hn : a ≤ n) :
    simpleRatioCoeff a (n + 1) ≤ simpleRatioCoeff a n := by
  rw [simpleRatioCoeff_succ]
  have hpos : 0 ≤ simpleRatioCoeff a n := by dsimp [simpleRatioCoeff]; positivity
  have hle : ((a : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by exact_mod_cast Nat.succ_le_succ hn)
  exact mul_le_of_le_one_left hpos hle

private theorem simpleRatioCoeff_le_at_a (a n : ℕ) :
    simpleRatioCoeff a n ≤ simpleRatioCoeff a a := by
  rcases lt_trichotomy n a with hlt | rfl | hgt
  · exact (strictMono_range_of_step (f := simpleRatioCoeff a) (N := a)
      (fun _ hm ↦ simpleRatioCoeff_strict_lt_of_lt (by omega)) hlt le_rfl).le
  · exact le_rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    induction k with
    | zero => exact simpleRatioCoeff_succ_le_of_le le_rfl
    | succ k ih => exact (simpleRatioCoeff_succ_le_of_le (by omega)).trans (ih (by omega))

/-- Upper-bound functional sequence `h_n(x) = ((a + 1)^n / n!) * x` in `Ω([0, 1])` for `0 < a`. -/
def simpleRatioUpperH (a : ℕ) (ha : 0 < a) (n : ℕ) : OmegaUnit :=
  have _ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  OmegaUnit.ofRealFun (fun x ↦ (((a : ℝ) + 1) ^ n / (Nat.factorial n : ℝ)) * x)
    (fun _ _ _ _ hxy ↦
      mul_lt_mul_of_pos_left hxy (by positivity : 0 < ((a : ℝ) + 1) ^ n / (Nat.factorial n : ℝ)))
    (continuousOn_const.mul continuousOn_id)

/-- Evaluation lemma for `simpleRatioUpperH`. -/
@[simp, grind =]
theorem simpleRatioUpperH_apply (a : ℕ) (ha : 0 < a) (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    simpleRatioUpperH a ha n x = (((a : ℝ) + 1) ^ n / (Nat.factorial n : ℝ)) * x.1 :=
  rfl

/-- Endpoint at `0` for `simpleRatioUpperH`. -/
@[simp]
theorem simpleRatioUpperH_atZero (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (simpleRatioUpperH a ha n).atZero = 0 := by
  simp [OmegaUnit.atZero_def]

/-- Endpoint at `1` for `simpleRatioUpperH`. -/
@[simp]
theorem simpleRatioUpperH_atOne (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (simpleRatioUpperH a ha n).atOne = ((a : ℝ) + 1) ^ n / (Nat.factorial n : ℝ) := by
  simp [OmegaUnit.atOne_def]

/-- Constant rate sequence `β_n = a / (a + 1)` in `(0, 1)` for `simpleRatioSeq a`. -/
def simpleRatioUpperBeta (a : ℕ) (ha : 0 < a) : ℕ → UnitOpen :=
  fun _ ↦ ⟨(a : ℝ) / ((a : ℝ) + 1), by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hden : (0 : ℝ) < (a : ℝ) + 1 := by linarith
    exact ⟨div_pos ha_pos hden, (div_lt_one hden).mpr (by linarith)⟩⟩

/-- Evaluation lemma for `simpleRatioUpperBeta`. -/
@[simp, grind =]
theorem simpleRatioUpperBeta_apply (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (simpleRatioUpperBeta a ha n).1 = (a : ℝ) / ((a : ℝ) + 1) :=
  rfl

private theorem simpleRatio_eq_upperH_apply {a : ℕ} (ha : 0 < a) (n : ℕ) :
    simpleRatioSeq a n =
      simpleRatioUpperH a ha n
        ⟨(simpleRatioUpperBeta a ha n).1 ^ n, unitOpen_pow_mem_Icc _ n⟩ := by
  simp only [simpleRatioSeq_def, simpleRatioUpperH_apply, simpleRatioUpperBeta_apply]
  have hden : (a : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, div_mul_div_comm, mul_comm (((a : ℝ) + 1) ^ n) ((a : ℝ) ^ n),
    mul_div_mul_right _ _ (pow_ne_zero n hden)]

/-- Eventually decreasing membership, exact monotonicity index `a`, full residual set `Set.univ`,
and usefulness for `(simpleRatioUpperH a ha, simpleRatioUpperBeta a ha)`. -/
theorem simpleRatio_mem_gammaEvDec {a : ℕ} (ha : 0 < a) :
    let h := simpleRatioUpperH a ha
    let β := simpleRatioUpperBeta a ha
    (h, β) ∈ gammaEvDec (simpleRatioSeq a) ∧
      monIndex h β = a ∧
      resSet (simpleRatioSeq a) h = Set.univ ∧
      IsUsefullyDec (simpleRatioSeq a) h β := by
  intro h β
  have hgam : (h, β) ∈ gammaSet (simpleRatioSeq a) := fun n ↦
    (simpleRatio_eq_upperH_apply ha n).le
  have hdec_from_a : ∀ n ≥ a, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n := fun n hn ↦
    ⟨fun x ↦ mul_le_mul_of_nonneg_right (simpleRatioCoeff_succ_le_of_le hn) x.2.1, le_rfl⟩
  have hev : (h, β) ∈ gammaEvDec (simpleRatioSeq a) := ⟨hgam, a, hdec_from_a⟩
  have hmon : monIndex h β = a := by
    apply le_antisymm (monIndex_le hdec_from_a)
    by_contra hnot
    have hlt : monIndex h β < a := lt_of_not_ge hnot
    have hspec := (monIndex_spec ⟨a, hdec_from_a⟩ (monIndex h β) le_rfl).1
    have h1 := hspec ⟨1, right_mem_Icc.mpr zero_le_one⟩
    simp only [h, simpleRatioUpperH_apply, mul_one] at h1
    exact (not_le_of_gt (simpleRatioCoeff_strict_lt_of_lt hlt)) h1
  have hres : resSet (simpleRatioSeq a) h = Set.univ := by
    ext n; simp only [h, mem_resSet_iff, simpleRatioUpperH_atZero, Set.mem_univ, iff_true]
    exact simpleRatioSeq_pos ha n
  exact ⟨hev, hmon, hres, ⟨hev, a, hres ▸ trivial, hmon.le⟩⟩

/-- Exact evaluation `fuFunReal (simpleRatioSeq a) a h β = a` at `k = a`. -/
theorem simpleRatio_fuFunReal_at_a {a : ℕ} (ha : 0 < a) :
    fuFunReal (simpleRatioSeq a) a (simpleRatioUpperH a ha) (simpleRatioUpperBeta a ha) =
      (a : ℝ) := by
  obtain ⟨hev, _, hres, _⟩ := simpleRatio_mem_gammaEvDec ha
  rw [fuFunReal_of_mem hev.1 (hres ▸ trivial), simpleRatio_eq_upperH_apply ha a,
    OmegaUnit.invFun_apply, Real.log_pow]
  exact mul_div_cancel_right₀ _
    (Real.log_neg (simpleRatioUpperBeta a ha a).2.1 (simpleRatioUpperBeta a ha a).2.2).ne

/-- Exact supremum, `argmaxSet = {a - 1, a}`, `kNat = a - 1`, and `ksNat = a` for
`simpleRatioSeq a`. -/
theorem simpleRatio_max_and_ksNat {a : ℕ} (ha : 0 < a) :
    simpleRatioSeq a ∈ LambdaSet ∧
      seqSupReal (simpleRatioSeq a) = (a : ℝ) ^ a / (Nat.factorial a : ℝ) ∧
      argmaxSet (simpleRatioSeq a) = {a - 1, a} ∧
      kNat (simpleRatioSeq a) = a - 1 ∧
      ksNat (simpleRatioSeq a) = a := by
  let x := simpleRatioSeq a
  have huse := (simpleRatio_mem_gammaEvDec ha).2.2.2
  obtain ⟨hx_mem, hdelta, _⟩ := ksNat_le_fuFun_of_usefullyDec huse
  have hlt_pred : ∀ n < a - 1, x n < x (a - 1) := fun _ hn ↦
    strictMono_range_of_step (f := simpleRatioSeq a) (N := a - 1)
      (fun _ hm ↦ simpleRatioSeq_lt_succ_of_lt ha (by omega)) hn le_rfl
  have hlt_gt : ∀ n, a < n → x n < x a := fun _ hn ↦
    strictAnti_from_of_step (fun _ hm ↦ simpleRatioSeq_succ_lt_of_ge ha hm) le_rfl hn
  have hle_a : ∀ n : ℕ, x n ≤ x a := fun n ↦ by
    rcases lt_trichotomy n a with hn_lt | rfl | hn_gt
    · rcases eq_or_lt_of_le (show n ≤ a - 1 by omega) with rfl | hlt
      · exact (simpleRatioSeq_pred_eq ha).le
      · exact (hlt_pred n hlt).le.trans (simpleRatioSeq_pred_eq ha).le
    · exact le_rfl
    · exact (hlt_gt n hn_gt).le
  have ha_arg : a ∈ argmaxSet x := mem_argmaxSet_iff_forall_le.mpr hle_a
  have hsup : seqSupReal x = (a : ℝ) ^ a / (Nat.factorial a : ℝ) := by
    have hE : (seqSupReal x : EReal) = (x a : EReal) := by
      rw [coe_seqSupReal hx_mem]; exact (mem_argmaxSet_iff.mp ha_arg).symm
    exact (EReal.coe_eq_coe_iff.mp hE).trans (simpleRatioSeq_def a a)
  have harg : argmaxSet x = {a - 1, a} := by
    ext n; simp only [mem_argmaxSet_iff_forall_le, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hn
      rcases lt_trichotomy n (a - 1) with h1 | rfl | h2
      · exact False.elim ((lt_of_lt_of_le (hlt_pred n h1) (hn (a - 1))).false)
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (show a ≤ n by omega) with rfl | hgt
        · exact Or.inr rfl
        · exact False.elim ((lt_of_lt_of_le (hlt_gt n hgt) (hn a)).false)
    · rintro (rfl | rfl) m
      · exact (hle_a m).trans (simpleRatioSeq_pred_eq ha).symm.le
      · exact hle_a m
  have hks : ksNat x = a := by
    obtain ⟨hks_arg, hks_max, _, _⟩ := ksInf_eq_greatest_argmaxSet hx_mem hdelta
    rw [harg] at hks_arg hks_max
    have ha_le : a ≤ ksNat x := hks_max a (by simp)
    rcases hks_arg with h1 | h2
    · have : a ≤ a - 1 := h1 ▸ ha_le; omega
    · exact h2
  have hk : kNat x = a - 1 := by
    have hdel_ne : (deltaSet x).Nonempty :=
      (argmaxSet_nonempty_iff_deltaSet_nonempty hx_mem).mp ⟨a, ha_arg⟩
    have hinf := kInf_eq_sInf_argmaxSet hx_mem
    rw [← coe_kNat_eq_kInf hdel_ne, harg] at hinf
    have hset : ((↑) '' ({a - 1, a} : Set ℕ) : Set ℕ∞) = {((a - 1 : ℕ) : ℕ∞), (a : ℕ∞)} := by
      ext z; simp
    rw [hset] at hinf
    have hsInf : sInf ({((a - 1 : ℕ) : ℕ∞), (a : ℕ∞)} : Set ℕ∞) = ((a - 1 : ℕ) : ℕ∞) := by
      refine le_antisymm (sInf_le (by simp)) (le_sInf fun z hz ↦ ?_)
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact Nat.cast_le.mpr (Nat.sub_le a 1)
    rw [hsInf] at hinf; exact Nat.cast_injective hinf
  exact ⟨hx_mem, hsup, harg, hk, hks⟩

/-- Constant upper-bound function `g(x) = (a + 1)^a * x` in `Ω([0, 1])`. -/
def simpleRatioConstG (a : ℕ) : OmegaUnit :=
  OmegaUnit.ofRealFun (fun x ↦ ((a : ℝ) + 1) ^ a * x)
    (fun _ _ _ _ hxy ↦ mul_lt_mul_of_pos_left hxy (by positivity : 0 < ((a : ℝ) + 1) ^ a))
    (continuousOn_const.mul continuousOn_id)

/-- Evaluation lemma for `simpleRatioConstG`. -/
@[simp, grind =]
theorem simpleRatioConstG_apply (a : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    simpleRatioConstG a x = ((a : ℝ) + 1) ^ a * x.1 :=
  rfl

/-- Endpoint at `0` for `simpleRatioConstG`. -/
@[simp]
theorem simpleRatioConstG_atZero (a : ℕ) : (simpleRatioConstG a).atZero = 0 := by
  simp [OmegaUnit.atZero_def]

/-- Endpoint at `1` for `simpleRatioConstG`. -/
@[simp]
theorem simpleRatioConstG_atOne (a : ℕ) :
    (simpleRatioConstG a).atOne = ((a : ℝ) + 1) ^ a := by
  simp [OmegaUnit.atOne_def]

private theorem simpleRatioUpperH_le_constG {a : ℕ} (ha : 0 < a) (n : ℕ) :
    simpleRatioUpperH a ha n ≤ simpleRatioConstG a := by
  intro x; rw [simpleRatioUpperH_apply, simpleRatioConstG_apply]
  have h1 : simpleRatioCoeff a n ≤ simpleRatioCoeff a a := simpleRatioCoeff_le_at_a a n
  have h2 : simpleRatioCoeff a a ≤ ((a : ℝ) + 1) ^ a :=
    div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a : (1 : ℝ) ≤ _)
  exact mul_le_mul_of_nonneg_right (h1.trans h2) x.2.1

/-- Membership of the constant pair `(fun _ ↦ simpleRatioConstG a, simpleRatioUpperBeta a ha)` in
`gammaZeroCst (simpleRatioSeq a)`. -/
theorem simpleRatio_constG_mem_gammaZeroCst {a : ℕ} (ha : 0 < a) :
    (fun _ ↦ simpleRatioConstG a, simpleRatioUpperBeta a ha) ∈
      gammaZeroCst (simpleRatioSeq a) :=
  ⟨fun n ↦ ((simpleRatio_mem_gammaEvDec ha).1.1 n).trans (simpleRatioUpperH_le_constG ha n _),
    simpleRatioConstG a, simpleRatioUpperBeta a ha 0, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Monotonicity comparison `fuFun (simpleRatioSeq a) a h β ≤ fuFun (simpleRatioSeq a) a g β`. -/
theorem simpleRatio_fuFun_le_constG {a : ℕ} (ha : 0 < a) :
    fuFun (simpleRatioSeq a) a (simpleRatioUpperH a ha) (simpleRatioUpperBeta a ha) ≤
      fuFun (simpleRatioSeq a) a (fun _ ↦ simpleRatioConstG a) (simpleRatioUpperBeta a ha) := by
  have hm := simpleRatio_mem_gammaEvDec ha
  exact fuFun_le_of_le (fun n ↦ simpleRatioUpperH_le_constG ha n) (hm.2.2.1 ▸ trivial) hm.1.1

/-- Corrected closed formula for `fuFunReal (simpleRatioSeq a) n (fun _ ↦ simpleRatioConstG a) β`
with `n!` in the denominator. -/
theorem simpleRatio_constG_fuFunReal {a : ℕ} (ha : 0 < a) (n : ℕ) :
    fuFunReal (simpleRatioSeq a) n (fun _ ↦ simpleRatioConstG a) (simpleRatioUpperBeta a ha) =
      Real.log ((a : ℝ) ^ n / ((Nat.factorial n : ℝ) * ((a : ℝ) + 1) ^ a)) /
        Real.log ((a : ℝ) / ((a : ℝ) + 1)) := by
  have hcst := simpleRatio_constG_mem_gammaZeroCst ha
  have hn_res : n ∈ resSet (simpleRatioSeq a) (fun _ ↦ simpleRatioConstG a) := by
    rw [mem_resSet_iff, simpleRatioConstG_atZero]; exact simpleRatioSeq_pos ha n
  rw [fuFunReal_of_mem hcst.1 hn_res]
  have hyc : simpleRatioSeq a n ≤ ((a : ℝ) + 1) ^ a := by
    calc simpleRatioSeq a n ≤ simpleRatioUpperH a ha n ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
          ((simpleRatio_mem_gammaEvDec ha).1.1 n).trans
            ((simpleRatioUpperH a ha n).strictMono.monotone
              (Subtype.mk_le_mk.mpr (unitOpen_pow_mem_Icc _ n).2))
      _ ≤ simpleRatioConstG a ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
          simpleRatioUpperH_le_constG ha n _
      _ = ((a : ℝ) + 1) ^ a := by simp
  rw [invFun_of_mul_const (by positivity : 0 < ((a : ℝ) + 1) ^ a)
    (simpleRatioConstG_apply a) (simpleRatioSeq_pos ha n).le hyc]
  simp only [simpleRatioSeq_def, simpleRatioUpperBeta_apply, div_div]

/-- Simplified closed formula at `n = a` for the constant overapproximation. -/
theorem simpleRatio_constG_fuFunReal_at_a {a : ℕ} (ha : 0 < a) :
    fuFunReal (simpleRatioSeq a) a (fun _ ↦ simpleRatioConstG a) (simpleRatioUpperBeta a ha) =
      -Real.log (Nat.factorial a : ℝ) / Real.log ((a : ℝ) / ((a : ℝ) + 1)) + (a : ℝ) := by
  rw [simpleRatio_constG_fuFunReal ha a]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial a : ℝ) := by positivity
  have hlog_ne : Real.log ((a : ℝ) / ((a : ℝ) + 1)) ≠ 0 :=
    (Real.log_neg (div_pos ha_pos ha1_pos) ((div_lt_one ha1_pos).mpr (by linarith))).ne
  have heq :
      (a : ℝ) ^ a / ((Nat.factorial a : ℝ) * ((a : ℝ) + 1) ^ a) =
        (Nat.factorial a : ℝ)⁻¹ * ((a : ℝ) / ((a : ℝ) + 1)) ^ a := by
    rw [div_pow]
    field_simp
  rw [heq, Real.log_mul (inv_ne_zero hfac_pos.ne') (pow_ne_zero a (div_pos ha_pos ha1_pos).ne'),
    Real.log_inv, Real.log_pow, add_div, mul_div_cancel_right₀ _ hlog_ne]

private theorem simpleRatio_constG_at_a_alt {a : ℕ} (ha : 0 < a) :
    fuFunReal (simpleRatioSeq a) a (fun _ ↦ simpleRatioConstG a) (simpleRatioUpperBeta a ha) =
      Real.log (Nat.factorial a : ℝ) / Real.log (((a : ℝ) + 1) / (a : ℝ)) + (a : ℝ) := by
  rw [simpleRatio_constG_fuFunReal_at_a ha]
  have hinv : ((a : ℝ) / ((a : ℝ) + 1)) = (((a : ℝ) + 1) / (a : ℝ))⁻¹ := by rw [inv_div]
  rw [hinv, Real.log_inv, neg_div_neg_eq]

/-- Benchmark floor `Nat.floor (fuFunReal (simpleRatioSeq 2) 2 ...) = 3`. -/
theorem simpleRatio_constG_floor_two :
    Nat.floor (fuFunReal (simpleRatioSeq 2) 2 (fun _ ↦ simpleRatioConstG 2)
      (simpleRatioUpperBeta 2 (by omega))) = 3 := by
  rw [simpleRatio_constG_at_a_alt (by omega)]
  norm_num [Nat.factorial]
  exact floor_log_div_log_add_nat_eq (k := 1) (a := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Benchmark floor `Nat.floor (fuFunReal (simpleRatioSeq 5) 5 ...) = 31`. -/
theorem simpleRatio_constG_floor_five :
    Nat.floor (fuFunReal (simpleRatioSeq 5) 5 (fun _ ↦ simpleRatioConstG 5)
      (simpleRatioUpperBeta 5 (by omega))) = 31 := by
  rw [simpleRatio_constG_at_a_alt (by omega)]
  norm_num [Nat.factorial]
  exact floor_log_div_log_add_nat_eq (k := 26) (a := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Benchmark floor `Nat.floor (fuFunReal (simpleRatioSeq 10) 10 ...) = 168`. -/
theorem simpleRatio_constG_floor_ten :
    Nat.floor (fuFunReal (simpleRatioSeq 10) 10 (fun _ ↦ simpleRatioConstG 10)
      (simpleRatioUpperBeta 10 (by omega))) = 168 := by
  rw [simpleRatio_constG_at_a_alt (by omega)]
  have hfac : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hfac]
  norm_num
  exact floor_log_div_log_add_nat_eq (k := 158) (a := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Subsection 4.2: Logistic sequences -/

/-- For `r ∈ (0, 1)` and `y0 ∈ (0, 1)`, every term of `logisticSeq r y0` lies strictly inside
`(0, 1)`. -/
theorem logisticSeq_mem_Ioo {r y0 : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 < logisticSeq r y0 n ∧ logisticSeq r y0 n < 1 := by
  induction n with
  | zero => exact hy0
  | succ n ih =>
    rw [logisticSeq_succ]
    refine ⟨mul_pos (mul_pos hr.1 ih.1) (sub_pos.mpr ih.2), ?_⟩
    have hq : logisticSeq r y0 n * (1 - logisticSeq r y0 n) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (logisticSeq r y0 n - 1 / 2)]
    rw [mul_assoc]
    have hle := mul_le_mul_of_nonneg_left hq hr.1.le
    linarith [hr.2]

/-- Campbell's upper bound for logistic sequences with `r ∈ (0, 1)` and `y0 ∈ (0, 1)`:
`logisticSeq r y0 n ≤ y0 / (r ^ (-(n : ℤ)) + y0 * n)`. -/
theorem logisticSeq_le_campbell {r y0 : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    logisticSeq r y0 n ≤ y0 / (r ^ (-(n : ℤ)) + y0 * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set y := logisticSeq r y0 n
    have hy_mem : 0 < y ∧ y < 1 := logisticSeq_mem_Ioo hr hy0 n
    have hy1_pos : 0 < 1 - y := sub_pos.mpr hy_mem.2
    have hden_n : 0 < r ^ (-(n : ℤ)) + y0 * (n : ℝ) :=
      add_pos_of_pos_of_nonneg (zpow_pos hr.1 _) (mul_nonneg hy0.1.le (Nat.cast_nonneg n))
    have hden_s : 0 < r ^ (-((n + 1 : ℕ) : ℤ)) + y0 * ((n + 1 : ℕ) : ℝ) :=
      add_pos_of_pos_of_nonneg (zpow_pos hr.1 _) (mul_nonneg hy0.1.le (Nat.cast_nonneg _))
    have hinv_ih : r ^ (-(n : ℤ)) + y0 * (n : ℝ) ≤ y0 / y :=
      (le_div_iff₀ hy_mem.1).mpr (by linarith [(le_div_iff₀ hden_n).mp ih])
    have hrz : r⁻¹ * r ^ (-(n : ℤ)) = r ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hr.1.ne']
      congr 1
      omega
    have hr_inv_gt : 1 < r⁻¹ := one_lt_inv₀ hr.1 |>.mpr hr.2
    have hy1_inv_gt : 1 < (1 - y)⁻¹ := one_lt_inv₀ hy1_pos |>.mpr (by linarith [hy_mem.1])
    have hstep1 : r ^ (-((n + 1 : ℕ) : ℤ)) + r⁻¹ * (y0 * (n : ℝ)) ≤ r⁻¹ * (y0 / y) := by
      rw [← hrz, ← mul_add]
      exact mul_le_mul_of_nonneg_left hinv_ih (inv_nonneg.mpr hr.1.le)
    have hstep2 : y0 * (n : ℝ) ≤ r⁻¹ * (y0 * (n : ℝ)) :=
      le_mul_of_one_le_left (mul_nonneg hy0.1.le (Nat.cast_nonneg n)) hr_inv_gt.le
    have hstep3 : y0 ≤ r⁻¹ * (y0 / (1 - y)) := by
      have h1 : y0 ≤ y0 / (1 - y) := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_right hy0.1.le hy1_inv_gt.le
      exact h1.trans (le_mul_of_one_le_left (div_nonneg hy0.1.le hy1_pos.le) hr_inv_gt.le)
    have hsum_id : r⁻¹ * (y0 / y) + r⁻¹ * (y0 / (1 - y)) = y0 / (r * y * (1 - y)) := by
      field_simp [hr.1.ne', hy_mem.1.ne', hy1_pos.ne']
      ring
    have hbound : r ^ (-((n + 1 : ℕ) : ℤ)) + y0 * ((n + 1 : ℕ) : ℝ) ≤
        y0 / logisticSeq r y0 (n + 1) := by
      rw [logisticSeq_succ]
      change r ^ (-((n + 1 : ℕ) : ℤ)) + y0 * ((n + 1 : ℕ) : ℝ) ≤ y0 / (r * y * (1 - y))
      rw [← hsum_id]
      have hn1 : y0 * ((n + 1 : ℕ) : ℝ) = y0 * (n : ℝ) + y0 := by push_cast; ring
      linarith [hstep1, hstep2, hstep3, hn1]
    have hy_succ_pos : 0 < logisticSeq r y0 (n + 1) := (logisticSeq_mem_Ioo hr hy0 (n + 1)).1
    exact (le_div_iff₀ hden_s).mpr (by linarith [(le_div_iff₀ hy_succ_pos).mp hbound])

/-- Smooth strictly increasing upper-bound function `x ↦ y0 * x / (1 + n * y0 * x)` in
`Ω([0, 1])` for `0 < y0`. -/
def logisticUpperH (y0 : ℝ) (hy0 : 0 < y0) (n : ℕ) : OmegaUnit :=
  OmegaUnit.ofRealFun (fun x ↦ y0 * x / (1 + (n : ℝ) * y0 * x))
    (fun x hx y hy hxy ↦ by
      have hdx : 0 < 1 + (n : ℝ) * y0 * x := by
        have : 0 ≤ (n : ℝ) * y0 * x := by positivity [hx.1]
        linarith
      have hdy : 0 < 1 + (n : ℝ) * y0 * y := by
        have : 0 ≤ (n : ℝ) * y0 * y := by positivity [hy.1]
        linarith
      rw [div_lt_div_iff₀ hdx hdy]
      have hdiff : y0 * y * (1 + (n : ℝ) * y0 * x) - y0 * x * (1 + (n : ℝ) * y0 * y) =
          y0 * (y - x) := by ring
      nlinarith [sub_pos.mpr hxy])
    ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun x hx ↦ by
        have : 0 ≤ (n : ℝ) * y0 * x := by positivity [hx.1]
        linarith)

/-- Evaluation lemma for `logisticUpperH`. -/
@[simp, grind =]
theorem logisticUpperH_apply (y0 : ℝ) (hy0 : 0 < y0) (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    logisticUpperH y0 hy0 n x = y0 * x.1 / (1 + (n : ℝ) * y0 * x.1) :=
  rfl

/-- Endpoint at `0` for `logisticUpperH`. -/
@[simp]
theorem logisticUpperH_atZero (y0 : ℝ) (hy0 : 0 < y0) (n : ℕ) :
    (logisticUpperH y0 hy0 n).atZero = 0 := by
  simp [OmegaUnit.atZero_def]

/-- Endpoint at `1` for `logisticUpperH` at index `0`. -/
@[simp]
theorem logisticUpperH_zero_atOne (y0 : ℝ) (hy0 : 0 < y0) :
    (logisticUpperH y0 hy0 0).atOne = y0 := by
  simp [OmegaUnit.atOne_def]

/-- Agreement with `y0 / (x⁻¹ + n * y0)` for `0 < x`. -/
theorem logisticUpperH_eq_inv {y0 : ℝ} (hy0 : 0 < y0) (n : ℕ) {x : Set.Icc (0 : ℝ) 1}
    (hx : 0 < x.1) :
    logisticUpperH y0 hy0 n x = y0 / (x.1⁻¹ + (n : ℝ) * y0) := by
  rw [logisticUpperH_apply]
  have hd : x.1⁻¹ + (n : ℝ) * y0 ≠ 0 := by positivity
  field_simp [hx.ne', hd]

/-- For `r, y0 ∈ (0, 1)`, `logisticUpperH y0 hy0 ∈ gammaFZeroDec (logisticSeq r y0)` with
constant companion `β = r` and `logisticSeq r y0 0 = (logisticUpperH y0 hy0 0).atOne`. -/
theorem logisticUpperH_mem_gammaFZeroDec {r y0 : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) :
    let h := logisticUpperH y0 hy0.1
    let β : ℕ → UnitOpen := fun _ ↦ ⟨r, hr⟩
    h ∈ gammaFZeroDec (logisticSeq r y0) ∧
      (h, β) ∈ gammaZeroDec (logisticSeq r y0) ∧
      logisticSeq r y0 0 = (h 0).atOne := by
  intro h β
  have hgam : (h, β) ∈ gammaSet (logisticSeq r y0) := by
    intro n
    rw [logisticUpperH_eq_inv hy0.1 n (unitOpen_pow_pos (β n) n)]
    have hinv : ((β n).1 ^ n)⁻¹ = r ^ (-(n : ℤ)) := by simp [β, zpow_neg, zpow_natCast]
    rw [hinv]
    simpa [mul_comm (n : ℝ) y0] using logisticSeq_le_campbell hr hy0 n
  have hdec : ∀ n : ℕ, h (n + 1) ≤ h n ∧ β (n + 1) ≤ β n := by
    intro n
    refine ⟨fun x ↦ ?_, le_rfl⟩
    rw [logisticUpperH_apply, logisticUpperH_apply]
    have hden1 : 0 < 1 + (n : ℝ) * y0 * x.1 := by
      have : 0 ≤ (n : ℝ) * y0 * x.1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hy0.1.le) x.2.1
      linarith
    have hden2 : 1 + (n : ℝ) * y0 * x.1 ≤ 1 + ((n + 1 : ℕ) : ℝ) * y0 * x.1 := by
      push_cast
      nlinarith [hy0.1, x.2.1]
    exact div_le_div_of_nonneg_left (mul_nonneg hy0.1.le x.2.1) hden1 hden2
  exact ⟨⟨⟨β, hgam⟩, fun n ↦ (hdec n).1⟩, ⟨hgam, hdec⟩,
    by rw [logisticSeq_zero, logisticUpperH_zero_atOne]⟩

/-- Maximization of the logistic sequence for `r ∈ (0, 1)` and `y0 ∈ (0, 1)`:
`seqSupReal = y0`, `argmaxSet = {0}`, and `logisticSeq r y0 k < y0` for all `k > 0`. -/
theorem logisticSeq_max_of_lt_one {r y0 : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) :
    logisticSeq r y0 ∈ LambdaSet ∧
      seqSupReal (logisticSeq r y0) = y0 ∧
      argmaxSet (logisticSeq r y0) = {0} ∧
      ∀ k : ℕ, 0 < k → logisticSeq r y0 k < y0 := by
  obtain ⟨hF, _, h0_eq⟩ := logisticUpperH_mem_gammaFZeroDec hr hy0
  simpa [logisticSeq_zero] using
    seqSup_eq_zero_of_zeroDec_atOne ⟨logisticUpperH y0 hy0.1, hF, h0_eq⟩

/-- For general `r ∈ (0, 4]` and `y0 ∈ (0, 1)`, every term of `logisticSeq r y0` lies in `[0, 1]`.
-/
theorem logisticSeq_mem_Icc {r y0 : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 4)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ logisticSeq r y0 n ∧ logisticSeq r y0 n ≤ 1 := by
  induction n with
  | zero => exact ⟨hy0.1.le, hy0.2.le⟩
  | succ n ih =>
    rw [logisticSeq_succ, mul_assoc]
    have hq0 : 0 ≤ logisticSeq r y0 n * (1 - logisticSeq r y0 n) :=
      mul_nonneg ih.1 (sub_nonneg.mpr ih.2)
    have hq1 : logisticSeq r y0 n * (1 - logisticSeq r y0 n) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (logisticSeq r y0 n - 1 / 2)]
    exact ⟨mul_nonneg hr.1.le hq0,
      (mul_le_mul_of_nonneg_left hq1 hr.1.le).trans (by linarith [hr.2])⟩

/-- For `r ∈ (0, 4]`, every positive-index term of `logisticSeq r y0` satisfies
`logisticSeq r y0 (n + 1) ≤ r / 4`. -/
theorem logisticSeq_succ_le_quarter_mul {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 4) (y0 : ℝ) (n : ℕ) :
    logisticSeq r y0 (n + 1) ≤ r / 4 := by
  rw [logisticSeq_succ, mul_assoc]
  have hq1 : logisticSeq r y0 n * (1 - logisticSeq r y0 n) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (logisticSeq r y0 n - 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hq1 hr.1.le).trans_eq (by ring)

/-- For `r ∈ (0, 4]`, `y0 ∈ (0, 1)`, and any `b : UnitOpen`, the constant affine map
`x ↦ r / 4 + x` gives a pair in `gammaZeroCst (logisticSeq r y0)`. -/
theorem logisticSeq_const_affine_mem_gammaZeroCst {r y0 : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 4)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) (b : UnitOpen) :
    (fun _ ↦ OmegaUnit.affine one_pos (r / 4), fun _ ↦ b) ∈
      gammaZeroCst (logisticSeq r y0) := by
  refine ⟨fun k ↦ ?_, OmegaUnit.affine one_pos (r / 4), b, fun _ ↦ ⟨rfl, rfl⟩⟩
  simp only [OmegaUnit.affine_apply, one_mul]
  cases k with
  | zero =>
    rw [logisticSeq_zero, pow_zero]
    linarith [hr.1, hy0.2]
  | succ n =>
    have hpow : 0 ≤ b.1 ^ (n + 1) := (unitOpen_pow_mem_Icc b (n + 1)).1
    linarith [logisticSeq_succ_le_quarter_mul hr y0 n]

/-- Exact usefulness characterization of `h(x) = r / 4 + x` for the logistic sequence: useful iff
`r / 4 < y0`. -/
theorem logisticSeq_const_affine_isUseful_iff {r y0 : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 4)
    (hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1) (b : UnitOpen) :
    IsUseful (logisticSeq r y0) (fun _ ↦ OmegaUnit.affine one_pos (r / 4)) (fun _ ↦ b) ↔
      r / 4 < y0 := by
  have hgam := (logisticSeq_const_affine_mem_gammaZeroCst hr hy0 b).1
  constructor
  · rintro ⟨_, k, hk⟩
    rw [mem_resSet_iff, OmegaUnit.affine_atZero] at hk
    cases k with
    | zero => simpa [logisticSeq_zero] using hk
    | succ n => linarith [logisticSeq_succ_le_quarter_mul hr y0 n]
  · intro hlt
    refine ⟨hgam, 0, ?_⟩
    rw [mem_resSet_iff, OmegaUnit.affine_atZero, logisticSeq_zero]
    exact hlt

/-! ### Subsection 4.3: Fibonacci ratio sequences -/

/-- Ratio of consecutive terms of `fibSeq u0 u1`, set to `0` at `n = 0` when `u0 = 0`. -/
def fibRatioSeq (u0 u1 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 ∧ u0 = 0 then 0 else fibSeq u0 u1 (n + 1) / fibSeq u0 u1 n

/-- Definition lemma for `fibRatioSeq`. -/
theorem fibRatioSeq_def (u0 u1 : ℝ) (n : ℕ) :
    fibRatioSeq u0 u1 n =
      if n = 0 ∧ u0 = 0 then 0 else fibSeq u0 u1 (n + 1) / fibSeq u0 u1 n :=
  rfl

/-- Value of `fibRatioSeq` at `n = 0` when `u0 = 0`. -/
@[simp, grind =]
theorem fibRatioSeq_zero_of_zero (u1 : ℝ) : fibRatioSeq 0 u1 0 = 0 := by
  simp [fibRatioSeq_def]

/-- Value of `fibRatioSeq` at `n = 0` when `u0 ≠ 0`. -/
theorem fibRatioSeq_zero_of_ne {u0 : ℝ} (hu0 : u0 ≠ 0) (u1 : ℝ) :
    fibRatioSeq u0 u1 0 = u1 / u0 := by
  simp [fibRatioSeq_def, hu0]

/-- Evaluation of `fibRatioSeq` at positive indices. -/
@[simp, grind =]
theorem fibRatioSeq_succ (u0 u1 : ℝ) (n : ℕ) :
    fibRatioSeq u0 u1 (n + 1) = fibSeq u0 u1 (n + 2) / fibSeq u0 u1 (n + 1) := by
  simp [fibRatioSeq_def]

/-- Evaluation of `fibRatioSeq` for `0 < n`. -/
theorem fibRatioSeq_of_pos (u0 u1 : ℝ) {n : ℕ} (hn : 0 < n) :
    fibRatioSeq u0 u1 n = fibSeq u0 u1 (n + 1) / fibSeq u0 u1 n := by
  simp [fibRatioSeq_def, hn.ne']

/-- Binet's formula for general Fibonacci sequences `fibSeq u0 u1`. -/
theorem fibSeq_binet (u0 u1 : ℝ) (n : ℕ) :
    let φ : ℝ := Real.goldenRatio
    let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
    let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
    fibSeq u0 u1 n = A * φ ^ n + B * (-φ) ^ (-(n : ℤ)) := by
  intro φ A B
  have hφ_ne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hden_ne : 1 + φ ^ 2 ≠ 0 := by positivity
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [fibSeq_zero, pow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    dsimp [A, B]
    field_simp [hden_ne]
    ring
  | one =>
    rw [fibSeq_one, pow_one, Nat.cast_one, zpow_neg_one]
    dsimp [A, B]
    field_simp [hden_ne, hφ_ne]
    ring
  | more k ih0 ih1 =>
    rw [fibSeq_add_two, ih1, ih0]
    have hpow : φ ^ (k + 2) = φ ^ (k + 1) + φ ^ k := by
      calc φ ^ (k + 2) = φ ^ k * φ ^ 2 := by ring
        _ = φ ^ k * (φ + 1) := by rw [Real.goldenRatio_sq]
        _ = φ ^ (k + 1) + φ ^ k := by ring
    have hz1 : (-φ) ^ (-((k + 1 : ℕ) : ℤ)) = (-φ) ^ (-(k : ℤ)) * (-φ)⁻¹ := by
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ (neg_ne_zero.mpr hφ_ne), zpow_neg_one]
    have hz2 : (-φ) ^ (-((k + 2 : ℕ) : ℤ)) = (-φ) ^ (-(k : ℤ)) * (-φ) ^ (-2 : ℤ) := by
      rw [show -((k + 2 : ℕ) : ℤ) = -(k : ℤ) + (-2 : ℤ) by omega,
        zpow_add₀ (neg_ne_zero.mpr hφ_ne)]
    have hinv_rec : (-φ) ^ (-2 : ℤ) = (-φ)⁻¹ + 1 := by
      rw [zpow_neg, zpow_two, neg_mul_neg]
      field_simp [hφ_ne]
      linarith [Real.goldenRatio_sq]
    rw [hpow, hz1, hz2, hinv_rec]
    ring

/-- Positivity of the coefficient `A` when `0 ≤ u0` and `u0 * φ < u1`. -/
theorem fib_binet_A_pos {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1) :
    0 < (u0 + u1 * Real.goldenRatio) / (1 + Real.goldenRatio ^ 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hu1_pos : 0 < u1 := by nlinarith
  exact div_pos (by nlinarith) (by positivity)

/-- Negativity of the coefficient `B` when `u0 * φ < u1`. -/
theorem fib_binet_B_neg {u0 u1 : ℝ} (hlt : u0 * Real.goldenRatio < u1) :
    ((u0 * Real.goldenRatio - u1) * Real.goldenRatio) / (1 + Real.goldenRatio ^ 2) < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) Real.goldenRatio_pos)
    (by positivity)

private theorem fibSeq_nonneg_of {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1)
    (n : ℕ) : 0 ≤ fibSeq u0 u1 n := by
  have hu1_pos : 0 < u1 := by nlinarith [Real.goldenRatio_pos]
  induction n using Nat.twoStepInduction with
  | zero => simpa using hu0
  | one => simpa using hu1_pos.le
  | more k ih0 ih1 => rw [fibSeq_add_two]; linarith

/-- Strict positivity of `fibSeq u0 u1 n` for `n > 0` when `0 ≤ u0` and `u0 * φ < u1`. -/
theorem fibSeq_pos_of_pos {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1)
    {n : ℕ} (hn : 0 < n) : 0 < fibSeq u0 u1 n := by
  have hu1_pos : 0 < u1 := by nlinarith [Real.goldenRatio_pos]
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    clear hn
    induction k with
    | zero => simpa using hu1_pos
    | succ k ih =>
      rw [fibSeq_add_two]
      linarith [fibSeq_nonneg_of hu0 hlt k]

private theorem neg_goldenRatio_zpow_eq (n : ℕ) :
    (-Real.goldenRatio) ^ (-(n : ℤ)) = (-1 : ℝ) ^ n / Real.goldenRatio ^ n := by
  rw [zpow_neg, zpow_natCast, neg_eq_neg_one_mul, mul_pow, mul_inv, ← div_eq_mul_inv]
  congr 1
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, neg_one_pow_two_mul]
  exact inv_eq_of_mul_eq_one_left hsq

private theorem golden_den_mul_helper {φ A B s pn : ℝ} (hpn : pn ≠ 0) :
    φ ^ 2 = φ ^ 2 → A * (pn * pn) + B * s = pn * (A * pn + B * (s / pn)) := by
  intro _
  field_simp [hpn]

private theorem golden_ratio_step_helper {φ A B s1 s2 pn : ℝ} (hφ : φ ≠ 0) (hpn : pn ≠ 0)
    (hd : A * (pn * pn) + B * s1 ≠ 0) :
    (A * (pn * φ) + B * (s2 / (pn * φ))) / (A * pn + B * (s1 / pn)) =
      φ * (1 + (B * (φ ^ 2)⁻¹ * s2 - B * s1) / (A * (pn * pn) + B * s1)) := by
  have hd' : A * pn ^ 2 + B * s1 ≠ 0 := by simpa [sq] using hd
  field_simp [hφ, hpn, hd']
  ring

private theorem golden_at1_num_helper {φ u0 u1 : ℝ} (hsq : φ ^ 2 = φ + 1) :
    (u0 + u1 * φ) * φ ^ 2 + (u0 * φ - u1) * φ = (2 * u0 + u1) * φ ^ 2 := by
  linear_combination u1 * φ * hsq

private theorem golden_atOne_helper {φ u0 u1 : ℝ} (hφ : φ ≠ 0) (hden : 1 + φ ^ 2 ≠ 0)
    (hu0 : u0 ≠ 0) :
    let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
    let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
    φ * (1 - (B * (φ ^ 2)⁻¹ + B) * 1 / (A + B * 1)) = u1 / u0 := by
  intro A B
  have hAB : A + B * 1 = u0 := by dsimp [A, B]; field_simp [hden]; ring
  rw [hAB]; dsimp [B]; field_simp [hden, hφ, hu0]; ring

private theorem golden_even_eval_helper {φ A pn : ℝ} (hφ : φ ≠ 0) (hpn : pn ≠ 0)
    (hA : A ≠ 0) (hd2 : 1 - pn⁻¹ ≠ 0) :
    φ * (1 + (-A * (φ ^ 2)⁻¹ * -1 - -A * 1) / (A * pn + -A * 1)) =
      φ * (1 + ((φ ^ 2)⁻¹ + 1) * pn⁻¹ / (1 - pn⁻¹)) := by
  have hpn1 : pn - 1 ≠ 0 := fun h ↦ hd2 (by rw [sub_eq_zero.mp h, inv_one, sub_self])
  rw [show A * pn + -A * 1 = A * (pn - 1) by ring]
  field_simp [hφ, hpn, hA, hpn1]; ring

private theorem fib_binet_den_pos {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1)
    {n : ℕ} (hn : 0 < n) :
    let φ : ℝ := Real.goldenRatio
    let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
    let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
    0 < A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n := by
  intro φ A B
  have hbin := fibSeq_binet u0 u1 n; dsimp only at hbin
  rw [neg_goldenRatio_zpow_eq n] at hbin
  have hφn_pos : 0 < φ ^ n := pow_pos Real.goldenRatio_pos n
  rw [show φ ^ (2 * n) = φ ^ n * φ ^ n by rw [← pow_add, two_mul],
    golden_den_mul_helper hφn_pos.ne' (rfl : φ ^ 2 = φ ^ 2), ← hbin]
  exact mul_pos hφn_pos (fibSeq_pos_of_pos hu0 hlt hn)

/-- Closed-form Fibonacci ratio formula for `n ≥ 1` from Subsection 4.3. -/
theorem fibRatioSeq_formula {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1)
    {n : ℕ} (hn : 1 ≤ n) :
    let φ : ℝ := Real.goldenRatio
    let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
    let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
    fibRatioSeq u0 u1 n =
      φ * (1 + (-1 : ℝ) ^ (n + 1) * ((B * φ ^ (-2 : ℤ) + B) /
        (A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n))) := by
  intro φ A B
  rw [fibRatioSeq_of_pos u0 u1 hn]
  have hbin_n := fibSeq_binet u0 u1 n; have hbin_s := fibSeq_binet u0 u1 (n + 1)
  dsimp only at hbin_n hbin_s
  rw [neg_goldenRatio_zpow_eq n] at hbin_n
  rw [neg_goldenRatio_zpow_eq (n + 1), pow_succ, pow_succ] at hbin_s
  have hden_pos : 0 < A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n := fib_binet_den_pos hu0 hlt hn
  have h2n : φ ^ (2 * n) = φ ^ n * φ ^ n := by rw [← pow_add, two_mul]
  rw [h2n] at hden_pos ⊢
  rw [hbin_s, hbin_n, show φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ from zpow_neg _ 2]
  refine (golden_ratio_step_helper Real.goldenRatio_ne_zero
    (pow_ne_zero n Real.goldenRatio_ne_zero) hden_pos.ne').trans ?_
  congr 2; dsimp only [φ]; rw [← mul_div_assoc, pow_succ]; ring

/-- Limit `fibRatioSeq u0 u1 n → φ` as `n → ∞`. -/
theorem tendsto_fibRatioSeq_goldenRatio {u0 u1 : ℝ} (hu0 : 0 ≤ u0)
    (hlt : u0 * Real.goldenRatio < u1) :
    Tendsto (fibRatioSeq u0 u1) atTop (𝓝 Real.goldenRatio) := by
  set φ : ℝ := Real.goldenRatio
  set A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
  set B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
  have hφ2_gt : 1 < φ ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
  have hden_tend : Tendsto (fun n : ℕ ↦ A * (φ ^ 2) ^ n + B) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hφ2_gt).const_mul_atTop
      (fib_binet_A_pos hu0 hlt)).atTop_add tendsto_const_nhds
  have hC_pos : 0 < (-B) * (φ ^ (-2 : ℤ) + 1) :=
    mul_pos (neg_pos.mpr (fib_binet_B_neg hlt)) (by positivity [zpow_pos Real.goldenRatio_pos (-2)])
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((-B) * (φ ^ (-2 : ℤ) + 1)) / (A * (φ ^ 2) ^ n + B))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_tend
  have h_at1 : 0 < A * φ ^ 2 + B := by
    have hu1_pos : 0 < u1 := by nlinarith [Real.goldenRatio_pos]
    have hnum_pos : 0 < (u0 + u1 * φ) * φ ^ 2 + (u0 * φ - u1) * φ := by
      rw [golden_at1_num_helper Real.goldenRatio_sq]
      exact mul_pos (by linarith) (sq_pos_of_pos Real.goldenRatio_pos)
    have heq : A * φ ^ 2 + B = ((u0 + u1 * φ) * φ ^ 2 + (u0 * φ - u1) * φ) / (1 + φ ^ 2) := by
      dsimp [A, B]; ring
    exact heq ▸ div_pos hnum_pos (by positivity)
  have hfrac_tend :
      Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ((B * φ ^ (-2 : ℤ) + B) / (A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hinv_tend
    have hden_pos : 0 < A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n := fib_binet_den_pos hu0 hlt hn
    have h1 : (-1 : ℝ) ^ n ≤ 1 := (abs_le.mp (abs_neg_one_pow n).le).2
    have hden_ge : A * (φ ^ 2) ^ n + B ≤ A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n := by
      rw [show φ ^ (2 * n) = (φ ^ 2) ^ n by rw [pow_mul]]; have := fib_binet_B_neg hlt; nlinarith
    have hpow_ge : φ ^ 2 ≤ (φ ^ 2) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ hφ2_gt.le hn
    have hpow_ev : 0 < A * (φ ^ 2) ^ n + B := by have := fib_binet_A_pos hu0 hlt; nlinarith
    have hnum_norm : ‖B * φ ^ (-2 : ℤ) + B‖ = (-B) * (φ ^ (-2 : ℤ) + 1) := by
      rw [show B * φ ^ (-2 : ℤ) + B = -((-B) * (φ ^ (-2 : ℤ) + 1)) by ring,
        norm_neg, Real.norm_of_nonneg hC_pos.le]
    have hneg_norm : ‖(-1 : ℝ) ^ (n + 1)‖ = 1 := by
      rw [Real.norm_eq_abs, abs_neg_one_pow]
    rw [norm_mul, hneg_norm, one_mul, norm_div, hnum_norm, Real.norm_of_nonneg hden_pos.le]
    exact div_le_div_of_nonneg_left hC_pos.le hpow_ev hden_ge
  have hseq_tend : Tendsto
      (fun n : ℕ ↦ φ * (1 + (-1 : ℝ) ^ (n + 1) *
        ((B * φ ^ (-2 : ℤ) + B) / (A * φ ^ (2 * n) + B * (-1 : ℝ) ^ n)))) atTop (𝓝 φ) := by
    simpa using (tendsto_const_nhds (x := φ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hfrac_tend)
  exact hseq_tend.congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (fibRatioSeq_formula hu0 hlt hn).symm⟩)

/-- Exact limit superior `seqLimsup (fibRatioSeq u0 u1) = φ`. -/
theorem seqLimsup_fibRatioSeq {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1) :
    seqLimsup (fibRatioSeq u0 u1) = (Real.goldenRatio : EReal) :=
  seqLimsup_eq_of_tendsto (tendsto_fibRatioSeq_goldenRatio hu0 hlt)

/-- At odd indices `2 * k + 1`, `fibRatioSeq u0 u1 (2 * k + 1) < φ`. -/
theorem fibRatioSeq_odd_lt {u0 u1 : ℝ} (hu0 : 0 ≤ u0) (hlt : u0 * Real.goldenRatio < u1)
    (k : ℕ) : fibRatioSeq u0 u1 (2 * k + 1) < Real.goldenRatio := by
  rw [fibRatioSeq_formula hu0 hlt (by omega)]
  set φ : ℝ := Real.goldenRatio
  set A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
  set B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
  have hB_neg : B < 0 := fib_binet_B_neg hlt
  have hden_pos : 0 < A * φ ^ (2 * (2 * k + 1)) + B * (-1 : ℝ) ^ (2 * k + 1) :=
    fib_binet_den_pos hu0 hlt (by omega)
  have hpe : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, neg_one_pow_two_mul]
  rw [neg_one_pow_two_mul_add_one] at hden_pos
  rw [hpe, neg_one_pow_two_mul_add_one, one_mul]
  have h1 : 0 < φ ^ (-2 : ℤ) + 1 := by positivity [zpow_pos Real.goldenRatio_pos (-2)]
  have hfrac : (B * φ ^ (-2 : ℤ) + B) / (A * φ ^ (2 * (2 * k + 1)) + B * -1) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hden_pos
  nlinarith [Real.goldenRatio_pos]

/-- At positive even indices `2 * k + 2`, `φ < fibRatioSeq u0 u1 (2 * k + 2)`. -/
theorem goldenRatio_lt_fibRatioSeq_even {u0 u1 : ℝ} (hu0 : 0 ≤ u0)
    (hlt : u0 * Real.goldenRatio < u1) (k : ℕ) :
    Real.goldenRatio < fibRatioSeq u0 u1 (2 * k + 2) := by
  rw [fibRatioSeq_formula hu0 hlt (by omega)]
  set φ : ℝ := Real.goldenRatio
  set A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
  set B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
  have hB_neg : B < 0 := fib_binet_B_neg hlt
  have hden_pos : 0 < A * φ ^ (2 * (2 * k + 2)) + B * (-1 : ℝ) ^ (2 * k + 2) :=
    fib_binet_den_pos hu0 hlt (by omega)
  have hpo : (-1 : ℝ) ^ (2 * k + 2 + 1) = -1 := by
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, neg_one_pow_two_mul_add_one]
  have hpe : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, neg_one_pow_two_mul]
  rw [hpe] at hden_pos
  rw [hpo, hpe]
  have h1 : 0 < φ ^ (-2 : ℤ) + 1 := by positivity [zpow_pos Real.goldenRatio_pos (-2)]
  have hfrac : 0 < (-1 : ℝ) * ((B * φ ^ (-2 : ℤ) + B) / (A * φ ^ (2 * (2 * k + 2)) + B * 1)) :=
    mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_neg_of_pos (by nlinarith) hden_pos)
  nlinarith [Real.goldenRatio_pos]

/-- Constant upper-bound function in `Ω([0, 1])` for `fibRatioSeq u0 u1` when `0 < u0` and
`u0 * φ < u1`. -/
def fibRatioUpperH (u0 u1 : ℝ) (hu0 : 0 < u0) (hlt : u0 * Real.goldenRatio < u1) : OmegaUnit :=
  let φ : ℝ := Real.goldenRatio
  let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
  let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
  have hAB : A + B = u0 := by
    dsimp [A, B]; field_simp [show 1 + φ ^ 2 ≠ 0 by positivity]; ring
  have hB_neg : B < 0 := fib_binet_B_neg hlt
  have hden_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < A + B * x := fun x hx ↦ by nlinarith [hx.2]
  OmegaUnit.ofRealFun (fun x ↦ φ * (1 - (B * φ ^ (-2 : ℤ) + B) * x / (A + B * x)))
    (fun x hx y hy hxy ↦ by
      have hA_pos : 0 < A := fib_binet_A_pos hu0.le hlt
      have hC_pos : 0 < -(B * φ ^ (-2 : ℤ) + B) := by
        have : 0 < φ ^ (-2 : ℤ) + 1 := by positivity [zpow_pos Real.goldenRatio_pos (-2)]
        nlinarith
      have hfrac : x / (A + B * x) < y / (A + B * y) := by
        rw [div_lt_div_iff₀ (hden_pos x hx) (hden_pos y hy)]; nlinarith [sub_pos.mpr hxy]
      have hmul : -(B * φ ^ (-2 : ℤ) + B) * (x / (A + B * x)) <
          -(B * φ ^ (-2 : ℤ) + B) * (y / (A + B * y)) := mul_lt_mul_of_pos_left hfrac hC_pos
      have hsub : 1 - (B * φ ^ (-2 : ℤ) + B) * x / (A + B * x) <
          1 - (B * φ ^ (-2 : ℤ) + B) * y / (A + B * y) := by
        rw [show 1 - (B * φ ^ (-2 : ℤ) + B) * x / (A + B * x) =
          1 + -(B * φ ^ (-2 : ℤ) + B) * (x / (A + B * x)) by ring,
          show 1 - (B * φ ^ (-2 : ℤ) + B) * y / (A + B * y) =
          1 + -(B * φ ^ (-2 : ℤ) + B) * (y / (A + B * y)) by ring]
        linarith
      exact mul_lt_mul_of_pos_left hsub Real.goldenRatio_pos)
    (continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx ↦ (hden_pos x hx).ne')))

/-- Evaluation lemma for `fibRatioUpperH`. -/
theorem fibRatioUpperH_apply (u0 u1 : ℝ) (hu0 : 0 < u0) (hlt : u0 * Real.goldenRatio < u1)
    (x : Set.Icc (0 : ℝ) 1) :
    let φ : ℝ := Real.goldenRatio
    let A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
    let B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
    fibRatioUpperH u0 u1 hu0 hlt x = φ * (1 - (B * φ ^ (-2 : ℤ) + B) * x.1 / (A + B * x.1)) :=
  rfl

/-- Endpoint at `0` for `fibRatioUpperH`. -/
@[simp]
theorem fibRatioUpperH_atZero (u0 u1 : ℝ) (hu0 : 0 < u0) (hlt : u0 * Real.goldenRatio < u1) :
    (fibRatioUpperH u0 u1 hu0 hlt).atZero = Real.goldenRatio := by
  simp [OmegaUnit.atZero_def, fibRatioUpperH_apply]

/-- Endpoint at `1` for `fibRatioUpperH`. -/
@[simp]
theorem fibRatioUpperH_atOne (u0 u1 : ℝ) (hu0 : 0 < u0) (hlt : u0 * Real.goldenRatio < u1) :
    (fibRatioUpperH u0 u1 hu0 hlt).atOne = u1 / u0 := by
  rw [OmegaUnit.atOne_def, fibRatioUpperH_apply]; dsimp only
  rw [show Real.goldenRatio ^ (-2 : ℤ) = (Real.goldenRatio ^ 2)⁻¹ from zpow_neg _ 2]
  exact golden_atOne_helper Real.goldenRatio_ne_zero (by positivity) hu0.ne'

/-- Membership `Real.goldenRatio ^ (-2 : ℤ) ∈ (0, 1)`. -/
theorem goldenInvSq_mem_Ioo : Real.goldenRatio ^ (-2 : ℤ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hφ2 : 1 < Real.goldenRatio ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
  refine ⟨zpow_pos Real.goldenRatio_pos (-2), ?_⟩
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, inv_lt_one_iff₀]
  exact Or.inr hφ2

/-- For `0 < u0` and `u0 * φ < u1`, `fibRatioUpperH` with `β = φ^(-2)` lies in
`gammaZeroCst (fibRatioSeq u0 u1)` and satisfies `fibRatioSeq u0 u1 0 = h.atOne`. -/
theorem fibRatioUpperH_mem_gammaZeroCst {u0 u1 : ℝ} (hu0 : 0 < u0)
    (hlt : u0 * Real.goldenRatio < u1) :
    let h := fibRatioUpperH u0 u1 hu0 hlt
    let β : ℕ → UnitOpen := fun _ ↦ ⟨Real.goldenRatio ^ (-2 : ℤ), goldenInvSq_mem_Ioo⟩
    (fun _ ↦ h, β) ∈ gammaZeroCst (fibRatioSeq u0 u1) ∧
      fibRatioSeq u0 u1 0 = h.atOne := by
  intro h β
  have h0_eq : fibRatioSeq u0 u1 0 = h.atOne := by
    rw [fibRatioSeq_zero_of_ne hu0.ne', fibRatioUpperH_atOne]
  refine ⟨⟨fun n ↦ ?_, h, β 0, fun _ ↦ ⟨rfl, rfl⟩⟩, h0_eq⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [h0_eq, OmegaUnit.atOne_def]
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hn_pos ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]
      have hform := fibRatioSeq_formula hu0.le hlt (n := 2 * m + 2) (by omega)
      dsimp only at hform; rw [hform, fibRatioUpperH_apply]; dsimp only
      set φ : ℝ := Real.goldenRatio
      set A : ℝ := (u0 + u1 * φ) / (1 + φ ^ 2)
      set B : ℝ := ((u0 * φ - u1) * φ) / (1 + φ ^ 2)
      have hpo : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
        rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, neg_one_pow_two_mul_add_one]
      have hpe : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, neg_one_pow_two_mul]
      have hβ_pow : (β (2 * m + 2)).1 ^ (2 * m + 2) = (φ ^ (2 * (2 * m + 2)))⁻¹ := by
        simp only [β]
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, inv_pow, ← pow_mul]
      rw [hpo, hpe, hβ_pow]
      have hpow_ne : φ ^ (2 * (2 * m + 2)) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
      have hden_pos : 0 < A * φ ^ (2 * (2 * m + 2)) + B * (-1 : ℝ) ^ (2 * m + 2) :=
        fib_binet_den_pos hu0.le hlt (by omega)
      rw [hpe] at hden_pos
      have hden2_pos : 0 < A + B * (φ ^ (2 * (2 * m + 2)))⁻¹ := by
        have : A * φ ^ (2 * (2 * m + 2)) + B =
            φ ^ (2 * (2 * m + 2)) * (A + B * (φ ^ (2 * (2 * m + 2)))⁻¹) := by
          field_simp [hpow_ne]
        nlinarith [pow_pos Real.goldenRatio_pos (2 * (2 * m + 2))]
      apply le_of_eq; field_simp [hpow_ne, hden_pos.ne', hden2_pos.ne']; ring
    · have hodd : fibRatioSeq u0 u1 (2 * k + 1) < h.atZero :=
        (fibRatioUpperH_atZero u0 u1 hu0 hlt).symm ▸ fibRatioSeq_odd_lt hu0.le hlt k
      exact hodd.le.trans (h.apply_mem_Icc _).1

/-- Maximization of `fibRatioSeq u0 u1` when `0 < u0` and `u0 * φ < u1`:
`seqSupReal = u1 / u0` and `argmaxSet = {0}`. -/
theorem fibRatioSeq_max_of_pos {u0 u1 : ℝ} (hu0 : 0 < u0) (hlt : u0 * Real.goldenRatio < u1) :
    fibRatioSeq u0 u1 ∈ LambdaSet ∧
      seqSupReal (fibRatioSeq u0 u1) = u1 / u0 ∧
      argmaxSet (fibRatioSeq u0 u1) = {0} := by
  obtain ⟨hcst, h0_eq⟩ := fibRatioUpperH_mem_gammaZeroCst hu0 hlt
  have hF : (fun _ ↦ fibRatioUpperH u0 u1 hu0 hlt) ∈ gammaFZeroDec (fibRatioSeq u0 u1) :=
    ⟨⟨_, hcst.1⟩, fun _ ↦ le_rfl⟩
  obtain ⟨hmem, hsup, harg, _⟩ := seqSup_eq_zero_of_zeroDec_atOne ⟨_, hF, h0_eq⟩
  rw [fibRatioSeq_zero_of_ne hu0.ne'] at hsup
  exact ⟨hmem, hsup, harg⟩

/-- Membership `Real.goldenRatio ^ (-4 : ℤ) ∈ (0, 1)`. -/
theorem goldenInvFour_mem_Ioo : Real.goldenRatio ^ (-4 : ℤ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hφ4 : 1 < Real.goldenRatio ^ 4 := by
    have : 1 < Real.goldenRatio ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
    nlinarith
  refine ⟨zpow_pos Real.goldenRatio_pos (-4), ?_⟩
  rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, inv_lt_one_iff₀]
  exact Or.inr hφ4

private theorem golden_glue_helper {φ : ℝ} (hφ : φ ≠ 0) (h4 : 1 < φ ^ 4) (hsq : φ ^ 2 = φ + 1) :
    φ * (1 + ((φ ^ 2)⁻¹ + 1) * (φ ^ 4)⁻¹ / (1 - (φ ^ 4)⁻¹)) = 2 := by
  have h4ne : φ ^ 4 - 1 ≠ 0 := (sub_pos.mpr h4).ne'
  have h1 : φ * (1 + ((φ ^ 2)⁻¹ + 1) * (φ ^ 4)⁻¹ / (1 - (φ ^ 4)⁻¹)) =
      (φ ^ 6 + 1) / (φ * (φ ^ 4 - 1)) := by field_simp [hφ, h4ne]; ring
  have h2 : φ ^ 6 + 1 = 2 * φ * (φ ^ 4 - 1) := by
    linear_combination (φ ^ 4 - φ ^ 3 - φ - 1) * hsq
  rw [h1, h2]; field_simp [hφ, h4ne]

/-- Gluing value `f_L(φ^(-4)) = 2` for `fibRatioRepairedH`. -/
theorem fibRatioRepairedH_glue_eq :
    Real.goldenRatio *
      (1 + (Real.goldenRatio ^ (-2 : ℤ) + 1) * Real.goldenRatio ^ (-4 : ℤ) /
        (1 - Real.goldenRatio ^ (-4 : ℤ))) = 2 := by
  have hφ4 : 1 < Real.goldenRatio ^ 4 := by
    have : 1 < Real.goldenRatio ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
    nlinarith
  rw [show Real.goldenRatio ^ (-4 : ℤ) = (Real.goldenRatio ^ 4)⁻¹ by
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast],
    show Real.goldenRatio ^ (-2 : ℤ) = (Real.goldenRatio ^ 2)⁻¹ by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]]
  exact golden_glue_helper Real.goldenRatio_ne_zero hφ4 Real.goldenRatio_sq

/-- Repaired constant upper-bound function in `Ω([0, 1])` for `fibRatioSeq 0 u1`: agrees with
`φ * (1 + (φ^(-2) + 1) * x / (1 - x))` on `[0, φ^(-4)]` and extends linearly by
`2 + (x - φ^(-4))` on `[φ^(-4), 1]`. -/
def fibRatioRepairedH : OmegaUnit :=
  let c : ℝ := Real.goldenRatio ^ (-4 : ℤ)
  let fL : ℝ → ℝ := fun x ↦ Real.goldenRatio * (1 + (Real.goldenRatio ^ (-2 : ℤ) + 1) * x / (1 - x))
  let fR : ℝ → ℝ := fun x ↦ 2 + (x - c)
  let f : ℝ → ℝ := fun x ↦ if x ≤ c then fL x else fR x
  have hglue : fL c = 2 := fibRatioRepairedH_glue_eq
  have hfL_mono : StrictMonoOn fL (Set.Icc 0 c) := by
    intro x hx y hy hxy
    have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt goldenInvFour_mem_Ioo.2)
    have h1y : 0 < 1 - y := sub_pos.mpr (hy.2.trans_lt goldenInvFour_mem_Ioo.2)
    have hpos : 0 < Real.goldenRatio ^ (-2 : ℤ) + 1 :=
      by positivity [zpow_pos Real.goldenRatio_pos (-2)]
    have hfrac : x / (1 - x) < y / (1 - y) := by
      rw [div_lt_div_iff₀ h1x h1y]; nlinarith [sub_pos.mpr hxy]
    have hmul : (Real.goldenRatio ^ (-2 : ℤ) + 1) * x / (1 - x) <
        (Real.goldenRatio ^ (-2 : ℤ) + 1) * y / (1 - y) := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_left hfrac hpos
    exact mul_lt_mul_of_pos_left (add_lt_add_right hmul 1) Real.goldenRatio_pos
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro x hx y hy hxy
    rcases le_or_gt x c with hxc | hcx
    · rcases le_or_gt y c with hyc | hcy
      · simp only [f, ite_eq_left_of_eq_true _ _ (eq_true hxc),
          ite_eq_left_of_eq_true _ _ (eq_true hyc)]
        exact hfL_mono ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy
      · simp only [f, ite_eq_left_of_eq_true _ _ (eq_true hxc),
          ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hcy))]
        have hle_c := hfL_mono.monotoneOn ⟨hx.1, hxc⟩ ⟨goldenInvFour_mem_Ioo.1.le, le_rfl⟩ hxc
        exact hle_c.trans_lt (hglue ▸ by dsimp [fR]; linarith)
    · have hcy : ¬ y ≤ c := not_le_of_gt (hcx.trans hxy)
      simp only [f, ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hcx)),
        ite_eq_right_of_eq_false _ _ (eq_false hcy)]
      dsimp [fR]; linarith
  have hcontL : ContinuousOn f (Set.Icc 0 c) := by
    refine ContinuousOn.congr ?_ (fun x hx ↦ ite_eq_left_of_eq_true _ _ (eq_true hx.2))
    refine continuousOn_const.mul (continuousOn_const.add ?_)
    exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ (sub_pos.mpr (hx.2.trans_lt goldenInvFour_mem_Ioo.2)).ne'
  have hcontR : ContinuousOn f (Set.Icc c 1) := by
    have hg : ContinuousOn (fun x : ℝ ↦ 2 + (x - c)) (Set.Icc c 1) :=
      continuousOn_const.add (continuousOn_id.sub continuousOn_const)
    refine hg.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp only [f, le_rfl, ↓reduceIte, sub_self, add_zero]; exact hglue
    · exact ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hlt))
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc goldenInvFour_mem_Ioo.1.le goldenInvFour_mem_Ioo.2.le]
    exact hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  OmegaUnit.ofRealFun f hmono hcont

/-- Evaluation of `fibRatioRepairedH` on `[0, φ^(-4)]`. -/
theorem fibRatioRepairedH_apply_le {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ Real.goldenRatio ^ (-4 : ℤ)) :
    fibRatioRepairedH x =
      Real.goldenRatio * (1 + (Real.goldenRatio ^ (-2 : ℤ) + 1) * x.1 / (1 - x.1)) := by
  dsimp only [fibRatioRepairedH, OmegaUnit.ofRealFun_apply]
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- Evaluation of `fibRatioRepairedH` at `φ^(-4)`. -/
theorem fibRatioRepairedH_at_invFour :
    fibRatioRepairedH ⟨Real.goldenRatio ^ (-4 : ℤ),
      ⟨goldenInvFour_mem_Ioo.1.le, goldenInvFour_mem_Ioo.2.le⟩⟩ = 2 := by
  rw [fibRatioRepairedH_apply_le le_rfl]
  exact fibRatioRepairedH_glue_eq

/-- Endpoint at `0` for `fibRatioRepairedH`. -/
@[simp]
theorem fibRatioRepairedH_atZero : fibRatioRepairedH.atZero = Real.goldenRatio := by
  rw [OmegaUnit.atZero_def, fibRatioRepairedH_apply_le goldenInvFour_mem_Ioo.1.le]; simp

private theorem fibRatioSeq_zero_even_formula {u1 : ℝ} (hu1 : 0 < u1) {k : ℕ} (hk : 0 < k) :
    fibRatioSeq 0 u1 (2 * k) =
      fibRatioRepairedH ⟨(Real.goldenRatio ^ (-2 : ℤ)) ^ (2 * k),
        unitOpen_pow_mem_Icc ⟨Real.goldenRatio ^ (-2 : ℤ), goldenInvSq_mem_Ioo⟩ (2 * k)⟩ := by
  have hle4 : (Real.goldenRatio ^ (-2 : ℤ)) ^ (2 * k) ≤ Real.goldenRatio ^ (-4 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
  rw [fibRatioRepairedH_apply_le hle4]
  have hlt : (0 : ℝ) * Real.goldenRatio < u1 := by simpa using hu1
  have hform := fibRatioSeq_formula (u0 := 0) le_rfl hlt (n := 2 * k) (by omega)
  dsimp only at hform; rw [hform]
  set φ : ℝ := Real.goldenRatio
  set A : ℝ := (0 + u1 * φ) / (1 + φ ^ 2)
  set B : ℝ := ((0 * φ - u1) * φ) / (1 + φ ^ 2)
  have hBA : B = -A := by dsimp [A, B]; ring
  rw [neg_one_pow_two_mul_add_one, neg_one_pow_two_mul, hBA]
  have hpow_eq : (φ ^ (-2 : ℤ)) ^ (2 * k) = (φ ^ (2 * (2 * k)))⁻¹ := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, inv_pow, ← pow_mul]
  change φ * (1 + (-1 : ℝ) * ((-A * φ ^ (-2 : ℤ) + -A) / (A * φ ^ (2 * (2 * k)) + -A * 1))) =
      φ * (1 + (φ ^ (-2 : ℤ) + 1) * ((φ ^ (-2 : ℤ)) ^ (2 * k)) /
        (1 - (φ ^ (-2 : ℤ)) ^ (2 * k)))
  rw [show (-1 : ℝ) * ((-A * φ ^ (-2 : ℤ) + -A) / (A * φ ^ (2 * (2 * k)) + -A * 1)) =
      (-A * φ ^ (-2 : ℤ) * -1 - -A * 1) / (A * φ ^ (2 * (2 * k)) + -A * 1) by ring]
  rw [hpow_eq, show φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ from zpow_neg _ 2]
  have hden2 : 1 - (φ ^ (2 * (2 * k)))⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr
      (one_lt_pow₀ Real.one_lt_goldenRatio (by omega))))).ne'
  exact golden_even_eval_helper Real.goldenRatio_ne_zero
    (pow_ne_zero _ Real.goldenRatio_ne_zero) (fib_binet_A_pos le_rfl hlt).ne' hden2

/-- Membership of `(fun _ ↦ fibRatioRepairedH, β)` in `gammaZeroCst (fibRatioSeq 0 u1)` for
`0 < u1`. -/
theorem fibRatioRepairedH_mem_gammaZeroCst {u1 : ℝ} (hu1 : 0 < u1) :
    let β : ℕ → UnitOpen := fun _ ↦ ⟨Real.goldenRatio ^ (-2 : ℤ), goldenInvSq_mem_Ioo⟩
    (fun _ ↦ fibRatioRepairedH, β) ∈ gammaZeroCst (fibRatioSeq 0 u1) := by
  intro β
  have hlt : (0 : ℝ) * Real.goldenRatio < u1 := by simpa using hu1
  refine ⟨fun n ↦ ?_, fibRatioRepairedH, β 0, fun _ ↦ ⟨rfl, rfl⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [fibRatioSeq_zero_of_zero]
    have h2 : (2 : ℝ) ≤ fibRatioRepairedH ⟨(β 0).1 ^ 0, unitOpen_pow_mem_Icc _ 0⟩ := by
      rw [← fibRatioRepairedH_at_invFour]
      exact fibRatioRepairedH.strictMono.monotone
        (Subtype.mk_le_mk.mpr (by simpa using goldenInvFour_mem_Ioo.2.le))
    linarith
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hn_pos ⊢
      exact (fibRatioSeq_zero_even_formula hu1 (by omega : 0 < k)).le
    · have hodd := fibRatioSeq_odd_lt le_rfl hlt k
      rw [← fibRatioRepairedH_atZero] at hodd
      exact hodd.le.trans (fibRatioRepairedH.apply_mem_Icc _).1

/-- Residual set of `fibRatioSeq 0 u1` relative to `fibRatioRepairedH` is the set of positive even
integers `{2 * k | 0 < k}`. -/
theorem fibRatioRepairedH_resSet {u1 : ℝ} (hu1 : 0 < u1) :
    resSet (fibRatioSeq 0 u1) (fun _ ↦ fibRatioRepairedH) =
      {n : ℕ | ∃ k : ℕ, 0 < k ∧ n = 2 * k} := by
  have hlt : (0 : ℝ) * Real.goldenRatio < u1 := by simpa using hu1
  ext n; simp only [mem_resSet_iff, fibRatioRepairedH_atZero, Set.mem_ofPred_eq]
  constructor
  · intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [fibRatioSeq_zero_of_zero] at hn; exact absurd hn (not_lt_of_ge Real.goldenRatio_pos.le)
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, by omega, by omega⟩
      · exact absurd hn (not_lt_of_gt (fibRatioSeq_odd_lt le_rfl hlt k))
  · rintro ⟨k, hk_pos, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]; exact goldenRatio_lt_fibRatioSeq_even le_rfl hlt m

/-- Exact evaluation `fuFunReal (fibRatioSeq 0 u1) (2 * k) ... = (2 * k : ℝ)` for `0 < k`. -/
theorem fibRatioRepairedH_fuFunReal_even {u1 : ℝ} (hu1 : 0 < u1) {k : ℕ} (hk : 0 < k) :
    let β : ℕ → UnitOpen := fun _ ↦ ⟨Real.goldenRatio ^ (-2 : ℤ), goldenInvSq_mem_Ioo⟩
    fuFunReal (fibRatioSeq 0 u1) (2 * k) (fun _ ↦ fibRatioRepairedH) β = (2 * k : ℝ) := by
  intro β
  have hcst := fibRatioRepairedH_mem_gammaZeroCst hu1
  have hres : 2 * k ∈ resSet (fibRatioSeq 0 u1) (fun _ ↦ fibRatioRepairedH) := by
    rw [fibRatioRepairedH_resSet hu1]; exact ⟨k, hk, rfl⟩
  rw [fuFunReal_of_mem hcst.1 hres, fibRatioSeq_zero_even_formula hu1 hk, OmegaUnit.invFun_apply,
    Real.log_pow]
  push_cast; exact mul_div_cancel_right₀ _ (Real.log_neg (β (2 * k)).2.1 (β (2 * k)).2.2).ne

/-- Exact maximization of `fibRatioSeq 0 u1` (`0 < u1`): `ksNat = 2`, `seqSupReal = 2`, and
`argmaxSet = {2}`. -/
theorem fibRatioSeq_max_and_ksNat_of_zero {u1 : ℝ} (hu1 : 0 < u1) :
    fibRatioSeq 0 u1 ∈ LambdaSet ∧
      (rStrictSet (fibRatioSeq 0 u1)).Nonempty ∧
      ksNat (fibRatioSeq 0 u1) = 2 ∧
      seqSupReal (fibRatioSeq 0 u1) = 2 ∧
      argmaxSet (fibRatioSeq 0 u1) = {2} := by
  let β : ℕ → UnitOpen := fun _ ↦ ⟨Real.goldenRatio ^ (-2 : ℤ), goldenInvSq_mem_Ioo⟩
  let h : ℕ → OmegaUnit := fun _ ↦ fibRatioRepairedH
  have hcst := fibRatioRepairedH_mem_gammaZeroCst hu1
  have h0 : (h, β) ∈ gammaZeroDec (fibRatioSeq 0 u1) := gammaZeroCst_subset_gammaZeroDec _ hcst
  have h2_res : 2 ∈ resSet (fibRatioSeq 0 u1) h := by
    rw [fibRatioRepairedH_resSet hu1]; exact ⟨1, zero_lt_one, by ring⟩
  have huse : IsUseful (fibRatioSeq 0 u1) h β := ⟨hcst.1, ⟨2, h2_res⟩⟩
  have hdec := isUsefullyDec_of_zeroDec h0 huse
  have hmem : fibRatioSeq 0 u1 ∈ LambdaSet :=
    (mem_lambdaSet_iff_gammaFEvDec_nonempty _).mpr ⟨h, gammaEvDec_fst_mem_gammaFEvDec hdec.1⟩
  have hr : (rStrictSet (fibRatioSeq 0 u1)).Nonempty :=
    (rStrictSet_nonempty_iff_exists_usefullyDec hmem).mpr ⟨h, β, hdec⟩
  have hfu2E : fuFun (fibRatioSeq 0 u1) 2 h β = (2 : EReal) := by
    have hfu2 := fibRatioRepairedH_fuFunReal_even hu1 zero_lt_one
    change fuFunReal (fibRatioSeq 0 u1) (2 * 1) h β = (2 * (1 : ℕ) : ℝ) at hfu2
    simp only [mul_one, Nat.cast_one] at hfu2
    rw [← coe_fuFunReal hcst.1 h2_res, hfu2]; rfl
  have hu0_val : fibRatioSeq 0 u1 0 = 0 := fibRatioSeq_zero_of_zero u1
  have hu1_val : fibRatioSeq 0 u1 1 = 1 := by
    rw [fibRatioSeq_of_pos 0 u1 zero_lt_one, show (1 + 1 : ℕ) = 0 + 2 by rfl, fibSeq_add_two,
      fibSeq_zero, fibSeq_one, add_zero, div_self hu1.ne']
  have hu2_val : fibRatioSeq 0 u1 2 = 2 := by
    rw [fibRatioSeq_of_pos 0 u1 (by omega), show (2 + 1 : ℕ) = 1 + 2 by rfl, fibSeq_add_two,
      show (2 : ℕ) = 0 + 2 by rfl, fibSeq_add_two, fibSeq_zero, fibSeq_one, add_zero]
    field_simp [hu1.ne']; ring
  have hlt_gt2 : ∀ n : ℕ, 2 < n → fibRatioSeq 0 u1 n < 2 := fun n hn ↦ by
    have hltE : fuFun (fibRatioSeq 0 u1) 2 h β < (n : EReal) := by
      rw [hfu2E]; exact_mod_cast hn
    have hlt := lt_of_fuFun_lt_zeroDec hmem hr h0 huse 2 n hltE
    rwa [hu2_val] at hlt
  have hle2 : ∀ n : ℕ, fibRatioSeq 0 u1 n ≤ 2 := fun n ↦ by
    rcases lt_trichotomy n 2 with hlt | rfl | hgt
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> linarith
    · exact hu2_val.le
    · exact (hlt_gt2 n hgt).le
  have harg : argmaxSet (fibRatioSeq 0 u1) = {2} := by
    ext n; rw [mem_argmaxSet_iff_forall_le, Set.mem_singleton_iff]
    constructor
    · intro hn
      have h2le : 2 ≤ fibRatioSeq 0 u1 n := hu2_val ▸ hn 2
      rcases lt_trichotomy n 2 with hlt | rfl | hgt
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> linarith
      · rfl
      · exact False.elim ((lt_of_lt_of_le (hlt_gt2 n hgt) h2le).false)
    · rintro rfl m; rw [hu2_val]; exact hle2 m
  have hks_mem : ksNat (fibRatioSeq 0 u1) ∈ argmaxSet (fibRatioSeq 0 u1) :=
    (ksInf_eq_greatest_argmaxSet hmem
      ((deltaStrictSet_nonempty_iff_rStrictSet_nonempty hmem).mpr hr)).1
  rw [harg, Set.mem_singleton_iff] at hks_mem
  have hsup : seqSupReal (fibRatioSeq 0 u1) = 2 := by
    have h2_arg : (2 : ℕ) ∈ argmaxSet (fibRatioSeq 0 u1) := by simp [harg]
    rw [mem_argmaxSet_iff, ← coe_seqSupReal hmem, EReal.coe_eq_coe_iff, hu2_val] at h2_arg
    exact h2_arg.symm
  exact ⟨hmem, hr, hks_mem, hsup, harg⟩

/-! ### Subsection 4.4: Syracuse / Collatz equivalence -/

open PaperLib

/-- For `N ∈ {1, 2}`, the accelerated Syracuse trajectory stays in `{1, 2}`, so both its
supremum and limit superior equal `2`. -/
theorem syracuse_sup_and_limsup_of_one_two {N : ℕ} (hN : N = 1 ∨ N = 2) :
    seqSup (fun k ↦ (Nat.collatzStep^[k] N : ℝ)) = 2 ∧
      seqLimsup (fun k ↦ (Nat.collatzStep^[k] N : ℝ)) = 2 := by
  have hle2 : ∀ k : ℕ, (Nat.collatzStep^[k] N : ℝ) ≤ 2 := fun k ↦ by
    have hk : Nat.collatzStep^[k] N = Nat.collatzStep^[if N = 1 then k else k + 1] 1 := by
      rcases hN with rfl | rfl <;> simp [Function.iterate_succ_apply]
    rw [hk, Nat.collatzStep_iterate_one]
    exact_mod_cast (by split_ifs <;> omega : (if Even _ then 1 else 2) ≤ 2)
  have hsup : seqSup (fun k ↦ (Nat.collatzStep^[k] N : ℝ)) = 2 := by
    refine le_antisymm (iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (hle2 k)) ?_
    rcases hN with rfl | rfl
    · have h := le_seqSup (fun k ↦ (Nat.collatzStep^[k] 1 : ℝ)) 1
      rw [Function.iterate_one, Nat.collatzStep_one] at h; exact_mod_cast h
    · have h := le_seqSup (fun k ↦ (Nat.collatzStep^[k] 2 : ℝ)) 0
      rw [Function.iterate_zero_apply] at h; exact_mod_cast h
  refine ⟨hsup, le_antisymm (hsup ▸ seqLimsup_le_seqSup _) ?_⟩
  rw [seqLimsup_def]
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun M ↦ ?_)
    (by isBoundedDefault)
  rcases hN with rfl | rfl
  · exact ⟨2 * M + 1, by omega, by rw [Nat.collatzStep_iterate_two_mul_add_one_one M]; norm_cast⟩
  · refine ⟨2 * M, by omega, ?_⟩
    change (2 : EReal) ≤ ((Nat.collatzStep^[2 * M] (Nat.collatzStep 1) : ℝ) : EReal)
    rw [← Function.iterate_succ_apply, Nat.collatzStep_iterate_two_mul_add_one_one M]
    norm_cast

/-- The Collatz conjecture holds if and only if every trajectory starting at `N ≥ 3` admits an
affine-exponential upper bound `a * b ^ n + c` with `0 < a`, `b ∈ (0, 1)`, and `c ∈ (2, 3]`. -/
theorem collatzConjecture_iff_exists_affine_bound :
    Nat.CollatzConjecture ↔
      ∀ N : ℕ, 3 ≤ N →
        ∃ a : ℝ, 0 < a ∧ ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ c ∈ Set.Ioc (2 : ℝ) 3,
          ∀ n : ℕ, (Nat.collatzStep^[n] N : ℝ) ≤ a * b ^ n + c := by
  constructor
  · intro hc N hN
    obtain ⟨k, _, hk⟩ := hc N (by omega)
    let M : ℝ := ∑ i ∈ Finset.range (k + 1), (Nat.collatzStep^[i] N : ℝ)
    have hM_pos : 0 < M := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < N))
      (Finset.single_le_sum (f := fun i ↦ (Nat.collatzStep^[i] N : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos k)))
    let a : ℝ := M * (2 : ℝ) ^ k
    have ha_pos : 0 < a := mul_pos hM_pos (by positivity)
    refine ⟨a, ha_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, 3, ⟨by norm_num, le_rfl⟩, fun n ↦ ?_⟩
    rcases le_or_gt n k with hnk | hkn
    · have hn_le_M : (Nat.collatzStep^[n] N : ℝ) ≤ M :=
        Finset.single_le_sum (f := fun i ↦ (Nat.collatzStep^[i] N : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))
      have h1 : M = a * (1 / 2 : ℝ) ^ k := by dsimp [a]; rw [mul_assoc, ← mul_pow]; norm_num
      have h2 : a * (1 / 2 : ℝ) ^ k ≤ a * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk) ha_pos.le
      linarith
    · have htail : Nat.collatzStep^[n] N = Nat.collatzStep^[n - k] 1 := by
        conv_lhs => rw [show n = (n - k) + k by omega]
        rw [Function.iterate_add_apply, hk]
      have hle2 : (Nat.collatzStep^[n] N : ℝ) ≤ 2 := by
        rw [htail]
        exact_mod_cast (by rw [Nat.collatzStep_iterate_one]; split_ifs <;> omega :
          Nat.collatzStep^[n - k] 1 ≤ 2)
      linarith [show (0 : ℝ) ≤ a * (1 / 2 : ℝ) ^ n by positivity]
  · intro hbd n₀ hn₀
    rcases le_or_gt n₀ 2 with hn2 | hn3
    · exact Nat.collatzStep_hits_one_of_le_nine hn₀ (by omega)
    · obtain ⟨a, ha_pos, b, hb, c, hc, hub⟩ := hbd n₀ hn3
      have htend : Tendsto (fun n : ℕ ↦ a * b ^ n + c) atTop (𝓝 (a * 0 + c)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2).const_mul a).add tendsto_const_nhds
      rw [mul_zero, zero_add] at htend
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (htend.eventually (gt_mem_nhds (show c < (4 : ℝ) by linarith [hc.2])))
      have hM0 : Nat.collatzStep^[M] n₀ < 4 := by exact_mod_cast (hub M).trans_lt (hM M le_rfl)
      have hM1 : Nat.collatzStep^[M + 1] n₀ < 4 := by
        exact_mod_cast (hub (M + 1)).trans_lt (hM (M + 1) (by omega))
      have hpos : 0 < Nat.collatzStep^[M] n₀ := Nat.collatzStep_iterate_pos hn₀ M
      have hne3 : Nat.collatzStep^[M] n₀ ≠ 3 := fun h3 ↦ by
        rw [Function.iterate_succ_apply', h3] at hM1; exact absurd hM1 (by decide)
      rcases (by omega : Nat.collatzStep^[M] n₀ = 1 ∨ Nat.collatzStep^[M] n₀ = 2) with h1 | h2
      · exact ⟨M + 2, by omega, by rw [Nat.add_comm M 2, Function.iterate_add_apply, h1]; decide⟩
      · exact ⟨M + 1, by omega, by rw [Nat.add_comm M 1, Function.iterate_add_apply, h2]; decide⟩

/-- Variant of `collatzConjecture_iff_exists_affine_bound` allowing `0 ≤ a`. -/
theorem collatzConjecture_iff_exists_affine_bound_nonneg :
    Nat.CollatzConjecture ↔
      ∀ N : ℕ, 3 ≤ N →
        ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ c ∈ Set.Ioc (2 : ℝ) 3,
          ∀ n : ℕ, (Nat.collatzStep^[n] N : ℝ) ≤ a * b ^ n + c := by
  constructor
  · intro hc N hN
    obtain ⟨a, ha_pos, b, hb, c, hc_mem, hub⟩ :=
      collatzConjecture_iff_exists_affine_bound.mp hc N hN
    exact ⟨a, ha_pos.le, b, hb, c, hc_mem, hub⟩
  · intro hbd; rw [collatzConjecture_iff_exists_affine_bound]; intro N hN
    obtain ⟨a, _, b, hb, c, hc_mem, hub⟩ := hbd N hN
    exact ⟨a + 1, by linarith, b, hb, c, hc_mem, fun n ↦ by nlinarith [hub n, pow_nonneg hb.1.le n]⟩

end

end Papers.arxiv_2506_18409
