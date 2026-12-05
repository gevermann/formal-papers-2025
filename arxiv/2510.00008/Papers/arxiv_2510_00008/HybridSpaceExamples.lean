module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "A Universal Space of
   Arithmetic Functions:The Banach--Hilbert Hybrid Space U", arXiv:2510.00008 (v1),
   https://arxiv.org/abs/2510.00008. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2510_00008.HybridSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Classical Elements and Hardy--Hilbert Embedding in `HybridSpaceU`

This module formalizes `Remark 2.2` and the continuous linear embedding of $\ell^2(\mathbb{N}_+)$
from the Abstract of Es-said En-naoui, *"A Universal Space of Arithmetic Functions: The
Banach--Hilbert Hybrid Space $\mathbf{U}$"*, `arXiv:2510.00008v1`.

## Main Results

* `Papers.«arxiv-2510.00008».mem_hybridSpaceU_of_bounded` and
  `Papers.«arxiv-2510.00008».vonMangoldtHybrid`: every bounded arithmetic function and the
  von Mangoldt function $\Lambda$ belong to $\mathbf{U}$, yielding explicit membership of the
  constant function $1$ (`zeta`), the Möbius function $\mu$, the Liouville function $\lambda$,
  the von Mangoldt function $\Lambda$, and every Dirichlet character $\chi$ modulo $N$.
* `Papers.«arxiv-2510.00008».hilbertENorm_lt_top_of_logWeighted`: the Hilbert component of
  $\|\cdot\|_{\mathbf{U}}$ is finite whenever $|f(n)| \le C \log(2+n)$.
* `Papers.«arxiv-2510.00008».hardyL2ToHybrid`,
  `Papers.«arxiv-2510.00008».norm_hardyL2ToHybrid_le`, and
  `Papers.«arxiv-2510.00008».hardyL2ToHybrid_injective`: the injective continuous linear embedding
  of $\ell^2(\mathbb{N}_+)$ into $\mathbf{U}$.
-/

public section

namespace Papers.arxiv_2510_00008

open Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Private Helpers -/

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt).le

private lemma log_two_add_nat_pos (n : ℕ) : 0 < Real.log (2 + (n : ℝ)) := by
  apply Real.log_pos
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma one_le_log_two_add_nat {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.log (2 + (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma one_le_log_two_add_real {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ Real.log (2 + x) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma log_two_add_real_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.log (2 + x) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_two_add_real hx)

private noncomputable def hilbertSummand (f : ArithmeticFunction ℂ) (s : ℝ) (n : ℕ) : ℝ :=
  ‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s) * (Real.log (2 + (n : ℝ))) ^ 2)

private lemma hilbertSummand_nonneg (f : ArithmeticFunction ℂ) (s : ℝ) (n : ℕ) :
    0 ≤ hilbertSummand f s n :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _))

private lemma hilbertENorm_eq_iSup_subtype (f : ArithmeticFunction ℂ) :
    hilbertENorm f =
      ⨆ s : {s : ℝ // 1 < s},
        (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ) := by
  rw [hilbertENorm_def, iSup_subtype']
  rfl

private lemma avgENorm_eq_iSup_subtype (f : ArithmeticFunction ℂ) :
    avgENorm f =
      ⨆ x : {x : ℝ // 1 ≤ x},
        ENNReal.ofReal (‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ)‖ / Real.log (2 + x.1)) := by
  rw [avgENorm_def, iSup_subtype']

/-! ### Membership of Classical Bounded Arithmetic Functions (`Remark 2.2`) -/

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have halg : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        push_cast
        field_simp
        ring
      linarith
    linarith

private lemma harmonic_sum_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log (2 + x) := by
  have hfloor_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ) ≤ x)
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hfloor_cast_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hfloor_pos)
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (⌊x⌋₊ : ℝ) :=
    harmonic_sum_le_one_add_log hfloor_pos
  have h2 : (1 : ℝ) ≤ Real.log (2 + x) := one_le_log_two_add_real hx
  have h3 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log (2 + x) :=
    Real.log_le_log hfloor_cast_pos (by linarith)
  linarith

/-- Any bounded arithmetic function ($|f(n)| \le B$ for all $n \ge 1$) has finite hybrid norm
`hybridENorm f < ⊤` (`Remark 2.2` of En-naoui). -/
theorem mem_hybridSpaceU_of_bounded {f : ArithmeticFunction ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ B) :
    hybridENorm f < ⊤ := by
  rw [hybridENorm_def]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hhilbert_le :
        hilbertENorm f ≤
          ENNReal.ofReal (B * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by
      rw [hilbertENorm_eq_iSup_subtype]
      refine iSup_le fun s ↦ ?_
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (hilbertSummand f s.1 n) ≤
            ENNReal.ofReal (B ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) := by
        intro n
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [hilbertSummand]
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
          have hlog_ge_one : (1 : ℝ) ≤ Real.log (2 + (n : ℝ)) := one_le_log_two_add_nat hn1
          have hpow_ge : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 * s.1) := by
            rw [← Real.rpow_natCast (n : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by push_cast; linarith [s.2])
          have hdenom :
              (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2 := by
            have hlog_sq : (1 : ℝ) ≤ (Real.log (2 + (n : ℝ))) ^ 2 := by nlinarith
            nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 2]
          have hnum : ‖f n‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hf n hn1) 2
          calc
            hilbertSummand f s.1 n
              = ‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2) := rfl
            _ ≤ B ^ 2 / (n : ℝ) ^ (2 : ℕ) :=
              div_le_div₀ (sq_nonneg B) hnum (by positivity) hdenom
            _ = B ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) := by ring
      calc
        (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ)
          ≤ (∑' n : ℕ, ENNReal.ofReal (B ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable)
            (by norm_num)
        _ = (ENNReal.ofReal (B ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
            congr 1
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun n ↦ mul_nonneg (sq_nonneg B) (by positivity))
              (hsummable.mul_left (B ^ 2)), tsum_mul_left]
        _ = ENNReal.ofReal ((B ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (sq_nonneg B) (tsum_nonneg fun _ ↦ by positivity)) (by norm_num)
        _ = ENNReal.ofReal (B * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by
            congr 1
            rw [Real.mul_rpow (sq_nonneg B) (tsum_nonneg fun _ ↦ by positivity),
              ← Real.rpow_natCast B 2, ← Real.rpow_mul hB]
            norm_num
    exact lt_of_le_of_lt hhilbert_le ENNReal.ofReal_lt_top
  · have havg_le : avgENorm f ≤ ENNReal.ofReal (2 * B) := by
      rw [avgENorm_eq_iSup_subtype]
      refine iSup_le fun x ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog : 0 < Real.log (2 + x.1) := log_two_add_real_pos x.2
      rw [div_le_iff₀ hlog]
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, f n / (n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, B * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hf n hn.1) (by positivity)
        _ = B * ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (1 : ℝ) / (n : ℝ) := by
          rw [← Finset.mul_sum]
        _ ≤ B * (2 * Real.log (2 + x.1)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_two_mul_log x.2) hB
        _ = 2 * B * Real.log (2 + x.1) := by ring
    exact lt_of_le_of_lt havg_le ENNReal.ofReal_lt_top

/-- The constant arithmetic function $\zeta(n) = 1$ ($n \ge 1$) has finite hybrid norm
(`Remark 2.2`). -/
theorem hybridENorm_zeta_lt_top :
    hybridENorm (ArithmeticFunction.zeta : ArithmeticFunction ℂ) < ⊤ := by
  refine mem_hybridSpaceU_of_bounded zero_le_one fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  simp [ArithmeticFunction.zeta_apply, hn0]

/-- The constant arithmetic function $\zeta$ as an element of `HybridSpaceU`. -/
noncomputable def zetaHybrid : HybridSpaceU :=
  ⟨(ArithmeticFunction.zeta : ArithmeticFunction ℂ), hybridENorm_zeta_lt_top⟩

/-- The Möbius function $\mu$ has finite hybrid norm (`Remark 2.2`). -/
theorem hybridENorm_moebius_lt_top :
    hybridENorm (ArithmeticFunction.moebius : ArithmeticFunction ℂ) < ⊤ := by
  refine mem_hybridSpaceU_of_bounded zero_le_one fun n _ ↦ ?_
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

/-- The Möbius function $\mu$ as an element of `HybridSpaceU`. -/
noncomputable def moebiusHybrid : HybridSpaceU :=
  ⟨(ArithmeticFunction.moebius : ArithmeticFunction ℂ), hybridENorm_moebius_lt_top⟩

/-- The Liouville function $\lambda$ has finite hybrid norm (`Remark 2.2`). -/
theorem hybridENorm_liouville_lt_top :
    hybridENorm (ArithmeticFunction.liouville : ArithmeticFunction ℂ) < ⊤ := by
  refine mem_hybridSpaceU_of_bounded zero_le_one fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  simp [ArithmeticFunction.liouville_apply, hn0]

/-- The Liouville function $\lambda$ as an element of `HybridSpaceU`. -/
noncomputable def liouvilleHybrid : HybridSpaceU :=
  ⟨(ArithmeticFunction.liouville : ArithmeticFunction ℂ), hybridENorm_liouville_lt_top⟩

/-- View a Dirichlet character `χ : DirichletCharacter ℂ N` as an `ArithmeticFunction ℂ` sending
$0 \mapsto 0$ and $n \mapsto \chi(n)$ for $n \ge 1$. -/
def dirichletCharToArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else χ n
  map_zero' := rfl

/-- Evaluation of `dirichletCharToArithmeticFunction χ` at $n \ne 0$. -/
@[simp]
theorem dirichletCharToArithmeticFunction_apply {N : ℕ} (χ : DirichletCharacter ℂ N)
    {n : ℕ} (hn : n ≠ 0) :
    dirichletCharToArithmeticFunction χ n = χ n :=
  ite_eq_right hn

/-- Every Dirichlet character $\chi$ modulo $N$ has finite hybrid norm (`Remark 2.2`). -/
theorem hybridENorm_dirichletChar_lt_top {N : ℕ} (χ : DirichletCharacter ℂ N) :
    hybridENorm (dirichletCharToArithmeticFunction χ) < ⊤ := by
  refine mem_hybridSpaceU_of_bounded zero_le_one fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [dirichletCharToArithmeticFunction_apply χ hn0]
  by_cases hu : IsUnit (n : ZMod N)
  · rw [DirichletCharacter.toUnitHom_eq_char' χ hu]
    rcases eq_or_ne N 0 with rfl | hN
    · have hu_int : hu.unit = 1 ∨ hu.unit = -1 := Int.units_eq_one_or hu.unit
      rcases hu_int with h1 | h1
      · simp [h1]
      · have hsq : ((χ.toUnitHom hu.unit : ℂ)) ^ 2 = 1 := by
          have hunit_sq : (χ.toUnitHom hu.unit) ^ 2 = 1 := by
            rw [← map_pow, h1, neg_one_sq, map_one]
          rw [← Units.val_pow_eq_pow_val, hunit_sq, Units.val_one]
        have hnorm_sq : ‖(χ.toUnitHom hu.unit : ℂ)‖ ^ 2 = 1 := by
          rw [← norm_pow, hsq, norm_one]
        have hnorm_one : ‖(χ.toUnitHom hu.unit : ℂ)‖ = 1 :=
          (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hnorm_sq
        exact hnorm_one.le
    · have : NeZero N := ⟨hN⟩
      obtain ⟨k, hk0, hk⟩ := (isOfFinOrder_of_finite hu.unit).exists_pow_eq_one
      have hunit_pow : (χ.toUnitHom hu.unit) ^ k = 1 := by
        rw [← map_pow, hk, map_one]
      have hpow : (χ.toUnitHom hu.unit : ℂ) ^ k = 1 := by
        rw [← Units.val_pow_eq_pow_val, hunit_pow, Units.val_one]
      have hnorm_pow : ‖(χ.toUnitHom hu.unit : ℂ)‖ ^ k = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hnorm_one : ‖(χ.toUnitHom hu.unit : ℂ)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0.ne').mp hnorm_pow
      exact hnorm_one.le
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- Every Dirichlet character $\chi$ modulo $N$ as an element of `HybridSpaceU`. -/
noncomputable def dirichletCharHybrid {N : ℕ} (χ : DirichletCharacter ℂ N) : HybridSpaceU :=
  ⟨dirichletCharToArithmeticFunction χ, hybridENorm_dirichletChar_lt_top χ⟩

/-- Standalone Hilbert-component finiteness under the logarithmic growth bound
$|f(n)| \le C \log(2+n)$ used in Sections 3--5 of En-naoui. -/
theorem hilbertENorm_lt_top_of_logWeighted {f : ArithmeticFunction ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n : ℕ, ‖f n‖ ≤ C * Real.log (2 + (n : ℝ))) :
    hilbertENorm f < ⊤ := by
  have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hhilbert_le :
      hilbertENorm f ≤
        ENNReal.ofReal (C * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by
    rw [hilbertENorm_eq_iSup_subtype]
    refine iSup_le fun s ↦ ?_
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal (hilbertSummand f s.1 n) ≤
          ENNReal.ofReal (C ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) := by
      intro n
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hilbertSummand]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
        have hlog_pos : 0 < Real.log (2 + (n : ℝ)) := log_two_add_nat_pos n
        have hpow_ge : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 * s.1) := by
          rw [← Real.rpow_natCast (n : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by push_cast; linarith [s.2])
        have hnum : ‖f n‖ ^ 2 ≤ C ^ 2 * (Real.log (2 + (n : ℝ))) ^ 2 := by
          calc
            ‖f n‖ ^ 2 ≤ (C * Real.log (2 + (n : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hf n) 2
            _ = C ^ 2 * (Real.log (2 + (n : ℝ))) ^ 2 := mul_pow C _ 2
        calc
          hilbertSummand f s.1 n
            = ‖f n‖ ^ 2 / ((n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2) := rfl
          _ ≤ (C ^ 2 * (Real.log (2 + (n : ℝ))) ^ 2) /
                ((n : ℝ) ^ (2 : ℕ) * (Real.log (2 + (n : ℝ))) ^ 2) := by
            refine div_le_div₀ (by positivity) hnum (by positivity) ?_
            exact mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg _)
          _ = C ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) := by
            have hlog_sq_ne : (Real.log (2 + (n : ℝ))) ^ 2 ≠ 0 := (sq_pos_of_pos hlog_pos).ne'
            field_simp
    calc
      (∑' n : ℕ, ENNReal.ofReal (hilbertSummand f s.1 n)) ^ (1 / 2 : ℝ)
        ≤ (∑' n : ℕ, ENNReal.ofReal (C ^ 2 * ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow
          (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable)
          (by norm_num)
      _ = (ENNReal.ofReal (C ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (sq_nonneg C) (by positivity))
            (hsummable.mul_left (C ^ 2)), tsum_mul_left]
      _ = ENNReal.ofReal ((C ^ 2 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (sq_nonneg C) (tsum_nonneg fun _ ↦ by positivity)) (by norm_num)
      _ = ENNReal.ofReal (C * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [Real.mul_rpow (sq_nonneg C) (tsum_nonneg fun _ ↦ by positivity),
            ← Real.rpow_natCast C 2, ← Real.rpow_mul hC]
          norm_num
  exact lt_of_le_of_lt hhilbert_le ENNReal.ofReal_lt_top

/-- View the real-valued von Mangoldt function $\Lambda : \mathbb{N} \to \mathbb{R}$ as an
`ArithmeticFunction ℂ` sending $n \mapsto (\Lambda(n) : \mathbb{C})$. -/
@[expose]
noncomputable def vonMangoldtArith : ArithmeticFunction ℂ where
  toFun n := (ArithmeticFunction.vonMangoldt n : ℂ)
  map_zero' := by simp

/-- Evaluation of `vonMangoldtArith` at $n \in \mathbb{N}$. -/
@[simp]
theorem vonMangoldtArith_apply (n : ℕ) :
    vonMangoldtArith n = (ArithmeticFunction.vonMangoldt n : ℂ) :=
  rfl

private lemma sum_vonMangoldt_div_le_two_mul_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hsum_log :
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) =
        ∑ d ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N).filter (fun m ↦ d ∣ m)).card : ℝ) *
            ArithmeticFunction.vonMangoldt d := by
    calc
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d :=
          Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
      _ = ∑ m ∈ Finset.Icc 1 N,
            ∑ d ∈ Finset.Icc 1 N, if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm.1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, hm0, ne_eq,
            not_false_eq_true, and_true]
          refine ⟨fun hdm ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdm hm.1,
            (Nat.le_of_dvd hm.1 hdm).trans hm.2⟩, hdm⟩, fun ⟨_, hdm⟩ ↦ hdm⟩
      _ = ∑ d ∈ Finset.Icc 1 N,
            ∑ m ∈ Finset.Icc 1 N, if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N,
            (((Finset.Icc 1 N).filter (fun m ↦ d ∣ m)).card : ℝ) *
              ArithmeticFunction.vonMangoldt d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_ge : ∀ d ∈ Finset.Icc 1 N,
      (N : ℝ) / (d : ℝ) - 1 ≤ (((Finset.Icc 1 N).filter (fun m ↦ d ∣ m)).card : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd_pos_nat : 0 < d := Nat.succ_le_iff.mp hd.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    have hsub :
        (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) ⊆
          (Finset.Icc 1 N).filter (fun m ↦ d ∣ m) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd_pos_nat.ne'
          (Nat.one_le_iff_ne_zero.mp hk.1))
      · exact (Nat.mul_le_mul_left d hk.2).trans (Nat.mul_div_le N d)
    have hcard_nat : N / d ≤ ((Finset.Icc 1 N).filter (fun m ↦ d ∣ m)).card := by
      calc
        N / d = (Finset.Icc 1 (N / d)).card := by simp
        _ = ((Finset.Icc 1 (N / d)).image (fun k ↦ d * k)).card :=
          (Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos_nat.ne')).symm
        _ ≤ ((Finset.Icc 1 N).filter (fun m ↦ d ∣ m)).card :=
          Finset.card_le_card hsub
    have hdiv_lt : (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
      have hlt : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd_pos_nat
      have hlt' : (N : ℝ) < ((d * (N / d + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      push_cast at hlt'
      linarith
    have hdiv_le : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      linarith
    exact hdiv_le.trans (Nat.cast_le.mpr hcard_nat)
  have hlower :
      (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤
        ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
    rw [hsum_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hd).1)
    have hmul_eq :
        (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
            ArithmeticFunction.vonMangoldt d =
          ((N : ℝ) / (d : ℝ) - 1) * ArithmeticFunction.vonMangoldt d := by
      field_simp
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right (hcard_ge d hd) ArithmeticFunction.vonMangoldt_nonneg
  have hsum_log_le :
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm.1)
          exact Real.log_le_log hm_pos (Nat.cast_le.mpr hm.2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by simp
  have hsum_vm_le :
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤ (N : ℝ) * Real.log (N : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ ArithmeticFunction.vonMangoldt_le_log).trans hsum_log_le
  have hmul_le :
      (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
        (N : ℝ) * (2 * Real.log (N : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hN_pos

/-- The von Mangoldt function $\Lambda$ has finite hybrid norm (`Remark 2.2`). -/
theorem hybridENorm_vonMangoldt_lt_top : hybridENorm vonMangoldtArith < ⊤ := by
  rw [hybridENorm_def]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine hilbertENorm_lt_top_of_logWeighted (C := 1) zero_le_one fun n ↦ ?_
    rw [one_mul, vonMangoldtArith_apply, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, add_zero]
      exact Real.log_nonneg (by norm_num)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos (by linarith))
  · have havg_le : avgENorm vonMangoldtArith ≤ ENNReal.ofReal 2 := by
      rw [avgENorm_eq_iSup_subtype]
      refine iSup_le fun x ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog : 0 < Real.log (2 + x.1) := log_two_add_real_pos x.2
      rw [div_le_iff₀ hlog]
      have hfloor_ge : 1 ≤ ⌊x.1⌋₊ := Nat.le_floor (Nat.cast_one.le.trans x.2)
      have hfloor_pos : (0 : ℝ) < (⌊x.1⌋₊ : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_le_iff.mp hfloor_ge)
      have hfloor_le : (⌊x.1⌋₊ : ℝ) ≤ 2 + x.1 := by
        have h1 : (⌊x.1⌋₊ : ℝ) ≤ x.1 := Nat.floor_le (zero_le_one.trans x.2)
        linarith
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, vonMangoldtArith n / (n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖vonMangoldtArith n / (n : ℂ)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [vonMangoldtArith_apply, norm_div, Complex.norm_real, Complex.norm_natCast,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ 2 * Real.log (⌊x.1⌋₊ : ℝ) := sum_vonMangoldt_div_le_two_mul_log hfloor_ge
        _ ≤ 2 * Real.log (2 + x.1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hfloor_pos hfloor_le) (by norm_num)
    exact lt_of_le_of_lt havg_le ENNReal.ofReal_lt_top

/-- The von Mangoldt function $\Lambda$ as an element of `HybridSpaceU`. -/
noncomputable def vonMangoldtHybrid : HybridSpaceU :=
  ⟨vonMangoldtArith, hybridENorm_vonMangoldt_lt_top⟩

/-! ### Pointwise Evaluation Lemmas for Classical Elements -/

/-- Pointwise evaluation of `zetaHybrid` at $n \in \mathbb{N}$. -/
@[simp]
theorem zetaHybrid_apply (n : ℕ) :
    zetaHybrid n = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n := by
  unfold zetaHybrid
  rfl

/-- Pointwise evaluation of `moebiusHybrid` at $n \in \mathbb{N}$. -/
@[simp]
theorem moebiusHybrid_apply (n : ℕ) :
    moebiusHybrid n = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n := by
  unfold moebiusHybrid
  rfl

/-- Pointwise evaluation of `liouvilleHybrid` at $n \in \mathbb{N}$. -/
@[simp]
theorem liouvilleHybrid_apply (n : ℕ) :
    liouvilleHybrid n = (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n := by
  unfold liouvilleHybrid
  rfl

/-- Pointwise evaluation of `dirichletCharHybrid χ` at $n \in \mathbb{N}$. -/
@[simp]
theorem dirichletCharHybrid_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    dirichletCharHybrid χ n = dirichletCharToArithmeticFunction χ n := by
  unfold dirichletCharHybrid
  rfl

/-- Pointwise evaluation of `vonMangoldtHybrid` at $n \in \mathbb{N}$. -/
@[simp]
theorem vonMangoldtHybrid_apply (n : ℕ) :
    vonMangoldtHybrid n = (ArithmeticFunction.vonMangoldt n : ℂ) := by
  unfold vonMangoldtHybrid
  rfl

/-! ### Continuous Embedding of the Hardy--Hilbert Space $\ell^2(\mathbb{N}_+)$ into $\mathbf{U}$ -/

/-- View a square-summable sequence $u \in \ell^2(\mathbb{N}_+)$ as an `ArithmeticFunction ℂ`
extended by $0$ at $n = 0$. -/
@[expose]
noncomputable def lpToArith (u : lp (fun _ : ℕ+ ↦ ℂ) 2) : ArithmeticFunction ℂ where
  toFun n := if hn : n = 0 then 0 else u ⟨n, Nat.pos_of_ne_zero hn⟩
  map_zero' := by simp

/-- Evaluation of `lpToArith u` at $0$. -/
@[simp]
theorem lpToArith_zero (u : lp (fun _ : ℕ+ ↦ ℂ) 2) : lpToArith u 0 = 0 :=
  rfl

/-- Evaluation of `lpToArith u` at a positive integer $n \in \mathbb{N}_+$. -/
@[simp]
theorem lpToArith_apply_pnat (u : lp (fun _ : ℕ+ ↦ ℂ) 2) (n : ℕ+) :
    lpToArith u n = u n := by
  simp only [lpToArith, ArithmeticFunction.coe_mk]
  split_ifs with h
  · exact absurd h n.ne_zero
  · rfl

private lemma finset_sum_norm_lpToArith_sq_le (u : lp (fun _ : ℕ+ ↦ ℂ) 2) (F : Finset ℕ) :
    ∑ n ∈ F, ‖lpToArith u n‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let F' : Finset ℕ+ := F.subtype (fun n ↦ 0 < n)
  have hsum_eq : ∑ m ∈ F', ‖u m‖ ^ 2 = ∑ n ∈ F, ‖lpToArith u n‖ ^ 2 := by
    rw [← Finset.sum_filter_of_ne (s := F) (p := fun n ↦ 0 < n)]
    · refine Finset.sum_nbij (fun m : ℕ+ ↦ (m : ℕ)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_subtype.mp hm, m.2⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro n hn
        obtain ⟨hnF, hnPos⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        exact ⟨⟨n, hnPos⟩, Finset.mem_subtype.mpr hnF, rfl⟩
      · intro m _
        rw [lpToArith_apply_pnat]
    · intro n _ hne
      contrapose! hne
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hne
      subst hn0
      simp
  have hlp := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u F'
  simp only [ENNReal.toReal_ofNat] at hlp
  rw [← hsum_eq]
  simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hlp

private lemma hilbertENorm_lpToArith_le (u : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    hilbertENorm (lpToArith u) ≤ ENNReal.ofReal ‖u‖ := by
  rw [hilbertENorm_eq_iSup_subtype]
  refine iSup_le fun s ↦ ?_
  have htsum_le :
      ∑' n : ℕ, ENNReal.ofReal (hilbertSummand (lpToArith u) s.1 n) ≤
        ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hilbertSummand_nonneg _ s.1 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ∑ n ∈ F, hilbertSummand (lpToArith u) s.1 n
        ≤ ∑ n ∈ F, ‖lpToArith u n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [hilbertSummand]
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
            have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (2 * s.1) :=
              Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by linarith [s.2])
            have hlog : (1 : ℝ) ≤ (Real.log (2 + (n : ℝ))) ^ 2 :=
              one_le_pow₀ (one_le_log_two_add_nat hn1)
            have hdenom : (1 : ℝ) ≤ (n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2 :=
              one_le_mul_of_one_le_of_one_le hpow hlog
            exact div_le_self (sq_nonneg _) hdenom
      _ ≤ ‖u‖ ^ 2 := finset_sum_norm_lpToArith_sq_le u F
  calc
    (∑' n : ℕ, ENNReal.ofReal (hilbertSummand (lpToArith u) s.1 n)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (‖u‖ ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow htsum_le (by norm_num)
    _ = ENNReal.ofReal ((‖u‖ ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)
    _ = ENNReal.ofReal ‖u‖ := by
        congr 1
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
        norm_num

private lemma avgENorm_lpToArith_le (u : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    avgENorm (lpToArith u) ≤
      ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * ‖u‖) := by
  rw [avgENorm_eq_iSup_subtype]
  refine iSup_le fun x ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hcs :=
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 ⌊x.1⌋₊)
      (fun n ↦ ‖lpToArith u n‖) (fun n ↦ (1 : ℝ) / (n : ℝ))
  have hfirst :
      √(∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖lpToArith u n‖ ^ 2) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt (finset_sum_norm_lpToArith_sq_le u _)).trans_eq
      (Real.sqrt_sq (norm_nonneg u))
  have hsecond :
      √(∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ((1 : ℝ) / (n : ℝ)) ^ 2) ≤
        (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (by norm_num)
    have hrewrite :
        ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ((1 : ℝ) / (n : ℝ)) ^ 2 =
          ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div_pow]
    rw [hrewrite]
    exact hsummable.sum_le_tsum _ (fun _ _ ↦ by positivity)
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, lpToArith u n / (n : ℂ)‖ / Real.log (2 + x.1)
      ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, lpToArith u n / (n : ℂ)‖ :=
        div_le_self (norm_nonneg _) (one_le_log_two_add_real x.2)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖lpToArith u n / (n : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖lpToArith u n‖ * ((1 : ℝ) / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
    _ ≤ √(∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ‖lpToArith u n‖ ^ 2) *
          √(∑ n ∈ Finset.Icc 1 ⌊x.1⌋₊, ((1 : ℝ) / (n : ℝ)) ^ 2) := hcs
    _ ≤ ‖u‖ * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (norm_nonneg u)
    _ = (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * ‖u‖ := mul_comm _ _

/-- Quantitative extended hybrid norm bound for `lpToArith u`, $u \in \ell^2(\mathbb{N}_+)$. -/
theorem hybridENorm_lpToArith_le (u : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    hybridENorm (lpToArith u) ≤
      ENNReal.ofReal ((1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) * ‖u‖) := by
  have hc_nonneg :
      0 ≤ (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * ‖u‖ :=
    mul_nonneg (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _) (norm_nonneg u)
  calc
    hybridENorm (lpToArith u)
      = hilbertENorm (lpToArith u) + avgENorm (lpToArith u) := hybridENorm_def _
    _ ≤ ENNReal.ofReal ‖u‖ +
          ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * ‖u‖) :=
        add_le_add (hilbertENorm_lpToArith_le u) (avgENorm_lpToArith_le u)
    _ = ENNReal.ofReal
          (‖u‖ + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * ‖u‖) :=
        (ENNReal.ofReal_add (norm_nonneg u) hc_nonneg).symm
    _ = ENNReal.ofReal
          ((1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) * ‖u‖) := by
        ring_nf

/-- Every sequence in $\ell^2(\mathbb{N}_+)$ defines an element of `HybridSpaceU`. -/
theorem hybridENorm_lpToArith_lt_top (u : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    hybridENorm (lpToArith u) < ⊤ :=
  lt_of_le_of_lt (hybridENorm_lpToArith_le u) ENNReal.ofReal_lt_top

/-- Continuous linear embedding of the Hardy--Hilbert space $\ell^2(\mathbb{N}_+)$ of
square-summable Dirichlet series into the Banach--Hilbert hybrid space $\mathbf{U}$
(Abstract of En-naoui). -/
@[expose]
noncomputable def hardyL2ToHybrid : lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] HybridSpaceU :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨lpToArith u, hybridENorm_lpToArith_lt_top u⟩
      map_add' := fun u v ↦ by
        ext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · change lpToArith (u + v) n = lpToArith u n + lpToArith v n
          simp [lpToArith, hn]
          rfl
      map_smul' := fun c u ↦ by
        ext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · change lpToArith (c • u) n = c * lpToArith u n
          simp [lpToArith, hn]
          rfl }
    (1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ))
    fun u ↦ by
      rw [HybridSpaceU.norm_def, HybridSpaceU.coe_mk]
      have hC_nonneg :
          0 ≤ (1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) * ‖u‖ :=
        mul_nonneg
          (add_nonneg zero_le_one (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _))
          (norm_nonneg u)
      calc
        (hybridENorm (lpToArith u)).toReal
          ≤ (ENNReal.ofReal
              ((1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hybridENorm_lpToArith_le u)
        _ = (1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) * ‖u‖ :=
            ENNReal.toReal_ofReal hC_nonneg

/-- Pointwise evaluation of `hardyL2ToHybrid u` at a positive integer $n \in \mathbb{N}_+$. -/
@[simp]
theorem hardyL2ToHybrid_apply_pnat (u : lp (fun _ : ℕ+ ↦ ℂ) 2) (n : ℕ+) :
    hardyL2ToHybrid u n = u n := by
  change lpToArith u n = u n
  exact lpToArith_apply_pnat u n

/-- Operator norm bound for the continuous linear embedding `hardyL2ToHybrid`. -/
theorem norm_hardyL2ToHybrid_le :
    ‖hardyL2ToHybrid‖ ≤ 1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  have hC : 0 ≤ 1 + (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
  exact LinearMap.mkContinuous_norm_le _ hC _

/-- `hardyL2ToHybrid` is injective, certifying that it is a genuine continuous linear embedding. -/
theorem hardyL2ToHybrid_injective : Function.Injective hardyL2ToHybrid := by
  intro u v huv
  ext n
  have hn : (hardyL2ToHybrid u) (n : ℕ) = (hardyL2ToHybrid v) (n : ℕ) :=
    congr_arg (fun f : HybridSpaceU ↦ f (n : ℕ)) huv
  simpa [hardyL2ToHybrid_apply_pnat] using hn

end Papers.arxiv_2510_00008
