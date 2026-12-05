module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Real
public import Papers.arxiv_2509_24173.Defs

/-!
# Block-Design Thresholds and ULDP Objective Function

This module formalizes the block-design asymptotic error $R^{\mathrm{BD}}(v, k, \epsilon)$, the
threshold quantities $E(v, k)$ and optimal uniformity parameter set $K^*(v, \epsilon)$, and the
three-component privacy-utility trade-off (PUT) objective $M(\alpha, t) = M_1(\alpha, t) +
M_2(\alpha, t) + M_3(\alpha, t)$ together with its closed-form $\alpha$-derivative
$F(\alpha, t) = \frac{\partial}{\partial \alpha} M(\alpha, t)$ from `arXiv:2509.24173v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.kVal`, `Papers.arxiv_2509_24173.simplexPointMass`
- `Papers.arxiv_2509_24173.bdError`, `Papers.arxiv_2509_24173.bdThreshold`,
  `Papers.arxiv_2509_24173.bdOptimalKSet`, `Papers.arxiv_2509_24173.mem_bdOptimalKSet_iff`,
  `Papers.arxiv_2509_24173.bdOptimalKSet_nonempty`,
  `Papers.arxiv_2509_24173.one_notMem_bdOptimalKSet`,
  `Papers.arxiv_2509_24173.exists_mem_bdOptimalKSet_ge_two`
- `Papers.arxiv_2509_24173.uldpDenom1`, `Papers.arxiv_2509_24173.uldpDenom2`,
  `Papers.arxiv_2509_24173.uldpDenom3`, `Papers.arxiv_2509_24173.uldpM1`,
  `Papers.arxiv_2509_24173.uldpM2`, `Papers.arxiv_2509_24173.uldpM3`,
  `Papers.arxiv_2509_24173.uldpObjective`, `Papers.arxiv_2509_24173.uldpObjectiveENNReal`,
  `Papers.arxiv_2509_24173.uldpObjectiveDeriv`,
  `Papers.arxiv_2509_24173.hasDerivAt_uldpObjective`,
  `Papers.arxiv_2509_24173.uldpObjectiveDeriv_eq_formula`

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section III-C, Theorem 2 (`\label{thm:BD_opt}`, eqs. (12)–(16)): `bdError`, `bdThreshold`,
  `bdOptimalKSet`, `mem_bdOptimalKSet_iff`, `bdOptimalKSet_nonempty`,
  `one_notMem_bdOptimalKSet`, `exists_mem_bdOptimalKSet_ge_two`.
- Section IV, Theorem 3 (`\label{thm:ULDP_opt_PUT}`, eqs. (17)–(20)) and Section VI-B
  (line 812): `uldpDenom1`, `uldpDenom2`, `uldpDenom3`, `uldpM1`, `uldpM2`, `uldpM3`,
  `uldpObjective`, `uldpObjectiveENNReal`, `uldpObjectiveDeriv`, `hasDerivAt_uldpObjective`,
  `uldpObjectiveDeriv_eq_formula`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2509_24173

/-! ### 1-based uniformity index helper and standard simplex point masses -/

/-- The 1-based uniformity parameter $k = i + 1 \in \{1, \dots, v\}$ corresponding to a 0-based
index $i \in \mathrm{Fin}\,v$. -/
def kVal {v : ℕ} (i : Fin v) : ℝ :=
  (i.1 + 1 : ℝ)

/-- Definitional equality for `kVal`. -/
theorem kVal_def {v : ℕ} (i : Fin v) : kVal i = (i.1 + 1 : ℝ) :=
  rfl

/-- Evaluation of `kVal`. -/
@[simp, grind =]
theorem kVal_apply {v : ℕ} (i : Fin v) : kVal i = (i.1 + 1 : ℝ) :=
  rfl

/-- The point-mass probability vector $\delta^{(i+1; v)} \in \Delta_v$ concentrated at index
$i \in \mathrm{Fin}\,v$. -/
def simplexPointMass (v : ℕ) (i : Fin v) : Fin v → ℝ :=
  fun j ↦ if j = i then 1 else 0

/-- Definitional equality for `simplexPointMass`. -/
theorem simplexPointMass_def (v : ℕ) (i : Fin v) :
    simplexPointMass v i = fun j ↦ if j = i then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `simplexPointMass`. -/
@[simp, grind =]
theorem simplexPointMass_apply (v : ℕ) (i j : Fin v) :
    simplexPointMass v i j = if j = i then 1 else 0 :=
  rfl

/-- Every point mass `simplexPointMass v i` belongs to the probability simplex `probSimplex v`. -/
theorem simplexPointMass_mem_stdSimplex (v : ℕ) (i : Fin v) :
    simplexPointMass v i ∈ probSimplex v := by
  rw [mem_probSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [simplexPointMass_apply]
    split_ifs <;> norm_num
  · simp [simplexPointMass_apply]

/-- Weighted sum against a point mass `simplexPointMass v i` extracts the $i$-th value. -/
theorem sum_simplexPointMass_mul {v : ℕ} (i : Fin v) (f : Fin v → ℝ) :
    (∑ j : Fin v, simplexPointMass v i j * f j) = f i := by
  simp [simplexPointMass_apply]

/-- If $t \in \Delta_v$ has $t_i = 1$, then $t$ equals `simplexPointMass v i`. -/
theorem eq_simplexPointMass_of_apply_eq_one {v : ℕ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) {i : Fin v} (hi : t i = 1) :
    t = simplexPointMass v i := by
  ext j
  simp only [simplexPointMass_apply]
  split_ifs with hji
  · exact hji ▸ hi
  · have hsum : (∑ k ∈ Finset.univ.erase i, t k) = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
      linarith [ht.sum_eq_one]
    have h0 : ∀ k ∈ Finset.univ.erase i, t k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ ht.nonneg k)).mp hsum
    exact h0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

/-! ### Block-design asymptotic error and optimal uniformity parameter set $K^*(v, \epsilon)$ -/

/-- Asymptotic estimation error $R^{\mathrm{BD}}(v, k, \epsilon) =
\frac{(v - 1)^2 (k e^\epsilon + v - k)^2}{v k (v - k) (e^\epsilon - 1)^2}$ of a
$(v, b, r, k, \lambda, \epsilon)$-block design scheme. -/
noncomputable def bdError (v k : ℕ) (ε : ℝ) : ℝ :=
  ((v - 1 : ℝ) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) ^ 2) /
    ((v : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2)

/-- Definitional equality for `bdError`. -/
theorem bdError_def (v k : ℕ) (ε : ℝ) :
    bdError v k ε =
      ((v - 1 : ℝ) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) ^ 2) /
        ((v : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) :=
  rfl

/-- Threshold quantity $E(v, k) = \ln \sqrt{\frac{(v - k)(v - k - 1)}{k(k + 1)}}$ governing the
optimal block-design uniformity parameter $k \in [1, v - 1]$. -/
noncomputable def bdThreshold (v k : ℕ) : ℝ :=
  Real.log (Real.sqrt (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
    ((k : ℝ) * ((k : ℝ) + 1))))

/-- Definitional equality for `bdThreshold`. -/
theorem bdThreshold_def (v k : ℕ) :
    bdThreshold v k =
      Real.log (Real.sqrt (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
        ((k : ℝ) * ((k : ℝ) + 1)))) :=
  rfl

/-- Optimal uniformity parameter set $K^*(v, \epsilon) = \mathrm{argmin}_{k \in [1, v - 1]}
R^{\mathrm{BD}}(v, k, \epsilon)$. -/
def bdOptimalKSet (v : ℕ) (ε : ℝ) : Set ℕ :=
  {k : ℕ | k ∈ Finset.Icc 1 (v - 1) ∧
    ∀ k' ∈ Finset.Icc 1 (v - 1), bdError v k ε ≤ bdError v k' ε}

/-- Definitional equality for `bdOptimalKSet`. -/
theorem bdOptimalKSet_def (v : ℕ) (ε : ℝ) :
    bdOptimalKSet v ε =
      {k : ℕ | k ∈ Finset.Icc 1 (v - 1) ∧
        ∀ k' ∈ Finset.Icc 1 (v - 1), bdError v k ε ≤ bdError v k' ε} :=
  rfl

/-- At $k = 1$, $E(v, 1) = \ln \sqrt{\frac{(v - 1)(v - 2)}{2}}$. -/
theorem bdThreshold_one (v : ℕ) :
    bdThreshold v 1 = Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)) := by
  rw [bdThreshold_def]
  congr 2
  ring

/-- Exact step-difference factorization for `bdError v (k + 1) ε - bdError v k ε` when
$1 \le k \le v - 2$ and $\epsilon > 0$. -/
private theorem bdError_succ_sub (v k : ℕ) (ε : ℝ) (hk1 : 1 ≤ k) (hkv : k + 1 ≤ v - 1)
    (hε : 0 < ε) :
    bdError v (k + 1) ε - bdError v k ε =
      ((v - 1 : ℝ) ^ 2 / ((Real.exp ε - 1) ^ 2 *
        ((k : ℝ) * ((k : ℝ) + 1) * ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)))) *
        ((k : ℝ) * ((k : ℝ) + 1) * (Real.exp ε) ^ 2 -
          ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)) := by
  have hv : 2 ≤ v := by omega
  have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hvk_ne : (v : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : k < v)
    linarith
  have hvk1_ne : (v : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast (by omega : k + 1 < v)
    linarith
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_ne : Real.exp ε - 1 ≠ 0 := by linarith
  have hsub : (v : ℝ) - ((k + 1 : ℕ) : ℝ) = (v : ℝ) - (k : ℝ) - 1 := by
    push_cast
    ring
  rw [bdError_def, bdError_def, hsub]
  push_cast
  field_simp [hv_ne, hk_ne, hk1_ne, hvk_ne, hvk1_ne, hexp_ne]
  ring

/-- For $1 \le k \le v - 2$ and $\epsilon > 0$, `bdError v k ε ≤ bdError v (k + 1) ε` if and only
if `bdThreshold v k ≤ ε`. -/
private theorem bdError_le_succ_iff (v k : ℕ) (ε : ℝ) (hk1 : 1 ≤ k) (hkv : k + 1 ≤ v - 1)
    (hε : 0 < ε) :
    bdError v k ε ≤ bdError v (k + 1) ε ↔ bdThreshold v k ≤ ε := by
  have hv : 3 ≤ v := by omega
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hvk_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : k < v)
    linarith
  have hvk1_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast (by omega : k + 1 < v)
    linarith
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_pos : (0 : ℝ) < Real.exp ε - 1 := by linarith
  have hcoeff_pos :
      0 < ((v - 1 : ℝ) ^ 2 / ((Real.exp ε - 1) ^ 2 *
        ((k : ℝ) * ((k : ℝ) + 1) * ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)))) := by
    positivity
  have hsub := bdError_succ_sub v k ε hk1 hkv hε
  have hdiff : bdError v k ε ≤ bdError v (k + 1) ε ↔
      ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) ≤
        (k : ℝ) * ((k : ℝ) + 1) * (Real.exp ε) ^ 2 := by
    rw [← sub_nonneg, hsub, mul_nonneg_iff_of_pos_left hcoeff_pos, sub_nonneg]
  rw [hdiff, bdThreshold_def]
  have hquot_pos : 0 < ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
      ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
      ((k : ℝ) * ((k : ℝ) + 1))) := Real.sqrt_pos.mpr hquot_pos
  rw [Real.log_le_iff_le_exp hsqrt_pos, Real.sqrt_le_left (Real.exp_pos ε).le,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- For $1 \le k \le v - 2$ and $\epsilon > 0$, `bdError v (k + 1) ε ≤ bdError v k ε` if and only
if `ε ≤ bdThreshold v k`. -/
private theorem bdError_succ_le_iff (v k : ℕ) (ε : ℝ) (hk1 : 1 ≤ k) (hkv : k + 1 ≤ v - 1)
    (hε : 0 < ε) :
    bdError v (k + 1) ε ≤ bdError v k ε ↔ ε ≤ bdThreshold v k := by
  have hv : 3 ≤ v := by omega
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hvk_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : k < v)
    linarith
  have hvk1_pos : (0 : ℝ) < (v : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast (by omega : k + 1 < v)
    linarith
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp_pos : (0 : ℝ) < Real.exp ε - 1 := by linarith
  have hcoeff_pos :
      0 < ((v - 1 : ℝ) ^ 2 / ((Real.exp ε - 1) ^ 2 *
        ((k : ℝ) * ((k : ℝ) + 1) * ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)))) := by
    positivity
  have hsub := bdError_succ_sub v k ε hk1 hkv hε
  have hdiff : bdError v (k + 1) ε ≤ bdError v k ε ↔
      (k : ℝ) * ((k : ℝ) + 1) * (Real.exp ε) ^ 2 ≤
        ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) := by
    rw [← sub_nonpos, hsub, mul_nonpos_iff,
      or_iff_left (fun h ↦ not_lt_of_ge h.1 hcoeff_pos)]
    exact ⟨fun h ↦ sub_nonpos.mp h.2, fun h ↦ ⟨hcoeff_pos.le, sub_nonpos.mpr h⟩⟩
  rw [hdiff, bdThreshold_def]
  have hquot_pos : 0 < ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
      ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1) /
      ((k : ℝ) * ((k : ℝ) + 1))) := Real.sqrt_pos.mpr hquot_pos
  rw [Real.le_log_iff_exp_le hsqrt_pos, Real.le_sqrt (Real.exp_pos ε).le hquot_pos.le,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `bdThreshold v` on `[1, v - 2]`: if $1 \le k_1 \le k_2$ and
$k_2 + 1 \le v - 1$, then `bdThreshold v k₂ ≤ bdThreshold v k₁`. -/
private theorem bdThreshold_antitone_on (v k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂v : k₂ + 1 ≤ v - 1) :
    bdThreshold v k₂ ≤ bdThreshold v k₁ := by
  rw [bdThreshold_def, bdThreshold_def]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have hvk₂_pos : (0 : ℝ) < (v : ℝ) - (k₂ : ℝ) := by
    have : (k₂ : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : k₂ < v)
    linarith
  have hvk₂1_pos : (0 : ℝ) < (v : ℝ) - (k₂ : ℝ) - 1 := by
    have : (k₂ : ℝ) + 1 < (v : ℝ) := by exact_mod_cast (by omega : k₂ + 1 < v)
    linarith
  have hquot₂_pos : 0 < ((v : ℝ) - (k₂ : ℝ)) * ((v : ℝ) - (k₂ : ℝ) - 1) /
      ((k₂ : ℝ) * ((k₂ : ℝ) + 1)) := by positivity
  have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁₂
  have hnum : ((v : ℝ) - (k₂ : ℝ)) * ((v : ℝ) - (k₂ : ℝ) - 1) ≤
      ((v : ℝ) - (k₁ : ℝ)) * ((v : ℝ) - (k₁ : ℝ) - 1) := by
    refine mul_le_mul (by linarith) (by linarith) hvk₂1_pos.le (by linarith)
  have hden : (k₁ : ℝ) * ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) * ((k₂ : ℝ) + 1) := by
    refine mul_le_mul hle (by linarith) (by positivity) (by positivity)
  have hnum₁_nonneg : 0 ≤ ((v : ℝ) - (k₁ : ℝ)) * ((v : ℝ) - (k₁ : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hdiv : ((v : ℝ) - (k₂ : ℝ)) * ((v : ℝ) - (k₂ : ℝ) - 1) / ((k₂ : ℝ) * ((k₂ : ℝ) + 1)) ≤
      ((v : ℝ) - (k₁ : ℝ)) * ((v : ℝ) - (k₁ : ℝ) - 1) / ((k₁ : ℝ) * ((k₁ : ℝ) + 1)) :=
    div_le_div₀ hnum₁_nonneg hnum (by positivity) hden
  exact Real.log_le_log (Real.sqrt_pos.mpr hquot₂_pos) (Real.sqrt_le_sqrt hdiv)

/-- **Optimal block-design uniformity parameter characterization**: for $v \ge 2$, $\epsilon > 0$,
and $k \in [1, v - 1]$, $k \in K^*(v, \epsilon)$ if and only if $E(v, k) \le \epsilon$ and
$(2 \le k \to \epsilon \le E(v, k - 1))$. -/
theorem mem_bdOptimalKSet_iff {v k : ℕ} {ε : ℝ} (hv : 2 ≤ v) (hε : 0 < ε)
    (hk : k ∈ Finset.Icc 1 (v - 1)) :
    k ∈ bdOptimalKSet v ε ↔
      bdThreshold v k ≤ ε ∧ (2 ≤ k → ε ≤ bdThreshold v (k - 1)) := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkv⟩
  rw [bdOptimalKSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨?_, ?_⟩
    · by_cases hkv2 : k + 1 ≤ v - 1
      · exact (bdError_le_succ_iff v k ε hk1 hkv2 hε).mp
          (hmin (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkv2⟩))
      · have hkeq : k = v - 1 := by omega
        subst hkeq
        have hv_cast : ((v : ℝ) - ((v - 1 : ℕ) : ℝ) - 1) = 0 := by
          rw [Nat.cast_sub (by omega)]
          ring
        rw [bdThreshold_def, hv_cast, mul_zero, zero_div, Real.sqrt_zero, Real.log_zero]
        exact hε.le
    · intro hk2
      have hkm1 : k - 1 + 1 = k := by omega
      have hle := hmin (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← hkm1] at hle
      exact (bdError_succ_le_iff v (k - 1) ε (by omega) (by omega) hε).mp hle
  · rintro ⟨hright, hleft⟩
    refine ⟨Finset.mem_Icc.mpr ⟨hk1, hkv⟩, fun k' hk' ↦ ?_⟩
    rw [Finset.mem_Icc] at hk'
    rcases hk' with ⟨hk'1, hk'v⟩
    rcases lt_trichotomy k' k with hlt | rfl | hgt
    · have hk2 : 2 ≤ k := by omega
      have hε_le := hleft hk2
      have hstep : ∀ d : ℕ, k - d ≥ 1 → bdError v k ε ≤ bdError v (k - d) ε := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 : bdError v k ε ≤ bdError v (k - d) ε := ih (by omega)
          have h2 : bdError v (k - d) ε ≤ bdError v (k - (d + 1)) ε := by
            have heq : k - (d + 1) + 1 = k - d := by omega
            rw [← heq, bdError_succ_le_iff v (k - (d + 1)) ε (by omega) (by omega) hε]
            exact hε_le.trans (bdThreshold_antitone_on v (k - (d + 1)) (k - 1)
              (by omega) (by omega) (by omega))
          exact h1.trans h2
      have hkeq : k - (k - k') = k' := by omega
      simpa [hkeq] using hstep (k - k') (by omega)
    · exact le_rfl
    · have hstep : ∀ d : ℕ, k + d ≤ v - 1 → bdError v k ε ≤ bdError v (k + d) ε := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 : bdError v k ε ≤ bdError v (k + d) ε := ih (by omega)
          have h2 : bdError v (k + d) ε ≤ bdError v (k + d + 1) ε := by
            rw [bdError_le_succ_iff v (k + d) ε (by omega) (by omega) hε]
            exact (bdThreshold_antitone_on v k (k + d) hk1 (by omega) (by omega)).trans hright
          simpa [Nat.add_assoc] using h1.trans h2
      have hkeq : k + (k' - k) = k' := by omega
      simpa [hkeq] using hstep (k' - k) (by omega)

/-- For $v \ge 2$, the optimal uniformity parameter set $K^*(v, \epsilon)$ is nonempty. -/
theorem bdOptimalKSet_nonempty {v : ℕ} (hv : 2 ≤ v) (ε : ℝ) :
    (bdOptimalKSet v ε).Nonempty := by
  have hne : (Finset.Icc 1 (v - 1)).Nonempty :=
    Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (v - 1))
    (fun k' ↦ bdError v k' ε) hne
  exact ⟨k, hk, hmin⟩

/-- When $v \ge 3$ and $0 < \epsilon < E(v, 1)$, $1 \notin K^*(v, \epsilon)$. -/
theorem one_notMem_bdOptimalKSet {v : ℕ} {ε : ℝ} (hv : 3 ≤ v) (hε : 0 < ε)
    (hε_lt : ε < bdThreshold v 1) :
    1 ∉ bdOptimalKSet v ε := by
  have h1 : 1 ∈ Finset.Icc 1 (v - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [mem_bdOptimalKSet_iff (by omega) hε h1]
  rintro ⟨hle, _⟩
  linarith

/-- When $v \ge 4$ and $0 < \epsilon \le E(v, 1) = \ln \sqrt{\frac{(v - 1)(v - 2)}{2}}$, there
exists an optimal uniformity parameter $k^* \in K^*(v, \epsilon)$ satisfying
$2 \le k^* \le v - 1$. -/
theorem exists_mem_bdOptimalKSet_ge_two {v : ℕ} {ε : ℝ} (hv : 4 ≤ v) (hε : 0 < ε)
    (hε_le : ε ≤ bdThreshold v 1) :
    ∃ kStar ∈ bdOptimalKSet v ε, 2 ≤ kStar ∧ kStar ≤ v - 1 := by
  have hv2 : 2 ≤ v := by omega
  obtain ⟨k₀, hk₀⟩ := bdOptimalKSet_nonempty hv2 ε
  have hk₀_mem : k₀ ∈ Finset.Icc 1 (v - 1) := hk₀.1
  rw [Finset.mem_Icc] at hk₀_mem
  by_cases hk₀2 : 2 ≤ k₀
  · exact ⟨k₀, hk₀, hk₀2, hk₀_mem.2⟩
  · have hk₀1 : k₀ = 1 := by omega
    subst hk₀1
    have h1_mem : 1 ∈ Finset.Icc 1 (v - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1_char := (mem_bdOptimalKSet_iff hv2 hε h1_mem).mp hk₀
    have hε_eq : ε = bdThreshold v 1 := le_antisymm hε_le h1_char.1
    have h2_mem : 2 ∈ Finset.Icc 1 (v - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨2, ?_, le_rfl, by omega⟩
    rw [mem_bdOptimalKSet_iff hv2 hε h2_mem]
    refine ⟨?_, fun _ ↦ hε_le⟩
    rw [hε_eq]
    exact bdThreshold_antitone_on v 1 2 le_rfl (by omega) (by omega)

/-! ### ULDP objective functions $M_1, M_2, M_3, M(\alpha, t)$ and derivative $F(\alpha, t)$ -/

/-- Weighted denominator sum in $M_1(\alpha, t)$:
$\sum_{k=1}^v t_k \frac{k(v - k)}{(\alpha k (e^\epsilon - 1) + v)(k e^\epsilon + v - k)}$. -/
noncomputable def uldpDenom1 (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ∑ i : Fin v, t i * (((i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ))) /
    ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
      ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ))))

/-- Definitional equality for `uldpDenom1`. -/
theorem uldpDenom1_def (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpDenom1 v ε α t =
      ∑ i : Fin v, t i * (((i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ))) /
        ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
          ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ)))) :=
  rfl

/-- Weighted denominator sum in $M_2(\alpha, t)$:
$\sum_{k=1}^v t_k \frac{k}{k e^\epsilon + v - k}$. -/
noncomputable def uldpDenom2 (v : ℕ) (ε : ℝ) (t : Fin v → ℝ) : ℝ :=
  ∑ i : Fin v, t i * ((i.1 + 1 : ℝ) /
    ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ)))

/-- Definitional equality for `uldpDenom2`. -/
theorem uldpDenom2_def (v : ℕ) (ε : ℝ) (t : Fin v → ℝ) :
    uldpDenom2 v ε t =
      ∑ i : Fin v, t i * ((i.1 + 1 : ℝ) /
        ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ))) :=
  rfl

/-- Weighted denominator sum in $M_3(\alpha, t)$:
$\sum_{k=1}^v t_k \frac{k}{\alpha k (e^\epsilon - 1) + v}$. -/
noncomputable def uldpDenom3 (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ∑ i : Fin v, t i * ((i.1 + 1 : ℝ) /
    (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)))

/-- Definitional equality for `uldpDenom3`. -/
theorem uldpDenom3_def (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpDenom3 v ε α t =
      ∑ i : Fin v, t i * ((i.1 + 1 : ℝ) /
        (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ))) :=
  rfl

/-- First subspace CRLB component $M_1(\alpha, t)$ (equal to $0$ when $v = 1$). -/
noncomputable def uldpM1 (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  if v = 1 then 0
  else (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α t)

/-- Definitional equality for `uldpM1`. -/
theorem uldpM1_def (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpM1 v ε α t =
      if v = 1 then 0
      else (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α t) :=
  rfl

/-- Second subspace CRLB component $M_2(\alpha, t)$. -/
noncomputable def uldpM2 (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ((w - v - 1 : ℝ) * (1 - α)) / ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t)

/-- Definitional equality for `uldpM2`. -/
theorem uldpM2_def (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpM2 w v ε α t =
      ((w - v - 1 : ℝ) * (1 - α)) / ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t) :=
  rfl

/-- Third subspace CRLB component $M_3(\alpha, t)$. -/
noncomputable def uldpM3 (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ((w : ℝ) * (1 - α)) / ((v : ℝ) * (w - v : ℝ) * (Real.exp ε - 1) * uldpDenom3 v ε α t)

/-- Definitional equality for `uldpM3`. -/
theorem uldpM3_def (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpM3 w v ε α t =
      ((w : ℝ) * (1 - α)) / ((v : ℝ) * (w - v : ℝ) * (Real.exp ε - 1) * uldpDenom3 v ε α t) :=
  rfl

/-- Total finite-valued ULDP objective $M(\alpha, t) = M_1(\alpha, t) + M_2(\alpha, t) +
M_3(\alpha, t)$. -/
noncomputable def uldpObjective (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  uldpM1 v ε α t + uldpM2 w v ε α t + uldpM3 w v ε α t

/-- Definitional equality for `uldpObjective`. -/
theorem uldpObjective_def (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpObjective w v ε α t = uldpM1 v ε α t + uldpM2 w v ε α t + uldpM3 w v ε α t :=
  rfl

/-- Extended-nonnegative-real ULDP objective $M(\alpha, t) \in [0, \infty]$ taking the value
$\top$ when $v \ge 2$ and $t = \delta^{(v; v)}$. -/
noncomputable def uldpObjectiveENNReal (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ≥0∞ := by
  classical
  exact if (∃ h : 2 ≤ v, t = simplexPointMass v ⟨v - 1, by omega⟩) then ⊤
    else ENNReal.ofReal (uldpObjective w v ε α t)

/-- Definitional unfolding of `uldpObjectiveENNReal` away from the boundary point mass
$\delta^{(v; v)}$ ($v \ge 2$). -/
theorem uldpObjectiveENNReal_of_ne (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ)
    (ht : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩) :
    uldpObjectiveENNReal w v ε α t = ENNReal.ofReal (uldpObjective w v ε α t) := by
  classical
  unfold uldpObjectiveENNReal
  rw [ite_eq_right_iff]
  rintro ⟨h, hteq⟩
  exact False.elim (ht h hteq)

/-- At $t = \delta^{(v; v)}$ for $v \ge 2$, `uldpObjectiveENNReal` evaluates to $\top$. -/
theorem uldpObjectiveENNReal_pointMass_last (w v : ℕ) (ε α : ℝ) (hv : 2 ≤ v) :
    uldpObjectiveENNReal w v ε α (simplexPointMass v ⟨v - 1, by omega⟩) = ⊤ := by
  classical
  unfold uldpObjectiveENNReal
  rw [ite_eq_left_iff]
  intro h
  exact False.elim (h ⟨hv, rfl⟩)

/-- Positivity of the factor $\alpha (i + 1) (e^\epsilon - 1) + v$ for $\alpha \ge 0$ and
$\epsilon > 0$. -/
private theorem alpha_factor_pos {v : ℕ} (i : Fin v) {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) :
    0 < α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have h1 : 0 ≤ α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) := by positivity
  linarith

/-- Positivity of the factor $(i + 1) e^\epsilon + v - (i + 1)$ for $\epsilon > 0$. -/
private theorem exp_factor_pos {v : ℕ} (i : Fin v) {ε : ℝ} (hε : 0 < ε) :
    0 < (i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ) := by
  have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hle : (i.1 + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast i.2
  have hi_pos : (0 : ℝ) < (i.1 + 1 : ℝ) := by positivity
  nlinarith

/-- Nonnegativity of `uldpDenom1 v ε α t` for $t \in \Delta_v$, $\epsilon > 0$, and
$\alpha \ge 0$. -/
theorem uldpDenom1_nonneg {v : ℕ} {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα : 0 ≤ α) :
    0 ≤ uldpDenom1 v ε α t := by
  rw [uldpDenom1_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hti : 0 ≤ t i := ht.nonneg i
  have hle : (i.1 + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast i.2
  have h1 := alpha_factor_pos i hε hα
  have h2 := exp_factor_pos i hε
  exact mul_nonneg hti (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))

/-- Vanishing characterization of `uldpDenom1 v ε α t` on the standard simplex $\Delta_v$: for
$v \ge 1$, $\epsilon > 0$, $\alpha \ge 0$, and $t \in \Delta_v$, `uldpDenom1 v ε α t = 0` if and
only if $t = \delta^{(v; v)}$. -/
theorem uldpDenom1_eq_zero_iff {v : ℕ} (hv : 1 ≤ v) {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα : 0 ≤ α) :
    uldpDenom1 v ε α t = 0 ↔ t = simplexPointMass v ⟨v - 1, by omega⟩ := by
  rw [uldpDenom1_def]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin v)),
      0 ≤ t i * (((i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ))) /
        ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
          ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ)))) := by
    intro i _
    have hti : 0 ≤ t i := ht.nonneg i
    have hle : (i.1 + 1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast i.2
    have h1 := alpha_factor_pos i hε hα
    have h2 := exp_factor_pos i hε
    exact mul_nonneg hti (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  let ilast : Fin v := ⟨v - 1, by omega⟩
  constructor
  · intro hzero
    have h0 : ∀ i : Fin v, i ≠ ilast → t i = 0 := by
      intro i hi
      have hlt : i.1 + 1 < v := by
        have : i.1 ≠ v - 1 := fun h ↦ hi (Fin.ext h)
        omega
      have hvk_pos : (0 : ℝ) < (v : ℝ) - (i.1 + 1 : ℝ) := by
        have : (i.1 + 1 : ℝ) < (v : ℝ) := by exact_mod_cast hlt
        linarith
      have h1 := alpha_factor_pos i hε hα
      have h2 := exp_factor_pos i hε
      have hfrac_pos : 0 < (((i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ))) /
          ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
            ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ)))) := by positivity
      rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hti | hfrac
      · exact hti
      · linarith
    refine eq_simplexPointMass_of_apply_eq_one ht ?_
    have hsum := Finset.add_sum_erase Finset.univ t (Finset.mem_univ ilast)
    have herase : (∑ i ∈ Finset.univ.erase ilast, t i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ h0 i (Finset.mem_erase.mp hi).1
    linarith [ht.sum_eq_one]
  · rintro rfl i _
    simp only [simplexPointMass_apply]
    split_ifs with hi
    · subst hi
      have hsub : ((v : ℝ) - ((ilast.1 : ℝ) + 1)) = 0 := by
        simp only [ilast]
        rw [Nat.cast_sub hv]
        ring
      rw [hsub]
      ring
    · ring

/-- Strict positivity characterization of `uldpDenom1 v ε α t` on $\Delta_v$: for $v \ge 2$,
$\epsilon > 0$, $\alpha \ge 0$, and $t \in \Delta_v$, `0 < uldpDenom1 v ε α t` if and only if
$t \ne \delta^{(v; v)}$. -/
theorem uldpDenom1_pos_iff {v : ℕ} (hv : 2 ≤ v) {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα : 0 ≤ α) :
    0 < uldpDenom1 v ε α t ↔ t ≠ simplexPointMass v ⟨v - 1, by omega⟩ := by
  rw [(uldpDenom1_nonneg ht hε hα).lt_iff_ne', ne_eq,
    uldpDenom1_eq_zero_iff (by omega) ht hε hα]

/-- Strict positivity of `uldpDenom2 v ε t` for $\epsilon > 0$ and $t \in \Delta_v$. -/
theorem uldpDenom2_pos {v : ℕ} {ε : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) :
    0 < uldpDenom2 v ε t := by
  rw [uldpDenom2_def]
  have hne : ∃ i ∈ (Finset.univ : Finset (Fin v)), 0 < t i := by
    by_contra! h
    have h0 : (∑ i : Fin v, t i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (ht.nonneg i)
    linarith [ht.sum_eq_one]
  obtain ⟨i₀, hi₀, hti₀⟩ := hne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · have h2 := exp_factor_pos i hε
    exact mul_nonneg (ht.nonneg i) (by positivity)
  · have h2 := exp_factor_pos i₀ hε
    exact mul_pos hti₀ (by positivity)

/-- Strict positivity of `uldpDenom3 v ε α t` for $\epsilon > 0$, $\alpha \ge 0$, and
$t \in \Delta_v$. -/
theorem uldpDenom3_pos {v : ℕ} {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα : 0 ≤ α) :
    0 < uldpDenom3 v ε α t := by
  rw [uldpDenom3_def]
  have hne : ∃ i ∈ (Finset.univ : Finset (Fin v)), 0 < t i := by
    by_contra! h
    have h0 : (∑ i : Fin v, t i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (ht.nonneg i)
    linarith [ht.sum_eq_one]
  obtain ⟨i₀, hi₀, hti₀⟩ := hne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · have h1 := alpha_factor_pos i hε hα
    exact mul_nonneg (ht.nonneg i) (by positivity)
  · have h1 := alpha_factor_pos i₀ hε hα
    exact mul_pos hti₀ (by positivity)

/-- Nonnegativity of `uldpObjective w v ε α t` for $w > v \ge 1$, $\epsilon > 0$,
$\alpha \in [0, 1]$, and $t \in \Delta_v$. -/
theorem uldpObjective_nonneg {w v : ℕ} (hwv : v < w) {ε α : ℝ} {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) (hε : 0 < ε) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ uldpObjective w v ε α t := by
  rcases hα with ⟨hα0, hα1⟩
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hwv_pos : (0 : ℝ) < (w - v : ℝ) := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hwv
    linarith
  have hwv1_nonneg : (0 : ℝ) ≤ (w - v - 1 : ℝ) := by
    have : (v : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hwv
    linarith
  have h1α : 0 ≤ 1 - α := by linarith
  have hM1 : 0 ≤ uldpM1 v ε α t := by
    rw [uldpM1_def]
    split_ifs
    · exact le_rfl
    · have hd1 := uldpDenom1_nonneg ht hε hα0
      positivity
  have hM2 : 0 ≤ uldpM2 w v ε α t := by
    rw [uldpM2_def]
    have hd2 : 0 ≤ uldpDenom2 v ε t := (uldpDenom2_pos ht hε).le
    positivity
  have hM3 : 0 ≤ uldpM3 w v ε α t := by
    rw [uldpM3_def]
    have hd3 : 0 ≤ uldpDenom3 v ε α t := (uldpDenom3_pos ht hε hα0).le
    positivity
  rw [uldpObjective_def]
  linarith

/-- Explicit $\alpha$-derivative of `uldpDenom1 v ε α t`. -/
noncomputable def uldpDenom1Deriv (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ∑ i : Fin v, -(t i * ((i.1 + 1 : ℝ) ^ 2 * ((v : ℝ) - (i.1 + 1 : ℝ)) * (Real.exp ε - 1)) /
    ((α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2 *
      ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ))))

/-- Explicit $\alpha$-derivative of `uldpDenom3 v ε α t`. -/
noncomputable def uldpDenom3Deriv (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  ∑ i : Fin v, -(t i * ((i.1 + 1 : ℝ) ^ 2 * (Real.exp ε - 1)) /
    (α * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) ^ 2)

/-- Closed-form $\alpha$-derivative formula for `uldpM1 v ε α t`. -/
noncomputable def uldpM1Deriv (v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  if v = 1 then 0
  else -((v - 1 : ℝ) ^ 2 * uldpDenom1Deriv v ε α t) /
    ((v : ℝ) * (Real.exp ε - 1) ^ 2 * (uldpDenom1 v ε α t) ^ 2)

/-- Closed-form $\alpha$-derivative formula for `uldpM2 w v ε α t`. -/
noncomputable def uldpM2Deriv (w v : ℕ) (ε : ℝ) (t : Fin v → ℝ) : ℝ :=
  -(w - v - 1 : ℝ) / ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t)

/-- Closed-form $\alpha$-derivative formula for `uldpM3 w v ε α t`. -/
noncomputable def uldpM3Deriv (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  (-(w : ℝ) * uldpDenom3 v ε α t - (w : ℝ) * (1 - α) * uldpDenom3Deriv v ε α t) /
    ((v : ℝ) * (w - v : ℝ) * (Real.exp ε - 1) * (uldpDenom3 v ε α t) ^ 2)

/-- Closed-form $\alpha$-derivative formula for `uldpObjective w v ε α t`. -/
noncomputable def uldpObjectiveDerivFormula (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  uldpM1Deriv v ε α t + uldpM2Deriv w v ε t + uldpM3Deriv w v ε α t

/-- Partial derivative $F(\alpha, t) = \frac{\partial}{\partial \alpha} M(\alpha, t)$ of the ULDP
objective with respect to $\alpha$. -/
noncomputable def uldpObjectiveDeriv (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) : ℝ :=
  deriv (fun a ↦ uldpObjective w v ε a t) α

/-- Definitional equality for `uldpObjectiveDeriv`. -/
theorem uldpObjectiveDeriv_def (w v : ℕ) (ε α : ℝ) (t : Fin v → ℝ) :
    uldpObjectiveDeriv w v ε α t = deriv (fun a ↦ uldpObjective w v ε a t) α :=
  rfl

/-- `HasDerivAt` for `uldpDenom1` with respect to $\alpha$. -/
private theorem hasDerivAt_uldpDenom1 {v : ℕ} {ε α : ℝ} (t : Fin v → ℝ)
    (hε : 0 < ε) (hα : 0 ≤ α) :
    HasDerivAt (fun a ↦ uldpDenom1 v ε a t) (uldpDenom1Deriv v ε α t) α := by
  unfold uldpDenom1 uldpDenom1Deriv
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 := alpha_factor_pos i hε hα
  have h2 := exp_factor_pos i hε
  have hlin : HasDerivAt (fun a ↦ a * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ))
      ((i.1 + 1 : ℝ) * (Real.exp ε - 1)) α := by
    simpa using (((hasDerivAt_id α).mul_const (i.1 + 1 : ℝ)).mul_const
      (Real.exp ε - 1)).add_const (v : ℝ)
  have hden : HasDerivAt (fun a ↦ (a * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) *
      ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ)))
      (((i.1 + 1 : ℝ) * (Real.exp ε - 1)) *
        ((i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ))) α :=
    hlin.mul_const _
  have hdiv := ((hasDerivAt_const α ((i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ)))).div
    hden (by positivity)).const_mul (t i)
  convert hdiv using 1
  field_simp [h1.ne', h2.ne']
  ring

/-- `HasDerivAt` for `uldpDenom3` with respect to $\alpha$. -/
private theorem hasDerivAt_uldpDenom3 {v : ℕ} {ε α : ℝ} (t : Fin v → ℝ)
    (hε : 0 < ε) (hα : 0 ≤ α) :
    HasDerivAt (fun a ↦ uldpDenom3 v ε a t) (uldpDenom3Deriv v ε α t) α := by
  unfold uldpDenom3 uldpDenom3Deriv
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 := alpha_factor_pos i hε hα
  have hlin : HasDerivAt (fun a ↦ a * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ))
      ((i.1 + 1 : ℝ) * (Real.exp ε - 1)) α := by
    simpa using (((hasDerivAt_id α).mul_const (i.1 + 1 : ℝ)).mul_const
      (Real.exp ε - 1)).add_const (v : ℝ)
  have hdiv := ((hasDerivAt_const α (i.1 + 1 : ℝ)).div hlin h1.ne').const_mul (t i)
  convert hdiv using 1
  field_simp [h1.ne']
  ring

/-- **Closed-form $\alpha$-derivative of `uldpObjective`**: for $w > v \ge 1$, $\epsilon > 0$,
$\alpha \ge 0$, and $t \in \Delta_v$ (with $t \ne \delta^{(v; v)}$ if $v \ge 2$), the function
$a \mapsto M(a, t)$ has derivative `uldpObjectiveDerivFormula w v ε α t` at $\alpha$. -/
theorem hasDerivAt_uldpObjective {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε α : ℝ}
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    (hε : 0 < ε) (hα : 0 ≤ α) :
    HasDerivAt (fun a ↦ uldpObjective w v ε a t)
      (uldpObjectiveDerivFormula w v ε α t) α := by
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hwv_pos : (0 : ℝ) < (w - v : ℝ) := by
    have : (v : ℝ) < (w : ℝ) := by exact_mod_cast hwv
    linarith
  have hM1 : HasDerivAt (fun a ↦ uldpM1 v ε a t) (uldpM1Deriv v ε α t) α := by
    unfold uldpM1 uldpM1Deriv
    split_ifs with hv1
    · exact hasDerivAt_const α 0
    · have hv2 : 2 ≤ v := by omega
      have hd1_pos : 0 < uldpDenom1 v ε α t :=
        (uldpDenom1_pos_iff hv2 ht hε hα).mpr (ht_ne hv2)
      have hd1 := hasDerivAt_uldpDenom1 t hε hα
      have hden := hd1.const_mul ((v : ℝ) * (Real.exp ε - 1) ^ 2)
      have hdiv := (hasDerivAt_const α ((v - 1 : ℝ) ^ 2)).div hden (by positivity)
      convert hdiv using 1
      field_simp [hv_pos.ne', hexp.ne', hd1_pos.ne']
      ring
  have hM2 : HasDerivAt (fun a ↦ uldpM2 w v ε a t) (uldpM2Deriv w v ε t) α := by
    unfold uldpM2 uldpM2Deriv
    have hd2_pos := uldpDenom2_pos ht hε
    have h1 : HasDerivAt (fun a ↦ 1 - a) (-1) α := by
      simpa using (hasDerivAt_id α).const_sub 1
    have h2 := (h1.const_mul (w - v - 1 : ℝ)).div_const
      ((w - v : ℝ) * (Real.exp ε - 1) * uldpDenom2 v ε t)
    convert h2 using 1
    ring
  have hM3 : HasDerivAt (fun a ↦ uldpM3 w v ε a t) (uldpM3Deriv w v ε α t) α := by
    unfold uldpM3 uldpM3Deriv
    have hd3_pos := uldpDenom3_pos ht hε hα
    have hd3 := hasDerivAt_uldpDenom3 t hε hα
    have hnum : HasDerivAt (fun a ↦ (w : ℝ) * (1 - a)) (-(w : ℝ)) α := by
      have h1 : HasDerivAt (fun a ↦ 1 - a) (-1) α := by
        simpa using (hasDerivAt_id α).const_sub 1
      convert h1.const_mul (w : ℝ) using 1
      ring
    have hden := hd3.const_mul ((v : ℝ) * (w - v : ℝ) * (Real.exp ε - 1))
    have hdiv := hnum.div hden (by positivity)
    convert hdiv using 1
    field_simp [hv_pos.ne', hwv_pos.ne', hexp.ne', hd3_pos.ne']
  exact (hM1.add hM2).add hM3

/-- `uldpObjectiveDeriv` equals `uldpObjectiveDerivFormula` for $w > v \ge 1$, $\epsilon > 0$,
$\alpha \ge 0$, and $t \in \Delta_v$ ($t \ne \delta^{(v; v)}$ when $v \ge 2$). -/
theorem uldpObjectiveDeriv_eq_formula {w v : ℕ} (hv : 1 ≤ v) (hwv : v < w) {ε α : ℝ}
    {t : Fin v → ℝ} (ht : t ∈ probSimplex v)
    (ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩)
    (hε : 0 < ε) (hα : 0 ≤ α) :
    uldpObjectiveDeriv w v ε α t = uldpObjectiveDerivFormula w v ε α t :=
  (hasDerivAt_uldpObjective hv hwv ht ht_ne hε hα).deriv

end Papers.arxiv_2509_24173
