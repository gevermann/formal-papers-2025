module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.ThinRegimeModel
public import Papers.arxiv_2510_08134.ConsistencyTaylor
public import Papers.arxiv_2510_08134.CentralScheme
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Thin Regime ($\varepsilon \ll 1$) Scheme and Uniform Consistency (`arXiv:2510.08134`, Sec. 4.1)

Formalization of the second part of the Section 4.1 thin-regime consistency analysis
($\varepsilon \ll 1$, `\eqref{NCEl1}` vs `\eqref{CENEl1}` of `manuscript.tex`) from S. Sahu,
E. Macca, and R. Samala, *Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with
Relaxed Source Term* (`arXiv:2510.08134`), under standard Lean axioms: the scalar thin-regime
predictor–corrector step (`jinXinThinUPred`,
`jinXinThinUxPred`, `jinXinThinVPred`, `jinXinThinCorrector`, `jinXinThinStep`), its bridges to
`IsCsEbt2ScalarCorrector` and `conservativeUpdate`, its product-filter Taylor expansion
`\eqref{NCEl1}`, uniform $\mathcal{O}(\Delta x^3 + \varepsilon^2 + |\varepsilon| \Delta x^2)$
consistency against any jointly $C^4$ family of `IsJinXinThinSolution` solutions, and concrete
realization on `thinViscousWave` with `minmodGridSlope`.

## Main declarations

- **Thin-regime predictor–corrector scheme & bridges (`\eqref{NCEl1}`)**:
  `jinXinThinUPred`, `jinXinThinUxPred`, `jinXinThinVPred`, `jinXinThinCorrector`,
  `jinXinThinStep`, `isCsEbt2ScalarCorrector_thin_iff`, `jinXinThinCorrector_eq_conservativeUpdate`,
  `jinXinThinCorrector_lam_eq`.
- **Uniform product-filter consistency & `thinViscousWave` instantiation**:
  `jinXinThin_scheme_prod_isBigO`, `jinXinThin_consistency_prod_isBigO`,
  `jinXinThin_consistency_thinViscousWave`, `jinXinThin_consistency_thinViscousWave_pi_div_four`.

## Source correspondence

- `manuscript.tex`:
  - Section 4.1 (`\eqref{NCEl1}`): `jinXinThinUPred`, `jinXinThinUxPred`,
    `jinXinThinVPred`, `jinXinThinCorrector`, `jinXinThinStep`,
    `isCsEbt2ScalarCorrector_thin_iff`, `jinXinThinCorrector_eq_conservativeUpdate`,
    `jinXinThinCorrector_lam_eq`, `jinXinThin_scheme_prod_isBigO`.
  - Section 4.1 (`\eqref{NCEl1}` minus `\eqref{CENEl1}`):
    `jinXinThin_consistency_prod_isBigO`, `jinXinThin_consistency_thinViscousWave`,
    `jinXinThin_consistency_thinViscousWave_pi_div_four`.
-/

public section

namespace Papers.arxiv_2510_08134
noncomputable section

open Filter Set NumericalAnalysis.FiniteVolume
open scoped Asymptotics Topology

/-! ### Thin-Regime Predictor–Corrector Scheme and Uniform Consistency (`\eqref{NCEl1}`) -/

section ThinScheme

/-- Thin-regime predictor `uPred = u + (dt / 2) * (-a * (u' / dx) + ε * (1 - a^2) * uxx)`. -/
def jinXinThinUPred (a ε dt dx u u' uxx : ℝ) : ℝ :=
  u + (dt / 2) * (-a * (u' / dx) + ε * (1 - a ^ 2) * uxx)

/-- Thin-regime spatial-derivative predictor `uxPred = ux + (dt / 2) * (-a * uxx)`. -/
def jinXinThinUxPred (a dt ux uxx : ℝ) : ℝ := ux + (dt / 2) * (-a * uxx)

/-- Thin-regime predicted closure flux `vPred = a * uPred - ε * (1 - a^2) * uxPred`. -/
def jinXinThinVPred (a ε uPred uxPred : ℝ) : ℝ := a * uPred - ε * (1 - a ^ 2) * uxPred

/-- Thin-regime Nessyahu–Tadmor staggered corrector step. -/
def jinXinThinCorrector (lam uL uR uL' uR' vPredL vPredR : ℝ) : ℝ :=
  (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - lam * (vPredR - vPredL)

/-- Full scalar thin-regime predictor–corrector step on spatial slice `u`. -/
def jinXinThinStep (a ε lam dx : ℝ) (u uPrime : ℝ → ℝ) (x : ℝ) : ℝ :=
  let ux := deriv u; let uxx := iteratedDeriv 2 u
  jinXinThinCorrector lam (u (x - dx / 2)) (u (x + dx / 2))
    (uPrime (x - dx / 2)) (uPrime (x + dx / 2))
    (jinXinThinVPred a ε
      (jinXinThinUPred a ε (lam * dx) dx (u (x - dx / 2))
        (uPrime (x - dx / 2)) (uxx (x - dx / 2)))
      (jinXinThinUxPred a (lam * dx) (ux (x - dx / 2)) (uxx (x - dx / 2))))
    (jinXinThinVPred a ε
      (jinXinThinUPred a ε (lam * dx) dx (u (x + dx / 2))
        (uPrime (x + dx / 2)) (uxx (x + dx / 2)))
      (jinXinThinUxPred a (lam * dx) (ux (x + dx / 2)) (uxx (x + dx / 2))))

section
variable (a ε dt dx lam u u' ux uxx uPred uxPred uL uR uL' uR' vPredL vPredR c v x : ℝ)
  (uFn uPrime : ℝ → ℝ)
theorem jinXinThinUPred_def : jinXinThinUPred a ε dt dx u u' uxx =
    u + (dt / 2) * (-a * (u' / dx) + ε * (1 - a ^ 2) * uxx) := by rfl
@[simp, grind =] theorem jinXinThinUPred_zero_dt : jinXinThinUPred a ε 0 dx u u' uxx = u := by
  simp [jinXinThinUPred_def]
theorem jinXinThinUxPred_def : jinXinThinUxPred a dt ux uxx = ux + (dt / 2) * (-a * uxx) := by rfl
@[simp, grind =] theorem jinXinThinUxPred_zero_dt : jinXinThinUxPred a 0 ux uxx = ux := by
  simp [jinXinThinUxPred_def]
theorem jinXinThinVPred_def :
    jinXinThinVPred a ε uPred uxPred = a * uPred - ε * (1 - a ^ 2) * uxPred := by rfl
theorem jinXinThinCorrector_def : jinXinThinCorrector lam uL uR uL' uR' vPredL vPredR =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - lam * (vPredR - vPredL) := by rfl
@[simp, grind =] theorem jinXinThinCorrector_const : jinXinThinCorrector lam c c 0 0 v v = c := by
  simp [jinXinThinCorrector_def]; ring
theorem jinXinThinStep_def : jinXinThinStep a ε lam dx uFn uPrime x =
    let ux := deriv uFn; let uxx := iteratedDeriv 2 uFn
    jinXinThinCorrector lam (uFn (x - dx / 2)) (uFn (x + dx / 2))
      (uPrime (x - dx / 2)) (uPrime (x + dx / 2))
      (jinXinThinVPred a ε (jinXinThinUPred a ε (lam * dx) dx (uFn (x - dx / 2))
        (uPrime (x - dx / 2)) (uxx (x - dx / 2)))
        (jinXinThinUxPred a (lam * dx) (ux (x - dx / 2)) (uxx (x - dx / 2))))
      (jinXinThinVPred a ε (jinXinThinUPred a ε (lam * dx) dx (uFn (x + dx / 2))
        (uPrime (x + dx / 2)) (uxx (x + dx / 2)))
        (jinXinThinUxPred a (lam * dx) (ux (x + dx / 2)) (uxx (x + dx / 2)))) := by rfl
end

/-- Equivalence between `IsCsEbt2ScalarCorrector` (`f = id`, `g = 0`, `dg = 0`, `dt = lam * dx`)
and the scalar thin-regime corrector `jinXinThinCorrector`. -/
theorem isCsEbt2ScalarCorrector_thin_iff (ε lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (uL uR uL' uR' vPredL vPredR uNext : ℝ) :
    IsCsEbt2ScalarCorrector id 0 0 ε (lam * dx) dx uL uR uL' uR' vPredL vPredR uNext ↔
      uNext = jinXinThinCorrector lam uL uR uL' uR' vPredL vPredR := by
  rw [isCsEbt2ScalarCorrector_iff, jinXinThinCorrector_def, csEbt2SourceApprox_def]
  simp only [id_eq, Pi.zero_apply, mul_div_assoc, div_self hdx, mul_one]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Bridge between `jinXinThinCorrector` (`lam = dt / dx`) and `conservativeUpdate` on `ℤ`. -/
theorem jinXinThinCorrector_eq_conservativeUpdate (dt dx : ℝ) (u u' vPred : ℤ → ℝ) (i : ℤ) :
    jinXinThinCorrector (dt / dx) (u i) (u (i + 1)) (u' i) (u' (i + 1))
        (vPred i) (vPred (i + 1)) =
      conservativeUpdate dt dx
        (fun j ↦ (1 / 2) * (u j + u (j + 1)) + (1 / 8) * (u' j - u' (j + 1)))
        (fun j ↦ vPred (j + 1)) i := by
  rw [jinXinThinCorrector_def, conservativeUpdate_def, smul_eq_mul, show i - 1 + 1 = i by omega]

/-- Exact algebraic reduction of the thin-regime predictor–corrector step with `dt = lam * dx`. -/
theorem jinXinThinCorrector_lam_eq (a ε lam : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (uL uR uL' uR' uxL uxR uxxL uxxR : ℝ) :
    jinXinThinCorrector lam uL uR uL' uR'
        (jinXinThinVPred a ε (jinXinThinUPred a ε (lam * dx) dx uL uL' uxxL)
          (jinXinThinUxPred a (lam * dx) uxL uxxL))
        (jinXinThinVPred a ε (jinXinThinUPred a ε (lam * dx) dx uR uR' uxxR)
          (jinXinThinUxPred a (lam * dx) uxR uxxR)) =
      (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - a * lam * (uR - uL) +
        (1 / 2) * a ^ 2 * lam ^ 2 * (uR' - uL') +
        ε * (1 - a ^ 2) * lam * (uxR - uxL) -
        ε * a * (1 - a ^ 2) * lam ^ 2 * dx * (uxxR - uxxL) := by
  rw [jinXinThinCorrector_def, jinXinThinVPred_def, jinXinThinVPred_def,
    jinXinThinUPred_def, jinXinThinUPred_def, jinXinThinUxPred_def, jinXinThinUxPred_def]
  field_simp [hdx]; ring

/-- Uniform product-filter numerical Taylor expansion of `jinXinThinStep` for any jointly `C^4`
family `U (ε, ·)` as `(dx, ε) → 𝓝[>] 0 ×ˢ 𝓝 0`. -/
theorem jinXinThin_scheme_prod_isBigO (a lam : ℝ) {U : ℝ × (ℝ × ℝ) → ℝ} (hU : ContDiff ℝ 4 U)
    (t x : ℝ) {A : ℝ → ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ → ℝ}
    (hAp : (fun p : ℝ × ℝ ↦ (A p.2 (x + (1 / 2) * p.1) - A p.2 x) * p.1)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hAm : (fun p : ℝ × ℝ ↦ (A p.2 (x - (1 / 2) * p.1) - A p.2 x) * p.1)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hp : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x + p.1 / 2) / p.1 -
      (deriv (fun y ↦ U (p.2, (t, y))) (x + p.1 / 2) + A p.2 (x + p.1 / 2) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hm : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x - p.1 / 2) / p.1 -
      (deriv (fun y ↦ U (p.2, (t, y))) (x - p.1 / 2) + A p.2 (x - p.1 / 2) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2)) :
    (fun p : ℝ × ℝ ↦
      let u := fun y ↦ U (p.2, (t, y))
      jinXinThinStep a p.2 lam p.1 u (uPrime p.2 p.1) x -
        thinExactCKExpr a p.2 (lam * p.1) (u x) (deriv u x)
          (iteratedDeriv 2 u x) (iteratedDeriv 3 u x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) := by
  let Fx : ℝ × ℝ → ℝ := fun q ↦ U (q.1, (t, q.2))
  have hFx : ContDiff ℝ 4 Fx := hU.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hFx_t : ∀ c : ℝ, (fun p : ℝ × ℝ ↦
      Fx (p.2, x + c * p.1) - (Fx (p.2, x) + c * deriv (fun y ↦ Fx (p.2, y)) x * p.1 +
        (1 / 2) * c ^ 2 * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x * p.1 ^ 2))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3) := fun c ↦
    (uniform_taylor_shift_prod (hFx.of_le (by norm_num)) x c).congr_left fun p ↦ by
      simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one]; ring
  have hRp := (hFx_t (1 / 2)).congr_left fun p ↦ by
    rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring]
  have hRm := (hFx_t (-(1 / 2))).congr_left fun p ↦ by
    rw [show x + -(1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring]
  have hFk_t : ∀ (k : ℕ), ContDiff ℝ 2 ((dirDeriv (0, 1))^[k] Fx) → k ≤ 4 → ∀ c : ℝ,
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ Fx (p.2, y)) (x + c * p.1) -
        (iteratedDeriv k (fun y ↦ Fx (p.2, y)) x +
          c * iteratedDeriv (k + 1) (fun y ↦ Fx (p.2, y)) x * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) := fun k hFk hk4 c ↦
    (uniform_taylor_shift_prod hFk x c).congr_left fun p ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      have hdk : ∀ z, (dirDeriv (0, 1))^[k] Fx (p.2, z) = iteratedDeriv k (fun y ↦ Fx (p.2, y)) z :=
        fun z ↦ (iteratedDeriv_slice_snd k (hFx.of_le (by exact_mod_cast hk4)) p.2 z).symm
      simp_rw [hdk]; rw [← iteratedDeriv_succ]; ring
  have hF1_t : ∀ c : ℝ, (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Fx (p.2, y)) (x + c * p.1) -
      (deriv (fun y ↦ Fx (p.2, y)) x + c * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) := fun c ↦
    (hFk_t 1 (contDiff_dirDeriv_iterate (n := 2) (0, 1) 1 (hFx.of_le (by norm_num)))
      (by norm_num) c).congr_left fun _ ↦ by simp only [iteratedDeriv_one]
  have hF2_t := hFk_t 2 (contDiff_dirDeriv_iterate (n := 2) (0, 1) 2 hFx) (by norm_num)
  have hspR : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x + p.1 / 2) / p.1 -
      (deriv (fun y ↦ Fx (p.2, y)) x +
        (A p.2 x + (1 / 2) * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) :=
    ((hp.add ((hF1_t (1 / 2)).congr_left fun p ↦ by
        rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring])).add
      (hAp.congr_left fun p ↦ by
        rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring])).congr_left fun p ↦ by
      dsimp only [Fx]; ring
  have hspL : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x - p.1 / 2) / p.1 -
      (deriv (fun y ↦ Fx (p.2, y)) x +
        (A p.2 x - (1 / 2) * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) :=
    ((hm.add ((hF1_t (-(1 / 2))).congr_left fun p ↦ by
        rw [show x + -(1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring])).add
      (hAm.congr_left fun p ↦ by
        rw [show x - (1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring])).congr_left fun p ↦ by
      dsimp only [Fx]; ring
  have hmid : (fun p : ℝ × ℝ ↦ (1 / 2) * (Fx (p.2, x - p.1 / 2) + Fx (p.2, x + p.1 / 2)) +
      (1 / 8) * (uPrime p.2 p.1 (x - p.1 / 2) - uPrime p.2 p.1 (x + p.1 / 2)) - Fx (p.2, x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3) := by
    refine (((hRm.add hRp).const_mul_left (1 / 2 : ℝ)).add
      ((isBigO_prod_mul_dx (hspL.sub hspR)).const_mul_left (1 / 8 : ℝ))).congr'
      ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hp0 : 0 < p.1)
    field_simp [hp0.ne']; ring
  have hcd : (fun p : ℝ × ℝ ↦ -a * lam * (Fx (p.2, x + p.1 / 2) - Fx (p.2, x - p.1 / 2)) -
      (-a * lam * p.1 * deriv (fun y ↦ Fx (p.2, y)) x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3) :=
    ((hRp.sub hRm).const_mul_left (-a * lam)).congr_left fun _ ↦ by ring
  have hsd : (fun p : ℝ × ℝ ↦
      (1 / 2) * a ^ 2 * lam ^ 2 * (uPrime p.2 p.1 (x + p.1 / 2) - uPrime p.2 p.1 (x - p.1 / 2)) -
        (1 / 2) * a ^ 2 * lam ^ 2 * p.1 ^ 2 * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3) := by
    refine ((isBigO_prod_mul_dx (hspR.sub hspL)).const_mul_left
      ((1 / 2) * a ^ 2 * lam ^ 2)).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hp0 : 0 < p.1)
    field_simp [hp0.ne']; ring
  have hux_diff : (fun p : ℝ × ℝ ↦ p.2 * ((1 - a ^ 2) * lam *
      ((deriv (fun y ↦ Fx (p.2, y)) (x + p.1 / 2) - deriv (fun y ↦ Fx (p.2, y)) (x - p.1 / 2)) -
        p.1 * iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) x)))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ |p.2| * p.1 ^ 2) :=
    isBigO_prod_mul_eps ((((hF1_t (1 / 2)).congr_left fun p ↦ by
      rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring]).sub
      ((hF1_t (-(1 / 2))).congr_left fun p ↦ by
        rw [show x + -(1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring])).const_mul_left
      ((1 - a ^ 2) * lam) |>.congr_left fun _ ↦ by ring)
  have huxx_diff : (fun p : ℝ × ℝ ↦ p.2 * (-a * (1 - a ^ 2) * lam ^ 2 * p.1 *
      ((iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) (x + p.1 / 2) -
          iteratedDeriv 2 (fun y ↦ Fx (p.2, y)) (x - p.1 / 2)) -
        p.1 * iteratedDeriv 3 (fun y ↦ Fx (p.2, y)) x)))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ |p.2| * p.1 ^ 2) := by
    have hmul := (isBigO_prod_mul_dx (((hF2_t (1 / 2)).congr_left fun p ↦ by
        rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring]).sub
      ((hF2_t (-(1 / 2))).congr_left fun p ↦ by
        rw [show x + -(1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring]))).const_mul_left
      (-a * (1 - a ^ 2) * lam ^ 2)
    have hsub : (fun p : ℝ × ℝ ↦ p.1 ^ 3) =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT one_pos)] with p (hp : p.1 ∈ Ioo 0 1)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hp.1.le 3), abs_of_nonneg (sq_nonneg p.1)]
      nlinarith [hp.1, hp.2, sq_nonneg p.1]
    exact (isBigO_prod_mul_eps (hmul.trans hsub)).congr_left fun _ ↦ by ring
  refine ((isBigO_prod_to_thin (Or.inl ((hmid.add hcd).add hsd))).add
    (isBigO_prod_to_thin (Or.inr (Or.inr (hux_diff.add huxx_diff))))).congr'
    ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p (hpos : 0 < p.1)
  dsimp only; rw [jinXinThinStep_def]; dsimp only
  rw [jinXinThinCorrector_lam_eq a p.2 lam hpos.ne', thinExactCKExpr_def]; dsimp only [Fx]; ring

/-- Uniform second-order consistency of `jinXinThinStep` against any jointly `C^4` family of
`IsJinXinThinSolution` solutions as `(dx, ε) → 𝓝[>] 0 ×ˢ 𝓝 0`. -/
theorem jinXinThin_consistency_prod_isBigO (a lam : ℝ) {U : ℝ × (ℝ × ℝ) → ℝ} (hU : ContDiff ℝ 4 U)
    (hsol : ∀ᶠ ε in 𝓝 0, IsJinXinThinSolution a ε univ univ (fun q ↦ U (ε, q)))
    (t x : ℝ) {A : ℝ → ℝ → ℝ} {uPrime : ℝ → ℝ → ℝ → ℝ}
    (hAp : (fun p : ℝ × ℝ ↦ (A p.2 (x + (1 / 2) * p.1) - A p.2 x) * p.1)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hAm : (fun p : ℝ × ℝ ↦ (A p.2 (x - (1 / 2) * p.1) - A p.2 x) * p.1)
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hp : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x + p.1 / 2) / p.1 -
      (deriv (fun y ↦ U (p.2, (t, y))) (x + p.1 / 2) + A p.2 (x + p.1 / 2) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2))
    (hm : (fun p : ℝ × ℝ ↦ uPrime p.2 p.1 (x - p.1 / 2) / p.1 -
      (deriv (fun y ↦ U (p.2, (t, y))) (x - p.1 / 2) + A p.2 (x - p.1 / 2) * p.1))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2)) :
    (fun p : ℝ × ℝ ↦
      jinXinThinStep a p.2 lam p.1 (fun y ↦ U (p.2, (t, y))) (uPrime p.2 p.1) x -
        U (p.2, (t + lam * p.1, x)))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) :=
  ((jinXinThin_scheme_prod_isBigO a lam hU t x hAp hAm hp hm).sub
    (thin_cauchyKowalevski_prod_isBigO a lam hU hsol t x)).congr_left fun _ ↦ by dsimp only; ring

private lemma minmodGridSlope_thin_branch {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 3 F) {x : ℝ}
    (h1 : deriv (fun z ↦ F (0, z)) x ≠ 0) (h2 : iteratedDeriv 2 (fun z ↦ F (0, z)) x ≠ 0) :
    let d1 := deriv (fun z ↦ F (0, z)) x
    let d2 := iteratedDeriv 2 (fun z ↦ F (0, z)) x
    let A : ℝ → ℝ → ℝ := fun ε y ↦
      (if 0 < d1 * d2 then -(1 / 2) else 1 / 2) * iteratedDeriv 2 (fun z ↦ F (ε, z)) y
    ∀ c : ℝ,
      (fun p : ℝ × ℝ ↦ (A p.2 (x + c * p.1) - A p.2 x) * p.1)
        =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) ∧
      (fun p : ℝ × ℝ ↦ minmodGridSlope (fun z ↦ F (p.2, z)) p.1 (x + c * p.1) / p.1 -
          (deriv (fun z ↦ F (p.2, z)) (x + c * p.1) + A p.2 (x + c * p.1) * p.1))
        =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by
  intro d1 d2 A c; constructor
  · have hsh := (uniform_taylor_shift_prod
      (contDiff_dirDeriv_iterate (n := 1) (0, 1) 2 hF) x c).congr_left fun p ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDeriv_zero]
      have hd : ∀ z, (dirDeriv (0, 1))^[2] F (p.2, z) = iteratedDeriv 2 (fun s ↦ F (p.2, s)) z :=
        fun z ↦ (iteratedDeriv_slice_snd 2 (hF.of_le (by norm_num)) p.2 z).symm
      rw [hd, hd]
    exact (isBigO_prod_mul_dx (hsh.const_mul_left _)).congr_left fun p ↦ by dsimp [A]; ring
  · obtain ⟨M, hM0, hM⟩ := uniform_taylor_prod_bound (n := 2) hF x
    have hc1 : Continuous (dirDeriv (0, 1) F) := (contDiff_dirDeriv (n := 2) hF (0, 1)).continuous
    have hc2 : Continuous ((dirDeriv (0, 1))^[2] F) :=
      (contDiff_dirDeriv_iterate (n := 1) (0, 1) 2 hF).continuous
    have heq1 : dirDeriv (0, 1) F (0, x) = d1 := by
      rw [← Function.iterate_one (dirDeriv (0, 1)),
        ← iteratedDeriv_slice_snd 1 (hF.of_le (by norm_num)) 0 x, iteratedDeriv_one]
    have heq2 : (dirDeriv (0, 1))^[2] F (0, x) = d2 :=
      (iteratedDeriv_slice_snd 2 (hF.of_le (by norm_num)) 0 x).symm
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.mem_nhds_iff.mp
      (hc1.continuousAt (x := (0, x)) (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr h1))))
    obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.mem_nhds_iff.mp
      (hc2.continuousAt (x := (0, x)) (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr h2))))
    set δ := min (min δ₁ δ₂) 1; set r₁ := δ / (|c| + 1)
    have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
    set r₂ := (|d1| / 2) / ((3 / 2) * |d2| + M + 1); set r₃ := (|d2| / 2) / (2 * M + 1)
    have hrpos : 0 < min 1 (min r₁ (min r₂ r₃)) :=
      lt_min one_pos (lt_min (div_pos hδ0 (by positivity))
        (lt_min (div_pos (half_pos (abs_pos.mpr h1)) (by positivity))
          (div_pos (half_pos (abs_pos.mpr h2)) (by positivity))))
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [(tendsto_fst.eventually (Ioo_mem_nhdsGT hrpos)).and
      (tendsto_snd.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0))] with p ⟨hdx, heps⟩
    have hdx0 : 0 < p.1 := hdx.1; have hdx1 : p.1 ≤ 1 := (hdx.2.trans_le (min_le_left _ _)).le
    have hdxr1 : p.1 < r₁ := (hdx.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hdxr2 : p.1 < r₂ :=
      ((hdx.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hdxr3 : p.1 < r₃ :=
      ((hdx.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hcdx : |c * p.1| < δ := by
      rw [abs_mul, abs_of_pos hdx0]
      exact (mul_le_mul_of_nonneg_right (by linarith only) hdx0.le).trans_lt
        ((lt_div_iff₀' (by positivity)).mp hdxr1)
    set y := x + c * p.1
    have hp_raw := hM p.2 ⟨by linarith [heps.1, hδ1], by linarith [heps.2, hδ1]⟩ y
      ⟨by linarith [(abs_lt.mp hcdx).1, hδ1], by linarith [(abs_lt.mp hcdx).2, hδ1]⟩ p.1
      ⟨by linarith, hdx1⟩
    have hm_raw := hM p.2 ⟨by linarith [heps.1, hδ1], by linarith [heps.2, hδ1]⟩ y
      ⟨by linarith [(abs_lt.mp hcdx).1, hδ1], by linarith [(abs_lt.mp hcdx).2, hδ1]⟩ (-p.1)
      ⟨by linarith, by linarith⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      inv_one, pow_zero, pow_one, mul_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one]
      at hp_raw hm_raw
    rw [abs_of_pos hdx0] at hp_raw; rw [abs_neg, abs_of_pos hdx0] at hm_raw
    set ux := deriv (fun z ↦ F (p.2, z)) y; set uxx := iteratedDeriv 2 (fun z ↦ F (p.2, z)) y
    set fwd := (F (p.2, y + p.1) - F (p.2, y)) / p.1
    set bwd := (F (p.2, y) - F (p.2, y - p.1)) / p.1
    have hfwd_b : |fwd - (ux + (1 / 2) * uxx * p.1)| ≤ M * p.1 ^ 2 := by
      rw [show fwd - (ux + (1 / 2) * uxx * p.1) =
          (F (p.2, y + p.1) - (F (p.2, y) + p.1 * ux + 2⁻¹ * p.1 ^ 2 * uxx)) / p.1 by
        dsimp only [fwd]; field_simp [hdx0.ne']; ring, abs_div, abs_of_pos hdx0, div_le_iff₀ hdx0]
      exact hp_raw.trans_eq (by ring)
    have hbwd_b : |bwd - (ux - (1 / 2) * uxx * p.1)| ≤ M * p.1 ^ 2 := by
      rw [show bwd - (ux - (1 / 2) * uxx * p.1) =
          -(F (p.2, y + -p.1) - (F (p.2, y) + -p.1 * ux + 2⁻¹ * (-p.1) ^ 2 * uxx)) / p.1 by
        dsimp only [bwd]; rw [show y - p.1 = y + -p.1 by ring]; field_simp [hdx0.ne']; ring,
        abs_div, abs_neg, abs_of_pos hdx0, div_le_iff₀ hdx0]
      exact hm_raw.trans_eq (by ring)
    have hdist : dist (p.2, y) (0, x) < min δ₁ δ₂ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        show y - x = c * p.1 by ring]
      exact ⟨(abs_lt.mpr heps).trans_le (min_le_left _ _), hcdx.trans_le (min_le_left _ _)⟩
    have hy1 : |ux - d1| < |d1| / 2 := by
      have h1_eq : dirDeriv (0, 1) F (p.2, y) = ux := by
        rw [← Function.iterate_one (dirDeriv (0, 1)),
          ← iteratedDeriv_slice_snd 1 (hF.of_le (by norm_num)) p.2 y, iteratedDeriv_one]
      simpa [Real.dist_eq, heq1, h1_eq] using hb1 (hdist.trans_le (min_le_left _ _))
    have hy2 : |uxx - d2| < |d2| / 2 := by
      have h2_eq : (dirDeriv (0, 1))^[2] F (p.2, y) = uxx :=
        (iteratedDeriv_slice_snd 2 (hF.of_le (by norm_num)) p.2 y).symm
      have hb : dist ((dirDeriv (0, 1))^[2] F (p.2, y)) ((dirDeriv (0, 1))^[2] F (0, x)) <
          |d2| / 2 := hb2 (hdist.trans_le (min_le_right _ _))
      rwa [Real.dist_eq, heq2, h2_eq] at hb
    have huxx_abs : |uxx| ≤ (3 / 2) * |d2| := by linarith only [abs_sub_abs_le_abs_sub uxx d2, hy2]
    have herr_small : (1 / 2) * |uxx| * p.1 + M * p.1 ^ 2 < |d1| / 2 := by
      have hmul : ((3 / 2) * |d2| + M + 1) * p.1 < |d1| / 2 :=
        (lt_div_iff₀' (by positivity)).mp hdxr2
      have hsq : p.1 ^ 2 ≤ p.1 := by simpa [sq] using mul_le_mul_of_nonneg_left hdx1 hdx0.le
      nlinarith [abs_nonneg d2, huxx_abs, hM0]
    have hdiff_small : 2 * M * p.1 ^ 2 < (|d2| / 2) * p.1 := by
      have hmul : (2 * M + 1) * p.1 < |d2| / 2 := (lt_div_iff₀' (by positivity)).mp hdxr3
      nlinarith
    have hu2dx : |(1 / 2) * uxx * p.1| = (1 / 2) * |uxx| * p.1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hdx0]
    have hfc : |fwd - ux| ≤ (1 / 2) * |uxx| * p.1 + M * p.1 ^ 2 := by
      rw [show fwd - ux = (fwd - (ux + (1 / 2) * uxx * p.1)) + (1 / 2) * uxx * p.1 by ring]
      exact (abs_add_le _ _).trans (by rw [hu2dx]; linarith only [hfwd_b])
    have hbc : |bwd - ux| ≤ (1 / 2) * |uxx| * p.1 + M * p.1 ^ 2 := by
      rw [show bwd - ux = (bwd - (ux - (1 / 2) * uxx * p.1)) - (1 / 2) * uxx * p.1 by ring]
      exact (abs_sub _ _).trans (by rw [hu2dx]; linarith only [hbwd_b])
    have hgap : |fwd - bwd - uxx * p.1| ≤ 2 * M * p.1 ^ 2 := by
      rw [show fwd - bwd - uxx * p.1 =
        (fwd - (ux + (1 / 2) * uxx * p.1)) - (bwd - (ux - (1 / 2) * uxx * p.1)) by ring]
      exact (abs_sub _ _).trans (by linarith only [hfwd_b, hbwd_b])
    have hux_pos : 0 < d1 → 0 < fwd ∧ 0 < bwd := fun hp ↦ by
      rw [abs_of_pos hp] at hy1 herr_small
      exact ⟨by linarith [(abs_le.mp hfc).1, (abs_lt.mp hy1).1],
        by linarith [(abs_le.mp hbc).1, (abs_lt.mp hy1).1]⟩
    have hux_neg : d1 < 0 → fwd < 0 ∧ bwd < 0 := fun hn ↦ by
      rw [abs_of_neg hn] at hy1 herr_small
      exact ⟨by linarith [(abs_le.mp hfc).2, (abs_lt.mp hy1).2],
        by linarith [(abs_le.mp hbc).2, (abs_lt.mp hy1).2]⟩
    have hlt_pos : 0 < d2 → bwd < fwd := fun hp ↦ by
      have hgt : |d2| / 2 < uxx := by rw [abs_of_pos hp] at hy2 ⊢; linarith [(abs_lt.mp hy2).1]
      have hm := mul_lt_mul_of_pos_right hgt hdx0; linarith [(abs_le.mp hgap).1]
    have hlt_neg : d2 < 0 → fwd < bwd := fun hn ↦ by
      have hlt : uxx < -(|d2| / 2) := by rw [abs_of_neg hn] at hy2 ⊢; linarith [(abs_lt.mp hy2).2]
      have hm := mul_lt_mul_of_pos_right hlt hdx0; linarith [(abs_le.mp hgap).2]
    have hbr : minmodGridSlope (fun z ↦ F (p.2, z)) p.1 y / p.1 =
        if 0 < d1 * d2 then bwd else fwd := by
      rw [minmodGridSlope_def, ← minmod_div_of_pos hdx0]
      change minmod fwd bwd = if 0 < d1 * d2 then bwd else fwd
      rcases lt_or_gt_of_ne h1 with h1n | h1p <;> rcases lt_or_gt_of_ne h2 with h2n | h2p
      · obtain ⟨hf, hb⟩ := hux_neg h1n
        rw [minmod_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hb⟩ h, max_eq_right (hlt_neg h2n).le,
          ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos_of_neg_of_neg h1n h2n) h]
      · obtain ⟨hf, hb⟩ := hux_neg h1n
        rw [minmod_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hb⟩ h, max_eq_left (hlt_pos h2p).le,
          ite_eq_right_iff.mpr fun h ↦ absurd h (mul_neg_of_neg_of_pos h1n h2p).not_gt]
      · obtain ⟨hf, hb⟩ := hux_pos h1p
        rw [minmod_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hb⟩ h,
          min_eq_left (hlt_neg h2n).le,
          ite_eq_right_iff.mpr fun h ↦ absurd h (mul_neg_of_pos_of_neg h1p h2n).not_gt]
      · obtain ⟨hf, hb⟩ := hux_pos h1p
        rw [minmod_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hb⟩ h,
          min_eq_right (hlt_pos h2p).le, ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos h1p h2p) h]
    rw [hbr, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p.1)]
    by_cases hmul : 0 < d1 * d2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmul hn)]
      simpa [A, hmul, sub_eq_add_neg, neg_mul] using hbwd_b
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmul)]
      simpa [A, hmul] using hfwd_b

/-- Concrete thin-regime consistency instantiation on `thinViscousWave` with `minmodGridSlope`
at any `(t, x)` with `sin(x - a*t) ≠ 0`, `cos(x - a*t) ≠ 0`, uniformly as
`(dx, ε) → 𝓝[>] 0 ×ˢ 𝓝 0`. -/
theorem jinXinThin_consistency_thinViscousWave (a lam t x : ℝ)
    (hsin : Real.sin (x - a * t) ≠ 0) (hcos : Real.cos (x - a * t) ≠ 0) :
    (fun p : ℝ × ℝ ↦
      jinXinThinStep a p.2 lam p.1 (fun y ↦ thinViscousWave a p.2 (t, y))
        (minmodGridSlope (fun y ↦ thinViscousWave a p.2 (t, y)) p.1) x -
        thinViscousWave a p.2 (t + lam * p.1, x))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) := by
  let U : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ thinViscousWave a q.1 q.2
  have hU : ContDiff ℝ 4 U := (contDiff_thinViscousWave_joint a).of_le le_top
  let F : ℝ × ℝ → ℝ := fun q ↦ U (q.1, (t, q.2))
  have hF : ContDiff ℝ 3 F :=
    (hU.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hF0 : (fun z : ℝ ↦ F (0, z)) = fun z ↦ Real.cos (z - a * t) := by
    ext z; simp [F, U, thinViscousWave_def]
  have h1 : deriv (fun z ↦ F (0, z)) x ≠ 0 := by
    rw [hF0, (by simpa using ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).cos :
      HasDerivAt (fun z ↦ Real.cos (z - a * t)) (-Real.sin (x - a * t)) x).deriv]
    exact neg_ne_zero.mpr hsin
  have h2 : iteratedDeriv 2 (fun z ↦ F (0, z)) x ≠ 0 := by
    rw [hF0, iteratedDeriv_succ, iteratedDeriv_one, show
      deriv (fun z ↦ Real.cos (z - a * t)) = fun z ↦ -Real.sin (z - a * t) from funext fun z ↦
        (by simpa using ((hasDerivAt_id' z).fun_sub (hasDerivAt_const z (a * t))).cos :
          HasDerivAt _ (-Real.sin (z - a * t)) z).deriv,
      (by simpa using ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (a * t))).sin.fun_neg :
        HasDerivAt (fun z ↦ -Real.sin (z - a * t)) (-Real.cos (x - a * t)) x).deriv]
    exact neg_ne_zero.mpr hcos
  obtain ⟨hAp, hsp⟩ := minmodGridSlope_thin_branch hF h1 h2 (1 / 2)
  obtain ⟨hAm, hsm⟩ := minmodGridSlope_thin_branch hF h1 h2 (-(1 / 2))
  exact jinXinThin_consistency_prod_isBigO a lam hU
    (Filter.Eventually.of_forall fun ε ↦ isJinXinThinSolution_thinViscousWave a ε) t x
    (A := fun ε y ↦
      (if 0 < deriv (fun z ↦ F (0, z)) x * iteratedDeriv 2 (fun z ↦ F (0, z)) x then -(1 / 2)
      else 1 / 2) * iteratedDeriv 2 (fun z ↦ F (ε, z)) y)
    (uPrime := fun ε dx y ↦ minmodGridSlope (fun z ↦ U (ε, (t, z))) dx y) hAp
    (hAm.congr_left fun p ↦ by rw [show x - (1 / 2 : ℝ) * p.1 = x + -(1 / 2) * p.1 by ring])
    (hsp.congr_left fun p ↦ by rw [show x + (1 / 2 : ℝ) * p.1 = x + p.1 / 2 by ring])
    (hsm.congr_left fun p ↦ by rw [show x + -(1 / 2 : ℝ) * p.1 = x - p.1 / 2 by ring])

/-- Parameter-free concrete instantiation of `jinXinThin_consistency_thinViscousWave` at
`t = 0`, `x = Real.pi / 4` for all `a, lam : ℝ`. -/
theorem jinXinThin_consistency_thinViscousWave_pi_div_four (a lam : ℝ) :
    (fun p : ℝ × ℝ ↦
      jinXinThinStep a p.2 lam p.1 (fun y ↦ thinViscousWave a p.2 (0, y))
        (minmodGridSlope (fun y ↦ thinViscousWave a p.2 (0, y)) p.1) (Real.pi / 4) -
        thinViscousWave a p.2 (0 + lam * p.1, Real.pi / 4))
      =O[𝓝[>] 0 ×ˢ 𝓝 0] (fun p : ℝ × ℝ ↦ p.1 ^ 3 + p.2 ^ 2 + |p.2| * p.1 ^ 2) :=
  jinXinThin_consistency_thinViscousWave a lam 0 (Real.pi / 4)
    (by rw [mul_zero, sub_zero, Real.sin_pi_div_four]; positivity)
    (by rw [mul_zero, sub_zero, Real.cos_pi_div_four]; positivity)

end ThinScheme

end
end Papers.arxiv_2510_08134
