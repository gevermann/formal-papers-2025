module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_11670.DarbouxMatrices
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrable Discretisations of the Noncommutative NLS Equation (Section 4.1)

Formalization of Section 4.1 of S. Konstantinou-Rizos and P. Xenitidis,
*"Integrable discretisations of the noncommutative NLS equation"*
(`Noncommutative_NLS.tex`, `arXiv:2507.11670v1`).

Starting from the consistency around an elementary lattice quad of the linear Darboux matrix
$\mathrm{M}(x, y, z; \lambda)$ (`DT-10`), this module formalizes:
1. The noncommutative discrete NLS Lax compatibility system (`NLS-dis-sys`), its equivalence with
   the matrix compatibility condition (`NLS-dis-Lax`) for central spectral parameter $\lambda$, the
   quartic elimination identity (`all-f-g`), and the trivial $g = f$ reduction.
2. The two integrable noncommutative discrete NLS systems (`NLS-dis1` and `NLS-dis`) in
   Proposition 1 (`prop:NLS-2-sys`), both at the single-quad level and as lattice-wide
   `IsDiscreteLaxCompatible` equivalences (`IsDisNLSSys1Lattice`, `IsDisNLSSys2Lattice`), together
   with their discrete conservation law $(\mathcal{T} - 1)f = (\mathcal{S} - 1)g$
   (`conservation_law`). Both resolved systems express $(f_{01}, g, p_{01}, q_{01})$ explicitly in
   terms of $(f, g_{10}, p, p_{10}, q_{10}, q_{11})$, matching the staircase initial value problem
   in Remark 2 and Figure 2 (`fig-ivp`), and coincide in the commutative limit (Remark 1).
3. First integrals of both discrete NLS systems in Propositions 2 and 3 (`1st-ints-1`,
   `1st-ints-2`), proved both at the quad level and globally on $\mathbb{Z} \times \mathbb{Z}$ via
   `diffT`, `diffS`, `diffT_eq_zero_iff_exists`, and `diffS_eq_zero_iff_exists`.
4. Explicit noncommutative `Quaternion ℝ` witnesses demonstrating that both systems in
   Proposition 1 are genuinely non-vacuous with $p q_{11} \ne q_{11} p$, $g \ne f$, and
   $1 + p q_{11} \ne 0$.

All proofs use only standard Lean axioms.

## Main declarations

- **Lax System & Elimination**: `IsDisNLSLaxSys`, `isDisNLSLaxSys_iff`,
  `darbouxMatM_compat_iff_isDisNLSLaxSys`, `disNLSLaxSys_elim_eq`, `disNLSLaxSys_of_g_eq_f`.
- **Resolved Systems & Proposition 1 (Quad Level)**: `IsDisNLSSys1`, `isDisNLSSys1_iff`,
  `IsDisNLSSys2`, `isDisNLSSys2_iff`, `isDisNLSSys1_of_isDisNLSLaxSys`,
  `isDisNLSLaxSys_of_isDisNLSSys1`, `isDisNLSSys2_of_isDisNLSLaxSys`,
  `isDisNLSLaxSys_of_isDisNLSSys2`.
- **Lattice-Level Proposition 1 & Conservation Law**: `IsDisNLSSys1Lattice`,
  `isDisNLSSys1Lattice_iff`, `IsDisNLSSys2Lattice`, `isDisNLSSys2Lattice_iff`,
  `isDiscreteLaxCompatible_darbouxMatM_of_isDisNLSSys1Lattice`,
  `isDisNLSSys1Lattice_of_isDiscreteLaxCompatible_darbouxMatM`,
  `isDiscreteLaxCompatible_darbouxMatM_of_isDisNLSSys2Lattice`,
  `isDisNLSSys2Lattice_of_isDiscreteLaxCompatible_darbouxMatM`,
  `conservation_law_of_isDisNLSSys1`, `conservation_law_of_isDisNLSSys2`,
  `lattice_conservation_law_of_isDisNLSSys1`, `lattice_conservation_law_of_isDisNLSSys2`.
- **Propositions 2 & 3 (First Integrals)**: `first_integral_T_of_isDisNLSSys1`,
  `first_integral_S_of_isDisNLSSys1`, `first_integral_S_of_isDisNLSSys2`,
  `first_integral_T_of_isDisNLSSys2`, `diffT_first_integral_of_isDisNLSSys1Lattice`,
  `exists_first_integral_T_of_isDisNLSSys1Lattice`,
  `diffS_first_integral_of_isDisNLSSys1Lattice`,
  `exists_first_integral_S_of_isDisNLSSys1Lattice`,
  `diffS_first_integral_of_isDisNLSSys2Lattice`,
  `exists_first_integral_S_of_isDisNLSSys2Lattice`,
  `diffT_first_integral_of_isDisNLSSys2Lattice`,
  `exists_first_integral_T_of_isDisNLSSys2Lattice`.
- **Noncommutative Non-Vacuity Witnesses**: `exists_noncomm_quaternion_isDisNLSSys1`,
  `exists_noncomm_quaternion_isDisNLSSys2`.

## Source correspondence

- Section 4.1: `\label{NLS-dis-Lax}`, Proposition 1, Figure 2,
  Proposition 2,
  Proposition 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Discrete NLS Lax System and Quartic Elimination -/

section DiscreteNLSLax

variable {R : Type*} [Ring R]

/-- The algebraic compatibility system (`NLS-dis-sys`) arising from the discrete Lax compatibility
condition $\mathrm{M}(f_{01}, p_{01}, q_{11})\mathrm{M}(g, p, q_{01}) =
\mathrm{M}(g_{10}, p_{10}, q_{11})\mathrm{M}(f, p, q_{10})$. -/
def IsDisNLSLaxSys (f f01 g g10 p p10 p01 q10 q01 q11 : R) : Prop :=
  f01 + g = g10 + f ∧
    f01 * g + p01 * q01 = g10 * f + p10 * q10 ∧
    f01 * p + p01 = g10 * p + p10 ∧
    q11 * g + q01 = q11 * f + q10

theorem isDisNLSLaxSys_iff (f f01 g g10 p p10 p01 q10 q01 q11 : R) :
    IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 ↔
      f01 + g = g10 + f ∧
        f01 * g + p01 * q01 = g10 * f + p10 * q10 ∧
        f01 * p + p01 = g10 * p + p10 ∧
        q11 * g + q01 = q11 * f + q10 := by rfl

/-- Equivalence between the matrix Lax compatibility condition (`NLS-dis-Lax`) for central
spectral parameter $\lambda \in C(R)$ and the algebraic system `IsDisNLSLaxSys`
(`NLS-dis-sys`). -/
theorem darbouxMatM_compat_iff_isDisNLSLaxSys (f f01 g g10 p p10 p01 q10 q01 q11 : R) :
    (∀ lam ∈ Subring.center R,
      darbouxMatM f01 p01 q11 lam * darbouxMatM g p q01 lam =
        darbouxMatM g10 p10 q11 lam * darbouxMatM f p q10 lam) ↔
      IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 := by
  rw [isDisNLSLaxSys_iff]
  constructor
  · intro h
    have h0 := h 0 (Subring.zero_mem (Subring.center R))
    have h1 := h 1 (Subring.one_mem (Subring.center R))
    have h0_00 := congrFun (congrFun h0 0) 0
    have h0_01 := congrFun (congrFun h0 0) 1
    have h0_10 := congrFun (congrFun h0 1) 0
    have h1_00 := congrFun (congrFun h1 0) 0
    simp only [mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10,
      darbouxMatM_00, darbouxMatM_01, darbouxMatM_10, darbouxMatM_11,
      zero_add, mul_one, one_mul] at h0_00 h0_01 h0_10 h1_00
    have ha : f01 + g = g10 + f := by
      have hdiff :
          ((1 + f01) * (1 + g) + p01 * q01) - (f01 * g + p01 * q01) =
            ((1 + g10) * (1 + f) + p10 * q10) - (g10 * f + p10 * q10) := by
        rw [h1_00, h0_00]
      have hL :
          ((1 + f01) * (1 + g) + p01 * q01) - (f01 * g + p01 * q01) = 1 + (f01 + g) := by
        noncomm_ring
      have hR :
          ((1 + g10) * (1 + f) + p10 * q10) - (g10 * f + p10 * q10) = 1 + (g10 + f) := by
        noncomm_ring
      rw [hL, hR] at hdiff
      exact add_left_cancel hdiff
    exact ⟨ha, h0_00, h0_01, h0_10⟩
  · rintro ⟨ha, hb, hc, hd⟩ lam hlam
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2_mul_apply_00, darbouxMatM_00, darbouxMatM_01, darbouxMatM_10]
      have hcf : f01 * lam = lam * f01 := (mem_center_comm hlam f01).symm
      have hcg : g10 * lam = lam * g10 := (mem_center_comm hlam g10).symm
      calc
        (lam + f01) * (lam + g) + p01 * q01
          = lam * lam + (f01 * lam + lam * g) + (f01 * g + p01 * q01) := by noncomm_ring
        _ = lam * lam + lam * (f01 + g) + (f01 * g + p01 * q01) := by rw [hcf, ← mul_add]
        _ = lam * lam + lam * (g10 + f) + (g10 * f + p10 * q10) := by rw [ha, hb]
        _ = lam * lam + (g10 * lam + lam * f) + (g10 * f + p10 * q10) := by rw [mul_add, hcg]
        _ = (lam + g10) * (lam + f) + p10 * q10 := by noncomm_ring
    · simp only [mat2_mul_apply_01, darbouxMatM_00, darbouxMatM_01, darbouxMatM_11]
      calc
        (lam + f01) * p + p01 * 1 = lam * p + (f01 * p + p01) := by noncomm_ring
        _ = lam * p + (g10 * p + p10) := by rw [hc]
        _ = (lam + g10) * p + p10 * 1 := by noncomm_ring
    · simp only [mat2_mul_apply_10, darbouxMatM_00, darbouxMatM_10, darbouxMatM_11]
      calc
        q11 * (lam + g) + 1 * q01 = q11 * lam + (q11 * g + q01) := by noncomm_ring
        _ = q11 * lam + (q11 * f + q10) := by rw [hd]
        _ = q11 * (lam + f) + 1 * q10 := by noncomm_ring
    · simp only [mat2_mul_apply_11, darbouxMatM_01, darbouxMatM_10, darbouxMatM_11]

/-- Elimination identity (`all-f-g`) obtained by eliminating $f_{01}$, $p_{01}$, and $q_{01}$
from `IsDisNLSLaxSys`. -/
theorem disNLSLaxSys_elim_eq {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (h : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11) :
    (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
      (g10 - p10 * q11) * (g - f) = 0 := by
  rcases h with ⟨ha, hb, hc, hd⟩
  have hf01 : f01 = g10 + f - g := eq_sub_of_add_eq ha
  have hp01 : p01 = g10 * p + p10 - f01 * p := eq_sub_of_add_eq' hc
  have hq01 : q01 = q11 * f + q10 - q11 * g := eq_sub_of_add_eq' hd
  have hb0 : f01 * g + p01 * q01 - (g10 * f + p10 * q10) = 0 := sub_eq_zero.mpr hb
  rw [hp01, hq01, hf01] at hb0
  calc
    (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
        (g10 - p10 * q11) * (g - f)
      = (g10 + f - g) * g +
          (g10 * p + p10 - (g10 + f - g) * p) * (q11 * f + q10 - q11 * g) -
          (g10 * f + p10 * q10) := by noncomm_ring
    _ = 0 := hb0

/-- When $g = f$, system `IsDisNLSLaxSys` (`NLS-dis-sys`) collapses to the trivial solution
$f_{01} = g_{10}$, $p_{01} = p_{10}$, $q_{01} = q_{10}$. -/
theorem disNLSLaxSys_of_g_eq_f {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (h : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11) (hgf : g = f) :
    f01 = g10 ∧ p01 = p10 ∧ q01 = q10 := by
  rcases h with ⟨ha, _, hc, hd⟩
  subst hgf
  have hf01 : f01 = g10 := add_right_cancel ha
  subst hf01
  exact ⟨rfl, add_left_cancel hc, add_left_cancel hd⟩

end DiscreteNLSLax

/-! ### 2. Resolved Discrete NLS Systems and Proposition 1 (Quad Level) -/

section DiscreteNLSSystems

variable {R : Type*} [DivisionRing R]

/-- The first integrable noncommutative discrete NLS system (`NLS-dis1`) in Proposition 1
(`prop:NLS-2-sys`), corresponding to the commutation condition $[g - f, g - p q_{10}] = 0$. -/
def IsDisNLSSys1 (f f01 g g10 p p10 p01 q10 q01 q11 : R) : Prop :=
  f01 = (f - p * q10 + (g10 * p + p10) * q11) * (1 + p * q11)⁻¹ ∧
    g = (f * p * q11 + p * q10 + g10 - p10 * q11) * (1 + p * q11)⁻¹ ∧
    p01 = (p * q10 * p + (g10 - f) * p + p10) * (1 + q11 * p)⁻¹ ∧
    q01 = (q11 * p10 * q11 + q11 * (f - g10) + q10 +
      q10 * p * q11 - q11 * p * q10) * (1 + p * q11)⁻¹

theorem isDisNLSSys1_iff (f f01 g g10 p p10 p01 q10 q01 q11 : R) :
    IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11 ↔
      f01 = (f - p * q10 + (g10 * p + p10) * q11) * (1 + p * q11)⁻¹ ∧
        g = (f * p * q11 + p * q10 + g10 - p10 * q11) * (1 + p * q11)⁻¹ ∧
        p01 = (p * q10 * p + (g10 - f) * p + p10) * (1 + q11 * p)⁻¹ ∧
        q01 = (q11 * p10 * q11 + q11 * (f - g10) + q10 +
          q10 * p * q11 - q11 * p * q10) * (1 + p * q11)⁻¹ := by rfl

/-- The second integrable noncommutative discrete NLS system (`NLS-dis`) in Proposition 1
(`prop:NLS-2-sys`), corresponding to the commutation condition
$[g - f, g_{10} - p_{10} q_{11}] = 0$. -/
def IsDisNLSSys2 (f f01 g g10 p p10 p01 q10 q01 q11 : R) : Prop :=
  f01 = (1 + p * q11)⁻¹ * (f - p * q10 + p * q11 * g10 + p10 * q11) ∧
    g = (1 + p * q11)⁻¹ * (g10 + p * q10 - p10 * q11 + p * q11 * f) ∧
    p01 = (1 + p * q11)⁻¹ *
      (p * q10 * p + (g10 - f) * p + p10 + p * q11 * p10 - p10 * q11 * p) ∧
    q01 = (1 + q11 * p)⁻¹ * (q11 * p10 * q11 + q11 * (f - g10) + q10)

theorem isDisNLSSys2_iff (f f01 g g10 p p10 p01 q10 q01 q11 : R) :
    IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11 ↔
      f01 = (1 + p * q11)⁻¹ * (f - p * q10 + p * q11 * g10 + p10 * q11) ∧
        g = (1 + p * q11)⁻¹ * (g10 + p * q10 - p10 * q11 + p * q11 * f) ∧
        p01 = (1 + p * q11)⁻¹ *
          (p * q10 * p + (g10 - f) * p + p10 + p * q11 * p10 - p10 * q11 * p) ∧
        q01 = (1 + q11 * p)⁻¹ * (q11 * p10 * q11 + q11 * (f - g10) + q10) := by rfl

/-- Derivation of `IsDisNLSSys1` from `IsDisNLSLaxSys` whenever the Case 1 factor relation
$(f - g) p q_{11} - (g - p q_{10}) + (g_{10} - p_{10} q_{11}) = 0$ holds and
$1 + p q_{11} \ne 0$. -/
theorem isDisNLSSys1_of_isDisNLSLaxSys_of_factor
    {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11)
    (hfac : (f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11) = 0)
    (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11 := by
  rcases hLax with ⟨ha, _, hc, hd⟩
  have hinv' : 1 + q11 * p ≠ 0 := (one_add_mul_ne_zero_iff p q11).mp hinv
  have hg_mul : g * (1 + p * q11) = f * p * q11 + p * q10 + g10 - p10 * q11 := by
    apply sub_eq_zero.mp
    calc
      g * (1 + p * q11) - (f * p * q11 + p * q10 + g10 - p10 * q11)
        = -((f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11)) := by noncomm_ring
      _ = 0 := by rw [hfac, neg_zero]
  have hf01_mul : f01 * (1 + p * q11) = f - p * q10 + (g10 * p + p10) * q11 := by
    have hf01_eq : f01 = g10 + f - g := eq_sub_of_add_eq ha
    calc
      f01 * (1 + p * q11) = (g10 + f) * (1 + p * q11) - g * (1 + p * q11) := by
        rw [hf01_eq]; noncomm_ring
      _ = (g10 + f) * (1 + p * q11) - (f * p * q11 + p * q10 + g10 - p10 * q11) := by rw [hg_mul]
      _ = f - p * q10 + (g10 * p + p10) * q11 := by noncomm_ring
  have hp01_mul : p01 * (1 + q11 * p) = p * q10 * p + (g10 - f) * p + p10 := by
    have hp01_eq : p01 = g10 * p + p10 - f01 * p := eq_sub_of_add_eq' hc
    calc
      p01 * (1 + q11 * p) = (g10 * p + p10) * (1 + q11 * p) - (f01 * (1 + p * q11)) * p := by
        rw [hp01_eq]; noncomm_ring
      _ = (g10 * p + p10) * (1 + q11 * p) -
            (f - p * q10 + (g10 * p + p10) * q11) * p := by rw [hf01_mul]
      _ = p * q10 * p + (g10 - f) * p + p10 := by noncomm_ring
  have hq01_mul :
      q01 * (1 + p * q11) =
        q11 * p10 * q11 + q11 * (f - g10) + q10 + q10 * p * q11 - q11 * p * q10 := by
    have hq01_eq : q01 = q11 * f + q10 - q11 * g := eq_sub_of_add_eq' hd
    calc
      q01 * (1 + p * q11) = (q11 * f + q10) * (1 + p * q11) - q11 * (g * (1 + p * q11)) := by
        rw [hq01_eq]; noncomm_ring
      _ = (q11 * f + q10) * (1 + p * q11) -
            q11 * (f * p * q11 + p * q10 + g10 - p10 * q11) := by rw [hg_mul]
      _ = q11 * p10 * q11 + q11 * (f - g10) + q10 +
            q10 * p * q11 - q11 * p * q10 := by noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hf01_mul, mul_assoc, mul_inv_cancel₀ hinv, mul_one]
  · rw [← hg_mul, mul_assoc, mul_inv_cancel₀ hinv, mul_one]
  · rw [← hp01_mul, mul_assoc, mul_inv_cancel₀ hinv', mul_one]
  · rw [← hq01_mul, mul_assoc, mul_inv_cancel₀ hinv, mul_one]

/-- Proposition 1 (`prop:NLS-2-sys`, Case 1 forward): if `IsDisNLSLaxSys` holds with
$[g - f, g - p q_{10}] = 0$, $g \ne f$, and $1 + p q_{11} \ne 0$, then the resolved system
`IsDisNLSSys1` (`NLS-dis1`) holds. -/
theorem isDisNLSSys1_of_isDisNLSLaxSys {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11)
    (hcomm : ⁅g - f, g - p * q10⁆ = 0)
    (hne : g ≠ f) (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11 := by
  have helim := disNLSLaxSys_elim_eq hLax
  have hcomm' : (g - f) * (g - p * q10) = (g - p * q10) * (g - f) :=
    (lie_eq_zero_iff (g - f) (g - p * q10)).mp hcomm
  have hfact_prod :
      ((f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11)) * (g - f) = 0 := by
    calc
      ((f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11)) * (g - f)
        = (g - f) * p * q11 * (f - g) - (g - p * q10) * (g - f) +
            (g10 - p10 * q11) * (g - f) := by noncomm_ring
      _ = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g10 - p10 * q11) * (g - f) := by rw [hcomm']
      _ = 0 := helim
  have hfac : (f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11) = 0 :=
    (mul_eq_zero.mp hfact_prod).resolve_right (sub_ne_zero.mpr hne)
  exact isDisNLSSys1_of_isDisNLSLaxSys_of_factor hLax hfac hinv

/-- Linear equations of `IsDisNLSLaxSys` (`NLS-dis-sys`) hold for any solution of `IsDisNLSSys1`
with $1 + p q_{11} \ne 0$, independently of the commutator condition. -/
theorem linear_eqs_of_isDisNLSSys1 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    f01 + g = g10 + f ∧
      f01 * p + p01 = g10 * p + p10 ∧
      q11 * g + q01 = q11 * f + q10 := by
  rcases hSys with ⟨hf01, hg, hp01, hq01⟩
  have hinv' : 1 + q11 * p ≠ 0 := (one_add_mul_ne_zero_iff p q11).mp hinv
  have hf01_mul : f01 * (1 + p * q11) = f - p * q10 + (g10 * p + p10) * q11 := by
    rw [hf01, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  have hg_mul : g * (1 + p * q11) = f * p * q11 + p * q10 + g10 - p10 * q11 := by
    rw [hg, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  have hp01_mul : p01 * (1 + q11 * p) = p * q10 * p + (g10 - f) * p + p10 := by
    rw [hp01, mul_assoc, inv_mul_cancel₀ hinv', mul_one]
  have hq01_mul :
      q01 * (1 + p * q11) =
        q11 * p10 * q11 + q11 * (f - g10) + q10 + q10 * p * q11 - q11 * p * q10 := by
    rw [hq01, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  have ha : f01 + g = g10 + f := mul_right_cancel₀ hinv <| by
    rw [add_mul, hf01_mul, hg_mul]; noncomm_ring
  have hc : f01 * p + p01 = g10 * p + p10 := mul_right_cancel₀ hinv' <| by
    have h1 : (f01 * p + p01) * (1 + q11 * p) =
        f01 * (1 + p * q11) * p + p01 * (1 + q11 * p) := by noncomm_ring
    rw [h1, hf01_mul, hp01_mul]; noncomm_ring
  have hd : q11 * g + q01 = q11 * f + q10 := mul_right_cancel₀ hinv <| by
    have h1 : (q11 * g + q01) * (1 + p * q11) =
        q11 * (g * (1 + p * q11)) + q01 * (1 + p * q11) := by noncomm_ring
    rw [h1, hg_mul, hq01_mul]; noncomm_ring
  exact ⟨ha, hc, hd⟩

/-- Proposition 1 (`prop:NLS-2-sys`, Case 1 converse): if `IsDisNLSSys1` holds with
$[g - f, g - p q_{10}] = 0$ and $1 + p q_{11} \ne 0$, then the Lax compatibility system
`IsDisNLSLaxSys` (`NLS-dis-sys`) holds. -/
theorem isDisNLSLaxSys_of_isDisNLSSys1 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11)
    (hcomm : ⁅g - f, g - p * q10⁆ = 0)
    (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 := by
  rcases linear_eqs_of_isDisNLSSys1 hSys hinv with ⟨ha, hc, hd⟩
  have hg_mul : g * (1 + p * q11) = f * p * q11 + p * q10 + g10 - p10 * q11 := by
    rw [hSys.2.1, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  have hfac : (f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11) = 0 := by
    calc
      (f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11)
        = (f * p * q11 + p * q10 + g10 - p10 * q11) - g * (1 + p * q11) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hg_mul.symm
  have hcomm' : (g - f) * (g - p * q10) = (g - p * q10) * (g - f) :=
    (lie_eq_zero_iff (g - f) (g - p * q10)).mp hcomm
  have hf01_eq : f01 = g10 + f - g := eq_sub_of_add_eq ha
  have hp01_eq : p01 = g10 * p + p10 - f01 * p := eq_sub_of_add_eq' hc
  have hq01_eq : q01 = q11 * f + q10 - q11 * g := eq_sub_of_add_eq' hd
  have hb : f01 * g + p01 * q01 = g10 * f + p10 * q10 := by
    apply sub_eq_zero.mp
    rw [hp01_eq, hq01_eq, hf01_eq]
    calc
      (g10 + f - g) * g +
          (g10 * p + p10 - (g10 + f - g) * p) * (q11 * f + q10 - q11 * g) -
          (g10 * f + p10 * q10)
        = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g10 - p10 * q11) * (g - f) := by noncomm_ring
      _ = (g - f) * p * q11 * (f - g) - (g - p * q10) * (g - f) +
            (g10 - p10 * q11) * (g - f) := by rw [hcomm']
      _ = ((f - g) * p * q11 - (g - p * q10) + (g10 - p10 * q11)) * (g - f) := by noncomm_ring
      _ = 0 := by rw [hfac, zero_mul]
  exact ⟨ha, hb, hc, hd⟩

/-- Derivation of `IsDisNLSSys2` from `IsDisNLSLaxSys` whenever the Case 2 factor relation
$p q_{11} (f - g) - (g - p q_{10}) + (g_{10} - p_{10} q_{11}) = 0$ holds and
$1 + p q_{11} \ne 0$. -/
theorem isDisNLSSys2_of_isDisNLSLaxSys_of_factor
    {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11)
    (hfac : p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11) = 0)
    (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11 := by
  rcases hLax with ⟨ha, _, hc, hd⟩
  have hinv' : 1 + q11 * p ≠ 0 := (one_add_mul_ne_zero_iff p q11).mp hinv
  have hg_mul : (1 + p * q11) * g = g10 + p * q10 - p10 * q11 + p * q11 * f := by
    apply sub_eq_zero.mp
    calc
      (1 + p * q11) * g - (g10 + p * q10 - p10 * q11 + p * q11 * f)
        = -(p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11)) := by noncomm_ring
      _ = 0 := by rw [hfac, neg_zero]
  have hf01_mul : (1 + p * q11) * f01 = f - p * q10 + p * q11 * g10 + p10 * q11 := by
    have hf01_eq : f01 = g10 + f - g := eq_sub_of_add_eq ha
    calc
      (1 + p * q11) * f01 = (1 + p * q11) * (g10 + f) - (1 + p * q11) * g := by
        rw [hf01_eq]; noncomm_ring
      _ = (1 + p * q11) * (g10 + f) - (g10 + p * q10 - p10 * q11 + p * q11 * f) := by rw [hg_mul]
      _ = f - p * q10 + p * q11 * g10 + p10 * q11 := by noncomm_ring
  have hp01_mul :
      (1 + p * q11) * p01 =
        p * q10 * p + (g10 - f) * p + p10 + p * q11 * p10 - p10 * q11 * p := by
    have hp01_eq : p01 = g10 * p + p10 - f01 * p := eq_sub_of_add_eq' hc
    calc
      (1 + p * q11) * p01 = (1 + p * q11) * (g10 * p + p10) - ((1 + p * q11) * f01) * p := by
        rw [hp01_eq]; noncomm_ring
      _ = (1 + p * q11) * (g10 * p + p10) -
            (f - p * q10 + p * q11 * g10 + p10 * q11) * p := by rw [hf01_mul]
      _ = p * q10 * p + (g10 - f) * p + p10 + p * q11 * p10 - p10 * q11 * p := by noncomm_ring
  have hq01_mul :
      (1 + q11 * p) * q01 = q11 * p10 * q11 + q11 * (f - g10) + q10 := by
    have hq01_eq : q01 = q11 * f + q10 - q11 * g := eq_sub_of_add_eq' hd
    calc
      (1 + q11 * p) * q01 = (1 + q11 * p) * (q11 * f + q10) - q11 * ((1 + p * q11) * g) := by
        rw [hq01_eq]; noncomm_ring
      _ = (1 + q11 * p) * (q11 * f + q10) -
            q11 * (g10 + p * q10 - p10 * q11 + p * q11 * f) := by rw [hg_mul]
      _ = q11 * p10 * q11 + q11 * (f - g10) + q10 := by noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hf01_mul, ← mul_assoc, inv_mul_cancel₀ hinv, one_mul]
  · rw [← hg_mul, ← mul_assoc, inv_mul_cancel₀ hinv, one_mul]
  · rw [← hp01_mul, ← mul_assoc, inv_mul_cancel₀ hinv, one_mul]
  · rw [← hq01_mul, ← mul_assoc, inv_mul_cancel₀ hinv', one_mul]

/-- Proposition 1 (`prop:NLS-2-sys`, Case 2 forward): if `IsDisNLSLaxSys` holds with
$[g - f, g_{10} - p_{10} q_{11}] = 0$, $g \ne f$, and $1 + p q_{11} \ne 0$, then the resolved
system `IsDisNLSSys2` (`NLS-dis`) holds. -/
theorem isDisNLSSys2_of_isDisNLSLaxSys {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11)
    (hcomm : ⁅g - f, g10 - p10 * q11⁆ = 0)
    (hne : g ≠ f) (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11 := by
  have helim := disNLSLaxSys_elim_eq hLax
  have hcomm' : (g10 - p10 * q11) * (g - f) = (g - f) * (g10 - p10 * q11) :=
    ((lie_eq_zero_iff (g - f) (g10 - p10 * q11)).mp hcomm).symm
  have hfact_prod :
      (g - f) * (p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11)) = 0 := by
    calc
      (g - f) * (p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11))
        = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g - f) * (g10 - p10 * q11) := by noncomm_ring
      _ = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g10 - p10 * q11) * (g - f) := by rw [hcomm']
      _ = 0 := helim
  have hfac : p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11) = 0 :=
    (mul_eq_zero.mp hfact_prod).resolve_left (sub_ne_zero.mpr hne)
  exact isDisNLSSys2_of_isDisNLSLaxSys_of_factor hLax hfac hinv

/-- Linear equations of `IsDisNLSLaxSys` (`NLS-dis-sys`) hold for any solution of `IsDisNLSSys2`
with $1 + p q_{11} \ne 0$, independently of the commutator condition. -/
theorem linear_eqs_of_isDisNLSSys2 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    f01 + g = g10 + f ∧
      f01 * p + p01 = g10 * p + p10 ∧
      q11 * g + q01 = q11 * f + q10 := by
  rcases hSys with ⟨hf01, hg, hp01, hq01⟩
  have hinv' : 1 + q11 * p ≠ 0 := (one_add_mul_ne_zero_iff p q11).mp hinv
  have hf01_mul : (1 + p * q11) * f01 = f - p * q10 + p * q11 * g10 + p10 * q11 := by
    rw [hf01, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  have hg_mul : (1 + p * q11) * g = g10 + p * q10 - p10 * q11 + p * q11 * f := by
    rw [hg, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  have hp01_mul :
      (1 + p * q11) * p01 =
        p * q10 * p + (g10 - f) * p + p10 + p * q11 * p10 - p10 * q11 * p := by
    rw [hp01, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  have hq01_mul :
      (1 + q11 * p) * q01 = q11 * p10 * q11 + q11 * (f - g10) + q10 := by
    rw [hq01, ← mul_assoc, mul_inv_cancel₀ hinv', one_mul]
  have ha : f01 + g = g10 + f := mul_left_cancel₀ hinv <| by
    rw [mul_add, hf01_mul, hg_mul]; noncomm_ring
  have hc : f01 * p + p01 = g10 * p + p10 := mul_left_cancel₀ hinv <| by
    have h1 : (1 + p * q11) * (f01 * p + p01) =
        ((1 + p * q11) * f01) * p + (1 + p * q11) * p01 := by noncomm_ring
    rw [h1, hf01_mul, hp01_mul]; noncomm_ring
  have hd : q11 * g + q01 = q11 * f + q10 := mul_left_cancel₀ hinv' <| by
    have h1 : (1 + q11 * p) * (q11 * g + q01) =
        q11 * ((1 + p * q11) * g) + (1 + q11 * p) * q01 := by noncomm_ring
    rw [h1, hg_mul, hq01_mul]; noncomm_ring
  exact ⟨ha, hc, hd⟩

/-- Proposition 1 (`prop:NLS-2-sys`, Case 2 converse): if `IsDisNLSSys2` holds with
$[g - f, g_{10} - p_{10} q_{11}] = 0$ and $1 + p q_{11} \ne 0$, then the Lax compatibility
system `IsDisNLSLaxSys` (`NLS-dis-sys`) holds. -/
theorem isDisNLSLaxSys_of_isDisNLSSys2 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11)
    (hcomm : ⁅g - f, g10 - p10 * q11⁆ = 0)
    (hinv : 1 + p * q11 ≠ 0) :
    IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 := by
  rcases linear_eqs_of_isDisNLSSys2 hSys hinv with ⟨ha, hc, hd⟩
  have hg_mul : (1 + p * q11) * g = g10 + p * q10 - p10 * q11 + p * q11 * f := by
    rw [hSys.2.1, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  have hfac : p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11) = 0 := by
    calc
      p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11)
        = (g10 + p * q10 - p10 * q11 + p * q11 * f) - (1 + p * q11) * g := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hg_mul.symm
  have hcomm' : (g10 - p10 * q11) * (g - f) = (g - f) * (g10 - p10 * q11) :=
    ((lie_eq_zero_iff (g - f) (g10 - p10 * q11)).mp hcomm).symm
  have hf01_eq : f01 = g10 + f - g := eq_sub_of_add_eq ha
  have hp01_eq : p01 = g10 * p + p10 - f01 * p := eq_sub_of_add_eq' hc
  have hq01_eq : q01 = q11 * f + q10 - q11 * g := eq_sub_of_add_eq' hd
  have hb : f01 * g + p01 * q01 = g10 * f + p10 * q10 := by
    apply sub_eq_zero.mp
    rw [hp01_eq, hq01_eq, hf01_eq]
    calc
      (g10 + f - g) * g +
          (g10 * p + p10 - (g10 + f - g) * p) * (q11 * f + q10 - q11 * g) -
          (g10 * f + p10 * q10)
        = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g10 - p10 * q11) * (g - f) := by noncomm_ring
      _ = (g - f) * p * q11 * (f - g) - (g - f) * (g - p * q10) +
            (g - f) * (g10 - p10 * q11) := by rw [hcomm']
      _ = (g - f) * (p * q11 * (f - g) - (g - p * q10) + (g10 - p10 * q11)) := by noncomm_ring
      _ = 0 := by rw [hfac, mul_zero]
  exact ⟨ha, hb, hc, hd⟩

/-! ### 3. Lattice-Level Proposition 1 and Conservation Law -/

/-- Lattice-wide first noncommutative discrete NLS system (`NLS-dis1`) on
$\mathbb{Z} \times \mathbb{Z}$. -/
def IsDisNLSSys1Lattice (f g p q : ℤ → ℤ → R) : Prop :=
  ∀ n m : ℤ,
    IsDisNLSSys1 (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
      (p n m) (p (n + 1) m) (p n (m + 1))
      (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1))

theorem isDisNLSSys1Lattice_iff (f g p q : ℤ → ℤ → R) :
    IsDisNLSSys1Lattice f g p q ↔
      ∀ n m : ℤ,
        IsDisNLSSys1 (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
          (p n m) (p (n + 1) m) (p n (m + 1))
          (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1)) := by rfl

/-- Lattice-wide second noncommutative discrete NLS system (`NLS-dis`) on
$\mathbb{Z} \times \mathbb{Z}$. -/
def IsDisNLSSys2Lattice (f g p q : ℤ → ℤ → R) : Prop :=
  ∀ n m : ℤ,
    IsDisNLSSys2 (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
      (p n m) (p (n + 1) m) (p n (m + 1))
      (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1))

theorem isDisNLSSys2Lattice_iff (f g p q : ℤ → ℤ → R) :
    IsDisNLSSys2Lattice f g p q ↔
      ∀ n m : ℤ,
        IsDisNLSSys2 (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
          (p n m) (p (n + 1) m) (p n (m + 1))
          (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1)) := by rfl

/-- Proposition 1 (`prop:NLS-2-sys`, lattice Case 1 converse): any solution of
`IsDisNLSSys1Lattice` satisfying $[g - f, g - p q_{10}] = 0$ and $1 + p q_{11} \ne 0$ yields
discrete Lax compatibility `IsDiscreteLaxCompatible` for the Darboux Lax pair
$(\mathrm{M}(f, p, q_{10}; \lambda), \mathrm{M}(g, p, q_{01}; \lambda))$ for all central
$\lambda \in C(R)$. -/
theorem isDiscreteLaxCompatible_darbouxMatM_of_isDisNLSSys1Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q)
    (hcomm : ∀ n m : ℤ, ⁅g n m - f n m, g n m - p n m * q (n + 1) m⁆ = 0)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    ∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatM (f n m) (p n m) (q (n + 1) m) lam)
        (fun n m ↦ darbouxMatM (g n m) (p n m) (q n (m + 1)) lam) := by
  intro lam hlam
  rw [isDiscreteLaxCompatible_iff]
  intro n m
  simp only [shiftT_apply, shiftS_apply]
  have hLax := isDisNLSLaxSys_of_isDisNLSSys1 (hSys n m) (hcomm n m) (hinv n m)
  exact (darbouxMatM_compat_iff_isDisNLSLaxSys ..).mpr hLax lam hlam

/-- Proposition 1 (`prop:NLS-2-sys`, lattice Case 1 forward): discrete Lax compatibility
`IsDiscreteLaxCompatible` for
$(\mathrm{M}(f, p, q_{10}; \lambda), \mathrm{M}(g, p, q_{01}; \lambda))$
for all $\lambda \in C(R)$, together with $[g - f, g - p q_{10}] = 0$, $g \ne f$, and
$1 + p q_{11} \ne 0$, implies `IsDisNLSSys1Lattice`. -/
theorem isDisNLSSys1Lattice_of_isDiscreteLaxCompatible_darbouxMatM {f g p q : ℤ → ℤ → R}
    (hLax : ∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatM (f n m) (p n m) (q (n + 1) m) lam)
        (fun n m ↦ darbouxMatM (g n m) (p n m) (q n (m + 1)) lam))
    (hcomm : ∀ n m : ℤ, ⁅g n m - f n m, g n m - p n m * q (n + 1) m⁆ = 0)
    (hne : ∀ n m : ℤ, g n m ≠ f n m)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    IsDisNLSSys1Lattice f g p q := by
  rw [isDisNLSSys1Lattice_iff]
  intro n m
  have hQuad : IsDisNLSLaxSys (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
      (p n m) (p (n + 1) m) (p n (m + 1))
      (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1)) :=
    (darbouxMatM_compat_iff_isDisNLSLaxSys ..).mp fun lam hlam ↦ by
      simpa only [shiftT_apply, shiftS_apply] using
        (isDiscreteLaxCompatible_iff _ _).mp (hLax lam hlam) n m
  exact isDisNLSSys1_of_isDisNLSLaxSys hQuad (hcomm n m) (hne n m) (hinv n m)

/-- Proposition 1 (`prop:NLS-2-sys`, lattice Case 2 converse): any solution of
`IsDisNLSSys2Lattice` satisfying $[g - f, g_{10} - p_{10} q_{11}] = 0$ and $1 + p q_{11} \ne 0$
yields discrete Lax compatibility `IsDiscreteLaxCompatible` for the Darboux Lax pair
$(\mathrm{M}(f, p, q_{10}; \lambda), \mathrm{M}(g, p, q_{01}; \lambda))$ for all central
$\lambda \in C(R)$. -/
theorem isDiscreteLaxCompatible_darbouxMatM_of_isDisNLSSys2Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q)
    (hcomm : ∀ n m : ℤ,
      ⁅g n m - f n m, g (n + 1) m - p (n + 1) m * q (n + 1) (m + 1)⁆ = 0)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    ∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatM (f n m) (p n m) (q (n + 1) m) lam)
        (fun n m ↦ darbouxMatM (g n m) (p n m) (q n (m + 1)) lam) := by
  intro lam hlam
  rw [isDiscreteLaxCompatible_iff]
  intro n m
  simp only [shiftT_apply, shiftS_apply]
  have hLax := isDisNLSLaxSys_of_isDisNLSSys2 (hSys n m) (hcomm n m) (hinv n m)
  exact (darbouxMatM_compat_iff_isDisNLSLaxSys ..).mpr hLax lam hlam

/-- Proposition 1 (`prop:NLS-2-sys`, lattice Case 2 forward): discrete Lax compatibility
`IsDiscreteLaxCompatible` for
$(\mathrm{M}(f, p, q_{10}; \lambda), \mathrm{M}(g, p, q_{01}; \lambda))$
for all $\lambda \in C(R)$, together with $[g - f, g_{10} - p_{10} q_{11}] = 0$, $g \ne f$, and
$1 + p q_{11} \ne 0$, implies `IsDisNLSSys2Lattice`. -/
theorem isDisNLSSys2Lattice_of_isDiscreteLaxCompatible_darbouxMatM {f g p q : ℤ → ℤ → R}
    (hLax : ∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatM (f n m) (p n m) (q (n + 1) m) lam)
        (fun n m ↦ darbouxMatM (g n m) (p n m) (q n (m + 1)) lam))
    (hcomm : ∀ n m : ℤ,
      ⁅g n m - f n m, g (n + 1) m - p (n + 1) m * q (n + 1) (m + 1)⁆ = 0)
    (hne : ∀ n m : ℤ, g n m ≠ f n m)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    IsDisNLSSys2Lattice f g p q := by
  rw [isDisNLSSys2Lattice_iff]
  intro n m
  have hQuad : IsDisNLSLaxSys (f n m) (f n (m + 1)) (g n m) (g (n + 1) m)
      (p n m) (p (n + 1) m) (p n (m + 1))
      (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1)) :=
    (darbouxMatM_compat_iff_isDisNLSLaxSys ..).mp fun lam hlam ↦ by
      simpa only [shiftT_apply, shiftS_apply] using
        (isDiscreteLaxCompatible_iff _ _).mp (hLax lam hlam) n m
  exact isDisNLSSys2_of_isDisNLSLaxSys hQuad (hcomm n m) (hne n m) (hinv n m)

/-- Conservation law $f_{01} - f = g_{10} - g$ (`conservation_law`) for system
`IsDisNLSSys1` (`NLS-dis1`). -/
theorem conservation_law_of_isDisNLSSys1 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    f01 - f = g10 - g := by
  have ha := (linear_eqs_of_isDisNLSSys1 hSys hinv).1
  calc
    f01 - f = (f01 + g) - (f + g) := by abel
    _ = (g10 + f) - (f + g) := by rw [ha]
    _ = g10 - g := by abel

/-- Conservation law $f_{01} - f = g_{10} - g$ (`conservation_law`) for system
`IsDisNLSSys2` (`NLS-dis`). -/
theorem conservation_law_of_isDisNLSSys2 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    f01 - f = g10 - g := by
  have ha := (linear_eqs_of_isDisNLSSys2 hSys hinv).1
  calc
    f01 - f = (f01 + g) - (f + g) := by abel
    _ = (g10 + f) - (f + g) := by rw [ha]
    _ = g10 - g := by abel

/-- Lattice difference conservation law $(\mathcal{T} - 1)f = (\mathcal{S} - 1)g$
(`conservation_law`) for lattice fields satisfying `IsDisNLSSys1Lattice`. -/
theorem lattice_conservation_law_of_isDisNLSSys1 {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    diffT f n m = diffS g n m := by
  rw [diffT_apply, diffS_apply]
  exact conservation_law_of_isDisNLSSys1 (hSys n m) hinv

/-- Lattice difference conservation law $(\mathcal{T} - 1)f = (\mathcal{S} - 1)g$
(`conservation_law`) for lattice fields satisfying `IsDisNLSSys2Lattice`. -/
theorem lattice_conservation_law_of_isDisNLSSys2 {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    diffT f n m = diffS g n m := by
  rw [diffT_apply, diffS_apply]
  exact conservation_law_of_isDisNLSSys2 (hSys n m) hinv

/-! ### 4. Propositions 2 and 3: First Integrals (Quad and Lattice Levels) -/

/-- Proposition 2 (`1st-ints-1`, `first-ints-1a`, quad form): system `IsDisNLSSys1` (`NLS-dis1`)
admits the first integral $(f_{01} - p_{01} q_{11}) - (f - p q_{10}) = 0$. -/
theorem first_integral_T_of_isDisNLSSys1 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    (f01 - p01 * q11) - (f - p * q10) = 0 := by
  have hc := (linear_eqs_of_isDisNLSSys1 hSys hinv).2.1
  have hf01_mul : f01 * (1 + p * q11) = f - p * q10 + (g10 * p + p10) * q11 := by
    rw [hSys.1, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  calc
    (f01 - p01 * q11) - (f - p * q10)
      = f01 * (1 + p * q11) - (f01 * p + p01) * q11 - (f - p * q10) := by noncomm_ring
    _ = (f - p * q10 + (g10 * p + p10) * q11) - (g10 * p + p10) * q11 - (f - p * q10) := by
        rw [hf01_mul, hc]
    _ = 0 := by noncomm_ring

/-- Proposition 2 (`1st-ints-1`, `first-ints-1b`, quad form): if additionally
$[f, p q_{11}] = [g, p q_{11}] = 0$, then system `IsDisNLSSys1` (`NLS-dis1`) admits the second
first integral $(g_{10} - p_{10} q_{11}) - (g - p q_{01}) = 0$. -/
theorem first_integral_S_of_isDisNLSSys1 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0)
    (hf : ⁅f, p * q11⁆ = 0) (hg : ⁅g, p * q11⁆ = 0) :
    (g10 - p10 * q11) - (g - p * q01) = 0 := by
  have hd := (linear_eqs_of_isDisNLSSys1 hSys hinv).2.2
  have hg_mul : g * (1 + p * q11) = f * p * q11 + p * q10 + g10 - p10 * q11 := by
    rw [hSys.2.1, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  have hf' : f * (p * q11) = (p * q11) * f := (lie_eq_zero_iff f (p * q11)).mp hf
  have hg' : g * (p * q11) = (p * q11) * g := (lie_eq_zero_iff g (p * q11)).mp hg
  calc
    (g10 - p10 * q11) - (g - p * q01)
      = ((f * p * q11 + p * q10 + g10 - p10 * q11) - g * (1 + p * q11)) +
          (g * (p * q11) - (p * q11) * g) - (f * (p * q11) - (p * q11) * f) +
          p * ((q11 * g + q01) - (q11 * f + q10)) := by noncomm_ring
    _ = 0 := by rw [← hg_mul, hd, hf', hg']; noncomm_ring

/-- Proposition 3 (`1st-ints-2`, `first-ints-2a`, quad form): system `IsDisNLSSys2` (`NLS-dis`)
admits the first integral $(g_{10} - p_{10} q_{11}) - (g - p q_{01}) = 0$. -/
theorem first_integral_S_of_isDisNLSSys2 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0) :
    (g10 - p10 * q11) - (g - p * q01) = 0 := by
  have hd := (linear_eqs_of_isDisNLSSys2 hSys hinv).2.2
  have hg_mul : (1 + p * q11) * g = g10 + p * q10 - p10 * q11 + p * q11 * f := by
    rw [hSys.2.1, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  calc
    (g10 - p10 * q11) - (g - p * q01)
      = ((g10 + p * q10 - p10 * q11 + p * q11 * f) - (1 + p * q11) * g) +
          p * ((q11 * g + q01) - (q11 * f + q10)) := by noncomm_ring
    _ = 0 := by rw [← hg_mul, hd]; noncomm_ring

/-- Proposition 3 (`1st-ints-2`, `first-ints-2b`, quad form): if additionally
$[f_{01}, p q_{11}] = [g_{10}, p q_{11}] = 0$, then system `IsDisNLSSys2` (`NLS-dis`) admits the
second first integral $(f_{01} - p_{01} q_{11}) - (f - p q_{10}) = 0$. -/
theorem first_integral_T_of_isDisNLSSys2 {f f01 g g10 p p10 p01 q10 q01 q11 : R}
    (hSys : IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11)
    (hinv : 1 + p * q11 ≠ 0)
    (hf01 : ⁅f01, p * q11⁆ = 0) (hg10 : ⁅g10, p * q11⁆ = 0) :
    (f01 - p01 * q11) - (f - p * q10) = 0 := by
  have hc := (linear_eqs_of_isDisNLSSys2 hSys hinv).2.1
  have hf01_mul : (1 + p * q11) * f01 = f - p * q10 + p * q11 * g10 + p10 * q11 := by
    rw [hSys.1, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
  have hf01' : f01 * (p * q11) = (p * q11) * f01 := (lie_eq_zero_iff f01 (p * q11)).mp hf01
  have hg10' : g10 * (p * q11) = (p * q11) * g10 := (lie_eq_zero_iff g10 (p * q11)).mp hg10
  calc
    (f01 - p01 * q11) - (f - p * q10)
      = ((1 + p * q11) * f01 - (f - p * q10 + p * q11 * g10 + p10 * q11)) +
          (f01 * (p * q11) - (p * q11) * f01) - (g10 * (p * q11) - (p * q11) * g10) -
          ((f01 * p + p01) - (g10 * p + p10)) * q11 := by noncomm_ring
    _ = 0 := by rw [hf01_mul, hc, hf01', hg10']; noncomm_ring

/-- Proposition 2 (`1st-ints-1`, `first-ints-1a`, lattice form): system `IsDisNLSSys1Lattice`
satisfies $(\mathcal{T} - 1)(f - p q_{10}) = 0$. -/
theorem diffT_first_integral_of_isDisNLSSys1Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    diffT (fun i j ↦ f i j - p i j * q (i + 1) j) n m = 0 := by
  rw [diffT_apply]
  exact first_integral_T_of_isDisNLSSys1 (hSys n m) hinv

/-- Proposition 2 (`1st-ints-1`, `first-ints-1a`, integrated form): on a lattice solution of
`IsDisNLSSys1Lattice` with $1 + p q_{11} \ne 0$, the quantity $f - p q_{10}$ depends only on $n$. -/
theorem exists_first_integral_T_of_isDisNLSSys1Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    ∃ a : ℤ → R, ∀ n m : ℤ, f n m - p n m * q (n + 1) m = a n :=
  (diffT_eq_zero_iff_exists _).mp fun n m ↦
    diffT_first_integral_of_isDisNLSSys1Lattice hSys (hinv n m)

/-- Proposition 2 (`1st-ints-1`, `first-ints-1b`, lattice form): if additionally
$[f, p q_{11}] = [g, p q_{11}] = 0$, then `IsDisNLSSys1Lattice` satisfies
$(\mathcal{S} - 1)(g - p q_{01}) = 0$. -/
theorem diffS_first_integral_of_isDisNLSSys1Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hf : ⁅f n m, p n m * q (n + 1) (m + 1)⁆ = 0)
    (hg : ⁅g n m, p n m * q (n + 1) (m + 1)⁆ = 0) :
    diffS (fun i j ↦ g i j - p i j * q i (j + 1)) n m = 0 := by
  rw [diffS_apply]
  exact first_integral_S_of_isDisNLSSys1 (hSys n m) hinv hf hg

/-- Proposition 2 (`1st-ints-1`, `first-ints-1b`, integrated form): under
$[f, p q_{11}] = [g, p q_{11}] = 0$ and $1 + p q_{11} \ne 0$, the quantity $g - p q_{01}$ on a
solution of `IsDisNLSSys1Lattice` depends only on $m$. -/
theorem exists_first_integral_S_of_isDisNLSSys1Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys1Lattice f g p q)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hf : ∀ n m : ℤ, ⁅f n m, p n m * q (n + 1) (m + 1)⁆ = 0)
    (hg : ∀ n m : ℤ, ⁅g n m, p n m * q (n + 1) (m + 1)⁆ = 0) :
    ∃ b : ℤ → R, ∀ n m : ℤ, g n m - p n m * q n (m + 1) = b m :=
  (diffS_eq_zero_iff_exists _).mp fun n m ↦
    diffS_first_integral_of_isDisNLSSys1Lattice hSys (hinv n m) (hf n m) (hg n m)

/-- Proposition 3 (`1st-ints-2`, `first-ints-2a`, lattice form): system `IsDisNLSSys2Lattice`
satisfies $(\mathcal{S} - 1)(g - p q_{01}) = 0$. -/
theorem diffS_first_integral_of_isDisNLSSys2Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    diffS (fun i j ↦ g i j - p i j * q i (j + 1)) n m = 0 := by
  rw [diffS_apply]
  exact first_integral_S_of_isDisNLSSys2 (hSys n m) hinv

/-- Proposition 3 (`1st-ints-2`, `first-ints-2a`, integrated form): on a lattice solution of
`IsDisNLSSys2Lattice` with $1 + p q_{11} \ne 0$, the quantity $g - p q_{01}$ depends only on $m$. -/
theorem exists_first_integral_S_of_isDisNLSSys2Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    ∃ b : ℤ → R, ∀ n m : ℤ, g n m - p n m * q n (m + 1) = b m :=
  (diffS_eq_zero_iff_exists _).mp fun n m ↦
    diffS_first_integral_of_isDisNLSSys2Lattice hSys (hinv n m)

/-- Proposition 3 (`1st-ints-2`, `first-ints-2b`, lattice form): if additionally
$[f_{01}, p q_{11}] = [g_{10}, p q_{11}] = 0$, then `IsDisNLSSys2Lattice` satisfies
$(\mathcal{T} - 1)(f - p q_{10}) = 0$. -/
theorem diffT_first_integral_of_isDisNLSSys2Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q) {n m : ℤ}
    (hinv : 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hf01 : ⁅f n (m + 1), p n m * q (n + 1) (m + 1)⁆ = 0)
    (hg10 : ⁅g (n + 1) m, p n m * q (n + 1) (m + 1)⁆ = 0) :
    diffT (fun i j ↦ f i j - p i j * q (i + 1) j) n m = 0 := by
  rw [diffT_apply]
  exact first_integral_T_of_isDisNLSSys2 (hSys n m) hinv hf01 hg10

/-- Proposition 3 (`1st-ints-2`, `first-ints-2b`, integrated form): under
$[f_{01}, p q_{11}] = [g_{10}, p q_{11}] = 0$ and $1 + p q_{11} \ne 0$, the quantity
$f - p q_{10}$ on a solution of `IsDisNLSSys2Lattice` depends only on $n$. -/
theorem exists_first_integral_T_of_isDisNLSSys2Lattice {f g p q : ℤ → ℤ → R}
    (hSys : IsDisNLSSys2Lattice f g p q)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hf01 : ∀ n m : ℤ, ⁅f n (m + 1), p n m * q (n + 1) (m + 1)⁆ = 0)
    (hg10 : ∀ n m : ℤ, ⁅g (n + 1) m, p n m * q (n + 1) (m + 1)⁆ = 0) :
    ∃ a : ℤ → R, ∀ n m : ℤ, f n m - p n m * q (n + 1) m = a n :=
  (diffT_eq_zero_iff_exists _).mp fun n m ↦
    diffT_first_integral_of_isDisNLSSys2Lattice hSys (hinv n m) (hf01 n m) (hg10 n m)

end DiscreteNLSSystems

/-! ### 5. Noncommutative `Quaternion ℝ` Non-Vacuity Witnesses -/

section QuaternionWitnesses

/-- Non-vacuity of Proposition 1, Case 1 (`NLS-dis1`) over the noncommutative division ring
`Quaternion ℝ`, with non-commuting $p = i$ and $q_{11} = j$, $g \ne f$, $1 + p q_{11} \ne 0$,
and vanishing Case 1 commutator $[g - f, g - p q_{10}] = 0$. -/
theorem exists_noncomm_quaternion_isDisNLSSys1 :
    ∃ f f01 g g10 p p10 p01 q10 q01 q11 : Quaternion ℝ,
      IsDisNLSSys1 f f01 g g10 p p10 p01 q10 q01 q11 ∧
        IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 ∧
        ⁅g - f, g - p * q10⁆ = 0 ∧
        p * q11 ≠ q11 * p ∧ g ≠ f ∧ 1 + p * q11 ≠ 0 := by
  let f : Quaternion ℝ := 0
  let f01 : Quaternion ℝ := ⟨0, 1, -1, 0⟩
  let g : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let g10 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let p10 : Quaternion ℝ := 0
  let p01 : Quaternion ℝ := ⟨0, 0, 0, -1⟩
  let q10 : Quaternion ℝ := ⟨0, 0, 0, -1⟩
  let q01 : Quaternion ℝ := ⟨1, 0, 0, -1⟩
  let q11 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 := by
    rw [isDisNLSLaxSys_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [f, f01, g, g10, p, p10, p01, q10, q01, q11]
  have hcomm : ⁅g - f, g - p * q10⁆ = 0 := by
    rw [Ring.lie_def]
    ext <;> simp [f, g, p, q10]
  have hne : g ≠ f := by
    intro h
    have := congrArg QuaternionAlgebra.imJ h
    simp [f, g] at this
  have hinv : 1 + p * q11 ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.re h
    simp [p, q11] at this
  have hnc : p * q11 ≠ q11 * p := by
    intro h
    have := congrArg QuaternionAlgebra.imK h
    simp [p, q11] at this
    norm_num at this
  exact ⟨f, f01, g, g10, p, p10, p01, q10, q01, q11,
    isDisNLSSys1_of_isDisNLSLaxSys hLax hcomm hne hinv, hLax, hcomm, hnc, hne, hinv⟩

/-- Non-vacuity of Proposition 1, Case 2 (`NLS-dis`) over the noncommutative division ring
`Quaternion ℝ`, with non-commuting $p = i$ and $q_{11} = j$, $g \ne f$, $1 + p q_{11} \ne 0$,
and vanishing Case 2 commutator $[g - f, g_{10} - p_{10} q_{11}] = 0$. -/
theorem exists_noncomm_quaternion_isDisNLSSys2 :
    ∃ f f01 g g10 p p10 p01 q10 q01 q11 : Quaternion ℝ,
      IsDisNLSSys2 f f01 g g10 p p10 p01 q10 q01 q11 ∧
        IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 ∧
        ⁅g - f, g10 - p10 * q11⁆ = 0 ∧
        p * q11 ≠ q11 * p ∧ g ≠ f ∧ 1 + p * q11 ≠ 0 := by
  let f : Quaternion ℝ := 0
  let f01 : Quaternion ℝ := ⟨0, 0, -1, 0⟩
  let g : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let g10 : Quaternion ℝ := 0
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let p10 : Quaternion ℝ := 0
  let p01 : Quaternion ℝ := ⟨0, 0, 0, -1⟩
  let q10 : Quaternion ℝ := ⟨-1, 0, 0, -1⟩
  let q01 : Quaternion ℝ := ⟨0, 0, 0, -1⟩
  let q11 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hLax : IsDisNLSLaxSys f f01 g g10 p p10 p01 q10 q01 q11 := by
    rw [isDisNLSLaxSys_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [f, f01, g, g10, p, p10, p01, q10, q01, q11]
  have hcomm : ⁅g - f, g10 - p10 * q11⁆ = 0 := by
    rw [Ring.lie_def]
    ext <;> simp [f, g, g10, p10, q11]
  have hne : g ≠ f := by
    intro h
    have := congrArg QuaternionAlgebra.imJ h
    simp [f, g] at this
  have hinv : 1 + p * q11 ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.re h
    simp [p, q11] at this
  have hnc : p * q11 ≠ q11 * p := by
    intro h
    have := congrArg QuaternionAlgebra.imK h
    simp [p, q11] at this
    norm_num at this
  exact ⟨f, f01, g, g10, p, p10, p01, q10, q01, q11,
    isDisNLSSys2_of_isDisNLSLaxSys hLax hcomm hne hinv, hLax, hcomm, hnc, hne, hinv⟩

end QuaternionWitnesses

end Papers.arxiv_2507_11670
