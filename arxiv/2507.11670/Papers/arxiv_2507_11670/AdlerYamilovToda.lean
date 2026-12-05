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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_11670.DiscreteNLS
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncommutative Adler–Yamilov System and Discrete Toda Equation (Sections 4.2–4.3)

Formalization of Sections 4.2 and 4.3 of S. Konstantinou-Rizos and P. Xenitidis,
*"Integrable discretisations of the noncommutative NLS equation"*
(`Noncommutative_NLS.tex`, `arXiv:2507.11670v1`).

Using the first integrals established in Section 4.1 (`first-ints-1a` and `first-ints-2a`), this
module formalizes:
1. **Noncommutative Adler–Yamilov Type System (Section 4.2)**:
   - Automatic vanishing of the Proposition 1 commutators (`lie_first_integral_case1`,
     `lie_first_integral_case2`) under $f = a + p q_{10}$, $g = b + p q_{01}$, and
     $g_{10} = b + p_{10} q_{11}$ for central parameters $a, b \in C(R)$.
   - The noncommutative Adler–Yamilov quad and lattice system (`nc-Adler-Yamilov-r`,
     `IsAdlerYamilovQuad`, `IsAdlerYamilovSystem`) in both left- and right-resolvent forms via
     Woodall's identity (`mul_one_add_mul_inv`).
   - **Theorem 2 (`nc-Adler-Yamilov-Lax`, `eq:matM-AY`)**: equivalence between the
     Adler–Yamilov system and discrete Lax compatibility for `ayLaxMat` at any single central
     spectral parameter $\lambda \in C(R)$ as well as for all $\lambda \in C(R)$.
   - **Corollary 3**: embedding of Adler–Yamilov solutions into both integrable discrete NLS
     systems (`NLS-dis1` and `NLS-dis`), identification of `ayLaxMat` with the reduced continuous
     Darboux matrix $\mathrm{M}(x, y; a, \lambda)$ (`DT2-10`), and scaling invariance.
2. **Noncommutative Discrete Toda Equation (Section 4.3)**:
   - The discrete Toda Lax compatibility system (`Toda-sys`, `IsTodaLaxSys`) for the degenerate
     Darboux matrix $\mathrm{M}(f, p; \lambda)$ (`DT-10-deg`) and
     $\mathrm{M}(p, q_{01}; b(m), \lambda)$ (`eq:matM-AY`), and its equivalence with matrix
     compatibility (`todaLax_compat_iff_isTodaLaxSys`).
   - Quad reduction (`isTodaLaxSys_iff_f_eq`), the potential expressions `todaF` and `todaF01`,
     the noncommutative discrete Toda equation (`noncomm-d-Toda`, `IsNoncommDiscreteToda`), and
     the unified lattice Lax equivalence (`isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda`,
     `exists_todaLax_compatible_iff_isNoncommDiscreteToda`) deriving $p = q_{10}^{-1}$ globally.
   - Exponential reduction to the commutative Hirota–Suris fully discrete Toda equation (`d-Toda`,
     `IsCommDiscreteToda`, `isNoncommDiscreteToda_exp_iff_isCommDiscreteToda`).
3. **Noncommutative `Quaternion ℝ` Witnesses**:
   - Full-lattice noncommutative solutions on $\mathbb{Z} \times \mathbb{Z}$ over `Quaternion ℝ`
     for both `IsAdlerYamilovSystem` and `IsNoncommDiscreteToda`.

All proofs use only standard Lean axioms.

## Main declarations

- **Adler–Yamilov System (Section 4.2)**: `lie_first_integral_case1`, `lie_first_integral_case2`,
  `IsAdlerYamilovQuad`, `isAdlerYamilovQuad_iff`, `isAdlerYamilovQuad_iff_right`,
  `IsAdlerYamilovSystem`, `isAdlerYamilovSystem_iff`,
  `isDisNLSLaxSys_and_factors_of_isAdlerYamilovQuad`,
  `isAdlerYamilovQuad_iff_ayLaxMat_compat_single`, `isAdlerYamilovQuad_iff_ayLaxMat_compat`,
  `isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single`,
  `isAdlerYamilovSystem_iff_isDiscreteLaxCompatible`, `isDisNLSSys1_of_isAdlerYamilovQuad`,
  `isDisNLSSys2_of_isAdlerYamilovQuad`, `isDisNLSSys1Lattice_of_isAdlerYamilovSystem`,
  `isDisNLSSys2Lattice_of_isAdlerYamilovSystem`, `ayLaxMat_eq_darbouxMatM`,
  `isAdlerYamilovQuad_scale`, `isAdlerYamilovSystem_scale`, `isAdlerYamilovQuad_scale_right`,
  `isAdlerYamilovSystem_scale_right`.
- **Discrete Toda Equation (Section 4.3)**: `IsTodaLaxSys`, `isTodaLaxSys_iff`,
  `todaLax_compat_iff_isTodaLaxSys`, `isTodaLaxSys_iff_f_eq`, `todaF`, `todaF_def`,
  `todaF_apply`, `todaF01`, `todaF01_def`, `todaF01_apply`, `IsNoncommDiscreteToda`,
  `isNoncommDiscreteToda_iff`, `shiftT_todaF_eq_todaF01_iff_isNoncommDiscreteToda`,
  `isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda`,
  `exists_todaLax_compatible_iff_isNoncommDiscreteToda`, `IsCommDiscreteToda`,
  `isCommDiscreteToda_iff`, `isNoncommDiscreteToda_exp_iff_isCommDiscreteToda`.
- **Noncommutative `Quaternion ℝ` Witnesses**: `exists_noncomm_quaternion_isAdlerYamilovSystem`,
  `exists_noncomm_quaternion_isNoncommDiscreteToda`.

## Source correspondence

- Section 4.2: `\label{nc-Adler-Yamilov-r}`,
  Theorem 2, Corollary 3.
- Section 4.3: `\label{Toda-sys}`,
  `\label{d-Toda}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Noncommutative Adler–Yamilov Type System (Section 4.2) -/

section AdlerYamilov

/-- Under $f = a + p q_{10}$ and $g = b + p q_{01}$ with $a \in C(R)$, the Case 1 commutator
$[g - f, g - p q_{10}]$ from Proposition 1 vanishes identically. -/
theorem lie_first_integral_case1 {R : Type*} [Ring R] {a b f g p q10 q01 : R}
    (ha : a ∈ Subring.center R) (hf : f = a + p * q10) (hg : g = b + p * q01) :
    ⁅g - f, g - p * q10⁆ = 0 := by
  have hdiff : g - f = (g - p * q10) - a := by
    rw [hf, hg]
    abel
  have hcomm : a * (g - p * q10) = (g - p * q10) * a := mem_center_comm ha (g - p * q10)
  rw [hdiff, Ring.lie_def]
  calc
    ((g - p * q10) - a) * (g - p * q10) - (g - p * q10) * ((g - p * q10) - a)
      = (g - p * q10) * a - a * (g - p * q10) := by noncomm_ring
    _ = 0 := by rw [hcomm, sub_self]

/-- Under $g_{10} = b + p_{10} q_{11}$ with $b \in C(R)$, the Case 2 commutator
$[g - f, g_{10} - p_{10} q_{11}]$ from Proposition 1 vanishes identically. -/
theorem lie_first_integral_case2 {R : Type*} [Ring R] {b f g g10 p10 q11 : R}
    (hb : b ∈ Subring.center R) (hg10 : g10 = b + p10 * q11) :
    ⁅g - f, g10 - p10 * q11⁆ = 0 := by
  have hb' : g10 - p10 * q11 = b := by
    rw [hg10]
    abel
  rw [hb']
  exact lie_of_mem_center_right hb (g - f)

/-- Elementary quad equations of the noncommutative Adler–Yamilov type system
(`nc-Adler-Yamilov-r`, eqs. 31a–31b). -/
def IsAdlerYamilovQuad {R : Type*} [DivisionRing R]
    (a b p p10 p01 q10 q01 q11 : R) : Prop :=
  p01 = p10 - (a - b) * (1 + p * q11)⁻¹ * p ∧
    q01 = q10 + (a - b) * q11 * (1 + p * q11)⁻¹

theorem isAdlerYamilovQuad_iff {R : Type*} [DivisionRing R]
    (a b p p10 p01 q10 q01 q11 : R) :
    IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11 ↔
      p01 = p10 - (a - b) * (1 + p * q11)⁻¹ * p ∧
        q01 = q10 + (a - b) * q11 * (1 + p * q11)⁻¹ := by rfl

/-- Right-resolvent form of `IsAdlerYamilovQuad` obtained via Woodall's identity
`mul_one_add_mul_inv` (`nc-Adler-Yamilov-r`). -/
theorem isAdlerYamilovQuad_iff_right {R : Type*} [DivisionRing R]
    (a b p p10 p01 q10 q01 q11 : R) :
    IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11 ↔
      p01 = p10 - (a - b) * p * (1 + q11 * p)⁻¹ ∧
        q01 = q10 + (a - b) * (1 + q11 * p)⁻¹ * q11 := by
  rw [isAdlerYamilovQuad_iff]
  have hp : (1 + p * q11)⁻¹ * p = p * (1 + q11 * p)⁻¹ := (mul_one_add_mul_inv p q11).symm
  have hq : q11 * (1 + p * q11)⁻¹ = (1 + q11 * p)⁻¹ * q11 := mul_one_add_mul_inv q11 p
  simp only [mul_assoc, hp, hq]

/-- Lattice-wide noncommutative Adler–Yamilov type system on $\mathbb{Z} \times \mathbb{Z}$
(`nc-Adler-Yamilov-r`). -/
def IsAdlerYamilovSystem {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (p q : ℤ → ℤ → R) : Prop :=
  ∀ n m : ℤ,
    IsAdlerYamilovQuad (a n) (b m) (p n m) (p (n + 1) m) (p n (m + 1))
      (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1))

theorem isAdlerYamilovSystem_iff {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (p q : ℤ → ℤ → R) :
    IsAdlerYamilovSystem a b p q ↔
      ∀ n m : ℤ,
        IsAdlerYamilovQuad (a n) (b m) (p n m) (p (n + 1) m) (p n (m + 1))
          (q (n + 1) m) (q n (m + 1)) (q (n + 1) (m + 1)) := by rfl

/-- Any quad solution of `IsAdlerYamilovQuad` with central parameters $a, b \in C(R)$ and
$1 + p q_{11} \ne 0$ satisfies `IsDisNLSLaxSys` and both factor relations under
$f = a + p q_{10}$, $f_{01} = a + p_{01} q_{11}$, $g = b + p q_{01}$,
$g_{10} = b + p_{10} q_{11}$. -/
theorem isDisNLSLaxSys_and_factors_of_isAdlerYamilovQuad {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R)
    (hinv : 1 + p * q11 ≠ 0)
    (hAY : IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11) :
    IsDisNLSLaxSys (a + p * q10) (a + p01 * q11) (b + p * q01) (b + p10 * q11)
      p p10 p01 q10 q01 q11 ∧
    ((a + p * q10) - (b + p * q01)) * p * q11 - ((b + p * q01) - p * q10) +
      ((b + p10 * q11) - p10 * q11) = 0 ∧
    p * q11 * ((a + p * q10) - (b + p * q01)) - ((b + p * q01) - p * q10) +
      ((b + p10 * q11) - p10 * q11) = 0 := by
  rcases hAY with ⟨hp01, hq01⟩
  have hab_mem : a - b ∈ Subring.center R := Subring.sub_mem (Subring.center R) ha hb
  have hab_comm : ∀ x : R, (a - b) * x = x * (a - b) := mem_center_comm hab_mem
  have ha_comm : ∀ x : R, a * x = x * a := mem_center_comm ha
  have hb_comm : ∀ x : R, b * x = x * b := mem_center_comm hb
  let u : R := (1 + p * q11)⁻¹
  have huL : u * (1 + p * q11) = 1 := inv_mul_cancel₀ hinv
  have huR : (1 + p * q11) * u = 1 := mul_inv_cancel₀ hinv
  have hupq : u * (p * q11) = 1 - u := by
    have h1 : u + u * (p * q11) = 1 := by
      calc
        u + u * (p * q11) = u * (1 + p * q11) := by noncomm_ring
        _ = 1 := huL
    exact eq_sub_of_add_eq' h1
  have hpqu : p * q11 * u = 1 - u := by
    have h1 : u + p * q11 * u = 1 := by
      calc
        u + p * q11 * u = (1 + p * q11) * u := by noncomm_ring
        _ = 1 := huR
    exact eq_sub_of_add_eq' h1
  have hupq_comm : u * p * q11 = p * q11 * u := by
    rw [mul_assoc u p q11, hupq, hpqu]
  have hp_diff : p01 - p10 = -(a - b) * u * p := by
    rw [hp01]
    noncomm_ring
  have hq_diff : q01 - q10 = (a - b) * q11 * u := by
    rw [hq01]
    noncomm_ring
  have heq1 :
      (a + p01 * q11) + (b + p * q01) = (b + p10 * q11) + (a + p * q10) := by
    apply sub_eq_zero.mp
    calc
      (a + p01 * q11) + (b + p * q01) - ((b + p10 * q11) + (a + p * q10))
        = (p01 - p10) * q11 + p * (q01 - q10) := by noncomm_ring
      _ = -(a - b) * u * p * q11 + p * ((a - b) * q11 * u) := by rw [hp_diff, hq_diff]
      _ = -(a - b) * (u * p * q11) + ((a - b) * p) * q11 * u := by
        rw [hab_comm p]
        noncomm_ring
      _ = -(a - b) * (p * q11 * u) + (a - b) * (p * q11 * u) := by
        rw [hupq_comm]
        noncomm_ring
      _ = 0 := by noncomm_ring
  have heq3 :
      (a + p01 * q11) * p + p01 = (b + p10 * q11) * p + p10 := by
    apply sub_eq_zero.mp
    have hup : u * p * (q11 * p + 1) = p := by
      calc
        u * p * (q11 * p + 1) = u * (1 + p * q11) * p := by noncomm_ring
        _ = p := by rw [huL, one_mul]
    calc
      (a + p01 * q11) * p + p01 - ((b + p10 * q11) * p + p10)
        = (a - b) * p + (p01 - p10) * (q11 * p + 1) := by noncomm_ring
      _ = (a - b) * p - (a - b) * (u * p * (q11 * p + 1)) := by
        rw [hp_diff]
        noncomm_ring
      _ = 0 := by rw [hup, sub_self]
  have heq4 :
      q11 * (b + p * q01) + q01 = q11 * (a + p * q10) + q10 := by
    apply sub_eq_zero.mp
    have hqu : (q11 * p + 1) * q11 * u = q11 := by
      calc
        (q11 * p + 1) * q11 * u = q11 * ((1 + p * q11) * u) := by noncomm_ring
        _ = q11 := by rw [huR, mul_one]
    calc
      q11 * (b + p * q01) + q01 - (q11 * (a + p * q10) + q10)
        = -((a - b) * q11) + (q11 * p + 1) * (q01 - q10) := by
          rw [hab_comm q11]
          noncomm_ring
      _ = -((a - b) * q11) + ((a - b) * (q11 * p + 1)) * q11 * u := by
        rw [hq_diff, hab_comm (q11 * p + 1)]
        noncomm_ring
      _ = -(a - b) * q11 + (a - b) * ((q11 * p + 1) * q11 * u) := by noncomm_ring
      _ = 0 := by rw [hqu]; noncomm_ring
  have heq2 :
      (a + p01 * q11) * (b + p * q01) + p01 * q01 =
        (b + p10 * q11) * (a + p * q10) + p10 * q10 := by
    apply sub_eq_zero.mp
    have h1 :
        p01 * q11 * (b + p * q01) + p01 * q01 = p01 * (q11 * (a + p * q10) + q10) := by
      calc
        p01 * q11 * (b + p * q01) + p01 * q01 = p01 * (q11 * (b + p * q01) + q01) := by
          noncomm_ring
        _ = p01 * (q11 * (a + p * q10) + q10) := by rw [heq4]
    have h2 :
        (a * p + p01 * q11 * p + p01) * q10 = (b * p + p10 * q11 * p + p10) * q10 := by
      have h3 : a * p + p01 * q11 * p + p01 = b * p + p10 * q11 * p + p10 := by
        calc
          a * p + p01 * q11 * p + p01 = (a + p01 * q11) * p + p01 := by noncomm_ring
          _ = (b + p10 * q11) * p + p10 := heq3
          _ = b * p + p10 * q11 * p + p10 := by noncomm_ring
      rw [h3]
    have h4 :
        (a + p01 * q11) + (b + p * q01) - ((b + p10 * q11) + (a + p * q10)) = 0 :=
      sub_eq_zero.mpr heq1
    have h5 :
        a * ((a + p01 * q11) + (b + p * q01) - ((b + p10 * q11) + (a + p * q10))) = 0 := by
      rw [h4, mul_zero]
    have hc_p01 : p01 * q11 * a = a * p01 * q11 := by
      calc
        p01 * q11 * a = a * (p01 * q11) := (ha_comm (p01 * q11)).symm
        _ = a * p01 * q11 := (mul_assoc a p01 q11).symm
    have hc_p10 : a * p10 * q11 = p10 * q11 * a := by
      rw [mul_assoc a p10 q11, ha_comm (p10 * q11)]
    calc
      (a + p01 * q11) * (b + p * q01) + p01 * q01 -
          ((b + p10 * q11) * (a + p * q10) + p10 * q10)
        = a * (b + p * q01) + (p01 * q11 * (b + p * q01) + p01 * q01) -
            ((b + p10 * q11) * (a + p * q10) + p10 * q10) := by noncomm_ring
      _ = a * (b + p * q01) + p01 * (q11 * (a + p * q10) + q10) -
            ((b + p10 * q11) * (a + p * q10) + p10 * q10) := by rw [h1]
      _ = (a * p + p01 * q11 * p + p01) * q10 - (b * p + p10 * q11 * p + p10) * q10 +
            (a * b - b * a) + (p01 * q11 * a - a * p01 * q11) +
            (a * p10 * q11 - p10 * q11 * a) +
            a * ((a + p01 * q11) + (b + p * q01) - ((b + p10 * q11) + (a + p * q10))) := by
        noncomm_ring
      _ = 0 := by
        rw [h2, h5, ha_comm b, hc_p01, hc_p10]
        noncomm_ring
  have hfg : (a + p * q10) - (b + p * q01) = (a - b) * u := by
    have h1 : 1 - p * q11 * u = u := by
      rw [hpqu]
      abel
    calc
      (a + p * q10) - (b + p * q01) = (a - b) - p * (q01 - q10) := by noncomm_ring
      _ = (a - b) - ((a - b) * p) * q11 * u := by
        rw [hq_diff, hab_comm p]
        noncomm_ring
      _ = (a - b) * (1 - p * q11 * u) := by noncomm_ring
      _ = (a - b) * u := by rw [h1]
  have hg_diff :
      -((b + p * q01) - p * q10) + ((b + p10 * q11) - p10 * q11) = -(a - b) * p * q11 * u := by
    calc
      -((b + p * q01) - p * q10) + ((b + p10 * q11) - p10 * q11)
        = -p * (q01 - q10) := by noncomm_ring
      _ = -((a - b) * p) * q11 * u := by
        rw [hq_diff, hab_comm p]
        noncomm_ring
      _ = -(a - b) * p * q11 * u := by noncomm_ring
  have hfac1 :
      ((a + p * q10) - (b + p * q01)) * p * q11 - ((b + p * q01) - p * q10) +
        ((b + p10 * q11) - p10 * q11) = 0 := by
    calc
      ((a + p * q10) - (b + p * q01)) * p * q11 - ((b + p * q01) - p * q10) +
          ((b + p10 * q11) - p10 * q11)
        = (a - b) * (u * p * q11) + (-(a - b) * p * q11 * u) := by
          rw [hfg]
          have hsub :
              (a - b) * u * p * q11 - ((b + p * q01) - p * q10) +
                ((b + p10 * q11) - p10 * q11) =
              (a - b) * u * p * q11 +
                (-((b + p * q01) - p * q10) + ((b + p10 * q11) - p10 * q11)) := by abel
          rw [hsub, hg_diff]
          noncomm_ring
      _ = 0 := by
        rw [hupq_comm]
        noncomm_ring
  have hfac2 :
      p * q11 * ((a + p * q10) - (b + p * q01)) - ((b + p * q01) - p * q10) +
        ((b + p10 * q11) - p10 * q11) = 0 := by
    calc
      p * q11 * ((a + p * q10) - (b + p * q01)) - ((b + p * q01) - p * q10) +
          ((b + p10 * q11) - p10 * q11)
        = ((a - b) * (p * q11)) * u + (-(a - b) * p * q11 * u) := by
          rw [hfg]
          have hcomm_pq : p * q11 * ((a - b) * u) = ((a - b) * (p * q11)) * u := by
            rw [← mul_assoc, hab_comm (p * q11)]
          have hsub :
              p * q11 * ((a - b) * u) - ((b + p * q01) - p * q10) +
                ((b + p10 * q11) - p10 * q11) =
              p * q11 * ((a - b) * u) +
                (-((b + p * q01) - p * q10) + ((b + p10 * q11) - p10 * q11)) := by abel
          rw [hsub, hcomm_pq, hg_diff]
      _ = 0 := by noncomm_ring
  exact ⟨(isDisNLSLaxSys_iff ..).mpr ⟨heq1, heq2, heq3, heq4⟩, hfac1, hfac2⟩

/-- Theorem 2 (`nc-Adler-Yamilov-r`, `nc-Adler-Yamilov-Lax`, `eq:matM-AY`, single $\lambda$):
over a division ring $R$, for central $a, b, \lambda \in C(R)$ and $1 + p q_{11} \ne 0$, the
Adler–Yamilov quad equations hold if and only if the matrix compatibility condition
$\mathrm{M}(p_{01}, q_{11}; a, \lambda)\mathrm{M}(p, q_{01}; b, \lambda) =
\mathrm{M}(p_{10}, q_{11}; b, \lambda)\mathrm{M}(p, q_{10}; a, \lambda)$ holds at that single
spectral parameter $\lambda$. -/
theorem isAdlerYamilovQuad_iff_ayLaxMat_compat_single {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 lam : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R)
    (hlam : lam ∈ Subring.center R) (hinv : 1 + p * q11 ≠ 0) :
    IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11 ↔
      ayLaxMat p01 q11 a lam * ayLaxMat p q01 b lam =
        ayLaxMat p10 q11 b lam * ayLaxMat p q10 a lam := by
  have hinv' : 1 + q11 * p ≠ 0 := (one_add_mul_ne_zero_iff p q11).mp hinv
  have hinv'' : q11 * p + 1 ≠ 0 := by rwa [add_comm]
  constructor
  · intro hAY
    rcases (isDisNLSLaxSys_iff ..).mp
        (isDisNLSLaxSys_and_factors_of_isAdlerYamilovQuad ha hb hinv hAY).1 with
      ⟨hlin, hb_eq, hc_eq, hd_eq⟩
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2_mul_apply_00, ayLaxMat_00, ayLaxMat_01, ayLaxMat_10]
      have hcf : (a + p01 * q11) * lam = lam * (a + p01 * q11) :=
        (mem_center_comm hlam (a + p01 * q11)).symm
      have hcg : (b + p10 * q11) * lam = lam * (b + p10 * q11) :=
        (mem_center_comm hlam (b + p10 * q11)).symm
      calc
        (lam + (a + p01 * q11)) * (lam + (b + p * q01)) + p01 * q01
          = lam * lam + ((a + p01 * q11) * lam + lam * (b + p * q01)) +
              ((a + p01 * q11) * (b + p * q01) + p01 * q01) := by noncomm_ring
        _ = lam * lam + lam * ((a + p01 * q11) + (b + p * q01)) +
              ((a + p01 * q11) * (b + p * q01) + p01 * q01) := by rw [hcf, ← mul_add]
        _ = lam * lam + lam * ((b + p10 * q11) + (a + p * q10)) +
              ((b + p10 * q11) * (a + p * q10) + p10 * q10) := by rw [hlin, hb_eq]
        _ = lam * lam + ((b + p10 * q11) * lam + lam * (a + p * q10)) +
              ((b + p10 * q11) * (a + p * q10) + p10 * q10) := by rw [mul_add, hcg]
        _ = (lam + (b + p10 * q11)) * (lam + (a + p * q10)) + p10 * q10 := by noncomm_ring
    · simp only [mat2_mul_apply_01, ayLaxMat_00, ayLaxMat_01, ayLaxMat_11]
      calc
        (lam + (a + p01 * q11)) * p + p01 * 1
          = lam * p + ((a + p01 * q11) * p + p01) := by noncomm_ring
        _ = lam * p + ((b + p10 * q11) * p + p10) := by rw [hc_eq]
        _ = (lam + (b + p10 * q11)) * p + p10 * 1 := by noncomm_ring
    · simp only [mat2_mul_apply_10, ayLaxMat_00, ayLaxMat_10, ayLaxMat_11]
      calc
        q11 * (lam + (b + p * q01)) + 1 * q01
          = q11 * lam + (q11 * (b + p * q01) + q01) := by noncomm_ring
        _ = q11 * lam + (q11 * (a + p * q10) + q10) := by rw [hd_eq]
        _ = q11 * (lam + (a + p * q10)) + 1 * q10 := by noncomm_ring
    · simp only [mat2_mul_apply_11, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11]
  · intro hmat
    have h01 := congrFun (congrFun hmat 0) 1
    have h10 := congrFun (congrFun hmat 1) 0
    simp only [mat2_mul_apply_01, mat2_mul_apply_10,
      ayLaxMat_00, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11, mul_one, one_mul] at h01 h10
    have hc : (a + p01 * q11) * p + p01 = (b + p10 * q11) * p + p10 := by
      apply add_left_cancel (a := lam * p)
      calc
        lam * p + ((a + p01 * q11) * p + p01)
          = (lam + (a + p01 * q11)) * p + p01 := by noncomm_ring
        _ = (lam + (b + p10 * q11)) * p + p10 := h01
        _ = lam * p + ((b + p10 * q11) * p + p10) := by noncomm_ring
    have hd : q11 * (b + p * q01) + q01 = q11 * (a + p * q10) + q10 := by
      apply add_left_cancel (a := q11 * lam)
      calc
        q11 * lam + (q11 * (b + p * q01) + q01)
          = q11 * (lam + (b + p * q01)) + q01 := by noncomm_ring
        _ = q11 * (lam + (a + p * q10)) + q10 := h10
        _ = q11 * lam + (q11 * (a + p * q10) + q10) := by noncomm_ring
    have hp_mul : (p01 - p10) * (q11 * p + 1) = -(a - b) * p := by
      apply sub_eq_zero.mp
      calc
        (p01 - p10) * (q11 * p + 1) - -(a - b) * p
          = ((a + p01 * q11) * p + p01) - ((b + p10 * q11) * p + p10) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hc
    have hq_mul : (q11 * p + 1) * (q01 - q10) = (a - b) * q11 := by
      have ha_comm : q11 * a = a * q11 := (mem_center_comm ha q11).symm
      have hb_comm : q11 * b = b * q11 := (mem_center_comm hb q11).symm
      apply sub_eq_zero.mp
      calc
        (q11 * p + 1) * (q01 - q10) - (a - b) * q11
          = (q11 * (b + p * q01) + q01) - (q11 * (a + p * q10) + q10) +
              (q11 * a - a * q11) + (b * q11 - q11 * b) := by noncomm_ring
        _ = 0 := by rw [hd, ha_comm, hb_comm]; noncomm_ring
    rw [isAdlerYamilovQuad_iff_right]
    refine ⟨?_, ?_⟩
    · have hp_div : p01 - p10 = -(a - b) * p * (1 + q11 * p)⁻¹ := by
        calc
          p01 - p10 = (p01 - p10) * (q11 * p + 1) * (q11 * p + 1)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hinv'', mul_one]
          _ = -(a - b) * p * (q11 * p + 1)⁻¹ := by rw [hp_mul]
          _ = -(a - b) * p * (1 + q11 * p)⁻¹ := by rw [add_comm (q11 * p) 1]
      calc
        p01 = -(a - b) * p * (1 + q11 * p)⁻¹ + p10 := eq_add_of_sub_eq hp_div
        _ = p10 + -(a - b) * p * (1 + q11 * p)⁻¹ := add_comm _ _
        _ = p10 - (a - b) * p * (1 + q11 * p)⁻¹ := by noncomm_ring
    · have hq_div : q01 - q10 = (a - b) * (1 + q11 * p)⁻¹ * q11 := by
        have hab_mem : a - b ∈ Subring.center R := Subring.sub_mem (Subring.center R) ha hb
        have hab_comm : (1 + q11 * p)⁻¹ * (a - b) = (a - b) * (1 + q11 * p)⁻¹ :=
          (mem_center_comm hab_mem (1 + q11 * p)⁻¹).symm
        calc
          q01 - q10 = (q11 * p + 1)⁻¹ * ((q11 * p + 1) * (q01 - q10)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hinv'', one_mul]
          _ = (q11 * p + 1)⁻¹ * ((a - b) * q11) := by rw [hq_mul]
          _ = ((1 + q11 * p)⁻¹ * (a - b)) * q11 := by rw [add_comm (q11 * p) 1, mul_assoc]
          _ = (a - b) * (1 + q11 * p)⁻¹ * q11 := by rw [hab_comm]
      rw [eq_add_of_sub_eq hq_div, add_comm]

/-- Theorem 2 (`nc-Adler-Yamilov-r`, `nc-Adler-Yamilov-Lax`, `eq:matM-AY`, all central $\lambda$):
equivalence between `IsAdlerYamilovQuad` and matrix Lax compatibility for all
$\lambda \in C(R)$. -/
theorem isAdlerYamilovQuad_iff_ayLaxMat_compat {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R)
    (hinv : 1 + p * q11 ≠ 0) :
    IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11 ↔
      ∀ lam ∈ Subring.center R,
        ayLaxMat p01 q11 a lam * ayLaxMat p q01 b lam =
          ayLaxMat p10 q11 b lam * ayLaxMat p q10 a lam :=
  ⟨fun h _ hlam ↦ (isAdlerYamilovQuad_iff_ayLaxMat_compat_single ha hb hlam hinv).mp h,
   fun h ↦ (isAdlerYamilovQuad_iff_ayLaxMat_compat_single ha hb
     (Subring.zero_mem _) hinv).mpr (h 0 (Subring.zero_mem _))⟩

/-- Theorem 2 (`nc-Adler-Yamilov-r`, `nc-Adler-Yamilov-Lax`, lattice single-$\lambda$ form):
equivalence between `IsAdlerYamilovSystem` on $\mathbb{Z} \times \mathbb{Z}$ and discrete Lax
compatibility at any single central spectral parameter $\lambda \in C(R)$. -/
theorem isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    {lam : R} (hlam : lam ∈ Subring.center R) :
    IsAdlerYamilovSystem a b p q ↔
      IsDiscreteLaxCompatible
        (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
        (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) := by
  rw [isAdlerYamilovSystem_iff, isDiscreteLaxCompatible_iff]
  refine forall₂_congr fun n m ↦ ?_
  simp only [shiftT_apply, shiftS_apply]
  exact isAdlerYamilovQuad_iff_ayLaxMat_compat_single (ha n) (hb m) hlam (hinv n m)

/-- Theorem 2 (`nc-Adler-Yamilov-r`, `nc-Adler-Yamilov-Lax`, lattice form): equivalence between
`IsAdlerYamilovSystem` on $\mathbb{Z} \times \mathbb{Z}$ and discrete Lax compatibility for all
$\lambda \in C(R)$. -/
theorem isAdlerYamilovSystem_iff_isDiscreteLaxCompatible {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) :
    IsAdlerYamilovSystem a b p q ↔
      ∀ lam ∈ Subring.center R,
        IsDiscreteLaxCompatible
          (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
          (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) :=
  ⟨fun h _ hlam ↦
    (isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinv hlam).mp h,
   fun h ↦
    (isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinv
      (Subring.zero_mem _)).mpr (h 0 (Subring.zero_mem _))⟩

/-- Corollary 3 (`nc-Adler-Yamilov-r`, quad Case 1 embedding): every solution of
`IsAdlerYamilovQuad` with central $a, b \in C(R)$ and $1 + p q_{11} \ne 0$ yields a solution of
the first discrete NLS system `IsDisNLSSys1` (`NLS-dis1`) via $f = a + p q_{10}$,
$f_{01} = a + p_{01} q_{11}$, $g = b + p q_{01}$, $g_{10} = b + p_{10} q_{11}$. -/
theorem isDisNLSSys1_of_isAdlerYamilovQuad {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R)
    (hinv : 1 + p * q11 ≠ 0)
    (hAY : IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11) :
    IsDisNLSSys1 (a + p * q10) (a + p01 * q11) (b + p * q01) (b + p10 * q11)
      p p10 p01 q10 q01 q11 := by
  rcases isDisNLSLaxSys_and_factors_of_isAdlerYamilovQuad ha hb hinv hAY with ⟨hLax, hfac1, _⟩
  exact isDisNLSSys1_of_isDisNLSLaxSys_of_factor hLax hfac1 hinv

/-- Corollary 3 (`nc-Adler-Yamilov-r`, quad Case 2 embedding): every solution of
`IsAdlerYamilovQuad` with central $a, b \in C(R)$ and $1 + p q_{11} \ne 0$ yields a solution of
the second discrete NLS system `IsDisNLSSys2` (`NLS-dis`) via $f = a + p q_{10}$,
$f_{01} = a + p_{01} q_{11}$, $g = b + p q_{01}$, $g_{10} = b + p_{10} q_{11}$. -/
theorem isDisNLSSys2_of_isAdlerYamilovQuad {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R)
    (hinv : 1 + p * q11 ≠ 0)
    (hAY : IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11) :
    IsDisNLSSys2 (a + p * q10) (a + p01 * q11) (b + p * q01) (b + p10 * q11)
      p p10 p01 q10 q01 q11 := by
  rcases isDisNLSLaxSys_and_factors_of_isAdlerYamilovQuad ha hb hinv hAY with ⟨hLax, _, hfac2⟩
  exact isDisNLSSys2_of_isDisNLSLaxSys_of_factor hLax hfac2 hinv

/-- Corollary 3 (`nc-Adler-Yamilov-r`, lattice Case 1 embedding): every solution of
`IsAdlerYamilovSystem` embeds into `IsDisNLSSys1Lattice` (`NLS-dis1`) via
$f(n, m) = a(n) + p(n, m) q(n + 1, m)$ and $g(n, m) = b(m) + p(n, m) q(n, m + 1)$. -/
theorem isDisNLSSys1Lattice_of_isAdlerYamilovSystem {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hAY : IsAdlerYamilovSystem a b p q) :
    IsDisNLSSys1Lattice
      (fun n m ↦ a n + p n m * q (n + 1) m)
      (fun n m ↦ b m + p n m * q n (m + 1))
      p q :=
  (isDisNLSSys1Lattice_iff ..).mpr fun n m ↦
    isDisNLSSys1_of_isAdlerYamilovQuad (ha n) (hb m) (hinv n m) (hAY n m)

/-- Corollary 3 (`nc-Adler-Yamilov-r`, lattice Case 2 embedding): every solution of
`IsAdlerYamilovSystem` embeds into `IsDisNLSSys2Lattice` (`NLS-dis`) via
$f(n, m) = a(n) + p(n, m) q(n + 1, m)$ and $g(n, m) = b(m) + p(n, m) q(n, m + 1)$. -/
theorem isDisNLSSys2Lattice_of_isAdlerYamilovSystem {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hAY : IsAdlerYamilovSystem a b p q) :
    IsDisNLSSys2Lattice
      (fun n m ↦ a n + p n m * q (n + 1) m)
      (fun n m ↦ b m + p n m * q n (m + 1))
      p q :=
  (isDisNLSSys2Lattice_iff ..).mpr fun n m ↦
    isDisNLSSys2_of_isAdlerYamilovQuad (ha n) (hb m) (hinv n m) (hAY n m)

/-- Identification of the Adler–Yamilov Lax matrix `ayLaxMat x y a lam` (`eq:matM-AY`) with the
reduced continuous Darboux matrix $\mathrm{M}(xy + a, x, y; \lambda)$ (`DT2-10`), showing that
the Adler–Yamilov Lax pair is the Bianchi compatibility (`bianchi`) of continuous Darboux
transformations. -/
theorem ayLaxMat_eq_darbouxMatM {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam = darbouxMatM (x * y + a) x y lam := by
  rw [ayLaxMat_def, add_comm]

/-- Left scaling symmetry of `IsAdlerYamilovQuad`: invariance under
$(p, q) \mapsto (\alpha p, q \alpha^{-1})$ for $\alpha \ne 0$ and central $a, b \in C(R)$. -/
theorem isAdlerYamilovQuad_scale {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 alpha : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R) (halpha : alpha ≠ 0)
    (hAY : IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11) :
    IsAdlerYamilovQuad a b (alpha * p) (alpha * p10) (alpha * p01)
      (q10 * alpha⁻¹) (q01 * alpha⁻¹) (q11 * alpha⁻¹) := by
  rcases hAY with ⟨hp01, hq01⟩
  have hab_mem : a - b ∈ Subring.center R := Subring.sub_mem (Subring.center R) ha hb
  have hab_alpha : alpha * (a - b) = (a - b) * alpha := (mem_center_comm hab_mem alpha).symm
  have h1 : 1 + alpha * p * (q11 * alpha⁻¹) = alpha * (1 + p * q11) * alpha⁻¹ := by
    calc
      1 + alpha * p * (q11 * alpha⁻¹)
        = alpha * alpha⁻¹ + alpha * (p * q11) * alpha⁻¹ := by
          rw [mul_inv_cancel₀ halpha]
          noncomm_ring
      _ = alpha * (1 + p * q11) * alpha⁻¹ := by noncomm_ring
  have hinv_conj :
      (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ = alpha * (1 + p * q11)⁻¹ * alpha⁻¹ := by
    rw [h1, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have h_left :
      (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ * (alpha * p) = alpha * ((1 + p * q11)⁻¹ * p) := by
    calc
      (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ * (alpha * p)
        = (alpha * (1 + p * q11)⁻¹ * alpha⁻¹) * (alpha * p) := by rw [hinv_conj]
      _ = alpha * (1 + p * q11)⁻¹ * (alpha⁻¹ * alpha) * p := by noncomm_ring
      _ = alpha * ((1 + p * q11)⁻¹ * p) := by
        rw [inv_mul_cancel₀ halpha]
        noncomm_ring
  have h_right :
      (q11 * alpha⁻¹) * (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ =
        (q11 * (1 + p * q11)⁻¹) * alpha⁻¹ := by
    calc
      (q11 * alpha⁻¹) * (1 + alpha * p * (q11 * alpha⁻¹))⁻¹
        = (q11 * alpha⁻¹) * (alpha * (1 + p * q11)⁻¹ * alpha⁻¹) := by rw [hinv_conj]
      _ = q11 * (alpha⁻¹ * alpha) * (1 + p * q11)⁻¹ * alpha⁻¹ := by noncomm_ring
      _ = (q11 * (1 + p * q11)⁻¹) * alpha⁻¹ := by
        rw [inv_mul_cancel₀ halpha]
        noncomm_ring
  rw [isAdlerYamilovQuad_iff]
  refine ⟨?_, ?_⟩
  · calc
      alpha * p01 = alpha * (p10 - (a - b) * (1 + p * q11)⁻¹ * p) := by rw [hp01]
      _ = alpha * p10 - (alpha * (a - b)) * ((1 + p * q11)⁻¹ * p) := by noncomm_ring
      _ = alpha * p10 - (a - b) * (alpha * ((1 + p * q11)⁻¹ * p)) := by
        rw [hab_alpha]
        noncomm_ring
      _ = alpha * p10 - (a - b) * ((1 + alpha * p * (q11 * alpha⁻¹))⁻¹ * (alpha * p)) := by
        rw [h_left]
      _ = alpha * p10 - (a - b) * (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ * (alpha * p) := by
        noncomm_ring
  · calc
      q01 * alpha⁻¹ = (q10 + (a - b) * q11 * (1 + p * q11)⁻¹) * alpha⁻¹ := by rw [hq01]
      _ = q10 * alpha⁻¹ + (a - b) * ((q11 * (1 + p * q11)⁻¹) * alpha⁻¹) := by noncomm_ring
      _ = q10 * alpha⁻¹ +
            (a - b) * ((q11 * alpha⁻¹) * (1 + alpha * p * (q11 * alpha⁻¹))⁻¹) := by
        rw [h_right]
      _ = q10 * alpha⁻¹ +
            (a - b) * (q11 * alpha⁻¹) * (1 + alpha * p * (q11 * alpha⁻¹))⁻¹ := by
        noncomm_ring

/-- Left scaling symmetry of `IsAdlerYamilovSystem` on $\mathbb{Z} \times \mathbb{Z}$:
invariance under $(p, q) \mapsto (\alpha p, q \alpha^{-1})$ for $\alpha \ne 0$. -/
theorem isAdlerYamilovSystem_scale {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    {alpha : R} (halpha : alpha ≠ 0)
    (hAY : IsAdlerYamilovSystem a b p q) :
    IsAdlerYamilovSystem a b (fun n m ↦ alpha * p n m) (fun n m ↦ q n m * alpha⁻¹) :=
  fun n m ↦ isAdlerYamilovQuad_scale (ha n) (hb m) halpha (hAY n m)

/-- Right scaling symmetry of `IsAdlerYamilovQuad`: invariance under
$(p, q) \mapsto (p \beta, \beta^{-1} q)$ for $\beta \ne 0$ and central $a, b \in C(R)$. -/
theorem isAdlerYamilovQuad_scale_right {R : Type*} [DivisionRing R]
    {a b p p10 p01 q10 q01 q11 beta : R}
    (ha : a ∈ Subring.center R) (hb : b ∈ Subring.center R) (hbeta : beta ≠ 0)
    (hAY : IsAdlerYamilovQuad a b p p10 p01 q10 q01 q11) :
    IsAdlerYamilovQuad a b (p * beta) (p10 * beta) (p01 * beta)
      (beta⁻¹ * q10) (beta⁻¹ * q01) (beta⁻¹ * q11) := by
  rcases (isAdlerYamilovQuad_iff_right a b p p10 p01 q10 q01 q11).mp hAY with ⟨hp01, hq01⟩
  have hab_mem : a - b ∈ Subring.center R := Subring.sub_mem (Subring.center R) ha hb
  have hab_beta : beta⁻¹ * (a - b) = (a - b) * beta⁻¹ :=
    (mem_center_comm hab_mem beta⁻¹).symm
  have h1 : 1 + beta⁻¹ * q11 * (p * beta) = beta⁻¹ * (1 + q11 * p) * beta := by
    calc
      1 + beta⁻¹ * q11 * (p * beta)
        = beta⁻¹ * beta + beta⁻¹ * (q11 * p) * beta := by
          rw [inv_mul_cancel₀ hbeta]
          noncomm_ring
      _ = beta⁻¹ * (1 + q11 * p) * beta := by noncomm_ring
  have hinv_conj :
      (1 + beta⁻¹ * q11 * (p * beta))⁻¹ = beta⁻¹ * (1 + q11 * p)⁻¹ * beta := by
    rw [h1, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have h_left :
      (p * beta) * (1 + beta⁻¹ * q11 * (p * beta))⁻¹ = p * (1 + q11 * p)⁻¹ * beta := by
    calc
      (p * beta) * (1 + beta⁻¹ * q11 * (p * beta))⁻¹
        = (p * beta) * (beta⁻¹ * (1 + q11 * p)⁻¹ * beta) := by rw [hinv_conj]
      _ = p * (beta * beta⁻¹) * (1 + q11 * p)⁻¹ * beta := by noncomm_ring
      _ = p * (1 + q11 * p)⁻¹ * beta := by
        rw [mul_inv_cancel₀ hbeta]
        noncomm_ring
  have h_right :
      (1 + beta⁻¹ * q11 * (p * beta))⁻¹ * (beta⁻¹ * q11) =
        beta⁻¹ * ((1 + q11 * p)⁻¹ * q11) := by
    calc
      (1 + beta⁻¹ * q11 * (p * beta))⁻¹ * (beta⁻¹ * q11)
        = (beta⁻¹ * (1 + q11 * p)⁻¹ * beta) * (beta⁻¹ * q11) := by rw [hinv_conj]
      _ = beta⁻¹ * (1 + q11 * p)⁻¹ * (beta * beta⁻¹) * q11 := by noncomm_ring
      _ = beta⁻¹ * ((1 + q11 * p)⁻¹ * q11) := by
        rw [mul_inv_cancel₀ hbeta]
        noncomm_ring
  rw [isAdlerYamilovQuad_iff_right]
  refine ⟨?_, ?_⟩
  · calc
      p01 * beta = (p10 - (a - b) * p * (1 + q11 * p)⁻¹) * beta := by rw [hp01]
      _ = p10 * beta - (a - b) * (p * (1 + q11 * p)⁻¹ * beta) := by noncomm_ring
      _ = p10 * beta -
            (a - b) * ((p * beta) * (1 + beta⁻¹ * q11 * (p * beta))⁻¹) := by
        rw [h_left]
      _ = p10 * beta - (a - b) * (p * beta) * (1 + beta⁻¹ * q11 * (p * beta))⁻¹ := by
        noncomm_ring
  · calc
      beta⁻¹ * q01 = beta⁻¹ * (q10 + (a - b) * (1 + q11 * p)⁻¹ * q11) := by rw [hq01]
      _ = beta⁻¹ * q10 + (beta⁻¹ * (a - b)) * ((1 + q11 * p)⁻¹ * q11) := by noncomm_ring
      _ = beta⁻¹ * q10 + (a - b) * (beta⁻¹ * ((1 + q11 * p)⁻¹ * q11)) := by
        rw [hab_beta]
        noncomm_ring
      _ = beta⁻¹ * q10 +
            (a - b) * ((1 + beta⁻¹ * q11 * (p * beta))⁻¹ * (beta⁻¹ * q11)) := by
        rw [h_right]
      _ = beta⁻¹ * q10 +
            (a - b) * (1 + beta⁻¹ * q11 * (p * beta))⁻¹ * (beta⁻¹ * q11) := by
        noncomm_ring

/-- Right scaling symmetry of `IsAdlerYamilovSystem` on $\mathbb{Z} \times \mathbb{Z}$:
invariance under $(p, q) \mapsto (p \beta, \beta^{-1} q)$ for $\beta \ne 0$. -/
theorem isAdlerYamilovSystem_scale_right {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {p q : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    {beta : R} (hbeta : beta ≠ 0)
    (hAY : IsAdlerYamilovSystem a b p q) :
    IsAdlerYamilovSystem a b (fun n m ↦ p n m * beta) (fun n m ↦ beta⁻¹ * q n m) :=
  fun n m ↦ isAdlerYamilovQuad_scale_right (ha n) (hb m) hbeta (hAY n m)

end AdlerYamilov

/-! ### 2. Noncommutative Discrete Toda Equation (Section 4.3) -/

section NoncommDiscreteToda

/-- The algebraic compatibility system (`Toda-sys`, eqs. 34a–34e) arising from the discrete Toda
Lax pair $\mathcal{S}(\Psi) = \mathrm{M}(f, p; \lambda) \Psi$ (`DT-10-deg`) and
$\mathcal{T}(\Psi) = \mathrm{M}(p, q_{01}; b(m), \lambda) \Psi$ (`eq:matM-AY`). -/
def IsTodaLaxSys {R : Type*} [DivisionRing R]
    (b f f01 p p10 p01 q01 q11 : R) : Prop :=
  f01 + p * q01 = f + p10 * q11 ∧
    f01 * (b + p * q01) + p01 * q01 = (b + p10 * q11) * f + p10 * p⁻¹ ∧
    f01 * p + p01 = (b + p10 * q11) * p ∧
    p01⁻¹ * (b + p * q01) = q11 * f + p⁻¹ ∧
    p01⁻¹ = q11

theorem isTodaLaxSys_iff {R : Type*} [DivisionRing R]
    (b f f01 p p10 p01 q01 q11 : R) :
    IsTodaLaxSys b f f01 p p10 p01 q01 q11 ↔
      f01 + p * q01 = f + p10 * q11 ∧
        f01 * (b + p * q01) + p01 * q01 = (b + p10 * q11) * f + p10 * p⁻¹ ∧
        f01 * p + p01 = (b + p10 * q11) * p ∧
        p01⁻¹ * (b + p * q01) = q11 * f + p⁻¹ ∧
        p01⁻¹ = q11 := by rfl

/-- Equivalence between matrix Lax compatibility
$\mathrm{M}(f_{01}, p_{01}; \lambda)\mathrm{M}(p, q_{01}; b, \lambda) =
\mathrm{M}(p_{10}, q_{11}; b, \lambda)\mathrm{M}(f, p; \lambda)$
for central spectral parameter $\lambda \in C(R)$ and the algebraic system `IsTodaLaxSys`
(`Toda-sys`, eqs. 34a–34e) whenever $p \ne 0$. -/
theorem todaLax_compat_iff_isTodaLaxSys {R : Type*} [DivisionRing R]
    {b f f01 p p10 p01 q01 q11 : R} (hp : p ≠ 0) :
    (∀ lam ∈ Subring.center R,
      darbouxMatMDege f01 p01 lam * ayLaxMat p q01 b lam =
        ayLaxMat p10 q11 b lam * darbouxMatMDege f p lam) ↔
      IsTodaLaxSys b f f01 p p10 p01 q01 q11 := by
  rw [isTodaLaxSys_iff]
  constructor
  · intro h
    have h0 := h 0 (Subring.zero_mem (Subring.center R))
    have h1 := h 1 (Subring.one_mem (Subring.center R))
    have h0_00 := congrFun (congrFun h0 0) 0
    have h0_01 := congrFun (congrFun h0 0) 1
    have h0_10 := congrFun (congrFun h0 1) 0
    have h0_11 := congrFun (congrFun h0 1) 1
    have h1_00 := congrFun (congrFun h1 0) 0
    simp only [mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
      darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_10, darbouxMatMDege_11,
      ayLaxMat_00, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11,
      zero_add, mul_one, mul_zero, add_zero] at h0_00 h0_01 h0_10 h0_11 h1_00
    have hb_comm : f01 + b = b + f01 := add_comm f01 b
    have ha : f01 + p * q01 = f + p10 * q11 := by
      have hdiff :
          ((1 + f01) * (1 + (b + p * q01)) + p01 * q01) -
            (f01 * (b + p * q01) + p01 * q01) =
          ((1 + (b + p10 * q11)) * (1 + f) + p10 * p⁻¹) -
            ((b + p10 * q11) * f + p10 * p⁻¹) := by
        rw [h1_00, h0_00]
      have hL :
          ((1 + f01) * (1 + (b + p * q01)) + p01 * q01) -
            (f01 * (b + p * q01) + p01 * q01) = 1 + b + (f01 + p * q01) := by
        calc
          ((1 + f01) * (1 + (b + p * q01)) + p01 * q01) -
              (f01 * (b + p * q01) + p01 * q01)
            = 1 + (f01 + b) + p * q01 := by noncomm_ring
          _ = 1 + (b + f01) + p * q01 := by rw [hb_comm]
          _ = 1 + b + (f01 + p * q01) := by abel
      have hR :
          ((1 + (b + p10 * q11)) * (1 + f) + p10 * p⁻¹) -
            ((b + p10 * q11) * f + p10 * p⁻¹) = 1 + b + (f + p10 * q11) := by
        noncomm_ring
      rw [hL, hR] at hdiff
      exact add_left_cancel hdiff
    have h0_10' : p01⁻¹ * (b + p * q01) = q11 * f + p⁻¹ := by
      simpa only [zero_mul, add_zero, one_mul] using h0_10
    exact ⟨ha, h0_00, h0_01, h0_10', mul_right_cancel₀ hp h0_11⟩
  · rintro ⟨ha, hb_eq, hc, hd, he⟩ lam hlam
    have hlam_f01 : f01 * lam = lam * f01 := (mem_center_comm hlam f01).symm
    have hlam_b : (b + p10 * q11) * lam = lam * (b + p10 * q11) :=
      (mem_center_comm hlam (b + p10 * q11)).symm
    have hb_comm : f01 + b = b + f01 := add_comm f01 b
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2_mul_apply_00, darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_10,
        ayLaxMat_00, ayLaxMat_01, ayLaxMat_10]
      have hlin : f01 + (b + p * q01) = (b + p10 * q11) + f := by
        calc
          f01 + (b + p * q01) = (f01 + b) + p * q01 := by abel
          _ = (b + f01) + p * q01 := by rw [hb_comm]
          _ = b + (f01 + p * q01) := by abel
          _ = b + (f + p10 * q11) := by rw [ha]
          _ = (b + p10 * q11) + f := by abel
      calc
        (lam + f01) * (lam + (b + p * q01)) + p01 * q01
          = lam * lam + (f01 * lam + lam * (b + p * q01)) +
              (f01 * (b + p * q01) + p01 * q01) := by noncomm_ring
        _ = lam * lam + lam * (f01 + (b + p * q01)) +
              (f01 * (b + p * q01) + p01 * q01) := by rw [hlam_f01, ← mul_add]
        _ = lam * lam + lam * ((b + p10 * q11) + f) +
              ((b + p10 * q11) * f + p10 * p⁻¹) := by rw [hlin, hb_eq]
        _ = lam * lam + ((b + p10 * q11) * lam + lam * f) +
              ((b + p10 * q11) * f + p10 * p⁻¹) := by rw [mul_add, hlam_b]
        _ = (lam + (b + p10 * q11)) * (lam + f) + p10 * p⁻¹ := by noncomm_ring
    · simp only [mat2_mul_apply_01, darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDege_11,
        ayLaxMat_00, ayLaxMat_01, ayLaxMat_11]
      calc
        (lam + f01) * p + p01 * 1 = lam * p + (f01 * p + p01) := by noncomm_ring
        _ = lam * p + (b + p10 * q11) * p := by rw [hc]
        _ = (lam + (b + p10 * q11)) * p + p10 * 0 := by noncomm_ring
    · simp only [mat2_mul_apply_10, darbouxMatMDege_00, darbouxMatMDege_10, darbouxMatMDege_11,
        ayLaxMat_00, ayLaxMat_10, ayLaxMat_11]
      calc
        p01⁻¹ * (lam + (b + p * q01)) + 0 * q01
          = p01⁻¹ * lam + p01⁻¹ * (b + p * q01) := by noncomm_ring
        _ = p01⁻¹ * lam + (q11 * f + p⁻¹) := by rw [hd]
        _ = q11 * lam + (q11 * f + p⁻¹) := by rw [he]
        _ = q11 * (lam + f) + 1 * p⁻¹ := by noncomm_ring
    · simp only [mat2_mul_apply_11, darbouxMatMDege_01, darbouxMatMDege_10, darbouxMatMDege_11,
        ayLaxMat_01, ayLaxMat_10, ayLaxMat_11]
      rw [he]
      noncomm_ring

/-- Quad reduction (`f01`, `f`, eqs. 35–36): under $p = q_{10}^{-1}$, $p_{10} = q_{20}^{-1}$,
and $p_{01} = q_{11}^{-1}$ with $q_{10} \ne 0$ and $q_{11} \ne 0$, system `IsTodaLaxSys` is
equivalent to $f_{01} = b + q_{20}^{-1} q_{11} - q_{11}^{-1} q_{10}$ and
$f = b + q_{10}^{-1} q_{01} - q_{11}^{-1} q_{10}$. -/
theorem isTodaLaxSys_iff_f_eq {R : Type*} [DivisionRing R]
    {b f f01 q10 q01 q11 q20 : R}
    (hb : b ∈ Subring.center R) (hq10 : q10 ≠ 0) (hq11 : q11 ≠ 0) :
    IsTodaLaxSys b f f01 q10⁻¹ q20⁻¹ q11⁻¹ q01 q11 ↔
      f01 = b + q20⁻¹ * q11 - q11⁻¹ * q10 ∧
        f = b + q10⁻¹ * q01 - q11⁻¹ * q10 := by
  rw [isTodaLaxSys_iff]
  constructor
  · rintro ⟨_, _, hc, hd, _⟩
    have hf01 : f01 = b + q20⁻¹ * q11 - q11⁻¹ * q10 := by
      have hc' : (f01 + q11⁻¹ * q10) * q10⁻¹ = (b + q20⁻¹ * q11) * q10⁻¹ := by
        calc
          (f01 + q11⁻¹ * q10) * q10⁻¹ = f01 * q10⁻¹ + q11⁻¹ * (q10 * q10⁻¹) := by noncomm_ring
          _ = f01 * q10⁻¹ + q11⁻¹ := by rw [mul_inv_cancel₀ hq10, mul_one]
          _ = (b + q20⁻¹ * q11) * q10⁻¹ := hc
      exact eq_sub_of_add_eq (mul_right_cancel₀ (inv_ne_zero hq10) hc')
    have hf : f = b + q10⁻¹ * q01 - q11⁻¹ * q10 := by
      rw [inv_inv, inv_inv] at hd
      have hd' : q11 * (b + q10⁻¹ * q01) = q11 * (f + q11⁻¹ * q10) := by
        calc
          q11 * (b + q10⁻¹ * q01) = q11 * f + q10 := hd
          _ = q11 * f + (q11 * q11⁻¹) * q10 := by rw [mul_inv_cancel₀ hq11, one_mul]
          _ = q11 * (f + q11⁻¹ * q10) := by noncomm_ring
      exact eq_sub_of_add_eq (mul_left_cancel₀ hq11 hd').symm
    exact ⟨hf01, hf⟩
  · rintro ⟨hf01, hf⟩
    have ha : f01 + q10⁻¹ * q01 = f + q20⁻¹ * q11 := by
      rw [hf01, hf]
      abel
    have hc : f01 * q10⁻¹ + q11⁻¹ = (b + q20⁻¹ * q11) * q10⁻¹ := by
      rw [hf01]
      calc
        (b + q20⁻¹ * q11 - q11⁻¹ * q10) * q10⁻¹ + q11⁻¹
          = (b + q20⁻¹ * q11) * q10⁻¹ - q11⁻¹ * (q10 * q10⁻¹) + q11⁻¹ := by noncomm_ring
        _ = (b + q20⁻¹ * q11) * q10⁻¹ := by rw [mul_inv_cancel₀ hq10]; noncomm_ring
    have hd : (q11⁻¹)⁻¹ * (b + q10⁻¹ * q01) = q11 * f + (q10⁻¹)⁻¹ := by
      rw [inv_inv, inv_inv, hf]
      calc
        q11 * (b + q10⁻¹ * q01)
          = q11 * (b + q10⁻¹ * q01 - q11⁻¹ * q10) + (q11 * q11⁻¹) * q10 := by noncomm_ring
        _ = q11 * (b + q10⁻¹ * q01 - q11⁻¹ * q10) + q10 := by rw [mul_inv_cancel₀ hq11, one_mul]
    have hb_comm : b * (q11⁻¹ * q10) = q11⁻¹ * (b * q10) := by
      rw [← mul_assoc, mem_center_comm hb q11⁻¹, mul_assoc]
    have hb_eq :
        f01 * (b + q10⁻¹ * q01) + q11⁻¹ * q01 = (b + q20⁻¹ * q11) * f + q20⁻¹ * (q10⁻¹)⁻¹ := by
      have h_b_plus : b + q10⁻¹ * q01 = f + q11⁻¹ * q10 := by
        rw [hf]
        abel
      have h_zero : b - f - q11⁻¹ * q10 + q10⁻¹ * q01 = 0 := by
        rw [hf]
        abel
      rw [inv_inv]
      calc
        f01 * (b + q10⁻¹ * q01) + q11⁻¹ * q01
          = (b + q20⁻¹ * q11 - q11⁻¹ * q10) * (f + q11⁻¹ * q10) + q11⁻¹ * q01 := by
            rw [hf01, h_b_plus]
        _ = (b + q20⁻¹ * q11) * f + b * (q11⁻¹ * q10) + q20⁻¹ * (q11 * q11⁻¹) * q10 -
              q11⁻¹ * q10 * f - q11⁻¹ * q10 * q11⁻¹ * q10 +
              q11⁻¹ * ((q10 * q10⁻¹) * q01) := by
            rw [mul_inv_cancel₀ hq10]
            noncomm_ring
        _ = (b + q20⁻¹ * q11) * f + q20⁻¹ * q10 +
              q11⁻¹ * q10 * (b - f - q11⁻¹ * q10 + q10⁻¹ * q01) := by
            rw [hb_comm, mem_center_comm hb q10, mul_inv_cancel₀ hq11]
            noncomm_ring
        _ = (b + q20⁻¹ * q11) * f + q20⁻¹ * q10 := by rw [h_zero]; noncomm_ring
    exact ⟨ha, hb_eq, hc, hd, inv_inv q11⟩

/-- The discrete Toda potential expression
$f(n, m) = b(m) + q_{10}^{-1} q_{01} - q_{11}^{-1} q_{10}$ (`f`, eq. 36). -/
def todaF {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) (n m : ℤ) : R :=
  b m + (q (n + 1) m)⁻¹ * q n (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m

theorem todaF_def {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) :
    todaF b q = fun n m ↦
      b m + (q (n + 1) m)⁻¹ * q n (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m := by rfl

@[simp]
theorem todaF_apply {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) (n m : ℤ) :
    todaF b q n m =
      b m + (q (n + 1) m)⁻¹ * q n (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m := by rfl

/-- The shifted discrete Toda potential expression
$f_{01}(n, m) = b(m) + q_{20}^{-1} q_{11} - q_{11}^{-1} q_{10}$ (`f01`, eq. 35). -/
def todaF01 {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) (n m : ℤ) : R :=
  b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m

theorem todaF01_def {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) :
    todaF01 b q = fun n m ↦
      b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m := by rfl

@[simp]
theorem todaF01_apply {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) (n m : ℤ) :
    todaF01 b q n m =
      b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m := by rfl

/-- The noncommutative discrete Toda equation (`noncomm-d-Toda`, eq. 37):
$q_{20}^{-1} q_{11} - q_{11}^{-1} q_{02} + q_{12}^{-1} q_{11} - q_{11}^{-1} q_{10} =
b(m + 1) - b(m)$. -/
def IsNoncommDiscreteToda {R : Type*} [DivisionRing R] (b : ℤ → R) (q : ℤ → ℤ → R) : Prop :=
  ∀ n m : ℤ,
    (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q n (m + 2) +
      (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q (n + 1) m =
        b (m + 1) - b m

theorem isNoncommDiscreteToda_iff {R : Type*} [DivisionRing R]
    (b : ℤ → R) (q : ℤ → ℤ → R) :
    IsNoncommDiscreteToda b q ↔
      ∀ n m : ℤ,
        (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q n (m + 2) +
          (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1) -
            (q (n + 1) (m + 1))⁻¹ * q (n + 1) m = b (m + 1) - b m := by rfl

/-- Compatibility $\mathcal{T}(f) = f_{01}$ of the discrete Toda potential expressions (eqs. 35–36)
holds on $\mathbb{Z} \times \mathbb{Z}$ if and only if $q$ solves `IsNoncommDiscreteToda`
(`noncomm-d-Toda`, eq. 37). -/
theorem shiftT_todaF_eq_todaF01_iff_isNoncommDiscreteToda {R : Type*} [DivisionRing R]
    (b : ℤ → R) (q : ℤ → ℤ → R) :
    (∀ n m : ℤ, shiftT (todaF b q) n m = todaF01 b q n m) ↔
      IsNoncommDiscreteToda b q := by
  rw [isNoncommDiscreteToda_iff]
  refine forall₂_congr fun n m ↦ ?_
  have hm2 : m + 1 + 1 = m + 2 := by ring
  simp only [shiftT_apply, todaF_apply, todaF01_apply, hm2]
  constructor
  · intro h
    have hsub :
        (b (m + 1) + (q (n + 1) (m + 1))⁻¹ * q n (m + 2) -
          (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1)) -
        (b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) -
          (q (n + 1) (m + 1))⁻¹ * q (n + 1) m) = 0 := sub_eq_zero.mpr h
    calc
      (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) - (q (n + 1) (m + 1))⁻¹ * q n (m + 2) +
          (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1) -
          (q (n + 1) (m + 1))⁻¹ * q (n + 1) m
        = (b (m + 1) - b m) -
            ((b (m + 1) + (q (n + 1) (m + 1))⁻¹ * q n (m + 2) -
              (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1)) -
            (b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) -
              (q (n + 1) (m + 1))⁻¹ * q (n + 1) m)) := by abel
      _ = b (m + 1) - b m := by rw [hsub, sub_zero]
  · intro h
    calc
      b (m + 1) + (q (n + 1) (m + 1))⁻¹ * q n (m + 2) -
          (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1)
        = (b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) -
            (q (n + 1) (m + 1))⁻¹ * q (n + 1) m) +
            ((b (m + 1) - b m) -
              ((q (n + 2) m)⁻¹ * q (n + 1) (m + 1) -
                (q (n + 1) (m + 1))⁻¹ * q n (m + 2) +
                (q (n + 1) (m + 2))⁻¹ * q (n + 1) (m + 1) -
                (q (n + 1) (m + 1))⁻¹ * q (n + 1) m)) := by abel
      _ = b m + (q (n + 2) m)⁻¹ * q (n + 1) (m + 1) -
            (q (n + 1) (m + 1))⁻¹ * q (n + 1) m := by rw [h, sub_self, add_zero]

/-- Unified lattice equivalence for the noncommutative discrete Toda Lax pair (Section 4.3):
for central $b(m) \in C(R)$ and non-vanishing $q(n, m) \ne 0$, discrete Lax compatibility of
$(\mathrm{M}(f, p; \lambda), \mathrm{M}(p, q_{01}; b(m), \lambda))$ for all
$\lambda \in C(R)$ is equivalent to $p(n, m) = q(n + 1, m)^{-1}$, $f = \mathrm{todaF}(b, q)$,
and `IsNoncommDiscreteToda b q`. -/
theorem isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda {R : Type*} [DivisionRing R]
    {b : ℤ → R} {f p q : ℤ → ℤ → R}
    (hb : ∀ m : ℤ, b m ∈ Subring.center R) (hq : ∀ n m : ℤ, q n m ≠ 0) :
    (∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatMDege (f n m) (p n m) lam)
        (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)) ↔
      (∀ n m : ℤ, p n m = (q (n + 1) m)⁻¹) ∧
        (∀ n m : ℤ, f n m = todaF b q n m) ∧
        IsNoncommDiscreteToda b q := by
  constructor
  · intro hLax
    have hp_inv_shift : ∀ n m : ℤ, (p n (m + 1))⁻¹ = q (n + 1) (m + 1) := by
      intro n m
      have h0 := (isDiscreteLaxCompatible_iff _ _).mp (hLax 0 (Subring.zero_mem _)) n m
      have h1 := (isDiscreteLaxCompatible_iff _ _).mp (hLax 1 (Subring.one_mem _)) n m
      have h0_10 := congrFun (congrFun h0 1) 0
      have h1_10 := congrFun (congrFun h1 1) 0
      simp only [shiftT_apply, shiftS_apply, mat2_mul_apply_10,
        darbouxMatMDege_00, darbouxMatMDege_10, darbouxMatMDege_11,
        ayLaxMat_00, ayLaxMat_10, ayLaxMat_11,
        zero_add, zero_mul, add_zero, one_mul] at h0_10 h1_10
      have hdiff :
          (p n (m + 1))⁻¹ * (1 + (b m + p n m * q n (m + 1))) -
            (p n (m + 1))⁻¹ * (b m + p n m * q n (m + 1)) =
          (q (n + 1) (m + 1) * (1 + f n m) + (p n m)⁻¹) -
            (q (n + 1) (m + 1) * f n m + (p n m)⁻¹) := by
        rw [h1_10, h0_10]
      have hL :
          (p n (m + 1))⁻¹ * (1 + (b m + p n m * q n (m + 1))) -
            (p n (m + 1))⁻¹ * (b m + p n m * q n (m + 1)) = (p n (m + 1))⁻¹ := by
        noncomm_ring
      have hR :
          (q (n + 1) (m + 1) * (1 + f n m) + (p n m)⁻¹) -
            (q (n + 1) (m + 1) * f n m + (p n m)⁻¹) = q (n + 1) (m + 1) := by
        noncomm_ring
      rwa [hL, hR] at hdiff
    have hp_eq : ∀ n m : ℤ, p n m = (q (n + 1) m)⁻¹ := by
      intro n m
      have h1 := hp_inv_shift n (m - 1)
      rw [sub_add_cancel] at h1
      calc
        p n m = ((p n m)⁻¹)⁻¹ := (inv_inv (p n m)).symm
        _ = (q (n + 1) m)⁻¹ := by rw [h1]
    have hp_ne : ∀ n m : ℤ, p n m ≠ 0 := fun n m ↦ by
      rw [hp_eq n m]
      exact inv_ne_zero (hq (n + 1) m)
    have hf_both : ∀ n m : ℤ,
        f n (m + 1) = todaF01 b q n m ∧ f n m = todaF b q n m := by
      intro n m
      have hn2 : n + 1 + 1 = n + 2 := by ring
      have hSys : IsTodaLaxSys (b m) (f n m) (f n (m + 1)) (p n m) (p (n + 1) m)
          (p n (m + 1)) (q n (m + 1)) (q (n + 1) (m + 1)) :=
        (todaLax_compat_iff_isTodaLaxSys (hp_ne n m)).mp fun lam hlam ↦ by
          simpa only [shiftT_apply, shiftS_apply] using
            (isDiscreteLaxCompatible_iff _ _).mp (hLax lam hlam) n m
      rw [hp_eq n m, hp_eq (n + 1) m, hp_eq n (m + 1), hn2] at hSys
      exact (isTodaLaxSys_iff_f_eq (hb m) (hq (n + 1) m) (hq (n + 1) (m + 1))).mp hSys
    have hf_eq : ∀ n m : ℤ, f n m = todaF b q n m := fun n m ↦ (hf_both n m).2
    have hToda : IsNoncommDiscreteToda b q :=
      (shiftT_todaF_eq_todaF01_iff_isNoncommDiscreteToda b q).mp fun n m ↦ by
        rw [shiftT_apply, ← hf_eq n (m + 1), (hf_both n m).1]
    exact ⟨hp_eq, hf_eq, hToda⟩
  · rintro ⟨hp_eq, hf_eq, hToda⟩ lam hlam
    rw [isDiscreteLaxCompatible_iff]
    intro n m
    simp only [shiftT_apply, shiftS_apply]
    have hn2 : n + 1 + 1 = n + 2 := by ring
    have hp_ne : p n m ≠ 0 := by
      rw [hp_eq n m]
      exact inv_ne_zero (hq (n + 1) m)
    have hf01 : f n (m + 1) = todaF01 b q n m := by
      rw [hf_eq n (m + 1), ← shiftT_apply (todaF b q) n m]
      exact (shiftT_todaF_eq_todaF01_iff_isNoncommDiscreteToda b q).mpr hToda n m
    have hSys : IsTodaLaxSys (b m) (f n m) (f n (m + 1)) (p n m) (p (n + 1) m)
        (p n (m + 1)) (q n (m + 1)) (q (n + 1) (m + 1)) := by
      rw [hp_eq n m, hp_eq (n + 1) m, hp_eq n (m + 1), hn2]
      refine (isTodaLaxSys_iff_f_eq (hb m) (hq (n + 1) m) (hq (n + 1) (m + 1))).mpr ⟨?_, hf_eq n m⟩
      simpa only [todaF01_apply] using hf01
    exact ((todaLax_compat_iff_isTodaLaxSys hp_ne).mpr hSys) lam hlam

/-- Existence of a discrete Toda Lax pair `(M(f, p; λ), M(p, q_{01}; b(m), λ))` compatible for
all central $\lambda \in C(R)$ is equivalent to `IsNoncommDiscreteToda b q`. -/
theorem exists_todaLax_compatible_iff_isNoncommDiscreteToda {R : Type*} [DivisionRing R]
    {b : ℤ → R} {q : ℤ → ℤ → R}
    (hb : ∀ m : ℤ, b m ∈ Subring.center R) (hq : ∀ n m : ℤ, q n m ≠ 0) :
    (∃ p f : ℤ → ℤ → R, ∀ lam ∈ Subring.center R,
      IsDiscreteLaxCompatible
        (fun n m ↦ darbouxMatMDege (f n m) (p n m) lam)
        (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)) ↔
      IsNoncommDiscreteToda b q := by
  constructor
  · rintro ⟨p, f, hLax⟩
    exact ((isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda hb hq).mp hLax).2.2
  · intro hToda
    refine ⟨fun n m ↦ (q (n + 1) m)⁻¹, todaF b q, ?_⟩
    exact (isDiscreteLaxCompatible_toda_iff_isNoncommDiscreteToda hb hq).mpr
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hToda⟩

/-- The commutative Hirota–Suris fully discrete Toda equation (`d-Toda`, eq. 38):
$\exp(w_{1,-1} - w) - \exp(w - w_{-1,1}) + \exp(w_{01} - w) - \exp(w - w_{0,-1}) =
b(m + 1) - b(m)$. -/
def IsCommDiscreteToda (b : ℤ → ℝ) (w : ℤ → ℤ → ℝ) : Prop :=
  ∀ n m : ℤ,
    Real.exp (w (n + 1) (m - 1) - w n m) -
      Real.exp (w n m - w (n - 1) (m + 1)) +
      Real.exp (w n (m + 1) - w n m) -
      Real.exp (w n m - w n (m - 1)) = b (m + 1) - b m

theorem isCommDiscreteToda_iff (b : ℤ → ℝ) (w : ℤ → ℤ → ℝ) :
    IsCommDiscreteToda b w ↔
      ∀ n m : ℤ,
        Real.exp (w (n + 1) (m - 1) - w n m) -
          Real.exp (w n m - w (n - 1) (m + 1)) +
          Real.exp (w n (m + 1) - w n m) -
          Real.exp (w n m - w n (m - 1)) = b (m + 1) - b m := by rfl

/-- Commutative exponential reduction (`d-Toda`, eq. 38): under the substitution
$q(n, m) = \exp(-w(n - 1, m - 1))$, the noncommutative discrete Toda equation
`IsNoncommDiscreteToda` reduces identically to `IsCommDiscreteToda`. -/
theorem isNoncommDiscreteToda_exp_iff_isCommDiscreteToda
    (b : ℤ → ℝ) (w : ℤ → ℤ → ℝ) :
    IsNoncommDiscreteToda b (fun n m ↦ Real.exp (-w (n - 1) (m - 1))) ↔
      IsCommDiscreteToda b w := by
  rw [isNoncommDiscreteToda_iff, isCommDiscreteToda_iff]
  refine forall₂_congr fun n m ↦ ?_
  have h1 :
      (Real.exp (-w (n + 2 - 1) (m - 1)))⁻¹ * Real.exp (-w (n + 1 - 1) (m + 1 - 1)) =
        Real.exp (w (n + 1) (m - 1) - w n m) := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
    congr 1
    ring
  have h2 :
      (Real.exp (-w (n + 1 - 1) (m + 1 - 1)))⁻¹ * Real.exp (-w (n - 1) (m + 2 - 1)) =
        Real.exp (w n m - w (n - 1) (m + 1)) := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
    congr 1
    ring
  have h3 :
      (Real.exp (-w (n + 1 - 1) (m + 2 - 1)))⁻¹ * Real.exp (-w (n + 1 - 1) (m + 1 - 1)) =
        Real.exp (w n (m + 1) - w n m) := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
    congr 1
    ring
  have h4 :
      (Real.exp (-w (n + 1 - 1) (m + 1 - 1)))⁻¹ * Real.exp (-w (n + 1 - 1) (m - 1)) =
        Real.exp (w n m - w n (m - 1)) := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, h3, h4]

end NoncommDiscreteToda

/-! ### 3. Noncommutative `Quaternion ℝ` Non-Vacuity Witnesses -/

section QuaternionWitnesses

private def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

private def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

private def todaPeriod4Wave (r : ℤ) : Quaternion ℝ :=
  quatJ * quatI ^ (r % 4).toNat

private lemma todaPeriod4Wave_succ (r : ℤ) :
    todaPeriod4Wave (r + 1) = todaPeriod4Wave r * quatI := by
  have h4 : quatI ^ 4 = 1 := by
    ext <;> simp [quatI, pow_succ]
  have hmod : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
  have hnonneg : 0 ≤ r % 4 := Int.emod_nonneg r (by decide)
  have hlt : r % 4 < 4 := Int.emod_lt_of_pos r (by decide)
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with
    h | h | h | h
  · simp [todaPeriod4Wave, hmod, h]
  · simp [todaPeriod4Wave, hmod, h, pow_two, mul_assoc]
  · simp [todaPeriod4Wave, hmod, h, pow_succ, mul_assoc]
  · have hrem : ((3 : ℤ) + 1) % 4 = 0 := rfl
    have h3 : (3 : ℤ).toNat = 3 := rfl
    simp only [todaPeriod4Wave, hmod, h, hrem, Int.toNat_zero, pow_zero, mul_one, h3]
    calc
      quatJ = quatJ * quatI ^ 4 := by rw [h4, mul_one]
      _ = quatJ * quatI ^ 3 * quatI := by rw [pow_succ, mul_assoc]

private lemma quatI_pow_ne_zero (k : ℕ) : quatI ^ k ≠ 0 := by
  have hI : quatI ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.imI h
    simp [quatI] at this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact mul_ne_zero ih hI

private lemma todaPeriod4Wave_ne_zero (r : ℤ) : todaPeriod4Wave r ≠ 0 := by
  have hJ : quatJ ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.imJ h
    simp [quatJ] at this
  exact mul_ne_zero hJ (quatI_pow_ne_zero _)

/-- Non-vacuity of the noncommutative Adler–Yamilov system (`nc-Adler-Yamilov-r`) on the full
lattice $\mathbb{Z} \times \mathbb{Z}$ over `Quaternion ℝ`, with non-commuting fields
$p(n, m) = i$ and $q(n, m) = j$ and non-vanishing resolvent denominator $1 + p q_{11} =
  1 + k \ne 0$. -/
theorem exists_noncomm_quaternion_isAdlerYamilovSystem :
    ∃ (a b : ℤ → Quaternion ℝ) (p q : ℤ → ℤ → Quaternion ℝ),
      (∀ n : ℤ, a n ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ)) ∧
        IsAdlerYamilovSystem a b p q ∧
        (∀ n m : ℤ, p n m * q n m ≠ q n m * p n m) ∧
        (∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ quatI, fun _ _ ↦ quatJ,
    fun _ ↦ Subring.zero_mem _, fun _ ↦ Subring.zero_mem _, ?_, ?_, ?_⟩
  · intro n m
    rw [isAdlerYamilovQuad_iff]
    simp
  · intro n m h
    have := congrArg QuaternionAlgebra.imK h
    simp [quatI, quatJ] at this
    norm_num at this
  · intro n m h
    have := congrArg QuaternionAlgebra.re h
    simp [quatI, quatJ] at this

/-- Non-vacuity of the noncommutative discrete Toda equation (`noncomm-d-Toda`, eq. 37) and its
Lax pair on the full lattice $\mathbb{Z} \times \mathbb{Z}$ over `Quaternion ℝ`, realized by the
period-4 traveling wave $q(n, m) = j i^{(n + m) \bmod 4}$ with $q(0, 0) q(1, 0) \ne q(1, 0) q(0, 0)$
and $q(n, m) \ne 0$ everywhere. -/
theorem exists_noncomm_quaternion_isNoncommDiscreteToda :
    ∃ (b : ℤ → Quaternion ℝ) (q : ℤ → ℤ → Quaternion ℝ),
      (∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ n m : ℤ, q n m ≠ 0) ∧
        q 0 0 * q 1 0 ≠ q 1 0 * q 0 0 ∧
        IsNoncommDiscreteToda b q ∧
        ∃ p f : ℤ → ℤ → Quaternion ℝ, ∀ lam ∈ Subring.center (Quaternion ℝ),
          IsDiscreteLaxCompatible
            (fun n m ↦ darbouxMatMDege (f n m) (p n m) lam)
            (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) := by
  let b : ℤ → Quaternion ℝ := fun _ ↦ 0
  let q : ℤ → ℤ → Quaternion ℝ := fun n m ↦ todaPeriod4Wave (n + m)
  have hb : ∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ) := fun _ ↦ Subring.zero_mem _
  have hq : ∀ n m : ℤ, q n m ≠ 0 := fun n m ↦ todaPeriod4Wave_ne_zero (n + m)
  have hnc : q 0 0 * q 1 0 ≠ q 1 0 * q 0 0 := by
    intro h
    have := congrArg QuaternionAlgebra.imI h
    simp [q, todaPeriod4Wave, quatI, quatJ] at this
    norm_num at this
  have hToda : IsNoncommDiscreteToda b q := by
    rw [isNoncommDiscreteToda_iff]
    intro n m
    have hidx1 : n + 2 + m = n + m + 2 := by ring
    have hidx2 : n + 1 + (m + 1) = n + m + 2 := by ring
    have hidx3 : n + (m + 2) = n + m + 2 := by ring
    have hidx4 : n + 1 + (m + 2) = n + m + 3 := by ring
    have hidx5 : n + 1 + m = n + m + 1 := by ring
    have hratio : ∀ r : ℤ, (todaPeriod4Wave (r + 1))⁻¹ * todaPeriod4Wave r = quatI⁻¹ := by
      intro r
      rw [todaPeriod4Wave_succ r, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (todaPeriod4Wave_ne_zero r), mul_one]
    have hr1 := hratio (n + m + 2)
    have hr2 := hratio (n + m + 1)
    have hadd1 : n + m + 2 + 1 = n + m + 3 := by ring
    have hadd2 : n + m + 1 + 1 = n + m + 2 := by ring
    rw [hadd1] at hr1
    rw [hadd2] at hr2
    simp only [q, b, hidx1, hidx2, hidx3, hidx4, hidx5, hr1, hr2, sub_self, zero_add]
  exact ⟨b, q, hb, hq, hnc, hToda,
    (exists_todaLax_compatible_iff_isNoncommDiscreteToda hb hq).mpr hToda⟩

end QuaternionWitnesses

end Papers.arxiv_2507_11670
