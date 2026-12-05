module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_11670.ContinuousTheorem1
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Reduced Darboux Matrices and Auto-Bäcklund Transformations for Noncommutative NLS

Formalization of the commutator first-integral equations, Corollary 1 (`eq:DT2-10-all`,
`eq:DT2-01-all`), the full temporal Darboux intertwining characterization, Corollary 2
(auto-Bäcklund transformations for the noncommutative NLS system), and concrete noncommutative
`Quaternion ℝ` witnesses from Section 3 of
`Noncommutative_NLS.tex` (`arXiv:2507.11670v1`), using standard
Lean axioms.

## Main declarations

- **Commutator First-Integral ODEs**:
  `dx_sub_mul_of_isContDarbouxBT10`, `dx_sub_mul_of_isContDarbouxBT01`,
  `dx_sub_mul_eq_lie_of_add_center_left`, `dx_sub_mul_eq_lie_of_add_center_right`.
- **Corollary 1 (Reduced Darboux Matrices and Spatial Systems)**:
  `IsReducedContBT10`, `isReducedContBT10_iff`, `IsReducedContBT01`, `isReducedContBT01_iff`,
  `isContDarbouxBT10_reduced_iff`, `darbouxMatM_reduced_intertwine_nlsLaxU_iff`,
  `darbouxMatM_reduced_eq_ayLaxMat`, `isContDarbouxBT01_reduced_iff`,
  `darbouxMatK_reduced_intertwine_nlsLaxU_iff`.
- **Temporal Darboux Characterization & Corollary 2 (Auto-Bäcklund Transformations)**:
  `IsReducedContBT10Temporal`, `isReducedContBT10Temporal_iff`,
  `darbouxMatM_reduced_intertwine_nlsLaxV_iff`, `isContDarbouxPair_darbouxMatM_reduced_iff`,
  `isNoncommNLSSolution_iff_of_darbouxM`, `isReducedContBT10_of_darbouxM`,
  `isNoncommNLSSolution_iff_of_isReducedContBT10`, `isContAutoBaecklund_nls_of_reducedBT10`,
  and the symmetric `darbouxMatK` / `IsReducedContBT01` family.
- **Non-Vacuity Witnesses over `Quaternion ℝ`**:
  `exists_noncomm_quaternion_isReducedContBT10_and_nls`,
  `exists_noncomm_quaternion_isReducedContBT01_and_nls`.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Commutator First-Integral ODEs -/

section FirstIntegrals

variable {R : Type*} [Ring R]

/-- From the primary Darboux system `IsContDarbouxBT10` (`BT-10`), the difference
$\bm{f} - \bm{p}\tilde{\bm{q}}$ obeys the commutator differential equation
$\partial_x(\bm{f} - \bm{p}\tilde{\bm{q}}) = 2[\bm{f}, \bm{p}\tilde{\bm{q}}]$. -/
theorem dx_sub_mul_of_isContDarbouxBT10 (dx : RingDerivation R)
    (f p q ptilde qtilde : R) (h : IsContDarbouxBT10 dx f p q ptilde qtilde) :
    dx (f - p * qtilde) = 2 * ⁅f, p * qtilde⁆ := by
  rw [isContDarbouxBT10_iff] at h
  rcases h with ⟨hf, hp, hqt⟩
  rw [map_sub, dx.leibniz, hf, hp, hqt, Ring.lie_def]
  noncomm_ring

/-- From the second Darboux system `IsContDarbouxBT01` (`BT-01`), the difference
$\bm{g} - \bm{q}\tilde{\bm{p}}$ obeys the commutator differential equation
$\partial_x(\bm{g} - \bm{q}\tilde{\bm{p}}) = 2[\bm{g}, \bm{q}\tilde{\bm{p}}]$. -/
theorem dx_sub_mul_of_isContDarbouxBT01 (dx : RingDerivation R)
    (g p q ptilde qtilde : R) (h : IsContDarbouxBT01 dx g p q ptilde qtilde) :
    dx (g - q * ptilde) = 2 * ⁅g, q * ptilde⁆ := by
  rw [isContDarbouxBT01_iff] at h
  rcases h with ⟨hg, hpt, hq⟩
  rw [map_sub, dx.leibniz, hg, hpt, hq, Ring.lie_def]
  noncomm_ring

/-- Any central constant $a \in C(R)$ with $\partial_x a = 0$ yields a solution
$\bm{f} = \bm{p}\tilde{\bm{q}} + a$ to
$\partial_x(\bm{f} - \bm{p}\tilde{\bm{q}}) = 2[\bm{f}, \bm{p}\tilde{\bm{q}}]$. -/
theorem dx_sub_mul_eq_lie_of_add_center_left (dx : RingDerivation R)
    (a p qtilde : R) (ha : a ∈ Subring.center R) (hdx_a : dx a = 0) :
    dx ((p * qtilde + a) - p * qtilde) = 2 * ⁅p * qtilde + a, p * qtilde⁆ := by
  rw [add_sub_cancel_left, hdx_a, Ring.lie_def]
  have hcomm : a * (p * qtilde) = p * qtilde * a := mem_center_comm ha (p * qtilde)
  calc
    (0 : R) = 2 * (a * (p * qtilde) - p * qtilde * a) := by rw [hcomm, sub_self, mul_zero]
    _ = 2 * ((p * qtilde + a) * (p * qtilde) - p * qtilde * (p * qtilde + a)) := by noncomm_ring

/-- Any central constant $b \in C(R)$ with $\partial_x b = 0$ yields a solution
$\bm{g} = \bm{q}\tilde{\bm{p}} + b$ to
$\partial_x(\bm{g} - \bm{q}\tilde{\bm{p}}) = 2[\bm{g}, \bm{q}\tilde{\bm{p}}]$. -/
theorem dx_sub_mul_eq_lie_of_add_center_right (dx : RingDerivation R)
    (b q ptilde : R) (hb : b ∈ Subring.center R) (hdx_b : dx b = 0) :
    dx ((q * ptilde + b) - q * ptilde) = 2 * ⁅q * ptilde + b, q * ptilde⁆ :=
  dx_sub_mul_eq_lie_of_add_center_left dx b q ptilde hb hdx_b

end FirstIntegrals

/-! ### 2. Corollary 1: Reduced Darboux Matrices and Spatial Systems -/

section Corollary1

variable {R : Type*} [Ring R]

/-- The reduced spatial differential system (`BT2-10`) of Corollary 1:
$\bm{p}_x = 2\tilde{\bm{p}} - 2(\bm{p}\tilde{\bm{q}} + a)\bm{p}$ and
$\tilde{\bm{q}}_x = 2\tilde{\bm{q}}(\bm{p}\tilde{\bm{q}} + a) - 2\bm{q}$. -/
def IsReducedContBT10 (dx : RingDerivation R) (a p q ptilde qtilde : R) : Prop :=
  dx p = 2 * ptilde - 2 * (p * qtilde + a) * p ∧
    dx qtilde = 2 * qtilde * (p * qtilde + a) - 2 * q

theorem isReducedContBT10_iff (dx : RingDerivation R) (a p q ptilde qtilde : R) :
    IsReducedContBT10 dx a p q ptilde qtilde ↔
      dx p = 2 * ptilde - 2 * (p * qtilde + a) * p ∧
        dx qtilde = 2 * qtilde * (p * qtilde + a) - 2 * q := by rfl

/-- The reduced spatial differential system (`BT2-01`) of Corollary 1:
$\tilde{\bm{p}}_x = 2\tilde{\bm{p}}(\bm{q}\tilde{\bm{p}} + b) - 2\bm{p}$ and
$\bm{q}_x = 2\tilde{\bm{q}} - 2(\bm{q}\tilde{\bm{p}} + b)\bm{q}$. -/
def IsReducedContBT01 (dx : RingDerivation R) (b p q ptilde qtilde : R) : Prop :=
  dx ptilde = 2 * ptilde * (q * ptilde + b) - 2 * p ∧
    dx q = 2 * qtilde - 2 * (q * ptilde + b) * q

theorem isReducedContBT01_iff (dx : RingDerivation R) (b p q ptilde qtilde : R) :
    IsReducedContBT01 dx b p q ptilde qtilde ↔
      dx ptilde = 2 * ptilde * (q * ptilde + b) - 2 * p ∧
        dx q = 2 * qtilde - 2 * (q * ptilde + b) * q := by rfl

/-- Upon substituting $\bm{f} = \bm{p}\tilde{\bm{q}} + a$ with central constant $a \in C(R)$
($\partial_x a = 0$), the first equation of `IsContDarbouxBT10` becomes an identity and the system
reduces equivalently to `IsReducedContBT10` (`BT2-10`). -/
theorem isContDarbouxBT10_reduced_iff (dx : RingDerivation R)
    (a p q ptilde qtilde : R) (ha : a ∈ Subring.center R) (hdx_a : dx a = 0) :
    IsContDarbouxBT10 dx (p * qtilde + a) p q ptilde qtilde ↔
      IsReducedContBT10 dx a p q ptilde qtilde := by
  rw [isContDarbouxBT10_iff, isReducedContBT10_iff]
  refine ⟨fun ⟨_, hp, hqt⟩ ↦ ⟨hp, hqt⟩, fun ⟨hp, hqt⟩ ↦ ⟨?_, hp, hqt⟩⟩
  rw [map_add, dx.leibniz, hp, hqt, hdx_a, add_zero]
  have hcomm : a * (p * qtilde) = p * qtilde * a := mem_center_comm ha (p * qtilde)
  calc
    (2 * ptilde - 2 * (p * qtilde + a) * p) * qtilde +
        p * (2 * qtilde * (p * qtilde + a) - 2 * q)
      = 2 * ptilde * qtilde - 2 * p * q + 2 * (p * qtilde * a - a * (p * qtilde)) := by
        noncomm_ring
    _ = 2 * ptilde * qtilde - 2 * p * q := by rw [hcomm, sub_self, mul_zero, add_zero]

/-- **Corollary 1 (Part 1)**: Spatial Darboux intertwining equivalence for the reduced Darboux
matrix $\mathrm{M}(\bm{p}, \tilde{\bm{q}}; a) = \mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p},
\tilde{\bm{q}}; \lambda)$ (`DT2-10`, `BT2-10`). -/
theorem darbouxMatM_reduced_intertwine_nlsLaxU_iff (dx : RingDerivation R)
    (a p q ptilde qtilde lam : R)
    (ha : a ∈ Subring.center R) (hdx_a : dx a = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatM (p * qtilde + a) p qtilde lam) +
        darbouxMatM (p * qtilde + a) p qtilde lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatM (p * qtilde + a) p qtilde lam ↔
      IsReducedContBT10 dx a p q ptilde qtilde :=
  (darbouxMatM_intertwine_nlsLaxU_iff dx (p * qtilde + a) p q ptilde qtilde lam hlam hdx_lam).trans
    (isContDarbouxBT10_reduced_iff dx a p q ptilde qtilde ha hdx_a)

/-- Identification of the reduced Darboux matrix $\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p},
\tilde{\bm{q}}; \lambda)$ (`DT2-10`) with the Adler–Yamilov Lax matrix `ayLaxMat`
(`eq:matM-AY`). -/
theorem darbouxMatM_reduced_eq_ayLaxMat (a p qtilde lam : R) :
    darbouxMatM (p * qtilde + a) p qtilde lam = ayLaxMat p qtilde a lam := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [add_comm]

/-- Upon substituting $\bm{g} = \bm{q}\tilde{\bm{p}} + b$ with central constant $b \in C(R)$
($\partial_x b = 0$), the first equation of `IsContDarbouxBT01` becomes an identity and the system
reduces equivalently to `IsReducedContBT01` (`BT2-01`). -/
theorem isContDarbouxBT01_reduced_iff (dx : RingDerivation R)
    (b p q ptilde qtilde : R) (hb : b ∈ Subring.center R) (hdx_b : dx b = 0) :
    IsContDarbouxBT01 dx (q * ptilde + b) p q ptilde qtilde ↔
      IsReducedContBT01 dx b p q ptilde qtilde := by
  rw [isContDarbouxBT01_iff, isReducedContBT01_iff]
  refine ⟨fun ⟨_, hpt, hq⟩ ↦ ⟨hpt, hq⟩, fun ⟨hpt, hq⟩ ↦ ⟨?_, hpt, hq⟩⟩
  rw [map_add, dx.leibniz, hq, hpt, hdx_b, add_zero]
  have hcomm : b * (q * ptilde) = q * ptilde * b := mem_center_comm hb (q * ptilde)
  calc
    (2 * qtilde - 2 * (q * ptilde + b) * q) * ptilde +
        q * (2 * ptilde * (q * ptilde + b) - 2 * p)
      = 2 * qtilde * ptilde - 2 * q * p + 2 * (q * ptilde * b - b * (q * ptilde)) := by
        noncomm_ring
    _ = 2 * qtilde * ptilde - 2 * q * p := by rw [hcomm, sub_self, mul_zero, add_zero]

/-- **Corollary 1 (Part 2)**: Spatial Darboux intertwining equivalence for the reduced Darboux
matrix $\mathrm{K}(\tilde{\bm{p}}, \bm{q}; b) = \mathrm{K}(\bm{q}\tilde{\bm{p}} + b,
\tilde{\bm{p}}, \bm{q}; \lambda)$ (`DT2-01`, `BT2-01`). -/
theorem darbouxMatK_reduced_intertwine_nlsLaxU_iff (dx : RingDerivation R)
    (b p q ptilde qtilde lam : R)
    (hb : b ∈ Subring.center R) (hdx_b : dx b = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    mapMatrix dx (darbouxMatK (q * ptilde + b) ptilde q lam) +
        darbouxMatK (q * ptilde + b) ptilde q lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * darbouxMatK (q * ptilde + b) ptilde q lam ↔
      IsReducedContBT01 dx b p q ptilde qtilde :=
  (darbouxMatK_intertwine_nlsLaxU_iff dx (q * ptilde + b) p q ptilde qtilde lam hlam hdx_lam).trans
    (isContDarbouxBT01_reduced_iff dx b p q ptilde qtilde hb hdx_b)

end Corollary1

/-! ### 3. Temporal Darboux Characterization and Corollary 2 (Auto-Bäcklund Transformations) -/

section Corollary2

section RingTemporal

variable {R : Type*} [Ring R]

private lemma add_center_sq_comm {x c : R} (hc : c ∈ Subring.center R) :
    (x + c) * (x + c) * x = x * (x + c) * (x + c) := by
  have h1 : (x + c) * x = x * (x + c) := by
    calc
      (x + c) * x = x * x + c * x := by noncomm_ring
      _ = x * (x + c) := by rw [mem_center_comm hc x]; noncomm_ring
  calc
    (x + c) * (x + c) * x = (x + c) * ((x + c) * x) := by noncomm_ring
    _ = (x + c) * (x * (x + c)) := by rw [h1]
    _ = ((x + c) * x) * (x + c) := by noncomm_ring
    _ = x * (x + c) * (x + c) := by rw [h1]

/-- Temporal Bäcklund relations associated with the reduced Darboux matrix
$\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p}, \tilde{\bm{q}}; \lambda)$ (`DT2-10`),
expressing the $(0, 1)$ and $(1, 0)$ entries of $\partial_t \mathrm{M} + \mathrm{M}\mathrm{V} =
\tilde{\mathrm{V}}\mathrm{M}$. -/
def IsReducedContBT10Temporal (dx dt : RingDerivation R) (a p q ptilde qtilde : R) : Prop :=
  dt p = dx ptilde - (p * qtilde + a) * dx p - 2 * p * q * p - 2 * ptilde * qtilde * p ∧
    dt qtilde = dx q - dx qtilde * (p * qtilde + a) + 2 * qtilde * p * q +
      2 * qtilde * ptilde * qtilde

theorem isReducedContBT10Temporal_iff (dx dt : RingDerivation R) (a p q ptilde qtilde : R) :
    IsReducedContBT10Temporal dx dt a p q ptilde qtilde ↔
      dt p = dx ptilde - (p * qtilde + a) * dx p - 2 * p * q * p - 2 * ptilde * qtilde * p ∧
        dt qtilde = dx q - dx qtilde * (p * qtilde + a) + 2 * qtilde * p * q +
          2 * qtilde * ptilde * qtilde := by rfl

private lemma darbouxMatM_V_01_sub (dx dt : RingDerivation R) (a p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R)
    (hdx_p : dx p = 2 * ptilde - 2 * (p * qtilde + a) * p) :
    (mapMatrix dt (darbouxMatM (p * qtilde + a) p qtilde lam) +
        darbouxMatM (p * qtilde + a) p qtilde lam * nlsLaxV dx p q lam -
        nlsLaxV dx ptilde qtilde lam * darbouxMatM (p * qtilde + a) p qtilde lam) 0 1 =
      dt p - (dx ptilde - (p * qtilde + a) * dx p - 2 * p * q * p - 2 * ptilde * qtilde * p) := by
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_01,
    darbouxMatM_00, darbouxMatM_01, darbouxMatM_11, nlsLaxV_00, nlsLaxV_01, nlsLaxV_11, mul_one]
  set f := p * qtilde + a
  calc
    _ = dt p - (dx ptilde - f * dx p - 2 * p * q * p - 2 * ptilde * qtilde * p) +
          lam * (dx p + 2 * f * p - 2 * ptilde) + 2 * (f * lam - lam * f) * p +
          (lam * lam * p - p * (lam * lam)) := by noncomm_ring
    _ = _ := by rw [hdx_p, ← mem_center_comm hlam f, mem_center_comm hlam2 p]; noncomm_ring

private lemma darbouxMatM_V_10_sub (dx dt : RingDerivation R) (a p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R)
    (hdx_qt : dx qtilde = 2 * qtilde * (p * qtilde + a) - 2 * q) :
    (mapMatrix dt (darbouxMatM (p * qtilde + a) p qtilde lam) +
        darbouxMatM (p * qtilde + a) p qtilde lam * nlsLaxV dx p q lam -
        nlsLaxV dx ptilde qtilde lam * darbouxMatM (p * qtilde + a) p qtilde lam) 1 0 =
      dt qtilde - (dx q - dx qtilde * (p * qtilde + a) + 2 * qtilde * p * q +
        2 * qtilde * ptilde * qtilde) := by
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_10,
    darbouxMatM_00, darbouxMatM_10, darbouxMatM_11, nlsLaxV_00, nlsLaxV_10, nlsLaxV_11, one_mul]
  set f := p * qtilde + a
  calc
    _ = dt qtilde - (dx q - dx qtilde * f + 2 * qtilde * p * q + 2 * qtilde * ptilde * qtilde) +
          lam * (dx qtilde - 2 * qtilde * f + 2 * q) + (dx qtilde * lam - lam * dx qtilde) +
          2 * (lam * (lam * qtilde) - lam * (qtilde * lam)) +
          (qtilde * (lam * lam) - lam * lam * qtilde) := by noncomm_ring
    _ = _ := by
      rw [← mem_center_comm hlam (dx qtilde), hdx_qt, ← mem_center_comm hlam qtilde,
        mem_center_comm hlam2 qtilde]
      noncomm_ring

/-- Given the spatial reduced system `IsReducedContBT10`, the temporal Darboux intertwining
equation $\partial_t \mathrm{M} + \mathrm{M}\mathrm{V} = \tilde{\mathrm{V}}\mathrm{M}$ for
$\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p}, \tilde{\bm{q}}; \lambda)$ holds if and only if
the temporal Bäcklund relations `IsReducedContBT10Temporal` hold; the $(0, 0)$ and $(1, 1)$
matrix entries are then satisfied automatically. -/
theorem darbouxMatM_reduced_intertwine_nlsLaxV_iff (dx dt : RingDerivation R)
    (a p q ptilde qtilde lam : R)
    (ha : a ∈ Subring.center R) (hdt_a : dt a = 0)
    (hlam : lam ∈ Subring.center R) (hdt_lam : dt lam = 0)
    (hS : IsReducedContBT10 dx a p q ptilde qtilde) :
    mapMatrix dt (darbouxMatM (p * qtilde + a) p qtilde lam) +
        darbouxMatM (p * qtilde + a) p qtilde lam * nlsLaxV dx p q lam =
      nlsLaxV dx ptilde qtilde lam * darbouxMatM (p * qtilde + a) p qtilde lam ↔
      IsReducedContBT10Temporal dx dt a p q ptilde qtilde := by
  rw [isReducedContBT10_iff] at hS
  rcases hS with ⟨hdx_p, hdx_qt⟩
  rw [isReducedContBT10Temporal_iff]
  have h01_sub := darbouxMatM_V_01_sub dx dt a p q ptilde qtilde lam hlam hdx_p
  have h10_sub := darbouxMatM_V_10_sub dx dt a p q ptilde qtilde lam hlam hdx_qt
  constructor
  · intro h
    have hD := sub_eq_zero.mpr h
    exact ⟨sub_eq_zero.mp (h01_sub.symm.trans (congrFun (congrFun hD 0) 1)),
      sub_eq_zero.mp (h10_sub.symm.trans (congrFun (congrFun hD 1) 0))⟩
  · rintro ⟨hdt_p, hdt_qt⟩
    have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
    apply sub_eq_zero.mp
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, mapMatrix_apply,
        mat2_mul_apply_00, darbouxMatM_00, darbouxMatM_01, darbouxMatM_10, nlsLaxV_00, nlsLaxV_01,
        nlsLaxV_10, map_add, hdt_lam, hdt_a, zero_add, add_zero, dt.leibniz, hdt_p, hdt_qt]
      set f := p * qtilde + a
      calc
        _ = -f * dx p * qtilde - p * dx qtilde * f - 2 * p * q * p * qtilde -
              2 * ptilde * qtilde * p * qtilde + 2 * p * qtilde * p * q +
              2 * p * qtilde * ptilde * qtilde - 2 * f * (p * q) + 2 * (ptilde * qtilde) * f +
              (f * (lam * lam) - lam * lam * f) + 2 * (p * lam - lam * p) * q +
              2 * (ptilde * qtilde * lam - lam * (ptilde * qtilde)) := by noncomm_ring
        _ = 2 * (f * f * (p * qtilde) - (p * qtilde) * f * f) +
              2 * (p * q * a - a * (p * q)) +
                2 * (ptilde * qtilde * a - a * (ptilde * qtilde)) := by
          rw [hdx_p, hdx_qt, ← mem_center_comm hlam2 f, ← mem_center_comm hlam p,
            ← mem_center_comm hlam (ptilde * qtilde)]
          dsimp [f]; noncomm_ring
        _ = 0 := by
          rw [show f * f * (p * qtilde) = (p * qtilde) * f * f from add_center_sq_comm ha,
            ← mem_center_comm ha (p * q), ← mem_center_comm ha (ptilde * qtilde)]
          noncomm_ring
    · rw [h01_sub, hdt_p, sub_self, Matrix.zero_apply]
    · rw [h10_sub, hdt_qt, sub_self, Matrix.zero_apply]
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, mapMatrix_apply,
        mat2_mul_apply_11, darbouxMatM_01, darbouxMatM_10, darbouxMatM_11,
        nlsLaxV_01, nlsLaxV_10, nlsLaxV_11, dt.map_one, zero_add, mul_one, one_mul]
      calc
        _ = qtilde * dx p + dx qtilde * p + 2 * q * p - 2 * qtilde * ptilde +
              2 * (qtilde * lam - lam * qtilde) * p := by noncomm_ring
        _ = 0 := by rw [hdx_p, hdx_qt, ← mem_center_comm hlam qtilde]; noncomm_ring

/-- Full continuous Darboux pair characterization for the reduced Darboux matrix
$\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p}, \tilde{\bm{q}}; \lambda)$ (`DT2-10`): it
intertwines the noncommutative NLS Lax pairs $(U, V)$ and $(\tilde{U}, \tilde{V})$ if and only if
both the spatial system `IsReducedContBT10` and the temporal system `IsReducedContBT10Temporal`
hold. -/
theorem isContDarbouxPair_darbouxMatM_reduced_iff (dx dt : RingDerivation R)
    (a p q ptilde qtilde lam : R)
    (ha : a ∈ Subring.center R) (hdx_a : dx a = 0) (hdt_a : dt a = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0) :
    IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
        (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
        (darbouxMatM (p * qtilde + a) p qtilde lam) ↔
      IsReducedContBT10 dx a p q ptilde qtilde ∧
        IsReducedContBT10Temporal dx dt a p q ptilde qtilde := by
  rw [isContDarbouxPair_iff,
    darbouxMatM_reduced_intertwine_nlsLaxU_iff dx a p q ptilde qtilde lam ha hdx_a hlam hdx_lam]
  exact and_congr_right fun hS ↦
    darbouxMatM_reduced_intertwine_nlsLaxV_iff dx dt a p q ptilde qtilde lam
      ha hdt_a hlam hdt_lam hS

/-- Extracting the reduced spatial system `IsReducedContBT10` (`BT2-10`) from a continuous Darboux
pair witnessed by $\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p}, \tilde{\bm{q}}; \lambda)$. -/
theorem isReducedContBT10_of_darbouxM {dx dt : RingDerivation R}
    {a p q ptilde qtilde lam : R}
    (ha : a ∈ Subring.center R) (hdx_a : dx a = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0)
    (hD : IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
      (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
      (darbouxMatM (p * qtilde + a) p qtilde lam)) :
    IsReducedContBT10 dx a p q ptilde qtilde :=
  (darbouxMatM_reduced_intertwine_nlsLaxU_iff dx a p q ptilde qtilde lam
    ha hdx_a hlam hdx_lam).mp ((isContDarbouxPair_iff ..).mp hD).1

/-- Temporal Bäcklund relations associated with the reduced Darboux matrix
$\mathrm{K}(\bm{q}\tilde{\bm{p}} + b, \tilde{\bm{p}}, \bm{q}; \lambda)$ (`DT2-01`),
expressing the $(0, 1)$ and $(1, 0)$ entries of $\partial_t \mathrm{K} + \mathrm{K}\mathrm{V} =
\tilde{\mathrm{V}}\mathrm{K}$. -/
def IsReducedContBT01Temporal (dx dt : RingDerivation R) (b p q ptilde qtilde : R) : Prop :=
  dt ptilde = dx ptilde * (q * ptilde + b) - dx p - 2 * ptilde * q * p -
      2 * ptilde * qtilde * ptilde ∧
    dt q = (q * ptilde + b) * dx q - dx qtilde + 2 * q * p * q + 2 * qtilde * ptilde * q

theorem isReducedContBT01Temporal_iff (dx dt : RingDerivation R) (b p q ptilde qtilde : R) :
    IsReducedContBT01Temporal dx dt b p q ptilde qtilde ↔
      dt ptilde = dx ptilde * (q * ptilde + b) - dx p - 2 * ptilde * q * p -
          2 * ptilde * qtilde * ptilde ∧
        dt q = (q * ptilde + b) * dx q - dx qtilde + 2 * q * p * q + 2 * qtilde * ptilde * q := by
  rfl

private lemma darbouxMatK_V_01_sub (dx dt : RingDerivation R) (b p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R)
    (hdx_pt : dx ptilde = 2 * ptilde * (q * ptilde + b) - 2 * p) :
    (mapMatrix dt (darbouxMatK (q * ptilde + b) ptilde q lam) +
        darbouxMatK (q * ptilde + b) ptilde q lam * nlsLaxV dx p q lam -
        nlsLaxV dx ptilde qtilde lam * darbouxMatK (q * ptilde + b) ptilde q lam) 0 1 =
      dt ptilde - (dx ptilde * (q * ptilde + b) - dx p - 2 * ptilde * q * p -
        2 * ptilde * qtilde * ptilde) := by
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_01,
    darbouxMatK_00, darbouxMatK_01, darbouxMatK_11, nlsLaxV_00, nlsLaxV_01, nlsLaxV_11, one_mul]
  set g := q * ptilde + b
  calc
    _ = dt ptilde - (dx ptilde * g - dx p - 2 * ptilde * q * p - 2 * ptilde * qtilde * ptilde) +
          lam * (2 * p - 2 * ptilde * g + dx ptilde) + (dx ptilde * lam - lam * dx ptilde) +
          2 * (lam * (ptilde * lam) - lam * (lam * ptilde)) +
          (lam * lam * ptilde - ptilde * (lam * lam)) := by noncomm_ring
    _ = _ := by
      rw [← mem_center_comm hlam (dx ptilde), hdx_pt, ← mem_center_comm hlam ptilde,
        mem_center_comm hlam2 ptilde]
      noncomm_ring

private lemma darbouxMatK_V_10_sub (dx dt : RingDerivation R) (b p q ptilde qtilde lam : R)
    (hlam : lam ∈ Subring.center R)
    (hdx_q : dx q = 2 * qtilde - 2 * (q * ptilde + b) * q) :
    (mapMatrix dt (darbouxMatK (q * ptilde + b) ptilde q lam) +
        darbouxMatK (q * ptilde + b) ptilde q lam * nlsLaxV dx p q lam -
        nlsLaxV dx ptilde qtilde lam * darbouxMatK (q * ptilde + b) ptilde q lam) 1 0 =
      dt q - ((q * ptilde + b) * dx q - dx qtilde + 2 * q * p * q + 2 * qtilde * ptilde * q) := by
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_10,
    darbouxMatK_00, darbouxMatK_10, darbouxMatK_11, nlsLaxV_00, nlsLaxV_10, nlsLaxV_11, mul_one]
  set g := q * ptilde + b
  calc
    _ = dt q - (g * dx q - dx qtilde + 2 * q * p * q + 2 * qtilde * ptilde * q) +
          lam * (dx q + 2 * g * q - 2 * qtilde) + 2 * (g * lam - lam * g) * q +
          (q * (lam * lam) - lam * lam * q) := by noncomm_ring
    _ = _ := by rw [hdx_q, ← mem_center_comm hlam g, mem_center_comm hlam2 q]; noncomm_ring

/-- Given the spatial reduced system `IsReducedContBT01`, the temporal Darboux intertwining
equation $\partial_t \mathrm{K} + \mathrm{K}\mathrm{V} = \tilde{\mathrm{V}}\mathrm{K}$ for
$\mathrm{K}(\bm{q}\tilde{\bm{p}} + b, \tilde{\bm{p}}, \bm{q}; \lambda)$ holds if and only if
the temporal Bäcklund relations `IsReducedContBT01Temporal` hold; the $(0, 0)$ and $(1, 1)$
matrix entries are then satisfied automatically. -/
theorem darbouxMatK_reduced_intertwine_nlsLaxV_iff (dx dt : RingDerivation R)
    (b p q ptilde qtilde lam : R)
    (hb : b ∈ Subring.center R) (hdt_b : dt b = 0)
    (hlam : lam ∈ Subring.center R) (hdt_lam : dt lam = 0)
    (hS : IsReducedContBT01 dx b p q ptilde qtilde) :
    mapMatrix dt (darbouxMatK (q * ptilde + b) ptilde q lam) +
        darbouxMatK (q * ptilde + b) ptilde q lam * nlsLaxV dx p q lam =
      nlsLaxV dx ptilde qtilde lam * darbouxMatK (q * ptilde + b) ptilde q lam ↔
      IsReducedContBT01Temporal dx dt b p q ptilde qtilde := by
  rw [isReducedContBT01_iff] at hS
  rcases hS with ⟨hdx_pt, hdx_q⟩
  rw [isReducedContBT01Temporal_iff]
  have h01_sub := darbouxMatK_V_01_sub dx dt b p q ptilde qtilde lam hlam hdx_pt
  have h10_sub := darbouxMatK_V_10_sub dx dt b p q ptilde qtilde lam hlam hdx_q
  constructor
  · intro h
    have hD := sub_eq_zero.mpr h
    exact ⟨sub_eq_zero.mp (h01_sub.symm.trans (congrFun (congrFun hD 0) 1)),
      sub_eq_zero.mp (h10_sub.symm.trans (congrFun (congrFun hD 1) 0))⟩
  · rintro ⟨hdt_pt, hdt_q⟩
    have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
    apply sub_eq_zero.mp
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, mapMatrix_apply,
        mat2_mul_apply_00, darbouxMatK_00, darbouxMatK_01, darbouxMatK_10,
        nlsLaxV_00, nlsLaxV_01, nlsLaxV_10, dt.map_one, zero_add, mul_one, one_mul]
      calc
        _ = -(ptilde * dx q + dx ptilde * q + 2 * p * q - 2 * ptilde * qtilde) +
              2 * (ptilde * lam - lam * ptilde) * q := by noncomm_ring
        _ = 0 := by rw [hdx_pt, hdx_q, ← mem_center_comm hlam ptilde]; noncomm_ring
    · rw [h01_sub, hdt_pt, sub_self, Matrix.zero_apply]
    · rw [h10_sub, hdt_q, sub_self, Matrix.zero_apply]
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, mapMatrix_apply,
        mat2_mul_apply_11, darbouxMatK_01, darbouxMatK_10, darbouxMatK_11, nlsLaxV_01, nlsLaxV_10,
        nlsLaxV_11, map_add, map_neg, hdt_lam, neg_zero, hdt_b, zero_add, add_zero, dt.leibniz,
        hdt_pt, hdt_q]
      set g := q * ptilde + b
      calc
        _ = g * dx q * ptilde + q * dx ptilde * g + 2 * q * p * q * ptilde +
              2 * qtilde * ptilde * q * ptilde - 2 * q * ptilde * q * p -
              2 * q * ptilde * qtilde * ptilde + 2 * g * (q * p) - 2 * (qtilde * ptilde) * g +
              (lam * lam * g - g * (lam * lam)) + 2 * (q * lam - lam * q) * p +
              2 * (qtilde * ptilde * lam - lam * (qtilde * ptilde)) := by noncomm_ring
        _ = 2 * ((q * ptilde) * g * g - g * g * (q * ptilde)) +
              2 * (b * (q * p) - q * p * b) +
                2 * (b * (qtilde * ptilde) - qtilde * ptilde * b) := by
          rw [hdx_q, hdx_pt, ← mem_center_comm hlam2 g, ← mem_center_comm hlam q,
            ← mem_center_comm hlam (qtilde * ptilde)]
          dsimp [g]; noncomm_ring
        _ = 0 := by
          rw [show g * g * (q * ptilde) = (q * ptilde) * g * g from add_center_sq_comm hb,
            mem_center_comm hb (q * p), mem_center_comm hb (qtilde * ptilde)]
          noncomm_ring

/-- Full continuous Darboux pair characterization for the reduced Darboux matrix
$\mathrm{K}(\bm{q}\tilde{\bm{p}} + b, \tilde{\bm{p}}, \bm{q}; \lambda)$ (`DT2-01`): it
intertwines the noncommutative NLS Lax pairs $(U, V)$ and $(\tilde{U}, \tilde{V})$ if and only if
both the spatial system `IsReducedContBT01` and the temporal system `IsReducedContBT01Temporal`
hold. -/
theorem isContDarbouxPair_darbouxMatK_reduced_iff (dx dt : RingDerivation R)
    (b p q ptilde qtilde lam : R)
    (hb : b ∈ Subring.center R) (hdx_b : dx b = 0) (hdt_b : dt b = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0) :
    IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
        (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
        (darbouxMatK (q * ptilde + b) ptilde q lam) ↔
      IsReducedContBT01 dx b p q ptilde qtilde ∧
        IsReducedContBT01Temporal dx dt b p q ptilde qtilde := by
  rw [isContDarbouxPair_iff,
    darbouxMatK_reduced_intertwine_nlsLaxU_iff dx b p q ptilde qtilde lam hb hdx_b hlam hdx_lam]
  exact and_congr_right fun hS ↦
    darbouxMatK_reduced_intertwine_nlsLaxV_iff dx dt b p q ptilde qtilde lam
      hb hdt_b hlam hdt_lam hS

/-- Extracting the reduced spatial system `IsReducedContBT01` (`BT2-01`) from a continuous Darboux
pair witnessed by $\mathrm{K}(\bm{q}\tilde{\bm{p}} + b, \tilde{\bm{p}}, \bm{q}; \lambda)$. -/
theorem isReducedContBT01_of_darbouxK {dx dt : RingDerivation R}
    {b p q ptilde qtilde lam : R}
    (hb : b ∈ Subring.center R) (hdx_b : dx b = 0)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0)
    (hD : IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
      (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
      (darbouxMatK (q * ptilde + b) ptilde q lam)) :
    IsReducedContBT01 dx b p q ptilde qtilde :=
  (darbouxMatK_reduced_intertwine_nlsLaxU_iff dx b p q ptilde qtilde lam
    hb hdx_b hlam hdx_lam).mp ((isContDarbouxPair_iff ..).mp hD).1

end RingTemporal

section DivAutoBaecklund

variable {R : Type*} [DivisionRing R]

/-- Under commuting derivations over a division ring, any continuous Darboux pair witnessed by the
reduced matrix $\mathrm{M}(\bm{p}\tilde{\bm{q}} + a, \bm{p}, \tilde{\bm{q}}; \lambda)$ with
$\lambda + a \ne 0$ preserves solutions of the noncommutative NLS system. -/
theorem isNoncommNLSSolution_iff_of_darbouxM {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {a p q ptilde qtilde lam : R}
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0)
    (hunit : lam + a ≠ 0)
    (hD : IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
      (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
      (darbouxMatM (p * qtilde + a) p qtilde lam)) :
    IsNoncommNLSSolution dx dt p q ↔ IsNoncommNLSSolution dx dt ptilde qtilde := by
  have hM : IsUnit (darbouxMatM (p * qtilde + a) p qtilde lam) := by
    apply isUnit_darbouxMatM
    have hsc : lam + (p * qtilde + a) - p * qtilde = lam + a := by abel
    rwa [hsc]
  rw [← isZeroCurvature_nlsLax_iff dx dt p q lam hlam hdx_lam hdt_lam,
    ← isZeroCurvature_nlsLax_iff dx dt ptilde qtilde lam hlam hdx_lam hdt_lam]
  exact isZeroCurvature_iff_of_isContDarbouxPair hcomm hD hM

/-- **Corollary 2 (Part 1, explicit form)**: Over a division ring with commuting derivations
$(\partial_x, \partial_t)$ and a central constant $a \in C(R)$ ($\partial_x a = \partial_t a = 0$),
any pair of fields linked by `IsReducedContBT10` and `IsReducedContBT10Temporal` satisfies the
noncommutative NLS system simultaneously. -/
theorem isNoncommNLSSolution_iff_of_isReducedContBT10 {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {a p q ptilde qtilde : R}
    (ha : a ∈ Subring.center R) (hdx_a : dx a = 0) (hdt_a : dt a = 0)
    (hS : IsReducedContBT10 dx a p q ptilde qtilde)
    (hT : IsReducedContBT10Temporal dx dt a p q ptilde qtilde) :
    IsNoncommNLSSolution dx dt p q ↔ IsNoncommNLSSolution dx dt ptilde qtilde := by
  have hlam : (1 - a : R) ∈ Subring.center R := Subring.sub_mem _ (Subring.one_mem _) ha
  have hdx_lam : dx (1 - a) = 0 := by rw [map_sub, dx.map_one, hdx_a, sub_self]
  have hdt_lam : dt (1 - a) = 0 := by rw [map_sub, dt.map_one, hdt_a, sub_self]
  have hunit : (1 - a) + a ≠ 0 := by rw [sub_add_cancel]; exact one_ne_zero
  have hD := (isContDarbouxPair_darbouxMatM_reduced_iff dx dt a p q ptilde qtilde (1 - a)
    ha hdx_a hdt_a hlam hdx_lam hdt_lam).mpr ⟨hS, hT⟩
  exact isNoncommNLSSolution_iff_of_darbouxM hcomm hlam hdx_lam hdt_lam hunit hD

/-- **Corollary 2 (Part 1, Definition 2 instantiation)**: The reduced Bäcklund system
(`IsReducedContBT10`, `IsReducedContBT10Temporal`) constitutes an auto-Bäcklund transformation
(`IsContAutoBaecklund`) for the noncommutative NLS system. -/
theorem isContAutoBaecklund_nls_of_reducedBT10 {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {a : R} (ha : a ∈ Subring.center R) (hdx_a : dx a = 0) (hdt_a : dt a = 0) :
    IsContAutoBaecklund
      (fun pq : R × R ↦ IsNoncommNLSSolution dx dt pq.1 pq.2)
      (fun pq pqtilde : R × R ↦
        IsReducedContBT10 dx a pq.1 pq.2 pqtilde.1 pqtilde.2 ∧
          IsReducedContBT10Temporal dx dt a pq.1 pq.2 pqtilde.1 pqtilde.2) := by
  rw [isContAutoBaecklund_iff]
  rintro ⟨p, q⟩ ⟨ptilde, qtilde⟩ ⟨hS, hT⟩
  exact isNoncommNLSSolution_iff_of_isReducedContBT10 hcomm ha hdx_a hdt_a hS hT

/-- Under commuting derivations over a division ring, any continuous Darboux pair witnessed by the
reduced matrix $\mathrm{K}(\bm{q}\tilde{\bm{p}} + b, \tilde{\bm{p}}, \bm{q}; \lambda)$ with
$-\lambda + b \ne 0$ preserves solutions of the noncommutative NLS system. -/
theorem isNoncommNLSSolution_iff_of_darbouxK {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {b p q ptilde qtilde lam : R}
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0)
    (hunit : -lam + b ≠ 0)
    (hD : IsContDarbouxPair dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)
      (nlsLaxU ptilde qtilde lam) (nlsLaxV dx ptilde qtilde lam)
      (darbouxMatK (q * ptilde + b) ptilde q lam)) :
    IsNoncommNLSSolution dx dt p q ↔ IsNoncommNLSSolution dx dt ptilde qtilde := by
  have hK : IsUnit (darbouxMatK (q * ptilde + b) ptilde q lam) := by
    apply isUnit_darbouxMatK
    have hsc : -lam + (q * ptilde + b) - q * ptilde = -lam + b := by abel
    rwa [hsc]
  rw [← isZeroCurvature_nlsLax_iff dx dt p q lam hlam hdx_lam hdt_lam,
    ← isZeroCurvature_nlsLax_iff dx dt ptilde qtilde lam hlam hdx_lam hdt_lam]
  exact isZeroCurvature_iff_of_isContDarbouxPair hcomm hD hK

/-- **Corollary 2 (Part 2, explicit form)**: Over a division ring with commuting derivations
$(\partial_x, \partial_t)$ and a central constant $b \in C(R)$ ($\partial_x b = \partial_t b = 0$),
any pair of fields linked by `IsReducedContBT01` and `IsReducedContBT01Temporal` satisfies the
noncommutative NLS system simultaneously. -/
theorem isNoncommNLSSolution_iff_of_isReducedContBT01 {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {b p q ptilde qtilde : R}
    (hb : b ∈ Subring.center R) (hdx_b : dx b = 0) (hdt_b : dt b = 0)
    (hS : IsReducedContBT01 dx b p q ptilde qtilde)
    (hT : IsReducedContBT01Temporal dx dt b p q ptilde qtilde) :
    IsNoncommNLSSolution dx dt p q ↔ IsNoncommNLSSolution dx dt ptilde qtilde := by
  have hlam : (b - 1 : R) ∈ Subring.center R := Subring.sub_mem _ hb (Subring.one_mem _)
  have hdx_lam : dx (b - 1) = 0 := by rw [map_sub, hdx_b, dx.map_one, sub_self]
  have hdt_lam : dt (b - 1) = 0 := by rw [map_sub, hdt_b, dt.map_one, sub_self]
  have hunit : -(b - 1) + b ≠ 0 := by
    have h1 : -(b - 1) + b = (1 : R) := by abel
    rw [h1]
    exact one_ne_zero
  have hD := (isContDarbouxPair_darbouxMatK_reduced_iff dx dt b p q ptilde qtilde (b - 1)
    hb hdx_b hdt_b hlam hdx_lam hdt_lam).mpr ⟨hS, hT⟩
  exact isNoncommNLSSolution_iff_of_darbouxK hcomm hlam hdx_lam hdt_lam hunit hD

/-- **Corollary 2 (Part 2, Definition 2 instantiation)**: The reduced Bäcklund system
(`IsReducedContBT01`, `IsReducedContBT01Temporal`) constitutes an auto-Bäcklund transformation
(`IsContAutoBaecklund`) for the noncommutative NLS system. -/
theorem isContAutoBaecklund_nls_of_reducedBT01 {dx dt : RingDerivation R}
    (hcomm : ∀ r : R, dx (dt r) = dt (dx r))
    {b : R} (hb : b ∈ Subring.center R) (hdx_b : dx b = 0) (hdt_b : dt b = 0) :
    IsContAutoBaecklund
      (fun pq : R × R ↦ IsNoncommNLSSolution dx dt pq.1 pq.2)
      (fun pq pqtilde : R × R ↦
        IsReducedContBT01 dx b pq.1 pq.2 pqtilde.1 pqtilde.2 ∧
          IsReducedContBT01Temporal dx dt b pq.1 pq.2 pqtilde.1 pqtilde.2) := by
  rw [isContAutoBaecklund_iff]
  rintro ⟨p, q⟩ ⟨ptilde, qtilde⟩ ⟨hS, hT⟩
  exact isNoncommNLSSolution_iff_of_isReducedContBT01 hcomm hb hdx_b hdt_b hS hT

end DivAutoBaecklund

end Corollary2

/-! ### 4. Concrete Noncommutative Witnesses over the Quaternion Division Ring -/

section QuaternionWitnesses

open scoped Quaternion QuaternionAlgebra

private lemma inner_comm_of_commute_cor {R : Type*} [Ring R] {u v : R} (huv : u * v = v * u)
    (r : R) :
    RingDerivation.inner u (RingDerivation.inner v r) =
      RingDerivation.inner v (RingDerivation.inner u r) := by
  have hlie : ⁅RingDerivation.inner u, RingDerivation.inner v⁆ = 0 := by
    rw [RingDerivation.inner_lie_inner, Ring.lie_def, huv.symm, sub_self, RingDerivation.inner_zero]
  have hx := RingDerivation.congr_fun hlie r
  rw [RingDerivation.commutator_apply, RingDerivation.zero_apply] at hx
  exact sub_eq_zero.mp hx

private lemma real_quat_mem_center (c : ℝ) :
    (⟨c, 0, 0, 0⟩ : Quaternion ℝ) ∈ Subring.center (Quaternion ℝ) := by
  rw [Subring.mem_center_iff]; intro x; ext <;> simp [mul_comm]

private lemma inner_real_quat (u : Quaternion ℝ) (c : ℝ) :
    RingDerivation.inner u (⟨c, 0, 0, 0⟩ : Quaternion ℝ) = 0 := by
  rw [RingDerivation.inner_def, mem_center_comm (real_quat_mem_center c) u, sub_self]

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ exhibiting nonzero
commuting derivations $(\partial_x, \partial_t)$, a central constant $a$, and noncommuting
quaternions $(\bm{p}, \bm{q})$ and $(\tilde{\bm{p}}, \tilde{\bm{q}})$ linked by
`IsReducedContBT10` and `IsReducedContBT10Temporal` that both solve `IsNoncommNLSSolution`. -/
theorem exists_noncomm_quaternion_isReducedContBT10_and_nls :
    ∃ (dx dt : RingDerivation (Quaternion ℝ)) (a p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ dt ≠ 0 ∧ (∀ r : Quaternion ℝ, dx (dt r) = dt (dx r)) ∧
      a ∈ Subring.center (Quaternion ℝ) ∧ dx a = 0 ∧ dt a = 0 ∧ p * q ≠ q * p ∧
      IsReducedContBT10 dx a p q ptilde qtilde ∧
      IsReducedContBT10Temporal dx dt a p q ptilde qtilde ∧
      IsNoncommNLSSolution dx dt p q ∧ IsNoncommNLSSolution dx dt ptilde qtilde := by
  let u : Quaternion ℝ := ⟨0, 0, 0, 2⟩; let v : Quaternion ℝ := ⟨0, 0, 0, 8⟩
  let dx := RingDerivation.inner u; let dt := RingDerivation.inner v
  let a : Quaternion ℝ := ⟨4, 0, 0, 0⟩; let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, 2, 4, 0⟩; let ptilde : Quaternion ℝ := ⟨0, 3, -1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 1, 1, 0⟩
  have hcomm : ∀ r, dx (dt r) = dt (dx r) :=
    inner_comm_of_commute_cor (by ext <;> simp [u, v] ; norm_num)
  have hS : IsReducedContBT10 dx a p q ptilde qtilde := by
    rw [isReducedContBT10_iff]
    constructor <;> (ext <;> simp [dx, u, a, p, q, ptilde, qtilde, Ring.lie_def] <;> norm_num)
  have hT : IsReducedContBT10Temporal dx dt a p q ptilde qtilde := by
    rw [isReducedContBT10Temporal_iff]
    constructor <;>
      (ext <;> simp [dx, dt, u, v, a, p, q, ptilde, qtilde, Ring.lie_def] <;> norm_num)
  have hNLS : IsNoncommNLSSolution dx dt p q := by
    rw [isNoncommNLSSolution_iff]
    constructor <;> (ext <;> simp [dx, dt, u, v, p, q, Ring.lie_def] <;> norm_num)
  refine ⟨dx, dt, a, p, q, ptilde, qtilde, ?_, ?_, hcomm, real_quat_mem_center 4,
    inner_real_quat u 4, inner_real_quat v 4, ?_, hS, hT, hNLS,
    (isNoncommNLSSolution_iff_of_isReducedContBT10 hcomm (real_quat_mem_center 4)
      (inner_real_quat u 4) (inner_real_quat v 4) hS hT).mp hNLS⟩
  · intro h; have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun h p)
    simp [dx, u, p, Ring.lie_def] at h1; norm_num at h1
  · intro h; have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun h p)
    simp [dt, v, p, Ring.lie_def] at h1; norm_num at h1
  · intro h; have h1 := congrArg QuaternionAlgebra.imK h
    simp [p, q] at h1; norm_num at h1

/-- Noncommutative witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ exhibiting nonzero
commuting derivations $(\partial_x, \partial_t)$, a central constant $b$, and noncommuting
quaternions $(\bm{p}, \bm{q})$ and $(\tilde{\bm{p}}, \tilde{\bm{q}})$ linked by
`IsReducedContBT01` and `IsReducedContBT01Temporal` that both solve `IsNoncommNLSSolution`. -/
theorem exists_noncomm_quaternion_isReducedContBT01_and_nls :
    ∃ (dx dt : RingDerivation (Quaternion ℝ)) (b p q ptilde qtilde : Quaternion ℝ),
      dx ≠ 0 ∧ dt ≠ 0 ∧ (∀ r : Quaternion ℝ, dx (dt r) = dt (dx r)) ∧
      b ∈ Subring.center (Quaternion ℝ) ∧ dx b = 0 ∧ dt b = 0 ∧ p * q ≠ q * p ∧
      IsReducedContBT01 dx b p q ptilde qtilde ∧
      IsReducedContBT01Temporal dx dt b p q ptilde qtilde ∧
      IsNoncommNLSSolution dx dt p q ∧ IsNoncommNLSSolution dx dt ptilde qtilde := by
  let u : Quaternion ℝ := ⟨0, 0, 0, 2⟩; let v : Quaternion ℝ := ⟨0, 0, 0, -8⟩
  let dx := RingDerivation.inner u; let dt := RingDerivation.inner v
  let b : Quaternion ℝ := ⟨4, 0, 0, 0⟩; let p : Quaternion ℝ := ⟨0, 2, 4, 0⟩
  let q : Quaternion ℝ := ⟨0, 1, 0, 0⟩; let ptilde : Quaternion ℝ := ⟨0, 1, 1, 0⟩
  let qtilde : Quaternion ℝ := ⟨0, 3, -1, 0⟩
  have hcomm : ∀ r, dx (dt r) = dt (dx r) :=
    inner_comm_of_commute_cor (by ext <;> simp [u, v] ; norm_num)
  have hS : IsReducedContBT01 dx b p q ptilde qtilde := by
    rw [isReducedContBT01_iff]
    constructor <;> (ext <;> simp [dx, u, b, p, q, ptilde, qtilde, Ring.lie_def] <;> norm_num)
  have hT : IsReducedContBT01Temporal dx dt b p q ptilde qtilde := by
    rw [isReducedContBT01Temporal_iff]
    constructor <;>
      (ext <;> simp [dx, dt, u, v, b, p, q, ptilde, qtilde, Ring.lie_def] <;> norm_num)
  have hNLS : IsNoncommNLSSolution dx dt p q := by
    rw [isNoncommNLSSolution_iff]
    constructor <;> (ext <;> simp [dx, dt, u, v, p, q, Ring.lie_def] <;> norm_num)
  refine ⟨dx, dt, b, p, q, ptilde, qtilde, ?_, ?_, hcomm, real_quat_mem_center 4,
    inner_real_quat u 4, inner_real_quat v 4, ?_, hS, hT, hNLS,
    (isNoncommNLSSolution_iff_of_isReducedContBT01 hcomm (real_quat_mem_center 4)
      (inner_real_quat u 4) (inner_real_quat v 4) hS hT).mp hNLS⟩
  · intro h; have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun h q)
    simp [dx, u, q, Ring.lie_def] at h1; norm_num at h1
  · intro h; have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun h q)
    simp [dt, v, q, Ring.lie_def] at h1
  · intro h; have h1 := congrArg QuaternionAlgebra.imK h
    simp [p, q] at h1; norm_num at h1

end QuaternionWitnesses

end Papers.arxiv_2507_11670
