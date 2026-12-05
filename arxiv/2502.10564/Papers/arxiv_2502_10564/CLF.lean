module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "Efficient Stabilization of
   Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions", arXiv:2502.10564,
   https://arxiv.org/abs/2502.10564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2502_10564.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie Derivatives, Control Lyapunov Functions, and LMI Synthesis for HCSF

Lie derivatives of scalar functions along HCSF drift and input channels, Coulomb symmetric Lie
matrix $\lfloor L_{g_C} V \rceil$, Control Lyapunov Function (CLF) axioms via `EReal` infima,
linear matrix inequality (LMI) synthesis of quadratic CLFs, Rayleigh bounds, and closed-form LMI
witnesses under standard Lean axioms for Adam M. Tahir, *Efficient Stabilization of Hybrid
Coulomb Spacecraft Formations using Control Lyapunov Functions* (`arXiv:2502.10564v1`).

## Main declarations

- **Lie derivatives and Coulomb Lie matrix**: `lieDerivVec`, `lieDerivMat`,
  `hasDerivAt_clf_along_hcsf`, `coulombLieMat`, `hasDerivAt_clf_along_hcsf_quad`,
  `coulombLieMat_apply`, `coulombLieMat_apply_lieDerivB`.
- **Control Lyapunov Functions**: `IsControlLyapunovFunction`,
  `ereal_iInf_affine_le_zero_iff_eq_zero_imp`, `ereal_iInf_affine_le_zero_iff_exists`.
- **Quadratic CLFs and LMI synthesis**: `IsClfLmiSolution`, `quadLyapunov`, `blockSymmMat`,
  `exists_rayleigh_bounds_of_posDef`, `isControlLyapunovFunction_quadLyapunov_inv`, `lmiWitnessQ`,
  `lmiWitnessY`, `exists_isClfLmiSolution`, `exists_quad_isControlLyapunovFunction`.

## Source correspondence

- Section II.C and Section III.A: Lie derivatives, CLF evolution along HCSF trajectories, LMI
  synthesis of
  quadratic CLFs, and closed-form LMI solvability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Matrix

/-! ## 4. Lie Derivatives, Control Lyapunov Functions, and LMI Synthesis -/

/-- Lie derivative $L_f V(x) = \frac{\partial V}{\partial x}(x)\,f(x)$. -/
noncomputable def lieDerivVec {ι : Type*} (V : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ V x (f x)
/-- Definitional expansion of `lieDerivVec`. -/
theorem lieDerivVec_def {ι : Type*} (V : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    lieDerivVec V f x = fderiv ℝ V x (f x) := rfl

/-- Matrix-valued Lie derivative $L_G V(x) = \frac{\partial V}{\partial x}(x)\,G$. -/
noncomputable def lieDerivMat {ι κ : Type*}
    (V : EuclideanSpace ℝ ι → ℝ) (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix Unit κ ℝ := Matrix.of fun _ j ↦ fderiv ℝ V x (WithLp.toLp 2 fun i ↦ G i j)
/-- Definitional expansion of `lieDerivMat`. -/
theorem lieDerivMat_def {ι κ : Type*}
    (V : EuclideanSpace ℝ ι → ℝ) (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) :
    lieDerivMat V G x = Matrix.of fun _ j ↦ fderiv ℝ V x (WithLp.toLp 2 fun i ↦ G i j) := rfl
/-- Entrywise formula for `lieDerivMat`. -/
@[simp, grind =] theorem lieDerivMat_apply {ι κ : Type*}
    (V : EuclideanSpace ℝ ι → ℝ) (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (j : κ) :
    lieDerivMat V G x () j = fderiv ℝ V x (WithLp.toLp 2 fun i ↦ G i j) := rfl
/-- Action `(L_G V(x) u) ()` equals `fderiv ℝ V x (G u)`. -/
@[simp, grind =] theorem lieDerivMat_mulVec {ι κ : Type*} [Fintype κ]
    (V : EuclideanSpace ℝ ι → ℝ) (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (u : κ → ℝ) :
    (lieDerivMat V G x *ᵥ u) () = fderiv ℝ V x (WithLp.toLp 2 (G *ᵥ u)) := by
  have hsum : (WithLp.toLp 2 (G *ᵥ u) : EuclideanSpace ℝ ι) =
      ∑ j : κ, u j • WithLp.toLp 2 (fun i ↦ G i j) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, map_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]
/-- Right-associativity $L_{G H} V(x) = L_G V(x)\,H$. -/
theorem lieDerivMat_mul {ι κ μ : Type*} [Fintype κ]
    (V : EuclideanSpace ℝ ι → ℝ) (G : Matrix ι κ ℝ) (H : Matrix κ μ ℝ)
    (x : EuclideanSpace ℝ ι) : lieDerivMat V (G * H) x = lieDerivMat V G x * H := by
  ext ⟨⟩ k
  have hcol : (fun i ↦ (G * H) i k) = G *ᵥ fun j ↦ H j k := rfl
  rw [lieDerivMat_apply, hcol, ← lieDerivMat_mulVec]; rfl
/-- Factorization $L_{g_C(\xi)} V(\Xi) = L_B V(\Xi)\,\tilde{g}_C(\xi + \xi^{\mathrm{des}})$. -/
@[simp, grind =] theorem lieDerivMat_stateGC {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des ξ : RelVec N d) (Ξ : StateVec N d) :
    lieDerivMat V (stateGC m κ_c ξ_des ξ) Ξ =
      lieDerivMat V (stateMatB N d) Ξ * tildeGC m κ_c (ξ + ξ_des) := by
  rw [stateGC_def, lieDerivMat_mul]
/-- Factorization $L_{g_T} V(\Xi) = L_B V(\Xi)\,\tilde{g}_T$. -/
@[simp, grind =] theorem lieDerivMat_stateGT {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (Ξ : StateVec N d) :
    lieDerivMat V (stateGT m) Ξ = lieDerivMat V (stateMatB N d) Ξ * tildeGT m := by
  rw [stateGT_def, lieDerivMat_mul]

/-- Lead-spacecraft entry of $L_{g_T} V(\Xi)$ in terms of $L_B V(\Xi)$ and $m_1$. -/
theorem lieDerivMat_stateGT_apply_zero {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (Ξ : StateVec N d) (c : Fin d) :
    lieDerivMat V (stateGT m) Ξ () (⟨0, hN⟩, c) =
      -(m ⟨0, hN⟩)⁻¹ * ∑ r : Fin (N - 1), lieDerivMat V (stateMatB N d) Ξ () (r, c) := by
  rw [lieDerivMat_stateGT, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ r : Fin (N - 1), ∑ c' : Fin d,
      lieDerivMat V (stateMatB N d) Ξ () (r, c') * tildeGT m (r, c') (⟨0, hN⟩, c) =
      lieDerivMat V (stateMatB N d) Ξ () (r, c) * (-(m ⟨0, hN⟩)⁻¹) := by
    intro r; rw [Finset.sum_eq_single c]
    · simp [tildeGT_apply]
    · intro c' _ hc'; simp [tildeGT_apply, hc']
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  simp_rw [hinner, ← Finset.sum_mul]; ring

/-- Follower-spacecraft entry of $L_{g_T} V(\Xi)$ in terms of $L_B V(\Xi)$ and $m_{i+1}$. -/
theorem lieDerivMat_stateGT_apply_succ {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (Ξ : StateVec N d) (i : Fin (N - 1)) (c : Fin d) :
    lieDerivMat V (stateGT m) Ξ () (⟨i.1 + 1, by have := i.isLt; omega⟩, c) =
      (m ⟨i.1 + 1, by have := i.isLt; omega⟩)⁻¹ * lieDerivMat V (stateMatB N d) Ξ () (i, c) := by
  rw [lieDerivMat_stateGT, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single c]
    · simp [tildeGT_apply]; ring
    · intro c' _ hc'; simp [tildeGT_apply, hc']
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  · intro r _ hr; refine Finset.sum_eq_zero fun c' _ ↦ ?_
    simp [tildeGT_apply, show i.1 ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Splitting identity $L_B V(\Xi)(\tilde{g}_C w + \tilde{g}_T v) = L_{g_C} V(\Xi) w +
L_{g_T} V(\Xi) v$. -/
theorem lieDerivB_tildeGC_add_tildeGT {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) (w : ChargePairIdx N → ℝ) (v : ThrustIdx N d → ℝ) :
    (lieDerivMat V (stateMatB N d) Ξ *ᵥ
        (tildeGC m κ_c (statePos Ξ + ξ_des) *ᵥ w + tildeGT m *ᵥ v)) () =
      (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ w) () +
        (lieDerivMat V (stateGT m) Ξ *ᵥ v) () := by
  rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← lieDerivMat_stateGC, ← lieDerivMat_stateGT]

/-- Time derivative $\dot{V} = L_f V + L_{g_C} V\,\mathrm{vec}(q q^\top) + L_{g_T} V\,T$. -/
theorem hasDerivAt_clf_along_hcsf {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) {Ξ : ℝ → StateVec N d} {q : ℝ → ChargeVec N} {T : ℝ → ThrustVec N d}
    {t : ℝ} (hV : DifferentiableAt ℝ V (Ξ t))
    (hΞ : HasDerivAt Ξ (hcsfRhs m κ_c ξ_des (Ξ t) (q t) (T t)) t) :
    HasDerivAt (V ∘ Ξ)
      (lieDerivVec V (driftField N d) (Ξ t) +
        (lieDerivMat V (stateGC m κ_c ξ_des (statePos (Ξ t))) (Ξ t) *ᵥ
          (vecMat (outerProd (q t))).ofLp) () +
        (lieDerivMat V (stateGT m) (Ξ t) *ᵥ (T t).ofLp) ()) t := by
  have hcomp := hV.hasFDerivAt.comp_hasDerivAt t hΞ
  have hval : fderiv ℝ V (Ξ t) (hcsfRhs m κ_c ξ_des (Ξ t) (q t) (T t)) =
      lieDerivVec V (driftField N d) (Ξ t) + (lieDerivMat V (stateGC m κ_c ξ_des (statePos (Ξ t)))
        (Ξ t) *ᵥ (vecMat (outerProd (q t))).ofLp) () +
        (lieDerivMat V (stateGT m) (Ξ t) *ᵥ (T t).ofLp) () := by
    rw [hcsfRhs_def, map_add, map_add, ← lieDerivVec_def, ← lieDerivMat_mulVec,
      ← lieDerivMat_mulVec]
  rwa [hval] at hcomp

/-- Symmetric Coulomb Lie matrix $\lfloor L_{g_C} V \rceil \in \mathbb{S}^{\mathcal{N}}$. -/
noncomputable def coulombLieMat {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) : Matrix (Fin N) (Fin N) ℝ :=
  reshapeSymm (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ)
/-- Definitional expansion of `coulombLieMat`. -/
theorem coulombLieMat_def {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) : coulombLieMat V m κ_c ξ_des Ξ =
      reshapeSymm (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ) := rfl
/-- `coulombLieMat` is symmetric. -/
theorem isSymm_coulombLieMat {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) :
    (coulombLieMat V m κ_c ξ_des Ξ).IsSymm := isSymm_reshapeSymm _
/-- `coulombLieMat` is Hermitian over `ℝ`. -/
theorem isHermitian_coulombLieMat {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) : (coulombLieMat V m κ_c ξ_des Ξ).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_coulombLieMat V m κ_c ξ_des Ξ
/-- All diagonal entries of $\lfloor L_{g_C} V \rceil$ vanish. -/
@[simp, grind =] theorem coulombLieMat_diag_eq_zero {N d : ℕ} (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) (i : Fin N) :
    coulombLieMat V m κ_c ξ_des Ξ i i = 0 := by
  rw [coulombLieMat_def, reshapeSymm_diag, lieDerivMat_stateGC, Matrix.mul_apply]; simp
/-- The trace of $\lfloor L_{g_C} V \rceil$ vanishes identically. -/
@[simp] theorem trace_coulombLieMat {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) :
    (coulombLieMat V m κ_c ξ_des Ξ).trace = 0 := by simp [Matrix.trace]
/-- Quadratic Coulomb Lie identity $L_{g_C} V\,\mathrm{vec}(q q^\top) = q^\top \lfloor L_{g_C} V
\rceil q$. -/
theorem lieDeriv_stateGC_eq_coulombLieMat_quad {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) (q : ChargeVec N) :
    (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ (vecMat (outerProd q)).ofLp) () =
      dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) := by
  rw [coulombLieMat_def, mulVec_vecMat_outerProd_eq_quad]
/-- Quadratic CLF evolution $\dot{V} = L_f V + q^\top \lfloor L_{g_C} V \rceil q + L_{g_T} V\,T$. -/
theorem hasDerivAt_clf_along_hcsf_quad {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) {Ξ : ℝ → StateVec N d} {q : ℝ → ChargeVec N}
    {T : ℝ → ThrustVec N d} {t : ℝ} (hV : DifferentiableAt ℝ V (Ξ t))
    (hΞ : HasDerivAt Ξ (hcsfRhs m κ_c ξ_des (Ξ t) (q t) (T t)) t) :
    HasDerivAt (V ∘ Ξ) (lieDerivVec V (driftField N d) (Ξ t) +
      dotProduct (q t).ofLp (coulombLieMat V m κ_c ξ_des (Ξ t) *ᵥ (q t).ofLp) +
      (lieDerivMat V (stateGT m) (Ξ t) *ᵥ (T t).ofLp) ()) t := by
  rw [← lieDeriv_stateGC_eq_coulombLieMat_quad]
  exact hasDerivAt_clf_along_hcsf V m κ_c ξ_des hV hΞ

/-- Pairwise entry formula for $\lfloor L_{g_C} V \rceil_{i j}$ via $L_{g_T} V$. -/
theorem coulombLieMat_apply {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) (i j : Fin N) :
    coulombLieMat V m κ_c ξ_des Ξ i j = (κ_c / 2) * ∑ c : Fin d,
      (lieDerivMat V (stateGT m) Ξ () (i, c) - lieDerivMat V (stateGT m) Ξ () (j, c)) *
        coulombKernel (relSeparation (statePos Ξ + ξ_des) i j) c := by
  let w : RelVec N d := WithLp.toLp 2 fun r ↦ lieDerivMat V (stateMatB N d) Ξ () r
  have hmat : lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ =
      Matrix.of fun _ pair ↦ dotProduct w.ofLp fun r ↦ tildeGC m κ_c (statePos Ξ + ξ_des) r pair :=
    by ext ⟨⟩ pair; rw [lieDerivMat_stateGC, Matrix.mul_apply]; simp [w, dotProduct]
  have hwGT : ∀ p : ThrustIdx N d, (w.ofLp ᵥ* tildeGT m) p = lieDerivMat V (stateGT m) Ξ () p :=
    fun p ↦ by rw [lieDerivMat_stateGT, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [coulombLieMat_def, hmat, reshapeSymm_dotProduct_tildeGC_apply]; simp_rw [hwGT]

/-- Explicit entry formula for $\lfloor L_{g_C} V \rceil_{i j}$ in terms of $L_B V(\Xi)$. -/
theorem coulombLieMat_apply_lieDerivB {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (Ξ : StateVec N d) (i j : Fin N) :
    coulombLieMat V m κ_c ξ_des Ξ i j = (κ_c / 2) * ∑ c : Fin d,
      ((if _hi : i.1 = 0 then
          -(m i)⁻¹ * ∑ r : Fin (N - 1), lieDerivMat V (stateMatB N d) Ξ () (r, c)
        else (m i)⁻¹ * lieDerivMat V (stateMatB N d) Ξ () (⟨i.1 - 1, by omega⟩, c)) -
       (if _hj : j.1 = 0 then
          -(m j)⁻¹ * ∑ r : Fin (N - 1), lieDerivMat V (stateMatB N d) Ξ () (r, c)
        else (m j)⁻¹ * lieDerivMat V (stateMatB N d) Ξ () (⟨j.1 - 1, by omega⟩, c))) *
        coulombKernel (relSeparation (statePos Ξ + ξ_des) i j) c := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have heval : ∀ (k : Fin N) (c : Fin d), lieDerivMat V (stateGT m) Ξ () (k, c) =
      if _hk : k.1 = 0 then -(m k)⁻¹ * ∑ r : Fin (N - 1), lieDerivMat V (stateMatB N d) Ξ () (r, c)
      else (m k)⁻¹ * lieDerivMat V (stateMatB N d) Ξ () (⟨k.1 - 1, by omega⟩, c) := by
    intro k c; by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, hN⟩ := Fin.ext hk; subst hk0; simp [lieDerivMat_stateGT_apply_zero hN]
    · obtain ⟨r, hr⟩ : ∃ r : Fin (N - 1), k = ⟨r.1 + 1, by omega⟩ :=
        ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hr
      simp [lieDerivMat_stateGT_apply_succ V m Ξ r c]
  rw [coulombLieMat_apply]; simp_rw [heval]

/-- Exponentially stabilizing Control Lyapunov Function (CLF) predicate on the HCSF relative error
state space $\mathbb{R}^{2d(\mathcal{N}-1)}$, formulated with the `EReal` infimum. -/
structure IsControlLyapunovFunction (N d : ℕ) (ε : ℝ) (V : StateVec N d → ℝ) : Prop where
  /-- Smoothness $V \in C^\infty(\mathbb{R}^{2d(\mathcal{N}-1)}, \mathbb{R})$. -/
  smooth : ContDiff ℝ ⊤ V
  /-- Vanishing at the desired equilibrium $\Xi = 0$. -/
  map_zero : V 0 = 0
  /-- Strict positivity away from the origin. -/
  pos_of_ne_zero : ∀ Ξ : StateVec N d, Ξ ≠ 0 → 0 < V Ξ
  /-- Pointwise infimum CLF condition $\inf_{u} \{L_f V + L_B V\,u + \varepsilon V\} \le 0$. -/
  inf_decay_le_zero : ∀ Ξ : StateVec N d, (⨅ u : RelVec N d, ((lieDerivVec V (driftField N d) Ξ +
    (lieDerivMat V (stateMatB N d) Ξ *ᵥ u.ofLp) () + ε * V Ξ : ℝ) : EReal)) ≤ 0

/-- Logical equivalence unfolding `IsControlLyapunovFunction`. -/
@[grind =] theorem isControlLyapunovFunction_iff {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ} :
    IsControlLyapunovFunction N d ε V ↔
      ContDiff ℝ ⊤ V ∧ V 0 = 0 ∧ (∀ Ξ, Ξ ≠ 0 → 0 < V Ξ) ∧
        ∀ Ξ, (⨅ u : RelVec N d, ((lieDerivVec V (driftField N d) Ξ +
          (lieDerivMat V (stateMatB N d) Ξ *ᵥ u.ofLp) () + ε * V Ξ : ℝ) : EReal)) ≤ 0 :=
  ⟨fun h ↦ ⟨h.smooth, h.map_zero, h.pos_of_ne_zero, h.inf_decay_le_zero⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- An affine functional on `EuclideanSpace ℝ κ` has `EReal` infimum `≤ 0` iff `b = 0 → c ≤ 0`. -/
theorem ereal_iInf_affine_le_zero_iff_eq_zero_imp {κ : Type*} [Fintype κ] (c : ℝ)
    (b : Matrix Unit κ ℝ) :
    (⨅ u : EuclideanSpace ℝ κ, ((c + (b *ᵥ u.ofLp) () : ℝ) : EReal)) ≤ 0 ↔ (b = 0 → c ≤ 0) := by
  classical
  constructor
  · intro hinf hb; subst hb
    have hconst : (⨅ _ : EuclideanSpace ℝ κ, (c : EReal)) ≤ ((0 : ℝ) : EReal) := by simpa using hinf
    rw [iInf_const] at hconst; exact EReal.coe_le_coe_iff.mp hconst
  · intro hbc; by_cases hb : b = 0
    · refine le_trans (iInf_le _ 0) ?_; simpa [hb] using EReal.coe_le_coe_iff.mpr (hbc hb)
    · have hex : ∃ k : κ, b () k ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hb; ext ⟨⟩ k; exact hnone k
      obtain ⟨k, hbk⟩ := hex
      let u : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (-c / b () k))
      have hu : (b *ᵥ u.ofLp) () = -c := by
        change ∑ j : κ, b () j * Pi.single (M := fun _ ↦ ℝ) k (-c / b () k) j = -c
        rw [Finset.sum_eq_single k]
        · simp [mul_div_cancel₀ (-c) hbk]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      refine le_trans (iInf_le _ u) ?_; simp [hu]

/-- An affine functional on `EuclideanSpace ℝ κ` has `EReal` infimum `≤ 0` iff it attains `≤ 0`. -/
theorem ereal_iInf_affine_le_zero_iff_exists {κ : Type*} [Fintype κ] (c : ℝ)
    (b : Matrix Unit κ ℝ) :
    (⨅ u : EuclideanSpace ℝ κ, ((c + (b *ᵥ u.ofLp) () : ℝ) : EReal)) ≤ 0 ↔
      ∃ u : EuclideanSpace ℝ κ, c + (b *ᵥ u.ofLp) () ≤ 0 := by
  classical
  rw [ereal_iInf_affine_le_zero_iff_eq_zero_imp]
  constructor
  · intro hbc; by_cases hb : b = 0
    · exact ⟨0, by simpa [hb] using hbc hb⟩
    · have hex : ∃ k : κ, b () k ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hb; ext ⟨⟩ k; exact hnone k
      obtain ⟨k, hbk⟩ := hex
      refine ⟨WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (-c / b () k)), ?_⟩
      have hu : (b *ᵥ (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k
          (-c / b () k)) : EuclideanSpace ℝ κ).ofLp) () = -c := by
        change ∑ j : κ, b () j * Pi.single (M := fun _ ↦ ℝ) k (-c / b () k) j = -c
        rw [Finset.sum_eq_single k]
        · simp [mul_div_cancel₀ (-c) hbk]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      linarith
  · rintro ⟨u, hu⟩ rfl; simpa using hu

namespace IsControlLyapunovFunction
/-- Every CLF is everywhere differentiable. -/
theorem differentiable {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) : Differentiable ℝ V :=
  hV.smooth.differentiable (by simp)
/-- Every CLF is continuous. -/
theorem continuous {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) : Continuous V := hV.smooth.continuous
/-- Every CLF is everywhere nonnegative. -/
theorem nonneg {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) (Ξ : StateVec N d) : 0 ≤ V Ξ := by
  by_cases hΞ : Ξ = 0; · simp [hΞ, hV.map_zero]
  · exact (hV.pos_of_ne_zero Ξ hΞ).le
/-- A CLF vanishes at `Ξ` if and only if `Ξ = 0`. -/
theorem eq_zero_iff {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {Ξ : StateVec N d} : V Ξ = 0 ↔ Ξ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hΞ ↦ by simp [hΞ, hV.map_zero]⟩
  by_contra hne; exact (hV.pos_of_ne_zero Ξ hne).ne' h0
/-- Pointwise existence of a virtual relative acceleration achieving CLF decay. -/
theorem exists_virtual_control {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) (Ξ : StateVec N d) :
    ∃ u : RelVec N d, lieDerivVec V (driftField N d) Ξ +
      (lieDerivMat V (stateMatB N d) Ξ *ᵥ u.ofLp) () + ε * V Ξ ≤ 0 := by
  have hinf : (⨅ u : RelVec N d, (((lieDerivVec V (driftField N d) Ξ + ε * V Ξ) +
      (lieDerivMat V (stateMatB N d) Ξ *ᵥ u.ofLp) () : ℝ) : EReal)) ≤ 0 :=
    le_trans (iInf_mono fun u ↦ EReal.coe_le_coe_iff.mpr (by linarith)) (hV.inf_decay_le_zero Ξ)
  obtain ⟨u, hu⟩ := (ereal_iInf_affine_le_zero_iff_exists _ _).mp hinf
  exact ⟨u, by linarith⟩
/-- Whenever $L_B V(\Xi) = 0$, $L_f V(\Xi) + \varepsilon V(\Xi) \le 0$. -/
theorem decay_le_zero_of_lieDerivB_eq_zero {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {Ξ : StateVec N d}
    (hB : lieDerivMat V (stateMatB N d) Ξ = 0) :
    lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0 := by
  obtain ⟨u, hu⟩ := hV.exists_virtual_control Ξ; simpa [hB] using hu
/-- Whenever $L_f V(\Xi) + \varepsilon V(\Xi) > 0$ and masses are positive,
$L_{g_T} V(\Xi) \ne 0$. -/
theorem lieDerivGT_ne_zero_of_pos_openLoop {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {Ξ : StateVec N d} (hpos : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ) :
    lieDerivMat V (stateGT m) Ξ ≠ 0 := by
  intro hGT
  have hB : lieDerivMat V (stateMatB N d) Ξ = 0 := calc
    lieDerivMat V (stateMatB N d) Ξ
        = lieDerivMat V (stateMatB N d) Ξ * (tildeGT m * tildeGTPseudoInv (d := d) m) := by
          rw [tildeGT_mul_tildeGTPseudoInv hm, Matrix.mul_one]
    _ = (lieDerivMat V (stateMatB N d) Ξ * tildeGT m) * tildeGTPseudoInv (d := d) m := by
          rw [Matrix.mul_assoc]
    _ = 0 := by rw [← lieDerivMat_stateGT, hGT, Matrix.zero_mul]
  linarith [hV.decay_le_zero_of_lieDerivB_eq_zero hB]
end IsControlLyapunovFunction

/-- Linear matrix inequality (LMI) conditions on $(Q, Y)$ for synthesizing a quadratic CLF. -/
def IsClfLmiSolution (N d : ℕ) (ε σ : ℝ) (Q : Matrix (StateIdx N d) (StateIdx N d) ℝ)
    (Y : Matrix (RelIdx N d) (StateIdx N d) ℝ) : Prop :=
  Q.IsSymm ∧ (-(stateMatA N d * Q + Q * (stateMatA N d)ᵀ + stateMatB N d * Y +
    Yᵀ * (stateMatB N d)ᵀ + ε • Q)).PosSemidef ∧
    (Q - σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ)).PosSemidef
/-- Definitional expansion of `IsClfLmiSolution`. -/
theorem isClfLmiSolution_def (N d : ℕ) (ε σ : ℝ) (Q : Matrix (StateIdx N d) (StateIdx N d) ℝ)
    (Y : Matrix (RelIdx N d) (StateIdx N d) ℝ) : IsClfLmiSolution N d ε σ Q Y =
      (Q.IsSymm ∧ (-(stateMatA N d * Q + Q * (stateMatA N d)ᵀ + stateMatB N d * Y +
        Yᵀ * (stateMatB N d)ᵀ + ε • Q)).PosSemidef ∧
        (Q - σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ)).PosSemidef) := rfl
/-- Logical equivalence unfolding `IsClfLmiSolution`. -/
@[simp, grind =] theorem isClfLmiSolution_iff {N d : ℕ} {ε σ : ℝ}
    {Q : Matrix (StateIdx N d) (StateIdx N d) ℝ} {Y : Matrix (RelIdx N d) (StateIdx N d) ℝ} :
    IsClfLmiSolution N d ε σ Q Y ↔ Q.IsSymm ∧ (-(stateMatA N d * Q + Q * (stateMatA N d)ᵀ +
      stateMatB N d * Y + Yᵀ * (stateMatB N d)ᵀ + ε • Q)).PosSemidef ∧
      (Q - σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ)).PosSemidef := Iff.rfl

/-- Quadratic Lyapunov candidate $V(\Xi) = \Xi^\top P \Xi$ on the error state space. -/
def quadLyapunov {N d : ℕ} (P : Matrix (StateIdx N d) (StateIdx N d) ℝ) (Ξ : StateVec N d) : ℝ :=
  dotProduct Ξ.ofLp (P *ᵥ Ξ.ofLp)
/-- Definitional expansion of `quadLyapunov`. -/
theorem quadLyapunov_def {N d : ℕ} (P : Matrix (StateIdx N d) (StateIdx N d) ℝ)
    (Ξ : StateVec N d) : quadLyapunov P Ξ = dotProduct Ξ.ofLp (P *ᵥ Ξ.ofLp) := rfl
/-- `quadLyapunov P` vanishes at the origin. -/
@[simp] theorem quadLyapunov_zero {N d : ℕ} (P : Matrix (StateIdx N d) (StateIdx N d) ℝ) :
    quadLyapunov P 0 = 0 := by simp [quadLyapunov_def]
/-- Every quadratic form `quadLyapunov P` is smooth ($C^\infty$). -/
theorem contDiff_quadLyapunov {N d : ℕ} (P : Matrix (StateIdx N d) (StateIdx N d) ℝ) :
    ContDiff ℝ ⊤ (quadLyapunov P) := by
  have heq : quadLyapunov P = fun Ξ : StateVec N d ↦
      ∑ i : StateIdx N d, Ξ i * ∑ j : StateIdx N d, P i j * Ξ j := by
    ext Ξ; simp [quadLyapunov_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (contDiff_piLp_apply (p := 2)).mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_piLp_apply (p := 2)))

/-- Fréchet derivative of `quadLyapunov P` for symmetric $P$: $DV(\Xi)(h) = 2\,\Xi^\top P h$. -/
theorem hasFDerivAt_quadLyapunov_of_isSymm {N d : ℕ} {P : Matrix (StateIdx N d) (StateIdx N d) ℝ}
    (hP : P.IsSymm) (Ξ : StateVec N d) : HasFDerivAt (quadLyapunov P)
      (∑ i : StateIdx N d, ((2 : ℝ) * (P *ᵥ Ξ.ofLp) i) • EuclideanSpace.proj (𝕜 := ℝ) i) Ξ := by
  let L : StateIdx N d → StateVec N d →L[ℝ] ℝ := fun i ↦
    ∑ j : StateIdx N d, P i j • EuclideanSpace.proj (𝕜 := ℝ) j
  have hL_apply : ∀ (i : StateIdx N d) (x : StateVec N d), L i x = (P *ᵥ x.ofLp) i :=
    fun i x ↦ by simp [L, Matrix.mulVec, dotProduct]
  have hfun : quadLyapunov P = fun x : StateVec N d ↦ ∑ i : StateIdx N d, x i * L i x := by
    ext x; simp [quadLyapunov_def, dotProduct, hL_apply]
  have hderiv : HasFDerivAt (fun x : StateVec N d ↦ ∑ i : StateIdx N d, x i * L i x)
      (∑ i : StateIdx N d, (Ξ i • L i + L i Ξ • EuclideanSpace.proj (𝕜 := ℝ) i)) Ξ := by
    have hprod : ∀ i : StateIdx N d, HasFDerivAt (fun x : StateVec N d ↦ x i * L i x)
        (Ξ i • L i + L i Ξ • EuclideanSpace.proj (𝕜 := ℝ) i) Ξ := fun i ↦
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : StateIdx N d ↦ ℝ) 2 Ξ i).mul
        (L i).hasFDerivAt
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hprod i
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [Finset.sum_apply])
  rw [hfun]; refine hderiv.congr_fderiv ?_; ext h
  simp only [sum_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    Finset.sum_add_distrib]
  have hfirst : ∑ i : StateIdx N d, Ξ i * L i h = dotProduct Ξ.ofLp (P *ᵥ h.ofLp) := by
    simp [hL_apply, dotProduct]
  have hsecond : ∑ i : StateIdx N d, L i Ξ * h i = dotProduct (P *ᵥ Ξ.ofLp) h.ofLp := by
    simp [hL_apply, dotProduct]
  have hsymm : dotProduct Ξ.ofLp (P *ᵥ h.ofLp) = dotProduct (P *ᵥ Ξ.ofLp) h.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, hP.eq]
  rw [hfirst, hsecond, hsymm]; simp only [dotProduct]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
/-- Evaluation of `fderiv ℝ (quadLyapunov P) Ξ h` for symmetric $P$. -/
theorem fderiv_quadLyapunov_of_isSymm_apply {N d : ℕ} {P : Matrix (StateIdx N d) (StateIdx N d) ℝ}
    (hP : P.IsSymm) (Ξ h : StateVec N d) :
    fderiv ℝ (quadLyapunov P) Ξ h = 2 * dotProduct (P *ᵥ Ξ.ofLp) h.ofLp := by
  rw [(hasFDerivAt_quadLyapunov_of_isSymm hP Ξ).fderiv]
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring
/-- Lie derivative $L_f (\Xi^\top P \Xi) = 2 (P \Xi)^\top f(\Xi)$ for symmetric $P$. -/
theorem lieDerivVec_quadLyapunov_of_isSymm {N d : ℕ} {P : Matrix (StateIdx N d) (StateIdx N d) ℝ}
    (hP : P.IsSymm) (f : StateVec N d → StateVec N d) (Ξ : StateVec N d) :
    lieDerivVec (quadLyapunov P) f Ξ = 2 * dotProduct (P *ᵥ Ξ.ofLp) (f Ξ).ofLp :=
  fderiv_quadLyapunov_of_isSymm_apply hP Ξ (f Ξ)
/-- Matrix Lie derivative $L_G (\Xi^\top P \Xi)$ for symmetric $P$. -/
theorem lieDerivMat_quadLyapunov_of_isSymm {N d : ℕ} {κ : Type*}
    {P : Matrix (StateIdx N d) (StateIdx N d) ℝ} (hP : P.IsSymm)
    (G : Matrix (StateIdx N d) κ ℝ) (Ξ : StateVec N d) :
    lieDerivMat (quadLyapunov P) G Ξ =
      Matrix.of fun _ j ↦ 2 * dotProduct Ξ.ofLp (fun i ↦ (P * G) i j) := by
  ext ⟨⟩ j; rw [lieDerivMat_apply, fderiv_quadLyapunov_of_isSymm_apply hP, Matrix.of_apply]
  congr 1
  have hcol : (fun i ↦ (P * G) i j) = P *ᵥ fun k ↦ G k j := rfl
  rw [hcol, Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, hP.eq]

/-- Scalar-block $2 \times 2$ matrix $\begin{bmatrix} p_1 I & p_2 I \\ p_2 I & p_3 I \end{bmatrix}$
on `StateIdx N d`. -/
def blockSymmMat (N d : ℕ) (p₁ p₂ p₃ : ℝ) : Matrix (StateIdx N d) (StateIdx N d) ℝ :=
  Matrix.fromBlocks (p₁ • 1) (p₂ • 1) (p₂ • 1) (p₃ • 1)
/-- Definitional expansion of `blockSymmMat`. -/
theorem blockSymmMat_def (N d : ℕ) (p₁ p₂ p₃ : ℝ) :
    blockSymmMat N d p₁ p₂ p₃ = Matrix.fromBlocks (p₁ • 1) (p₂ • 1) (p₂ • 1) (p₃ • 1) := rfl
/-- `blockSymmMat` is symmetric. -/
theorem isSymm_blockSymmMat (N d : ℕ) (p₁ p₂ p₃ : ℝ) :
    (blockSymmMat N d p₁ p₂ p₃).IsSymm := by
  rw [blockSymmMat_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]; simp
/-- Closed-form evaluation of `quadLyapunov (blockSymmMat N d p₁ p₂ p₃) (stateStack ξ ν)`. -/
@[simp, grind =] theorem quadLyapunov_blockSymmMat {N d : ℕ} (p₁ p₂ p₃ : ℝ) (ξ ν : RelVec N d) :
    quadLyapunov (blockSymmMat N d p₁ p₂ p₃) (stateStack ξ ν) =
      p₁ * ‖ξ‖ ^ 2 + 2 * p₂ * dotProduct ξ.ofLp ν.ofLp + p₃ * ‖ν‖ ^ 2 := by
  rw [quadLyapunov_def, blockSymmMat_def, stateStack_def]
  simp only [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_ofLp_self, dotProduct_ofLp_self, dotProduct_comm ν.ofLp ξ.ofLp]; ring
/-- Closed-form drift Lie derivative for `quadLyapunov (blockSymmMat N d p₁ p₂ p₃)`. -/
@[simp, grind =] theorem lieDerivVec_driftField_blockSymmMat {N d : ℕ} (p₁ p₂ p₃ : ℝ)
    (ξ ν : RelVec N d) :
    lieDerivVec (quadLyapunov (blockSymmMat N d p₁ p₂ p₃)) (driftField N d) (stateStack ξ ν) =
      2 * p₁ * dotProduct ξ.ofLp ν.ofLp + 2 * p₂ * ‖ν‖ ^ 2 := by
  rw [lieDerivVec_quadLyapunov_of_isSymm (isSymm_blockSymmMat N d p₁ p₂ p₃), driftField_eq,
    stateVel_stateStack]
  simp only [blockSymmMat_def, stateStack_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr,
    WithLp.ofLp_zero, dotProduct_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_ofLp_self]; ring
/-- Closed-form input Lie derivative $L_B V$ for `quadLyapunov (blockSymmMat N d p₁ p₂ p₃)`. -/
theorem lieDerivMat_stateMatB_blockSymmMat_apply {N d : ℕ} (p₁ p₂ p₃ : ℝ)
    (ξ ν : RelVec N d) (r : RelIdx N d) :
    lieDerivMat (quadLyapunov (blockSymmMat N d p₁ p₂ p₃)) (stateMatB N d) (stateStack ξ ν) () r =
      2 * (p₂ * ξ r + p₃ * ν r) := by
  rw [lieDerivMat_quadLyapunov_of_isSymm (isSymm_blockSymmMat N d p₁ p₂ p₃)]
  have hcol : (fun i ↦ (blockSymmMat N d p₁ p₂ p₃ * stateMatB N d) i r) =
      Sum.elim (fun s ↦ (p₂ • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ)) s r)
        (fun s ↦ (p₃ • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ)) s r) := by
    ext (s | s) <;>
      simp [blockSymmMat_def, stateMatB_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
  simp only [Matrix.of_apply, hcol, stateStack_def, Matrix.dotProduct_block,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : dotProduct ξ.ofLp (fun s ↦ (p₂ • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ)) s r) =
      p₂ * ξ r := by simp [dotProduct, Matrix.one_apply, mul_comm]
  have h2 : dotProduct ν.ofLp (fun s ↦ (p₃ • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ)) s r) =
      p₃ * ν r := by simp [dotProduct, Matrix.one_apply, mul_comm]
  rw [h1, h2]

/-- Rayleigh quotient norm bounds $c_1 \|\Xi\|^2 \le \Xi^\top P \Xi \le c_2 \|\Xi\|^2$ for any
positive-definite matrix $P$. -/
theorem exists_rayleigh_bounds_of_posDef {N d : ℕ} {P : Matrix (StateIdx N d) (StateIdx N d) ℝ}
    (hP : P.PosDef) : ∃ c₁ > 0, ∃ c₂ > 0, ∀ Ξ : StateVec N d,
      c₁ * ‖Ξ‖ ^ 2 ≤ quadLyapunov P Ξ ∧ quadLyapunov P Ξ ≤ c₂ * ‖Ξ‖ ^ 2 := by
  classical
  by_cases hne : Nonempty (StateIdx N d)
  · have hH : P.IsHermitian := hP.isHermitian
    let ev := hH.eigenvalues; let s : Finset (StateIdx N d) := Finset.univ
    have hs : s.Nonempty := Finset.univ_nonempty
    let c₁ : ℝ := s.inf' hs ev; let c₂ : ℝ := s.sup' hs ev
    obtain ⟨i₁, _, hi₁⟩ := s.exists_mem_eq_inf' hs ev
    obtain ⟨i₂, _, hi₂⟩ := s.exists_mem_eq_sup' hs ev
    have hc₁ : 0 < c₁ := by change 0 < s.inf' hs ev; rw [hi₁]; exact hP.eigenvalues_pos i₁
    have hc₂ : 0 < c₂ := by change 0 < s.sup' hs ev; rw [hi₂]; exact hP.eigenvalues_pos i₂
    refine ⟨c₁, hc₁, c₂, hc₂, fun Ξ ↦ ?_⟩
    let U : Matrix (StateIdx N d) (StateIdx N d) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
    let y : StateIdx N d → ℝ := Uᵀ *ᵥ Ξ.ofLp
    have hUstar : star U = Uᵀ := rfl
    have hspec : P = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, hUstar] using hH.spectral_theorem
    have hy' : Ξ.ofLp ᵥ* U = y := by simpa [y] using Matrix.vecMul_transpose Uᵀ Ξ.ofLp
    have hquad : quadLyapunov P Ξ = ∑ i : StateIdx N d, ev i * (y i) ^ 2 := by
      rw [quadLyapunov_def]; conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hy']
      change dotProduct y (Matrix.diagonal ev *ᵥ y) = _
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have hnorm : ‖Ξ‖ ^ 2 = ∑ i : StateIdx N d, (y i) ^ 2 := by
      rw [← dotProduct_ofLp_self]
      have hUU : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hyy : dotProduct y y = dotProduct Ξ.ofLp Ξ.ofLp := by
        simp only [y, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          hUU, Matrix.one_mulVec]
      rw [← hyy]; simp [dotProduct, sq]
    rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (s.inf'_le ev hi) (sq_nonneg _),
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (s.le_sup' ev hi) (sq_nonneg _)⟩
  · have hempty : IsEmpty (StateIdx N d) := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun Ξ ↦ ?_⟩
    have hΞ : Ξ = 0 := Subsingleton.elim _ _; simp [hΞ]

/-- Every solution $(Q, Y)$ of the CLF LMI with $\varepsilon > 0$ and $\sigma > 0$ yields a
positive-definite invertible $Q$, $P = Q^{-1} \succ 0$, and a quadratic CLF $V(\Xi) = \Xi^\top
Q^{-1} \Xi$. -/
theorem isControlLyapunovFunction_quadLyapunov_inv {N d : ℕ} {ε σ : ℝ}
    {Q : Matrix (StateIdx N d) (StateIdx N d) ℝ} {Y : Matrix (RelIdx N d) (StateIdx N d) ℝ}
    (_hε : 0 < ε) (hσ : 0 < σ) (hLMI : IsClfLmiSolution N d ε σ Q Y) :
    Q.PosDef ∧ IsUnit Q.det ∧ Q⁻¹.PosDef ∧
      IsControlLyapunovFunction N d ε (quadLyapunov Q⁻¹) := by
  obtain ⟨hQsymm, hLyap, hLower⟩ := hLMI
  have hσ1 : (σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.isHermitian_iff_isSymm], fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxpos : 0 < dotProduct x x :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hσ hxpos
  have hQpos : Q.PosDef := by
    have hsplit : Q = σ • 1 + (Q - σ • 1) := by abel
    rw [hsplit]; exact hσ1.add_posSemidef hLower
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQpos.isUnit
  have hPpos : Q⁻¹.PosDef := hQpos.inv
  have hPsymm : Q⁻¹.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hPpos.isHermitian
  refine ⟨hQpos, hdet, hPpos,
    { smooth := contDiff_quadLyapunov Q⁻¹
      map_zero := quadLyapunov_zero Q⁻¹
      pos_of_ne_zero := fun Ξ hΞ ↦ by
        simpa [quadLyapunov_def] using hPpos.dotProduct_mulVec_pos
          (fun h ↦ hΞ (WithLp.ofLp_injective 2 h))
      inf_decay_le_zero := fun Ξ ↦ ?_ }⟩
  have hinf := (ereal_iInf_affine_le_zero_iff_exists
    (lieDerivVec (quadLyapunov Q⁻¹) (driftField N d) Ξ + ε * quadLyapunov Q⁻¹ Ξ)
    (lieDerivMat (quadLyapunov Q⁻¹) (stateMatB N d) Ξ)).mpr
  refine le_trans (iInf_mono fun u ↦ EReal.coe_le_coe_iff.mpr (by linarith)) (hinf ?_)
  let z : StateIdx N d → ℝ := Q⁻¹ *ᵥ Ξ.ofLp
  let u : RelVec N d := WithLp.toLp 2 (Y *ᵥ z)
  refine ⟨u, ?_⟩
  have hQz : Q *ᵥ z = Ξ.ofLp := by
    simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet]
  have hLf : lieDerivVec (quadLyapunov Q⁻¹) (driftField N d) Ξ =
      dotProduct z ((stateMatA N d * Q + Q * (stateMatA N d)ᵀ) *ᵥ z) := by
    rw [lieDerivVec_quadLyapunov_of_isSymm hPsymm, driftField_def]
    change 2 * dotProduct z (stateMatA N d *ᵥ Ξ.ofLp) = _
    rw [← hQz, Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
    have htr : dotProduct z ((Q * (stateMatA N d)ᵀ) *ᵥ z) =
        dotProduct z ((stateMatA N d * Q) *ᵥ z) := by
      conv_lhs => rw [← hQsymm.eq]
      rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_mul, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [htr, Matrix.mulVec_mulVec]; ring
  have hLB : (lieDerivMat (quadLyapunov Q⁻¹) (stateMatB N d) Ξ *ᵥ u.ofLp) () =
      dotProduct z ((stateMatB N d * Y + Yᵀ * (stateMatB N d)ᵀ) *ᵥ z) := by
    rw [lieDerivMat_mulVec, fderiv_quadLyapunov_of_isSymm_apply hPsymm]
    change 2 * dotProduct z (stateMatB N d *ᵥ (Y *ᵥ z)) = _
    rw [Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
    have htr : dotProduct z ((Yᵀ * (stateMatB N d)ᵀ) *ᵥ z) =
        dotProduct z ((stateMatB N d * Y) *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_mul, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [htr]; ring
  have hVval : quadLyapunov Q⁻¹ Ξ = dotProduct z (Q *ᵥ z) := by
    rw [quadLyapunov_def, hQz, dotProduct_comm]
  let M := stateMatA N d * Q + Q * (stateMatA N d)ᵀ + stateMatB N d * Y + Yᵀ * (stateMatB N d)ᵀ +
    ε • Q
  have hMeq : -M = -(stateMatA N d * Q + Q * (stateMatA N d)ᵀ + stateMatB N d * Y +
      Yᵀ * (stateMatB N d)ᵀ + ε • Q) := rfl
  have hnonneg : 0 ≤ dotProduct z ((-M) *ᵥ z) := by
    rw [hMeq]; simpa using hLyap.dotProduct_mulVec_nonneg z
  have hsum : (lieDerivVec (quadLyapunov Q⁻¹) (driftField N d) Ξ + ε * quadLyapunov Q⁻¹ Ξ) +
      (lieDerivMat (quadLyapunov Q⁻¹) (stateMatB N d) Ξ *ᵥ u.ofLp) () = dotProduct z (M *ᵥ z) := by
    rw [hLf, hLB, hVval]
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]; ring
  rw [hsum]; rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg; linarith

/-- Closed-form symmetric LMI state matrix witness $Q_{\varepsilon, \sigma}$. -/
def lmiWitnessQ (N d : ℕ) (ε σ : ℝ) : Matrix (StateIdx N d) (StateIdx N d) ℝ :=
  blockSymmMat N d (2 * σ) (-ε * σ) (σ * (2 + ε ^ 2))
/-- Definitional expansion of `lmiWitnessQ`. -/
theorem lmiWitnessQ_def (N d : ℕ) (ε σ : ℝ) :
    lmiWitnessQ N d ε σ = blockSymmMat N d (2 * σ) (-ε * σ) (σ * (2 + ε ^ 2)) := rfl
/-- Closed-form LMI feedback matrix witness $Y_{\varepsilon, \sigma}$ paired with `lmiWitnessQ`. -/
noncomputable def lmiWitnessY (N d : ℕ) (ε σ : ℝ) : Matrix (RelIdx N d) (StateIdx N d) ℝ :=
  Matrix.fromCols ((-2 * σ) • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ))
    ((-(ε / 2) * (σ * (2 + ε ^ 2))) • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ))
/-- Definitional expansion of `lmiWitnessY`. -/
theorem lmiWitnessY_def (N d : ℕ) (ε σ : ℝ) :
    lmiWitnessY N d ε σ =
      Matrix.fromCols ((-2 * σ) • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ))
        ((-(ε / 2) * (σ * (2 + ε ^ 2))) • (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ)) := rfl

/-- Closed-form feasibility of the CLF LMI for all `N`, `d`, `0 < ε`, and `0 < σ`. -/
theorem exists_isClfLmiSolution (N d : ℕ) {ε σ : ℝ} (_hε : 0 < ε) (hσ : 0 < σ) :
    IsClfLmiSolution N d ε σ (lmiWitnessQ N d ε σ) (lmiWitnessY N d ε σ) := by
  have hQsymm : (lmiWitnessQ N d ε σ).IsSymm := isSymm_blockSymmMat _ _ _ _ _
  refine ⟨hQsymm, ?_, ?_⟩
  · have hLyapEq : -(stateMatA N d * lmiWitnessQ N d ε σ +
        lmiWitnessQ N d ε σ * (stateMatA N d)ᵀ + stateMatB N d * lmiWitnessY N d ε σ +
        (lmiWitnessY N d ε σ)ᵀ * (stateMatB N d)ᵀ + ε • lmiWitnessQ N d ε σ) = 0 := by
      ext (r | r) (s | s) <;>
        simp only [Matrix.neg_apply, Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, stateMatA_def,
          stateMatB_def, lmiWitnessQ_def, lmiWitnessY_def, blockSymmMat_def,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
          Matrix.zero_apply, smul_eq_mul, zero_mul, mul_zero] <;>
        by_cases hrs : r = s <;> simp [hrs, eq_comm] <;> ring
    rw [hLyapEq]; exact Matrix.PosSemidef.zero
  · have hLowEq : lmiWitnessQ N d ε σ - σ • (1 : Matrix (StateIdx N d) (StateIdx N d) ℝ) =
        blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2)) := by
      ext (r | r) (s | s) <;>
        simp only [Matrix.sub_apply, lmiWitnessQ_def, blockSymmMat_def, Matrix.smul_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, smul_eq_mul] <;>
        by_cases hrs : r = s <;> simp [hrs] <;> ring
    rw [hLowEq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · simpa [Matrix.isHermitian_iff_isSymm] using
        isSymm_blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2))
    · have hz : dotProduct (star z) (blockSymmMat N d σ (-ε * σ) (σ * (1 + ε ^ 2)) *ᵥ z) =
          σ * ∑ r : RelIdx N d,
            ((z (Sum.inl r) - ε * z (Sum.inr r)) ^ 2 + (z (Sum.inr r)) ^ 2) := by
        simp only [star_trivial, blockSymmMat_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have hsum : ∀ r : RelIdx N d,
            z (Sum.inl r) * ((∑ x : RelIdx N d, (if r = x then 1 else 0) * σ * z (Sum.inl x)) +
                ∑ x : RelIdx N d, (if r = x then 1 else 0) * (-ε * σ) * z (Sum.inr x)) +
              z (Sum.inr r) * ((∑ x : RelIdx N d, (if r = x then 1 else 0) * (-ε * σ) *
                  z (Sum.inl x)) +
                ∑ x : RelIdx N d, (if r = x then 1 else 0) * (σ * (1 + ε ^ 2)) * z (Sum.inr x)) =
              σ * ((z (Sum.inl r) - ε * z (Sum.inr r)) ^ 2 + (z (Sum.inr r)) ^ 2) := by
          intro r
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr := hsum r
        simpa [mul_assoc, mul_left_comm, mul_comm] using hr
      rw [hz]
      exact mul_nonneg hσ.le (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Unconditional existence of a smooth quadratic Control Lyapunov Function on the HCSF error state
space for every `N`, `d`, and decay rate `0 < ε`. -/
theorem exists_quad_isControlLyapunovFunction (N d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix (StateIdx N d) (StateIdx N d) ℝ,
      P.PosDef ∧ IsControlLyapunovFunction N d ε (quadLyapunov P) := by
  have hLMI := exists_isClfLmiSolution N d hε zero_lt_one
  obtain ⟨_, _, hPpos, hCLF⟩ := isControlLyapunovFunction_quadLyapunov_inv hε zero_lt_one hLMI
  exact ⟨(lmiWitnessQ N d ε 1)⁻¹, hPpos, hCLF⟩

end Papers.arxiv_2502_10564
