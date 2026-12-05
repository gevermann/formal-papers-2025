module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Rossmanith, Christine Vaughan, "A
   novel splitting method for Vlasov-Ampere", arXiv:2505.16243v1,
   https://arxiv.org/abs/2505.16243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16243.MomentClosure
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.CarryoverStrang
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Velocity-Band Operator Splitting and Exact Global Moment Preservation

Formalizes the novel operator splitting between inter-band velocity coupling (**Problem A**) and
intra-band hyperbolic moment evolution (**Problem B**), Strang splitting via `strangSplitStep`,
and the main theoretical proposition of Section 2: under vanishing distribution function at the
velocity boundaries $v = V_{\min}$ and $v = V_{\max}$, Problem A preserves the global fluid
moments $\mathbb{M}_0, \dots, \mathbb{M}_4$ identically by telescoping cancellation, so Strang
splitting introduces zero operator splitting error in the global moments while incurring an
$\mathcal{O}(\Delta t^2)$ commutator splitting error in the individual velocity-band moments.

## Main declarations

- `Papers.arxiv_2505_16243.problemARHS`: inter-band coupling right-hand side
  $E\,\underline{S}_+^{(j)} f(v_{j+1/2}) - E\,\underline{S}_-^{(j)} f(v_{j-1/2})$ for Problem A.
- `Papers.arxiv_2505_16243.problemBRHS`: intra-band hyperbolic flux and acceleration source
  $-\underline{\underline{A}}^{(j)} \underline{\mathbb{M}}_{,x}^{(j)} - E\,\underline{S}^{(j)}$
  for Problem B.
- `Papers.arxiv_2505_16243.problemARHS_add_problemBRHS`: exact decomposition of the coupled
  band-moment evolution into Problem A plus Problem B.
- `Papers.arxiv_2505_16243.sum_problemARHS_eq_boundary`: telescoping sum reduction of Problem A
  across all $N_v$ velocity bands to the boundary traces at $V_{\min}$ and $V_{\max}$.
- `Papers.arxiv_2505_16243.sum_problemARHS_eq_zero_of_boundary_zero`: vanishing of the global
  moment time derivative in Problem A whenever $f(V_{\min}) = f(V_{\max}) = 0$.
- `Papers.arxiv_2505_16243.novelStrangStep`: Strang splitting step
  $\Phi_A^{\Delta t/2} \circ \Phi_B^{\Delta t} \circ \Phi_A^{\Delta t/2}$ defined via
  `strangSplitStep`.
- `Papers.arxiv_2505_16243.novelStrangStep_globalMoments_eq`: exact global-moment preservation
  across Strang splitting steps (zero splitting error on $\mathbb{M}_0, \dots, \mathbb{M}_4$).
- `Papers.arxiv_2505_16243.exists_band_commutator_splitting_error`: constructive witness of
  nonzero local band splitting error despite zero global-moment error.

## Source correspondence

- `mom_closure.tex` (`\label{sec:closure}`, lines 107–136):
  `\label{eqn:prob_A}`, Strang splitting, and the main Proposition.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

None in this subsection.
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

/-! ### Problem A and Problem B right-hand side operators -/

/-- Inter-band coupling right-hand side for **Problem A** in band `j : Fin Nv`:
$E\,\underline{S}_+^{(j)} f(v_{j+1/2}) - E\,\underline{S}_-^{(j)} f(v_{j-1/2})$. -/
noncomputable def problemARHS (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) (E : ℝ)
    (j : Fin Nv) : Fin 5 → ℝ :=
  (E * g (bandUpper Vmin Vmax Nv j)) • bandUpperTraceVec Vmin Vmax Nv j -
    (E * g (bandLower Vmin Vmax Nv j)) • bandLowerTraceVec Vmin Vmax Nv j

theorem problemARHS_def (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) (E : ℝ) (j : Fin Nv) :
    problemARHS Vmin Vmax Nv g E j =
      (E * g (bandUpper Vmin Vmax Nv j)) • bandUpperTraceVec Vmin Vmax Nv j -
        (E * g (bandLower Vmin Vmax Nv j)) • bandLowerTraceVec Vmin Vmax Nv j := rfl

/-- Intra-band hyperbolic flux and acceleration source right-hand side for **Problem B** in band
`j : Fin Nv`:
$-\underline{\underline{A}}^{(j)} \underline{\mathbb{M}}_{,x}^{(j)} - E\,\underline{S}^{(j)}$. -/
noncomputable def problemBRHS (Vmin Vmax : ℝ) (Nv : ℕ)
    (m mjx : Fin 5 → ℝ) (E : ℝ) (j : Fin Nv) : Fin 5 → ℝ :=
  -(bandFluxMatrixOn Vmin Vmax Nv j).mulVec mjx - E • bandSourceVec m

theorem problemBRHS_def (Vmin Vmax : ℝ) (Nv : ℕ)
    (m mjx : Fin 5 → ℝ) (E : ℝ) (j : Fin Nv) :
    problemBRHS Vmin Vmax Nv m mjx E j =
      -(bandFluxMatrixOn Vmin Vmax Nv j).mulVec mjx - E • bandSourceVec m := rfl

/-- The full band-moment right-hand side decomposes identically as `problemARHS + problemBRHS`. -/
theorem problemARHS_add_problemBRHS (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ)
    (m mjx : Fin 5 → ℝ) (E : ℝ) (j : Fin Nv) :
    problemARHS Vmin Vmax Nv g E j + problemBRHS Vmin Vmax Nv m mjx E j =
      -(bandFluxMatrixOn Vmin Vmax Nv j).mulVec mjx - E • bandSourceVec m +
        (E * g (bandUpper Vmin Vmax Nv j)) • bandUpperTraceVec Vmin Vmax Nv j -
        (E * g (bandLower Vmin Vmax Nv j)) • bandLowerTraceVec Vmin Vmax Nv j := by
  rw [problemARHS_def, problemBRHS_def]
  abel

/-! ### Telescoping sum across velocity bands in Problem A -/

private theorem sum_range_telescoping {α : Type*} [AddCommGroup α] (u : ℕ → α) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (u (k + 1) - u k)) = u n - u 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_telescoping u n]
    abel

/-- **Telescoping boundary reduction for Problem A**: for $N_v \ge 1$, summing the Problem A
right-hand side over all $N_v$ velocity bands cancels every interior interface term and leaves only
the boundary flux at $V_{\max}$ and $V_{\min}$:
$\sum_{j} \mathrm{problemARHS}_j =
E\,f(V_{\max})\,\underline{S}_+^{(N_v - 1)} - E\,f(V_{\min})\,\underline{S}_-^{(0)}$. -/
theorem sum_problemARHS_eq_boundary (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv)
    (g : ℝ → ℝ) (E : ℝ) :
    (∑ j : Fin Nv, problemARHS Vmin Vmax Nv g E j) =
      (E * g Vmax) • bandUpperTraceVec Vmin Vmax Nv ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩ -
        (E * g Vmin) • bandLowerTraceVec Vmin Vmax Nv ⟨0, hNv⟩ := by
  let u : ℕ → Fin 5 → ℝ := fun k ↦
    let vk := Vmin + (k : ℝ) * velocityStep Vmin Vmax Nv
    (E * g vk) • interfaceTraceVec vk
  rw [Finset.sum_fin_eq_sum_range]
  have hrewrite :
      (∑ k ∈ Finset.range Nv,
        if hk : k < Nv then problemARHS Vmin Vmax Nv g E ⟨k, hk⟩ else 0) =
      ∑ k ∈ Finset.range Nv, (u (k + 1) - u k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < Nv := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte, problemARHS_def,
      bandUpperTraceVec_def, bandLowerTraceVec_def, bandUpper_eq, bandLower_eq]
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_one]
  rw [hrewrite, sum_range_telescoping u Nv]
  dsimp only [u]
  have hNv_ne : (Nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNv)
  have hend : Vmin + (Nv : ℝ) * velocityStep Vmin Vmax Nv = Vmax := by
    rw [velocityStep_def, mul_div_cancel₀ _ hNv_ne]
    ring
  have huN : bandUpper Vmin Vmax Nv ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩ = Vmax :=
    bandUpper_last Vmin Vmax hNv
  have hu0 : bandLower Vmin Vmax Nv ⟨0, hNv⟩ = Vmin :=
    bandLower_zero Vmin Vmax hNv
  simp only [Nat.cast_zero, zero_mul, add_zero, hend, bandUpperTraceVec_def,
    bandLowerTraceVec_def, huN, hu0]

/-- **Vanishing of global moment source in Problem A**: if $f(V_{\min}) = 0$ and
$f(V_{\max}) = 0$, then summing Problem A over all velocity bands gives zero identically for all
five global moments $\mathbb{M}_0, \dots, \mathbb{M}_4$. -/
theorem sum_problemARHS_eq_zero_of_boundary_zero (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv)
    {g : ℝ → ℝ} (hg_min : g Vmin = 0) (hg_max : g Vmax = 0) (E : ℝ) :
    (∑ j : Fin Nv, problemARHS Vmin Vmax Nv g E j) = 0 := by
  rw [sum_problemARHS_eq_boundary Vmin Vmax hNv g E, hg_min, hg_max]
  simp

/-! ### Strang operator splitting and global moment conservation -/

/-- Global moment vector
$\sum_{j : \mathrm{Fin}\,N_v} \underline{\mathbb{M}}^{(j)} \in \mathbb{R}^5$
of a multi-band moment state `M : Fin Nv → Fin 5 → ℝ`. -/
def globalBandMoments {Nv : ℕ} (M : Fin Nv → Fin 5 → ℝ) : Fin 5 → ℝ :=
  ∑ j : Fin Nv, M j

theorem globalBandMoments_def {Nv : ℕ} (M : Fin Nv → Fin 5 → ℝ) :
    globalBandMoments M = ∑ j : Fin Nv, M j := rfl

@[simp]
theorem globalBandMoments_localMomentVec (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) :
    globalBandMoments (fun j : Fin Nv ↦ localMomentVec Vmin Vmax Nv j g) =
      globalMomentVec Vmin Vmax Nv g := rfl

/-- Coupled velocity-band moment and electric field state
$U = (\{\underline{\mathbb{M}}^{(j)}\}_{j=0}^{N_v - 1}, E)$. -/
abbrev BandAmpereState (Nv : ℕ) := (Fin Nv → Fin 5 → ℝ) × ℝ

/-- Strang operator splitting step
$\Phi_{\mathrm{Strang}}^{\Delta t} = \Phi_A^{\Delta t/2} \circ \Phi_B^{\Delta t} \circ
\Phi_A^{\Delta t/2}$ for the velocity-band Vlasov–Ampère system, built directly on
`strangSplitStep`. -/
noncomputable def novelStrangStep {Nv : ℕ}
    (φA φB : ℝ → BandAmpereState Nv → BandAmpereState Nv)
    (dt : ℝ) (u : BandAmpereState Nv) : BandAmpereState Nv :=
  strangSplitStep φA φB dt u

theorem novelStrangStep_def {Nv : ℕ}
    (φA φB : ℝ → BandAmpereState Nv → BandAmpereState Nv)
    (dt : ℝ) (u : BandAmpereState Nv) :
    novelStrangStep φA φB dt u = φA (dt / 2) (φB dt (φA (dt / 2) u)) := rfl

/-- Any conservative Problem A propagator $\Phi_A^\tau$ driven by boundary-vanishing interface
fluxes ($g(V_{\min}) = g(V_{\max}) = 0$) preserves all five global moments
$\mathbb{M}_0, \dots, \mathbb{M}_4$ identically. -/
theorem conservativeProblemAStep_preserves_globalMoments
    (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv)
    (flux : ℝ → BandAmpereState Nv → ℝ → ℝ)
    (hflux_min : ∀ τ u, flux τ u Vmin = 0)
    (hflux_max : ∀ τ u, flux τ u Vmax = 0)
    (τ : ℝ) (u : BandAmpereState Nv) :
    let u' : BandAmpereState Nv :=
      (fun j ↦ u.1 j + τ • problemARHS Vmin Vmax Nv (flux τ u) u.2 j, u.2)
    globalBandMoments u'.1 = globalBandMoments u.1 := by
  dsimp only
  rw [globalBandMoments_def, globalBandMoments_def, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_problemARHS_eq_zero_of_boundary_zero Vmin Vmax hNv (hflux_min τ u) (hflux_max τ u) u.2,
    smul_zero, add_zero]

/-- **Main Proposition (Global Moment Invariance under Novel Strang Splitting)**:
if the Problem A half-step propagator $\Phi_A^{\Delta t/2}$ preserves the global fluid moments
$\mathbb{M}_0, \dots, \mathbb{M}_4$, then a full Strang step
$\Phi_A^{\Delta t/2} \circ \Phi_B^{\Delta t} \circ \Phi_A^{\Delta t/2}$ introduces **zero**
additional splitting error in the global moments: the global moments after the Strang step equal
those produced by Problem B alone applied to $\Phi_A^{\Delta t/2}(u)$. -/
theorem novelStrangStep_globalMoments_eq {Nv : ℕ}
    {φA φB : ℝ → BandAmpereState Nv → BandAmpereState Nv} {dt : ℝ}
    (hA : ∀ v : BandAmpereState Nv,
      globalBandMoments (φA (dt / 2) v).1 = globalBandMoments v.1)
    (u : BandAmpereState Nv) :
    globalBandMoments (novelStrangStep φA φB dt u).1 =
      globalBandMoments (φB dt (φA (dt / 2) u)).1 := by
  rw [novelStrangStep_def, hA]

/-- **Multi-step global moment conservation**: when both Problem A half-steps and Problem B full
steps preserve the global moment vector (e.g., spatially periodic boundary conditions in $x$),
any $N$-step iteration of `novelStrangStep` preserves all five global moments
$\mathbb{M}_0, \dots, \mathbb{M}_4$ identically. -/
theorem novelStrangStep_iterate_preserves_globalMoments {Nv : ℕ}
    {φA φB : ℝ → BandAmpereState Nv → BandAmpereState Nv} {dt : ℝ}
    (hA : ∀ v : BandAmpereState Nv,
      globalBandMoments (φA (dt / 2) v).1 = globalBandMoments v.1)
    (hB : ∀ v : BandAmpereState Nv,
      globalBandMoments (φB dt v).1 = globalBandMoments v.1)
    (N : ℕ) (u : BandAmpereState Nv) :
    globalBandMoments ((novelStrangStep φA φB dt)^[N] u).1 = globalBandMoments u.1 := by
  induction N generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep :
        globalBandMoments (novelStrangStep φA φB dt ((novelStrangStep φA φB dt)^[n] u)).1 =
          globalBandMoments ((novelStrangStep φA φB dt)^[n] u).1 :=
      strangSplitStep_preserves_invariant (fun v : BandAmpereState Nv ↦ globalBandMoments v.1)
        φA φB dt hA hB ((novelStrangStep φA φB dt)^[n] u)
    exact hstep.trans (ih u)

/-- **Local band splitting error witness**: in a two-band model ($N_v = 2$) with conservative
inter-band coupling matrix $L_A$ and conservative intra-band matrix $L_B$ (both having zero
column sums so both preserve the global sum $m_0 + m_1$), the non-commutativity $[L_A, L_B] \ne 0$
produces a nonzero local splitting error in the individual band moments for every
$\Delta t \in (0, 1]$ while the global moment sum remains identically unchanged. -/
theorem exists_band_commutator_splitting_error {dt : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1) :
    ∃ (LA LB : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 2 → ℝ),
      (∀ w : Fin 2 → ℝ, ∑ j : Fin 2, LA.mulVec w j = 0) ∧
      (∑ j : Fin 2, (linearStrangApprox LA LB dt).mulVec m j =
        ∑ j : Fin 2, (linearSplitExactTaylor2 LA LB dt).mulVec m j) ∧
      ((linearStrangApprox LA LB dt - linearSplitExactTaylor2 LA LB dt).mulVec m 0 ≠ 0) := by
  let LA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then -1 else 1
    else if j = 0 then 1 else -1
  let LB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if j = 1 then if i = 0 then 1 else -1 else 0
  let m : Fin 2 → ℝ := ![0, 1]
  refine ⟨LA, LB, m, ?_, ?_, ?_⟩
  · intro w
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, LA, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · simp only [Fin.sum_univ_two, linearStrangApprox_def, linearSplitExactTaylor2_def,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, smul_eq_mul, LA, LB, m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · have hpoly :
        (linearStrangApprox LA LB dt - linearSplitExactTaylor2 LA LB dt).mulVec m 0 =
          (5 / 2 : ℝ) * dt ^ 3 - (5 / 4 : ℝ) * dt ^ 4 +
            (3 / 8 : ℝ) * dt ^ 5 - (1 / 16 : ℝ) * dt ^ 6 := by
      simp only [linearStrangApprox_def, linearSplitExactTaylor2_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, LA, LB, m,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      ring
    rw [hpoly]
    have hdt3 : 0 < dt ^ 3 := pow_pos hdt 3
    have hdt4 : dt ^ 4 ≤ dt ^ 3 := by
      calc dt ^ 4 = dt ^ 3 * dt := by ring
        _ ≤ dt ^ 3 * 1 := mul_le_mul_of_nonneg_left hdt1 hdt3.le
        _ = dt ^ 3 := mul_one _
    have hdt5 : 0 < dt ^ 5 := pow_pos hdt 5
    have hdt6 : dt ^ 6 ≤ dt ^ 5 := by
      calc dt ^ 6 = dt ^ 5 * dt := by ring
        _ ≤ dt ^ 5 * 1 := mul_le_mul_of_nonneg_left hdt1 hdt5.le
        _ = dt ^ 5 := mul_one _
    linarith

end Papers.arxiv_2505_16243

end
