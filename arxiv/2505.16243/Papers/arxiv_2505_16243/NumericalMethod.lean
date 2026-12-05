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

public import Papers.arxiv_2505_16243.OperatorSplitting
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Taylor and Gauss–Legendre Modal Discretizations for Problem A

Formalizes the fourth-order Taylor time discretization of **Problem A**, the Courant-type
parameter $\kappa = 5 E \Delta t / \Delta v$, the binomial-difference expansion of the
interface flux $\beta_+^{(j)}$, discrete global-moment conservation of the fourth-order Taylor
update, the Gauss–Legendre modal Lax–Wendroff discontinuous Galerkin (LxW-DG) interface flux
update, and formal verification of two index discrepancies in Section 3 of `arXiv:2505.16243v1`.

## Main declarations

- `Papers.arxiv_2505_16243.cflParam`: Courant-type dimensionless parameter
  $\kappa = 5 E \Delta t / \Delta v$.
- `Papers.arxiv_2505_16243.taylorFluxPlus`: fourth-order Taylor interface flux $\beta_+^{(j)}$
  for $E \ge 0$.
- `Papers.arxiv_2505_16243.taylorFluxPlus_eq_binomial_sum`: exact decomposition of
  $\beta_+^{(j)}$ into scaled binomial backward differences of $(\alpha_+^{(j-r)})_{r=0}^3$.
- `Papers.arxiv_2505_16243.problemATaylorStep`: fourth-order Taylor update for Problem A on
  velocity band `j : Fin Nv`.
- `Papers.arxiv_2505_16243.sum_problemATaylorStep_eq_self`: discrete global-moment
  conservation $\sum_{j} \underline{\mathbb{M}}^{(j)}(t^n + \Delta t) =
  \sum_{j} \underline{\mathbb{M}}^{(j)}(t^n)$ when boundary interface fluxes vanish.
- `Papers.arxiv_2505_16243.consistentUpwindLowerFlux`,
  `Papers.arxiv_2505_16243.consistentUpwindUpperFlux`,
  `Papers.arxiv_2505_16243.paperUpwindLowerFlux`,
  `Papers.arxiv_2505_16243.paperUpwindUpperFlux`: consistent and literal upwind interface
  fluxes at Gauss–Legendre quadrature nodes.
- `Papers.arxiv_2505_16243.modalInterfaceFlux`,
  `Papers.arxiv_2505_16243.modalProblemAStep`: Gauss–Legendre quadrature modal flux vectors
  $\underline{\gamma}_k^{(j \pm 1/2)}$ and modal Problem A update.
- `Papers.arxiv_2505_16243.sum_modalProblemAStep_eq_self`: telescoping conservation of all
  five global moments across velocity bands for every spatial DG mode $k$.
- `Papers.arxiv_2505_16243.upwindIndexShift_discrepancy`: counterexample witnessing the $+1$
  upwind index shift between `paperUpwindUpperFlux` and the $E \ge 0$ Taylor update when
  $E(\xi_m) > 0$.

## Source correspondence

- `numerical_method.tex` (`\label{sec:method}`, lines 1–54):
  fourth-order Taylor expansion of Problem A, $\beta_+^{(j)}$, Gauss–Legendre quadrature points
  $\xi_m$ and weights $\omega_m$, modal flux $\underline{\gamma}_k^{(j \pm 1/2)}$, and upwind
  interface fluxes $\beta_m^{(j \pm 1/2)}$.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

Two minor index discrepancies in `numerical_method.tex` (lines 47 and 51–52) are documented in
`README.md#formalization-notes` and formally verified here:
1. Line 47 writes $\psi_\ell(\xi_m)$ instead of $\psi_k(\xi_m)$ inside the definition of
   $\underline{\gamma}_k^{(j \pm 1/2)}$ (unbound basis index $\ell$ vs $k$).
2. Lines 51–52 write $\max(E(\xi_m), 0)\,\beta_+^{(j)}$ at $j - 1/2$ and
   $\max(E(\xi_m), 0)\,\beta_+^{(j+1)}$ at $j + 1/2$, shifted by $+1$ relative to line 14
   ($\beta_+^{(j-1)}$ at $j - 1/2$ and $\beta_+^{(j)}$ at $j + 1/2$ when $E > 0$).
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

/-! ### Fourth-order Taylor time discretization of Problem A -/

/-- Dimensionless Courant-type parameter $\kappa = \frac{5 E \Delta t}{\Delta v}$.
Requires $\Delta v \ne 0$. -/
noncomputable def cflParam (E dt dv : ℝ) : ℝ :=
  5 * E * dt / dv

theorem cflParam_def (E dt dv : ℝ) :
    cflParam E dt dv = 5 * E * dt / dv := rfl

/-- Fourth-order Taylor interface flux $\beta_+^{(j)}$ for $E \ge 0$ expressed in terms of
$\kappa = 5 E \Delta t / \Delta v$ and the four upwind interface traces
$(a_0, a_1, a_2, a_3) = (\alpha_+^{(j)}, \alpha_+^{(j-1)}, \alpha_+^{(j-2)}, \alpha_+^{(j-3)})$:
$\beta_+^{(j)} =
\left(1 - \frac{5\kappa}{2} + \frac{25\kappa^2}{6} - \frac{125\kappa^3}{24}\right) a_0 +
\left(\frac{\kappa}{2} - \frac{5\kappa^2}{3} + \frac{25\kappa^3}{8}\right) a_1 +
\left(\frac{\kappa^2}{6} - \frac{5\kappa^3}{8}\right) a_2 +
\frac{\kappa^3}{24} a_3$. -/
noncomputable def taylorFluxPlus (κ a0 a1 a2 a3 : ℝ) : ℝ :=
  (1 - 5 * κ / 2 + 25 * κ ^ 2 / 6 - 125 * κ ^ 3 / 24) * a0 +
    (κ / 2 - 5 * κ ^ 2 / 3 + 25 * κ ^ 3 / 8) * a1 +
    (κ ^ 2 / 6 - 5 * κ ^ 3 / 8) * a2 +
    (κ ^ 3 / 24) * a3

theorem taylorFluxPlus_def (κ a0 a1 a2 a3 : ℝ) :
    taylorFluxPlus κ a0 a1 a2 a3 =
      (1 - 5 * κ / 2 + 25 * κ ^ 2 / 6 - 125 * κ ^ 3 / 24) * a0 +
        (κ / 2 - 5 * κ ^ 2 / 3 + 25 * κ ^ 3 / 8) * a1 +
        (κ ^ 2 / 6 - 5 * κ ^ 3 / 8) * a2 +
        (κ ^ 3 / 24) * a3 := rfl

/-- **Binomial-difference structure of $\beta_+^{(j)}$**: grouping by powers of $\kappa$, the
four stencil weights equal scaled binomial expansions
$\sum_{m=0}^3 \frac{\kappa^m}{(m+1)!} \sum_{r=0}^m \binom{m}{r} (-5)^{m-r} a_r$. -/
theorem taylorFluxPlus_eq_binomial_sum (κ a0 a1 a2 a3 : ℝ) :
    taylorFluxPlus κ a0 a1 a2 a3 =
      a0 +
        (κ / 2) * (-5 * a0 + a1) +
        (κ ^ 2 / 6) * (25 * a0 - 10 * a1 + a2) +
        (κ ^ 3 / 24) * (-125 * a0 + 75 * a1 - 15 * a2 + a3) := by
  rw [taylorFluxPlus_def]
  ring

/-- For a spatially/velocity-uniform state $a_0 = a_1 = a_2 = a_3 = a$, $\beta_+^{(j)}$ reduces to
$\left(1 - 2\kappa + \frac{8}{3}\kappa^2 - \frac{8}{3}\kappa^3\right) a$. -/
theorem taylorFluxPlus_const (κ a : ℝ) :
    taylorFluxPlus κ a a a a = (1 - 2 * κ + (8 / 3 : ℝ) * κ ^ 2 - (8 / 3 : ℝ) * κ ^ 3) * a := by
  rw [taylorFluxPlus_def]
  ring

/-- Fourth-order Taylor update for Problem A in velocity band `j : Fin Nv` ($E \ge 0$):
$\underline{\mathbb{M}}^{(j)}(t^n + \Delta t) =
\underline{\mathbb{M}}^{(j)} - \Delta t\left(\underline{S}_+^{(j)} E \beta_+^{(j)} -
\underline{S}_-^{(j)} E \beta_+^{(j-1)}\right)$, where `betaUpper : ℤ → ℝ` maps interface
index $j \in \mathbb{Z}$ to $\beta_+^{(j)}$. -/
noncomputable def problemATaylorStep (Vmin Vmax : ℝ) (Nv : ℕ)
    (E dt : ℝ) (betaUpper : ℤ → ℝ) (M : Fin Nv → Fin 5 → ℝ) (j : Fin Nv) : Fin 5 → ℝ :=
  M j - dt • ((E * betaUpper (j.val : ℤ)) • bandUpperTraceVec Vmin Vmax Nv j -
    (E * betaUpper ((j.val : ℤ) - 1)) • bandLowerTraceVec Vmin Vmax Nv j)

theorem problemATaylorStep_def (Vmin Vmax : ℝ) (Nv : ℕ)
    (E dt : ℝ) (betaUpper : ℤ → ℝ) (M : Fin Nv → Fin 5 → ℝ) (j : Fin Nv) :
    problemATaylorStep Vmin Vmax Nv E dt betaUpper M j =
      M j - dt • ((E * betaUpper (j.val : ℤ)) • bandUpperTraceVec Vmin Vmax Nv j -
        (E * betaUpper ((j.val : ℤ) - 1)) • bandLowerTraceVec Vmin Vmax Nv j) := rfl

private theorem sum_range_telescoping_int {α : Type*} [AddCommGroup α] (u : ℤ → α) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (u (k : ℤ) - u ((k : ℤ) - 1))) = u ((n : ℤ) - 1) - u (-1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_telescoping_int u n]
    have hcast : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    have hprev : ((n : ℤ) - 1) = (((n : ℤ)) - 1) := rfl
    rw [hcast]
    abel

/-- **Discrete telescoping boundary reduction of `problemATaylorStep`**: summing the fourth-order
Taylor update across all $N_v \ge 1$ velocity bands cancels every interior interface flux and
leaves only the boundary fluxes $\beta_+^{(N_v - 1)}$ and $\beta_+^{(-1)}$. -/
theorem sum_problemATaylorStep_eq_boundary (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv)
    (E dt : ℝ) (betaUpper : ℤ → ℝ) (M : Fin Nv → Fin 5 → ℝ) :
    globalBandMoments (problemATaylorStep Vmin Vmax Nv E dt betaUpper M) =
      globalBandMoments M -
        dt • ((E * betaUpper ((Nv : ℤ) - 1)) •
          bandUpperTraceVec Vmin Vmax Nv ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩ -
          (E * betaUpper (-1)) • bandLowerTraceVec Vmin Vmax Nv ⟨0, hNv⟩) := by
  let u : ℤ → Fin 5 → ℝ := fun z ↦
    let vz := Vmin + ((z + 1 : ℤ) : ℝ) * velocityStep Vmin Vmax Nv
    (E * betaUpper z) • interfaceTraceVec vz
  rw [globalBandMoments_def, globalBandMoments_def, Finset.sum_fin_eq_sum_range,
    Finset.sum_fin_eq_sum_range]
  have hsplit :
      (∑ k ∈ Finset.range Nv,
        if hk : k < Nv then problemATaylorStep Vmin Vmax Nv E dt betaUpper M ⟨k, hk⟩ else 0) =
      (∑ k ∈ Finset.range Nv, if hk : k < Nv then M ⟨k, hk⟩ else 0) -
        dt • ∑ k ∈ Finset.range Nv, (u (k : ℤ) - u ((k : ℤ) - 1)) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < Nv := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte, problemATaylorStep_def, bandUpperTraceVec_def,
      bandLowerTraceVec_def, bandUpper_eq, bandLower_eq]
    dsimp only [u]
    have h1 : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by
      push_cast
      ring
    have h2 : ((((k : ℤ) - 1) + 1 : ℤ) : ℝ) = (k : ℝ) := by
      have hz : ((k : ℤ) - 1) + 1 = (k : ℤ) := by omega
      rw [hz, Int.cast_natCast]
    rw [h1, h2]
  rw [hsplit, sum_range_telescoping_int u Nv]
  congr 2
  dsimp only [u]
  have huN : bandUpper Vmin Vmax Nv ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩ =
      Vmin + ((((Nv : ℤ) - 1) + 1 : ℤ) : ℝ) * velocityStep Vmin Vmax Nv := by
    rw [bandUpper_eq]
    have hz : ((Nv : ℤ) - 1) + 1 = (Nv : ℤ) := by omega
    have hcast : ((Nv - 1 : ℕ) : ℝ) + 1 = (Nv : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hNv), Nat.cast_one]
      ring
    rw [hz, Int.cast_natCast, hcast]
  have hu0 : bandLower Vmin Vmax Nv ⟨0, hNv⟩ =
      Vmin + ((((-1 : ℤ) + 1 : ℤ)) : ℝ) * velocityStep Vmin Vmax Nv := by
    simp [bandLower_eq]
  rw [bandUpperTraceVec_def, bandLowerTraceVec_def, huN, hu0]

/-- **Discrete global-moment conservation of `problemATaylorStep`**: when boundary interface
fluxes vanish ($\beta_+^{(N_v - 1)} = 0$ and $\beta_+^{(-1)} = 0$), the fourth-order Taylor
update preserves all five global moments $\mathbb{M}_0, \dots, \mathbb{M}_4$ identically. -/
theorem sum_problemATaylorStep_eq_self (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv)
    (E dt : ℝ) {betaUpper : ℤ → ℝ}
    (hb_bot : betaUpper (-1) = 0) (hb_top : betaUpper ((Nv : ℤ) - 1) = 0)
    (M : Fin Nv → Fin 5 → ℝ) :
    globalBandMoments (problemATaylorStep Vmin Vmax Nv E dt betaUpper M) =
      globalBandMoments M := by
  rw [sum_problemATaylorStep_eq_boundary Vmin Vmax hNv E dt betaUpper M, hb_bot, hb_top]
  simp

/-! ### Gauss–Legendre spatial DG modal update and upwind interface fluxes -/

/-- Consistent Rusanov/upwind interface flux $\beta_m^{(j - 1/2)}$ at quadrature node $\xi_m$,
matching the $E \ge 0$ Taylor update when $E(\xi_m) > 0$:
$\min(E(\xi_m), 0)\,\beta_-^{(j)} + \max(E(\xi_m), 0)\,\beta_+^{(j-1)}$. -/
def consistentUpwindLowerFlux (Em betaMinus_j betaPlus_jm1 : ℝ) : ℝ :=
  min Em 0 * betaMinus_j + max Em 0 * betaPlus_jm1

/-- Consistent Rusanov/upwind interface flux $\beta_m^{(j + 1/2)}$ at quadrature node $\xi_m$,
matching the $E \ge 0$ Taylor update when $E(\xi_m) > 0$:
$\min(E(\xi_m), 0)\,\beta_-^{(j+1)} + \max(E(\xi_m), 0)\,\beta_+^{(j)}$. -/
def consistentUpwindUpperFlux (Em betaMinus_jp1 betaPlus_j : ℝ) : ℝ :=
  min Em 0 * betaMinus_jp1 + max Em 0 * betaPlus_j

/-- Literal interface flux formula written in lines 51–52 of `numerical_method.tex` at
$j - 1/2$: $\min(E(\xi_m), 0)\,\beta_-^{(j-1)} + \max(E(\xi_m), 0)\,\beta_+^{(j)}$. -/
def paperUpwindLowerFlux (Em betaMinus_jm1 betaPlus_j : ℝ) : ℝ :=
  min Em 0 * betaMinus_jm1 + max Em 0 * betaPlus_j

/-- Literal interface flux formula written in lines 51–52 of `numerical_method.tex` at
$j + 1/2$: $\min(E(\xi_m), 0)\,\beta_-^{(j)} + \max(E(\xi_m), 0)\,\beta_+^{(j+1)}$. -/
def paperUpwindUpperFlux (Em betaMinus_j betaPlus_jp1 : ℝ) : ℝ :=
  min Em 0 * betaMinus_j + max Em 0 * betaPlus_jp1

/-- **Upwind index-shift discrepancy witness**: when $E(\xi_m) = 1 > 0$, `paperUpwindUpperFlux`
evaluates to $\beta_+^{(j+1)}$ whereas `consistentUpwindUpperFlux` evaluates to $\beta_+^{(j)}$,
so the two formulas disagree whenever $\beta_+^{(j+1)} \ne \beta_+^{(j)}$. -/
theorem upwindIndexShift_discrepancy {betaMinus_j betaMinus_jp1 betaPlus_j betaPlus_jp1 : ℝ}
    (hne : betaPlus_jp1 ≠ betaPlus_j) :
    paperUpwindUpperFlux 1 betaMinus_j betaPlus_jp1 ≠
      consistentUpwindUpperFlux 1 betaMinus_jp1 betaPlus_j := by
  simp only [paperUpwindUpperFlux, consistentUpwindUpperFlux]
  have hmin : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
  have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  rw [hmin, hmax]
  simpa using hne

/-- Spatial DG modal interface flux vector
$\underline{\gamma}_k^{(j \pm 1/2)} =
\underline{S}_\pm^{(j)} \left[\frac{1}{2} \sum_{m=0}^{M_O - 1}
\omega_m \psi_k(\xi_m) \beta_m^{(j \pm 1/2)}\right]$ using the $M_O$-point Gauss–Legendre
quadrature rule `Quadrature.gaussLegendreUnitRule (MO - 1)` ($M_O \ge 1$). -/
noncomputable def modalInterfaceFlux (MO : ℕ) (S_pm : Fin 5 → ℝ)
    (psi_k : ℝ → ℝ) (beta_m : Fin MO → ℝ) : Fin 5 → ℝ :=
  let Q := Quadrature.gaussLegendreUnitRule (MO - 1)
  let coeff := (1 / 2 : ℝ) *
    ∑ m : Fin MO,
      let idx : Fin ((MO - 1) + 1) := ⟨m.val, by have := m.isLt; omega⟩
      Q.weights idx * psi_k (Quadrature.gaussLegendreUnitNodes (MO - 1) idx) * beta_m m
  coeff • S_pm

theorem modalInterfaceFlux_def (MO : ℕ) (S_pm : Fin 5 → ℝ)
    (psi_k : ℝ → ℝ) (beta_m : Fin MO → ℝ) :
    modalInterfaceFlux MO S_pm psi_k beta_m =
      ((1 / 2 : ℝ) *
        ∑ m : Fin MO,
          let idx : Fin ((MO - 1) + 1) := ⟨m.val, by have := m.isLt; omega⟩
          (Quadrature.gaussLegendreUnitRule (MO - 1)).weights idx *
            psi_k (Quadrature.gaussLegendreUnitNodes (MO - 1) idx) *
            beta_m m) • S_pm := rfl

/-- Modal Problem A DG update
$\underline{\mathbb{M}}_k^{(j)}(t^n + \Delta t) =
\underline{\mathbb{M}}_k^{(j)}(t^n) - \Delta t\left(\underline{\gamma}_k^{(j + 1/2)} -
\underline{\gamma}_k^{(j - 1/2)}\right)$. -/
noncomputable def modalProblemAStep (Vmin Vmax : ℝ) (Nv MO : ℕ) (dt : ℝ)
    (psi_k : ℝ → ℝ) (betaInterface : ℤ → Fin MO → ℝ)
    (Mk : Fin Nv → Fin 5 → ℝ) (j : Fin Nv) : Fin 5 → ℝ :=
  Mk j - dt •
    (modalInterfaceFlux MO (bandUpperTraceVec Vmin Vmax Nv j) psi_k (betaInterface (j.val : ℤ)) -
      modalInterfaceFlux MO (bandLowerTraceVec Vmin Vmax Nv j) psi_k
        (betaInterface ((j.val : ℤ) - 1)))

/-- **Telescoping global-moment conservation for the modal LxW-DG Problem A update**: for every
spatial DG basis mode $k$ and any interface quadrature fluxes vanishing at the velocity domain
boundaries (`betaInterface (-1) = 0` and `betaInterface (Nv - 1) = 0`), summing the modal update
across all $N_v \ge 1$ velocity bands preserves all five global modal moments identically. -/
theorem sum_modalProblemAStep_eq_self (Vmin Vmax : ℝ) (Nv MO : ℕ)
    (dt : ℝ) (psi_k : ℝ → ℝ) {betaInterface : ℤ → Fin MO → ℝ}
    (hb_bot : ∀ m : Fin MO, betaInterface (-1) m = 0)
    (hb_top : ∀ m : Fin MO, betaInterface ((Nv : ℤ) - 1) m = 0)
    (Mk : Fin Nv → Fin 5 → ℝ) :
    globalBandMoments (modalProblemAStep Vmin Vmax Nv MO dt psi_k betaInterface Mk) =
      globalBandMoments Mk := by
  let u : ℤ → Fin 5 → ℝ := fun z ↦
    let vz := Vmin + ((z + 1 : ℤ) : ℝ) * velocityStep Vmin Vmax Nv
    modalInterfaceFlux MO (interfaceTraceVec vz) psi_k (betaInterface z)
  rw [globalBandMoments_def, globalBandMoments_def, Finset.sum_fin_eq_sum_range,
    Finset.sum_fin_eq_sum_range]
  have hsplit :
      (∑ k ∈ Finset.range Nv,
        if hk : k < Nv then modalProblemAStep Vmin Vmax Nv MO dt psi_k betaInterface Mk ⟨k, hk⟩
        else 0) =
      (∑ k ∈ Finset.range Nv, if hk : k < Nv then Mk ⟨k, hk⟩ else 0) -
        dt • ∑ k ∈ Finset.range Nv, (u (k : ℤ) - u ((k : ℤ) - 1)) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < Nv := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte, modalProblemAStep, bandUpperTraceVec_def,
      bandLowerTraceVec_def, bandUpper_eq, bandLower_eq]
    dsimp only [u]
    have h1 : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by
      push_cast
      ring
    have h2 : ((((k : ℤ) - 1) + 1 : ℤ) : ℝ) = (k : ℝ) := by
      have hz : ((k : ℤ) - 1) + 1 = (k : ℤ) := by omega
      rw [hz, Int.cast_natCast]
    rw [h1, h2]
  rw [hsplit, sum_range_telescoping_int u Nv]
  have hu_top : u ((Nv : ℤ) - 1) = 0 := by
    dsimp only [u]
    simp [modalInterfaceFlux_def, hb_top]
  have hu_bot : u (-1) = 0 := by
    dsimp only [u]
    simp [modalInterfaceFlux_def, hb_bot]
  rw [hu_top, hu_bot, sub_zero, smul_zero, sub_zero]

end Papers.arxiv_2505_16243

end
