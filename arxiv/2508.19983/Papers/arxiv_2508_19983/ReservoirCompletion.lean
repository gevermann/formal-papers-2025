module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Enlarged ATP/ADP/Phosphate Reservoir Network and Non-Equilibrium Reduction

This module formalizes the enlarged detailed-balance chemical reaction network incorporating
$\mathrm{ATP}$, $\mathrm{ADP}$, and inorganic phosphate $P$, its conserved quantities, its Gibbs
equilibrium manifold, and its non-equilibrium reduction under frozen reservoir concentrations from
Section 3 of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.EnlargedState`: canonical state space
  $\mathbb{R}^{(N+1) + 4} \cong \ell^2(\mathrm{Fin}(N+1) \oplus \mathrm{Fin}\,4)$ for complexes
  $C_0, \dots, C_N$ together with $\mathrm{ATP}$, $\mathrm{ADP}$, $P$, and free ligand $S$.
- `Papers.arxiv_2508_19983.enlargedCycleRatio_eq_one`,
  `Papers.arxiv_2508_19983.stoichCycle_sum_eq_zero`: Wegscheider circuit condition and
  stoichiometric null net-effect theorem along every cycle $\overline{\omega}_k$.
- `Papers.arxiv_2508_19983.enlargedVectorField`: repaired mass-action ODE vector field for the
  enlarged reaction network.
- `Papers.arxiv_2508_19983.gibbsEnergyVector`,
  `Papers.arxiv_2508_19983.gibbsEquilibrium`,
  `Papers.arxiv_2508_19983.enlargedVectorField_gibbsEquilibrium`,
  `Papers.arxiv_2508_19983.steadyState_atp_ratio`: Gibbs equilibrium state
  $n^{\mathrm{eq}}_i = \exp(-\mathbf{E}_i)$ and characterization of the steady-state ratio
  $N_T / (N_P N_D) = e^{E_D + E_P - E_T}$.
- `Papers.arxiv_2508_19983.ligandConservation`,
  `Papers.arxiv_2508_19983.adenosineConservation`,
  `Papers.arxiv_2508_19983.m2Conservation`,
  `Papers.arxiv_2508_19983.phosphateConservation`: exact conservation laws along differentiable
  solutions on compact intervals.
- `Papers.arxiv_2508_19983.reservoirDelta`,
  `Papers.arxiv_2508_19983.reducedCycleRatio_eq_exp`,
  `Papers.arxiv_2508_19983.externalPhosphateFlux`: non-equilibrium reduction under
  frozen reservoir concentrations and exact external fluxes.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 3.1: enlarged network reactions `\eqref{completed}`, cycles $\overline{\omega}_k$,
  mass-action ODEs `\eqref{ode completed}`, Gibbs steady state $e^{-\mathbf{E}}$, conserved
  quantities $m_1^T n$ and $m_2^T n$, and steady-state ratio
  $N_T / (N_P N_D) = e^{E_D + E_P - E_T}$.
- Section 3.2: frozen-reservoir chemical potential $\Delta(\overline{n}_T, \overline{n}_D,
  \overline{n}_P)$, reduced reaction rates `\eqref{reduced chem net}`, and external fluxes
  $J_T^{\mathrm{ext}}, J_D^{\mathrm{ext}}, J_P^{\mathrm{ext}}$ in `\eqref{ode completed fluxes}`.

## Formalization Notes

1. In Section 3.1 (`\eqref{ode completed}`), the equation for $d n_k / d t$ omits the incoming
   phosphorylation flux $+\alpha e^{E_T} n_{k-1} n_T$ and outgoing dephosphorylation flux
   $-\alpha e^{E + E_D} n_k n_D$, writes $n_{k+1} n_T$ instead of $n_{k+1} n_D$, writes
   $e^{(k+1)(E_P - E)} n_P^{k+1} n_S$ instead of $e^{k(E_P - E)} n_P^k n_S$, and does not
   separate the $k = N$ boundary (where no $C_{N+1}$ complex exists).
2. In Section 3.1, the ambient dimension is written $\mathbb{R}^{N+4}$ with $E_S = 1$ in
   $\mathbf{E}$; since $C_0, \dots, C_N$ comprise $N+1$ complexes plus $\mathrm{ATP}, \mathrm{ADP},
   P, S$, the dimension is $(N+1) + 4$ and $E_S = 0$ is required for $e^{-\mathbf{E}}$ to be a
   steady state.
3. In Section 3.1, the vector $m_2 = (0, 1, \dots, N, 2, 1, 1, 0)^T$ yields the conserved quantity
   $2 n_T + n_D + n_P + \sum_{k=0}^N k n_k$, whereas the displayed formula
   $n_T + 2 n_D + n_P + \sum_{k=0}^N k n_k$ swaps the coefficients of $n_T$ and $n_D$ and is not
   conserved out of hydrolysis equilibrium (`line536_not_conserved`); physically,
   $\mathrm{ATP}, \mathrm{ADP}, P$ carry $3, 2, 1$ phosphate groups, giving the conserved total
   phosphate count $3 n_T + 2 n_D + n_P + \sum_{k=0}^N k n_k = (2 n_T + n_D + n_P +
   \sum_{k=0}^N k n_k) + (n_T + n_D)$.
4. In Section 3.2, the intermediate display for $J_T^{\mathrm{ext}}(N)$ omits the factor $e^E$ in
   front of $\sum_{k=1}^N e^{-kE}$, though the final closed form
   $(e^\Delta - 1)(1 + \alpha e^{-\sigma} \frac{1 - e^{-NE}}{1 - e^{-E}})$ is exact.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Enlarged State Space, Rates, and Cycles -/

section EnlargedNetwork

/-- Canonical state space $\mathbb{R}^{(N+1) + 4}$ for the enlarged chemical reaction network,
indexed by `Sum.inl k` ($k \in \{0, \dots, N\}$) for complexes $C_k$ and `Sum.inr 0..3` for
$\mathrm{ATP}$, $\mathrm{ADP}$, $P$, and free ligand $S$. -/
abbrev EnlargedState (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (N + 1) ⊕ Fin 4)

/-- Construct an enlarged state vector from complex concentrations $c_0, \dots, c_N$ and reservoir
concentrations $(n_T, n_D, n_P, n_S)$. -/
noncomputable def mkEnlargedState {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) :
    EnlargedState N :=
  WithLp.toLp 2 (Sum.elim c (fun r : Fin 4 ↦
    match r with
    | 0 => nT
    | 1 => nD
    | 2 => nP
    | 3 => nS))

/-- Concentration $n_{C_k}$ of the $k$-th phosphorylated complex. -/
def complexConc {N : ℕ} (x : EnlargedState N) (k : Fin (N + 1)) : ℝ :=
  x (Sum.inl k)

/-- Concentration $n_T$ of $\mathrm{ATP}$. -/
def atpConc {N : ℕ} (x : EnlargedState N) : ℝ :=
  x (Sum.inr 0)

/-- Concentration $n_D$ of $\mathrm{ADP}$. -/
def adpConc {N : ℕ} (x : EnlargedState N) : ℝ :=
  x (Sum.inr 1)

/-- Concentration $n_P$ of inorganic phosphate $P$. -/
def phosphateConc {N : ℕ} (x : EnlargedState N) : ℝ :=
  x (Sum.inr 2)

/-- Concentration $n_S$ of free ligand $S$. -/
def freeLigandConc {N : ℕ} (x : EnlargedState N) : ℝ :=
  x (Sum.inr 3)

@[simp, grind =]
theorem complexConc_mk {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) (k : Fin (N + 1)) :
    complexConc (mkEnlargedState c nT nD nP nS) k = c k := rfl

@[simp, grind =]
theorem atpConc_mk {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) :
    atpConc (mkEnlargedState c nT nD nP nS) = nT := rfl

@[simp, grind =]
theorem adpConc_mk {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) :
    adpConc (mkEnlargedState c nT nD nP nS) = nD := rfl

@[simp, grind =]
theorem phosphateConc_mk {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) :
    phosphateConc (mkEnlargedState c nT nD nP nS) = nP := rfl

@[simp, grind =]
theorem freeLigandConc_mk {N : ℕ} (c : Fin (N + 1) → ℝ) (nT nD nP nS : ℝ) :
    freeLigandConc (mkEnlargedState c nT nD nP nS) = nS := rfl

/-- Bimolecular phosphorylation rate $K_1 = \alpha e^{E_T}$ for $C_k + \mathrm{ATP} \to C_{k+1} +
\mathrm{ADP}$. -/
noncomputable def completedPhosRate (α E_T : ℝ) : ℝ :=
  α * Real.exp E_T

theorem completedPhosRate_def (α E_T : ℝ) :
    completedPhosRate α E_T = α * Real.exp E_T := rfl

/-- Bimolecular dephosphorylation rate $K_{-1} = \alpha e^{E + E_D}$ for $C_{k+1} + \mathrm{ADP}
\to C_k + \mathrm{ATP}$. -/
noncomputable def completedDephosRate (α E E_D : ℝ) : ℝ :=
  α * Real.exp (E + E_D)

theorem completedDephosRate_def (α E E_D : ℝ) :
    completedDephosRate α E E_D = α * Real.exp (E + E_D) := rfl

/-- Hydrolysis rate $K_2 = e^{E_T}$ for $\mathrm{ATP} \to \mathrm{ADP} + P$. -/
noncomputable def hydrolysisRate (E_T : ℝ) : ℝ :=
  Real.exp E_T

theorem hydrolysisRate_def (E_T : ℝ) : hydrolysisRate E_T = Real.exp E_T := rfl

/-- Synthesis rate $K_{-2} = e^{E_D + E_P}$ for $\mathrm{ADP} + P \to \mathrm{ATP}$. -/
noncomputable def synthesisRate (E_D E_P : ℝ) : ℝ :=
  Real.exp (E_D + E_P)

theorem synthesisRate_def (E_D E_P : ℝ) : synthesisRate E_D E_P = Real.exp (E_D + E_P) := rfl

/-- Detachment rate $K_3 = e^\sigma$ for $C_k \to S + k P$. -/
noncomputable def completedDetachRate (σ : ℝ) : ℝ :=
  Real.exp σ

theorem completedDetachRate_def (σ : ℝ) : completedDetachRate σ = Real.exp σ := rfl

/-- Reverse attachment rate $K_{-3}^{(k)} = e^{k(E_P - E)}$ for $S + k P \to C_k$. -/
noncomputable def completedAttachRate (E E_P : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) * (E_P - E))

theorem completedAttachRate_def (E E_P : ℝ) (k : ℕ) :
    completedAttachRate E E_P k = Real.exp ((k : ℝ) * (E_P - E)) := rfl

/-- Wegscheider product ratio around the enlarged cycle $\overline{\omega}_k = \{R_1^{(k)},
-R_2, -R_3^{(k)}, R_3^{(k+1)}\}$. -/
noncomputable def enlargedCycleRatio (α E E_T E_D E_P σ : ℝ) (k : ℕ) : ℝ :=
  (completedPhosRate α E_T * synthesisRate E_D E_P * completedAttachRate E E_P k *
      completedDetachRate σ) /
    (completedDephosRate α E E_D * hydrolysisRate E_T * completedDetachRate σ *
      completedAttachRate E E_P (k + 1))

theorem enlargedCycleRatio_def (α E E_T E_D E_P σ : ℝ) (k : ℕ) :
    enlargedCycleRatio α E E_T E_D E_P σ k =
      (completedPhosRate α E_T * synthesisRate E_D E_P * completedAttachRate E E_P k *
          completedDetachRate σ) /
        (completedDephosRate α E E_D * hydrolysisRate E_T * completedDetachRate σ *
          completedAttachRate E E_P (k + 1)) := rfl

/-- Forward-reverse rate product identity $K_1 K_{-2} K_{-3}^{(k)} K_3 =
K_{-1} K_2 K_3 K_{-3}^{(k+1)}$ along every cycle $\overline{\omega}_k$. -/
theorem enlargedCycle_product_eq (α E E_T E_D E_P σ : ℝ) (k : ℕ) :
    completedPhosRate α E_T * synthesisRate E_D E_P * completedAttachRate E E_P k *
        completedDetachRate σ =
      completedDephosRate α E E_D * hydrolysisRate E_T * completedDetachRate σ *
        completedAttachRate E E_P (k + 1) := by
  rw [completedPhosRate_def, completedDephosRate_def, hydrolysisRate_def, synthesisRate_def,
    completedDetachRate_def, completedAttachRate_def, completedAttachRate_def]
  have h1 : Real.exp E_T * Real.exp (E_D + E_P) * Real.exp ((k : ℝ) * (E_P - E)) * Real.exp σ =
      Real.exp (E_T + (E_D + E_P) + (k : ℝ) * (E_P - E) + σ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have h2 : Real.exp (E + E_D) * Real.exp E_T * Real.exp σ *
        Real.exp (((k + 1 : ℕ) : ℝ) * (E_P - E)) =
      Real.exp (E + E_D + E_T + σ + ((k + 1 : ℕ) : ℝ) * (E_P - E)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hexp : Real.exp (E_T + (E_D + E_P) + (k : ℝ) * (E_P - E) + σ) =
      Real.exp (E + E_D + E_T + σ + ((k + 1 : ℕ) : ℝ) * (E_P - E)) := by
    congr 1
    push_cast
    ring
  calc
    α * Real.exp E_T * Real.exp (E_D + E_P) * Real.exp ((k : ℝ) * (E_P - E)) * Real.exp σ
      = α * (Real.exp E_T * Real.exp (E_D + E_P) * Real.exp ((k : ℝ) * (E_P - E)) *
          Real.exp σ) := by ring
    _ = α * (Real.exp (E + E_D) * Real.exp E_T * Real.exp σ *
          Real.exp (((k + 1 : ℕ) : ℝ) * (E_P - E))) := by rw [h1, h2, hexp]
    _ = α * Real.exp (E + E_D) * Real.exp E_T * Real.exp σ *
          Real.exp (((k + 1 : ℕ) : ℝ) * (E_P - E)) := by ring

/-- Wegscheider circuit condition: the product ratio around every enlarged cycle
$\overline{\omega}_k$ equals $1$ whenever $\alpha \neq 0$. -/
@[simp]
theorem enlargedCycleRatio_eq_one {α : ℝ} (hα : α ≠ 0) (E E_T E_D E_P σ : ℝ) (k : ℕ) :
    enlargedCycleRatio α E E_T E_D E_P σ k = 1 := by
  rw [enlargedCycleRatio_def, enlargedCycle_product_eq]
  refine div_self ?_
  rw [completedDephosRate_def, hydrolysisRate_def, completedDetachRate_def, completedAttachRate_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα (Real.exp_ne_zero _))
    (Real.exp_ne_zero _)) (Real.exp_ne_zero _)) (Real.exp_ne_zero _)

/-- Stoichiometric change vector of reaction $R_1^{(k)} : C_k + \mathrm{ATP} \to C_{k+1} +
\mathrm{ADP}$. -/
noncomputable def stoichPhos (N k : ℕ) : EnlargedState N :=
  mkEnlargedState (fun j ↦ if (j : ℕ) = k + 1 then 1 else if (j : ℕ) = k then -1 else 0)
    (-1) 1 0 0

/-- Stoichiometric change vector of reverse hydrolysis $-R_2 : \mathrm{ADP} + P \to
\mathrm{ATP}$. -/
noncomputable def stoichSynthesis (N : ℕ) : EnlargedState N :=
  mkEnlargedState (fun _ ↦ 0) 1 (-1) (-1) 0

/-- Stoichiometric change vector of reverse attachment $-R_3^{(k)} : S + k P \to C_k$. -/
noncomputable def stoichAttach {N : ℕ} (k : Fin (N + 1)) : EnlargedState N :=
  mkEnlargedState (fun j ↦ if j = k then 1 else 0) 0 0 (-(k : ℝ)) (-1)

/-- Stoichiometric change vector of detachment $R_3^{(k)} : C_k \to S + k P$. -/
noncomputable def stoichDetach {N : ℕ} (k : Fin (N + 1)) : EnlargedState N :=
  mkEnlargedState (fun j ↦ if j = k then -1 else 0) 0 0 (k : ℝ) 1

/-- Stoichiometric null net-effect theorem: applying $R_1^{(k)}, -R_2, -R_3^{(k)}, R_3^{(k+1)}$ in
sequence produces zero net stoichiometric change on every species. -/
theorem stoichCycle_sum_eq_zero {N : ℕ} (k : ℕ) (hk : k + 1 ≤ N) :
    stoichPhos N k + stoichSynthesis N +
        stoichAttach ⟨k, by omega⟩ + stoichDetach ⟨k + 1, by omega⟩ = 0 := by
  ext i
  rcases i with j | r
  · change (stoichPhos N k) (Sum.inl j) + (stoichSynthesis N) (Sum.inl j) +
        (stoichAttach ⟨k, by omega⟩) (Sum.inl j) +
        (stoichDetach ⟨k + 1, by omega⟩) (Sum.inl j) = 0
    simp only [stoichPhos, stoichSynthesis, stoichAttach, stoichDetach, mkEnlargedState,
      Sum.elim_inl]
    by_cases hj1 : (j : ℕ) = k + 1
    · have heq1 : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
      simp [heq1]
    · by_cases hj0 : (j : ℕ) = k
      · have heq0 : j = ⟨k, by omega⟩ := Fin.ext hj0
        simp [heq0]
      · have hne0 : j ≠ ⟨k, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨k + 1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
        simp [hj1, hj0, hne0, hne1]
  · change (stoichPhos N k) (Sum.inr r) + (stoichSynthesis N) (Sum.inr r) +
        (stoichAttach ⟨k, by omega⟩) (Sum.inr r) +
        (stoichDetach ⟨k + 1, by omega⟩) (Sum.inr r) = 0
    fin_cases r <;>
      simp [stoichPhos, stoichSynthesis, stoichAttach, stoichDetach, mkEnlargedState]

end EnlargedNetwork

/-! ### Mass-Action ODE Vector Field and Gibbs Equilibrium -/

section MassActionAndGibbs

/-- Net forward reaction flux of $C_k + \mathrm{ATP} \rightleftarrows C_{k+1} + \mathrm{ADP}$ for
$k : \mathrm{Fin}\, N$. -/
noncomputable def phosFlux (α E E_T E_D : ℝ) {N : ℕ} (n : EnlargedState N) (k : Fin N) : ℝ :=
  completedPhosRate α E_T * complexConc n k.castSucc * atpConc n -
    completedDephosRate α E E_D * complexConc n k.succ * adpConc n

/-- Net forward reaction flux of $\mathrm{ATP} \rightleftarrows \mathrm{ADP} + P$. -/
noncomputable def hydrolysisFlux (E_T E_D E_P : ℝ) {N : ℕ} (n : EnlargedState N) : ℝ :=
  hydrolysisRate E_T * atpConc n - synthesisRate E_D E_P * phosphateConc n * adpConc n

/-- Net forward reaction flux of $C_k \rightleftarrows S + k P$. -/
noncomputable def detachFlux (E E_P σ : ℝ) {N : ℕ} (n : EnlargedState N)
    (k : Fin (N + 1)) : ℝ :=
  completedDetachRate σ * complexConc n k -
    completedAttachRate E E_P k * phosphateConc n ^ (k : ℕ) * freeLigandConc n

/-- Repaired mass-action ODE vector field for the enlarged network on `EnlargedState N`. -/
noncomputable def enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) : EnlargedState N :=
  mkEnlargedState
    (fun k : Fin (N + 1) ↦
      (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
      (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
      detachFlux E E_P σ n k)
    (- hydrolysisFlux E_T E_D E_P n - ∑ k : Fin N, phosFlux α E E_T E_D n k)
    (hydrolysisFlux E_T E_D E_P n + ∑ k : Fin N, phosFlux α E E_T E_D n k)
    (hydrolysisFlux E_T E_D E_P n + ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ n k)
    (∑ k : Fin (N + 1), detachFlux E E_P σ n k)

/-- Explicit $k = 0$ component of `enlargedVectorField` when $1 \le N$. -/
theorem complexConc_zero_enlargedVectorField (α E E_T E_D E_P σ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (n : EnlargedState N) :
    complexConc (enlargedVectorField α E E_T E_D E_P σ N n) ⟨0, by omega⟩ =
      - complexConc n ⟨0, by omega⟩ * (α * Real.exp E_T * atpConc n + Real.exp σ) +
        α * Real.exp (E + E_D) * complexConc n ⟨1, by omega⟩ * adpConc n + freeLigandConc n := by
  have hkN : (⟨0, by omega⟩ : Fin (N + 1)).val < N := by simp; omega
  simp only [enlargedVectorField, complexConc_mk, lt_self_iff_false, ↓reduceDIte,
    hkN, phosFlux, detachFlux, completedPhosRate_def, completedDephosRate_def,
    completedDetachRate_def, completedAttachRate_def, pow_zero]
  have hcs : (⟨0, hkN⟩ : Fin N).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
  have hsc : (⟨0, hkN⟩ : Fin N).succ = ⟨1, by omega⟩ := Fin.ext rfl
  have hexp0 : Real.exp (((⟨0, by omega⟩ : Fin (N + 1)) : ℝ) * (E_P - E)) = 1 := by
    simp
  rw [hcs, hsc, hexp0]
  ring

/-- Explicit interior component ($0 < k < N$) of `enlargedVectorField`. -/
theorem complexConc_interior_enlargedVectorField (α E E_T E_D E_P σ : ℝ) {N : ℕ}
    (k : Fin (N + 1)) (hk0 : 0 < (k : ℕ)) (hkN : (k : ℕ) < N) (n : EnlargedState N) :
    complexConc (enlargedVectorField α E E_T E_D E_P σ N n) k =
      - complexConc n k * (α * Real.exp E_T * atpConc n + Real.exp σ +
          α * Real.exp (E + E_D) * adpConc n) +
        α * Real.exp (E + E_D) * complexConc n ⟨(k : ℕ) + 1, by omega⟩ * adpConc n +
        α * Real.exp E_T * complexConc n ⟨(k : ℕ) - 1, by omega⟩ * atpConc n +
        Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) * freeLigandConc n := by
  simp only [enlargedVectorField, complexConc_mk, hk0, ↓reduceDIte, hkN, phosFlux, detachFlux,
    completedPhosRate_def, completedDephosRate_def, completedDetachRate_def,
    completedAttachRate_def]
  have h1 : (⟨(k : ℕ) - 1, by omega⟩ : Fin N).castSucc = ⟨(k : ℕ) - 1, by omega⟩ :=
    Fin.ext rfl
  have h2 : (⟨(k : ℕ) - 1, by omega⟩ : Fin N).succ = k := Fin.ext (Nat.sub_add_cancel hk0)
  have h3 : (⟨(k : ℕ), hkN⟩ : Fin N).castSucc = k := Fin.ext rfl
  have h4 : (⟨(k : ℕ), hkN⟩ : Fin N).succ = ⟨(k : ℕ) + 1, by omega⟩ := Fin.ext rfl
  rw [h1, h2, h3, h4]
  ring

/-- Explicit boundary component $k = N$ of `enlargedVectorField` when $1 \le N$. -/
theorem complexConc_last_enlargedVectorField (α E E_T E_D E_P σ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (n : EnlargedState N) :
    complexConc (enlargedVectorField α E E_T E_D E_P σ N n) ⟨N, Nat.lt_succ_self N⟩ =
      - complexConc n ⟨N, Nat.lt_succ_self N⟩ *
          (Real.exp σ + α * Real.exp (E + E_D) * adpConc n) +
        α * Real.exp E_T * complexConc n ⟨N - 1, by omega⟩ * atpConc n +
        Real.exp ((N : ℝ) * (E_P - E)) * phosphateConc n ^ N * freeLigandConc n := by
  have hk0 : 0 < (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).val := by simp; omega
  have hkN : ¬ ((⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).val < N) := by simp
  simp only [enlargedVectorField, complexConc_mk, hk0, ↓reduceDIte, hkN, phosFlux, detachFlux,
    completedPhosRate_def, completedDephosRate_def, completedDetachRate_def,
    completedAttachRate_def]
  have h1 : (⟨N - 1, by omega⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ := Fin.ext rfl
  have h2 : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ :=
    Fin.ext (Nat.sub_add_cancel hN)
  rw [h1, h2]
  ring

/-- Explicit $\mathrm{ATP}$ component of `enlargedVectorField`. -/
theorem atpConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ) (n : EnlargedState N) :
    atpConc (enlargedVectorField α E E_T E_D E_P σ N n) =
      - atpConc n * (Real.exp E_T + α * Real.exp E_T *
          ∑ k : Fin N, complexConc n k.castSucc) +
        α * Real.exp (E + E_D) * adpConc n * ∑ k : Fin N, complexConc n k.succ +
        Real.exp (E_D + E_P) * phosphateConc n * adpConc n := by
  simp only [enlargedVectorField, atpConc_mk, hydrolysisFlux, hydrolysisRate_def,
    synthesisRate_def, phosFlux, completedPhosRate_def, completedDephosRate_def,
    Finset.sum_sub_distrib]
  have hs1 : (∑ k : Fin N, α * Real.exp E_T * complexConc n k.castSucc * atpConc n) =
      (α * Real.exp E_T * atpConc n) * ∑ k : Fin N, complexConc n k.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hs2 : (∑ k : Fin N, α * Real.exp (E + E_D) * complexConc n k.succ * adpConc n) =
      (α * Real.exp (E + E_D) * adpConc n) * ∑ k : Fin N, complexConc n k.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs1, hs2]
  ring

/-- Explicit $\mathrm{ADP}$ component of `enlargedVectorField`. -/
theorem adpConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ) (n : EnlargedState N) :
    adpConc (enlargedVectorField α E E_T E_D E_P σ N n) =
      - adpConc n * (Real.exp (E_D + E_P) * phosphateConc n +
          α * Real.exp (E + E_D) * ∑ k : Fin N, complexConc n k.succ) +
        α * Real.exp E_T * atpConc n * ∑ k : Fin N, complexConc n k.castSucc +
        Real.exp E_T * atpConc n := by
  simp only [enlargedVectorField, adpConc_mk, hydrolysisFlux, hydrolysisRate_def,
    synthesisRate_def, phosFlux, completedPhosRate_def, completedDephosRate_def,
    Finset.sum_sub_distrib]
  have hs1 : (∑ k : Fin N, α * Real.exp E_T * complexConc n k.castSucc * atpConc n) =
      (α * Real.exp E_T * atpConc n) * ∑ k : Fin N, complexConc n k.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hs2 : (∑ k : Fin N, α * Real.exp (E + E_D) * complexConc n k.succ * adpConc n) =
      (α * Real.exp (E + E_D) * adpConc n) * ∑ k : Fin N, complexConc n k.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs1, hs2]
  ring

/-- Explicit inorganic phosphate $P$ component of `enlargedVectorField`. -/
theorem phosphateConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) :
    phosphateConc (enlargedVectorField α E E_T E_D E_P σ N n) =
      - Real.exp (E_D + E_P) * phosphateConc n * adpConc n -
        freeLigandConc n * ∑ k : Fin (N + 1),
          (k : ℝ) * Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) +
        Real.exp E_T * atpConc n +
        Real.exp σ * ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k := by
  simp only [enlargedVectorField, phosphateConc_mk, hydrolysisFlux, hydrolysisRate_def,
    synthesisRate_def, detachFlux, completedDetachRate_def, completedAttachRate_def]
  have hcongr : (∑ k : Fin (N + 1), (k : ℝ) * (Real.exp σ * complexConc n k -
      Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) * freeLigandConc n)) =
      (Real.exp σ * ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k) -
      (freeLigandConc n * ∑ k : Fin (N + 1),
        (k : ℝ) * Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ)) := by
    have hsplit : (∑ k : Fin (N + 1), (k : ℝ) * (Real.exp σ * complexConc n k -
        Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) * freeLigandConc n)) =
        (∑ k : Fin (N + 1), Real.exp σ * ((k : ℝ) * complexConc n k)) -
        (∑ k : Fin (N + 1), freeLigandConc n *
          ((k : ℝ) * Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcongr]
  ring

/-- Explicit free-ligand $S$ component of `enlargedVectorField`. -/
theorem freeLigandConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) :
    freeLigandConc (enlargedVectorField α E E_T E_D E_P σ N n) =
      Real.exp σ * ∑ k : Fin (N + 1), complexConc n k -
        freeLigandConc n * ∑ k : Fin (N + 1),
          Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) := by
  simp only [enlargedVectorField, freeLigandConc_mk, detachFlux, completedDetachRate_def,
    completedAttachRate_def, Finset.sum_sub_distrib]
  have hs1 : (∑ k : Fin (N + 1), Real.exp σ * complexConc n k) =
      Real.exp σ * ∑ k : Fin (N + 1), complexConc n k :=
    (Finset.mul_sum Finset.univ (fun k : Fin (N + 1) ↦ complexConc n k) (Real.exp σ)).symm
  have hs2 : (∑ k : Fin (N + 1),
        Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) * freeLigandConc n) =
      freeLigandConc n * ∑ k : Fin (N + 1),
        Real.exp ((k : ℝ) * (E_P - E)) * phosphateConc n ^ (k : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs1, hs2]

/-- Energy vector $\mathbf{E} \in \mathbb{R}^{(N+1) + 4}$ with $E_{C_k} = \sigma + k E$ and
$E_S = 0$. -/
noncomputable def gibbsEnergyVector (σ E E_T E_D E_P : ℝ) (N : ℕ) : EnlargedState N :=
  mkEnlargedState (fun k ↦ σ + (k : ℝ) * E) E_T E_D E_P 0

/-- Gibbs equilibrium concentration vector $n^{\mathrm{eq}}_i = \exp(-\mathbf{E}_i)$. -/
noncomputable def gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) : EnlargedState N :=
  WithLp.toLp 2 (fun i ↦ Real.exp (- gibbsEnergyVector σ E E_T E_D E_P N i))

@[simp, grind =]
theorem complexConc_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    complexConc (gibbsEquilibrium σ E E_T E_D E_P N) k =
      Real.exp (- (σ + (k : ℝ) * E)) := rfl

@[simp, grind =]
theorem atpConc_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) :
    atpConc (gibbsEquilibrium σ E E_T E_D E_P N) = Real.exp (- E_T) := rfl

@[simp, grind =]
theorem adpConc_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) :
    adpConc (gibbsEquilibrium σ E E_T E_D E_P N) = Real.exp (- E_D) := rfl

@[simp, grind =]
theorem phosphateConc_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) :
    phosphateConc (gibbsEquilibrium σ E E_T E_D E_P N) = Real.exp (- E_P) := rfl

@[simp, grind =]
theorem freeLigandConc_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) :
    freeLigandConc (gibbsEquilibrium σ E E_T E_D E_P N) = 1 := by
  simp [freeLigandConc, gibbsEquilibrium, gibbsEnergyVector, mkEnlargedState]

/-- Detailed balance of $R_1^{(k)}$ at the Gibbs equilibrium $n^{\mathrm{eq}}$. -/
theorem phosFlux_gibbsEquilibrium (α E E_T E_D E_P σ : ℝ) (N : ℕ) (k : Fin N) :
    phosFlux α E E_T E_D (gibbsEquilibrium σ E E_T E_D E_P N) k = 0 := by
  rw [phosFlux, completedPhosRate_def, completedDephosRate_def, complexConc_gibbsEquilibrium,
    complexConc_gibbsEquilibrium, atpConc_gibbsEquilibrium, adpConc_gibbsEquilibrium]
  have h1 : Real.exp E_T * Real.exp (-(σ + (k.castSucc : ℝ) * E)) * Real.exp (-E_T) =
      Real.exp (-(σ + (k : ℝ) * E)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp [Fin.val_castSucc]
  have h2 : Real.exp (E + E_D) * Real.exp (-(σ + (k.succ : ℝ) * E)) * Real.exp (-E_D) =
      Real.exp (-(σ + (k : ℝ) * E)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp [Fin.val_succ]
    ring
  calc
    α * Real.exp E_T * Real.exp (-(σ + (k.castSucc : ℝ) * E)) * Real.exp (-E_T) -
        α * Real.exp (E + E_D) * Real.exp (-(σ + (k.succ : ℝ) * E)) * Real.exp (-E_D)
      = α * (Real.exp E_T * Real.exp (-(σ + (k.castSucc : ℝ) * E)) * Real.exp (-E_T)) -
          α * (Real.exp (E + E_D) * Real.exp (-(σ + (k.succ : ℝ) * E)) *
            Real.exp (-E_D)) := by ring
    _ = 0 := by rw [h1, h2, sub_self]

/-- Detailed balance of $R_2$ at the Gibbs equilibrium $n^{\mathrm{eq}}$. -/
theorem hydrolysisFlux_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) :
    hydrolysisFlux E_T E_D E_P (gibbsEquilibrium σ E E_T E_D E_P N) = 0 := by
  rw [hydrolysisFlux, hydrolysisRate_def, synthesisRate_def, atpConc_gibbsEquilibrium,
    phosphateConc_gibbsEquilibrium, adpConc_gibbsEquilibrium, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  have h1 : E_T + -E_T = 0 := by ring
  have h2 : E_D + E_P + -E_P + -E_D = 0 := by ring
  rw [h1, h2]
  ring

/-- Detailed balance of $R_3^{(k)}$ at the Gibbs equilibrium $n^{\mathrm{eq}}$. -/
theorem detachFlux_gibbsEquilibrium (σ E E_T E_D E_P : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    detachFlux E E_P σ (gibbsEquilibrium σ E E_T E_D E_P N) k = 0 := by
  rw [detachFlux, completedDetachRate_def, completedAttachRate_def, complexConc_gibbsEquilibrium,
    phosphateConc_gibbsEquilibrium, freeLigandConc_gibbsEquilibrium, mul_one,
    ← Real.exp_nat_mul (-E_P) (k : ℕ), ← Real.exp_add, ← Real.exp_add]
  have hexp : σ + -(σ + (k : ℝ) * E) = (k : ℝ) * (E_P - E) + (k : ℝ) * -E_P := by ring
  rw [hexp, sub_self]

/-- The Gibbs equilibrium vector $n^{\mathrm{eq}} = e^{-\mathbf{E}}$ is a steady state of the
repaired enlarged mass-action ODE system. -/
theorem enlargedVectorField_gibbsEquilibrium (α E E_T E_D E_P σ : ℝ) (N : ℕ) :
    enlargedVectorField α E E_T E_D E_P σ N (gibbsEquilibrium σ E E_T E_D E_P N) = 0 := by
  ext i
  rcases i with k | r
  · change complexConc (enlargedVectorField α E E_T E_D E_P σ N
      (gibbsEquilibrium σ E E_T E_D E_P N)) k = 0
    simp [enlargedVectorField, phosFlux_gibbsEquilibrium, detachFlux_gibbsEquilibrium]
  · change (enlargedVectorField α E E_T E_D E_P σ N
      (gibbsEquilibrium σ E E_T E_D E_P N)) (Sum.inr r) = 0
    fin_cases r <;>
      simp [enlargedVectorField, mkEnlargedState, phosFlux_gibbsEquilibrium,
        hydrolysisFlux_gibbsEquilibrium, detachFlux_gibbsEquilibrium]

private lemma mul_log_sub_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * (Real.log x - Real.log y) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (sub_nonpos.mpr (Real.log_le_log hx hxy))
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (Real.log_le_log hy hyx))

private lemma eq_of_mul_log_sub_eq_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (x - y) * (Real.log x - Real.log y) = 0) : x = y := by
  rcases mul_eq_zero.mp h with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact Real.log_injOn_pos hx hy (sub_eq_zero.mp h2)

/-- Entropy-dissipation identity on positive states: pairing the chemical potential vector
$\mu_i = \log n_i + \mathbf{E}_i$ with `enlargedVectorField` yields minus the sum of
nonnegative reaction-affinity dissipation terms. -/
theorem chemicalPotential_pairing_eq (α E E_T E_D E_P σ : ℝ) (N : ℕ) (n : EnlargedState N)
    (hn : ∀ i, 0 < n i) :
    (∑ i : Fin (N + 1) ⊕ Fin 4,
        (Real.log (n i) + gibbsEnergyVector σ E E_T E_D E_P N i) *
          (enlargedVectorField α E E_T E_D E_P σ N n i)) =
      - (∑ k : Fin N, phosFlux α E E_T E_D n k *
          (Real.log (complexConc n k.castSucc * atpConc n * Real.exp E_T) -
            Real.log (complexConc n k.succ * adpConc n * Real.exp (E + E_D)))) -
        hydrolysisFlux E_T E_D E_P n *
          (Real.log (atpConc n * Real.exp E_T) -
            Real.log (phosphateConc n * adpConc n * Real.exp (E_D + E_P))) -
        (∑ k : Fin (N + 1), detachFlux E E_P σ n k *
          (Real.log (complexConc n k * Real.exp σ) -
            Real.log (phosphateConc n ^ (k : ℕ) * freeLigandConc n *
              Real.exp ((k : ℝ) * (E_P - E))))) := by
  let μC : Fin (N + 1) → ℝ := fun k ↦ Real.log (complexConc n k) + (σ + (k : ℝ) * E)
  let μT : ℝ := Real.log (atpConc n) + E_T
  let μD : ℝ := Real.log (adpConc n) + E_D
  let μP : ℝ := Real.log (phosphateConc n) + E_P
  let μS : ℝ := Real.log (freeLigandConc n)
  let J1 : Fin N → ℝ := fun k ↦ phosFlux α E E_T E_D n k
  let J2 : ℝ := hydrolysisFlux E_T E_D E_P n
  let J3 : Fin (N + 1) → ℝ := fun k ↦ detachFlux E E_P σ n k
  have hCpos : ∀ k, 0 < complexConc n k := fun k ↦ hn (Sum.inl k)
  have hTpos : 0 < atpConc n := hn (Sum.inr 0)
  have hDpos : 0 < adpConc n := hn (Sum.inr 1)
  have hPpos : 0 < phosphateConc n := hn (Sum.inr 2)
  have hSpos : 0 < freeLigandConc n := hn (Sum.inr 3)
  have hlog1 : ∀ k : Fin N,
      Real.log (complexConc n k.castSucc * atpConc n * Real.exp E_T) -
          Real.log (complexConc n k.succ * adpConc n * Real.exp (E + E_D)) =
        μC k.castSucc + μT - μC k.succ - μD := by
    intro k
    rw [Real.log_mul (mul_pos (hCpos _) hTpos).ne' (Real.exp_ne_zero _),
      Real.log_mul (hCpos _).ne' hTpos.ne', Real.log_exp,
      Real.log_mul (mul_pos (hCpos _) hDpos).ne' (Real.exp_ne_zero _),
      Real.log_mul (hCpos _).ne' hDpos.ne', Real.log_exp]
    simp only [μC, μT, μD, Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring
  have hlog2 :
      Real.log (atpConc n * Real.exp E_T) -
          Real.log (phosphateConc n * adpConc n * Real.exp (E_D + E_P)) =
        μT - μP - μD := by
    rw [Real.log_mul hTpos.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (mul_pos hPpos hDpos).ne' (Real.exp_ne_zero _),
      Real.log_mul hPpos.ne' hDpos.ne', Real.log_exp]
    simp only [μT, μP, μD]
    ring
  have hlog3 : ∀ k : Fin (N + 1),
      Real.log (complexConc n k * Real.exp σ) -
          Real.log (phosphateConc n ^ (k : ℕ) * freeLigandConc n *
            Real.exp ((k : ℝ) * (E_P - E))) =
        μC k - (k : ℝ) * μP - μS := by
    intro k
    rw [Real.log_mul (hCpos k).ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (mul_pos (pow_pos hPpos _) hSpos).ne' (Real.exp_ne_zero _),
      Real.log_mul (pow_pos hPpos _).ne' hSpos.ne', Real.log_pow, Real.log_exp]
    simp only [μC, μP, μS]
    ring
  have hsum_in : (∑ k : Fin (N + 1), μC k *
      (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0)) =
      ∑ k : Fin N, μC k.succ * J1 k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add, Fin.val_succ,
      Nat.succ_pos', Nat.add_sub_cancel, Fin.eta]
    rfl
  have hsum_out : (∑ k : Fin (N + 1), μC k *
      (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0)) =
      ∑ k : Fin N, μC k.castSucc * J1 k := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero, Fin.val_castSucc,
      Fin.is_lt, Fin.eta]
    rfl
  have hinl : (∑ k : Fin (N + 1),
      (Real.log (n (Sum.inl k)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inl k)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inl k))) =
      (∑ k : Fin N, (μC k.succ - μC k.castSucc) * J1 k) -
        ∑ k : Fin (N + 1), μC k * J3 k := by
    have hcongr : (∑ k : Fin (N + 1),
        (Real.log (n (Sum.inl k)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inl k)) *
          (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inl k))) =
        ∑ k : Fin (N + 1),
          (μC k * (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
           μC k * (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
           μC k * J3 k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (Real.log (complexConc n k) + (σ + (k : ℝ) * E)) *
          ((if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
           (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
           detachFlux E E_P σ n k) = _
      simp only [μC, J3]
      ring
    have h12 : (∑ k : Fin N, μC k.succ * J1 k) - (∑ k : Fin N, μC k.castSucc * J1 k) =
        ∑ k : Fin N, (μC k.succ - μC k.castSucc) * J1 k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_in, hsum_out, h12]
  have hinr : (∑ r : Fin 4,
      (Real.log (n (Sum.inr r)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inr r)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inr r))) =
      (∑ k : Fin N, (μD - μT) * J1 k) + (μD + μP - μT) * J2 +
        ∑ k : Fin (N + 1), ((k : ℝ) * μP + μS) * J3 k := by
    rw [Fin.sum_univ_four]
    have h0 : (Real.log (n (Sum.inr 0)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inr 0)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inr 0)) =
        μT * (- J2 - ∑ k : Fin N, J1 k) := rfl
    have h1' : (Real.log (n (Sum.inr 1)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inr 1)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inr 1)) =
        μD * (J2 + ∑ k : Fin N, J1 k) := rfl
    have h2' : (Real.log (n (Sum.inr 2)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inr 2)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inr 2)) =
        μP * (J2 + ∑ k : Fin (N + 1), (k : ℝ) * J3 k) := rfl
    have h3' : (Real.log (n (Sum.inr 3)) + gibbsEnergyVector σ E E_T E_D E_P N (Sum.inr 3)) *
        (enlargedVectorField α E E_T E_D E_P σ N n (Sum.inr 3)) =
        (μS + 0) * (∑ k : Fin (N + 1), J3 k) := rfl
    have hs1 : (∑ k : Fin N, (μD - μT) * J1 k) =
        μD * (∑ k : Fin N, J1 k) - μT * (∑ k : Fin N, J1 k) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
    have hs3 : (∑ k : Fin (N + 1), ((k : ℝ) * μP + μS) * J3 k) =
        μP * (∑ k : Fin (N + 1), (k : ℝ) * J3 k) + μS * (∑ k : Fin (N + 1), J3 k) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h0, h1', h2', h3', hs1, hs3]
    ring
  rw [Fintype.sum_sum_type, hinl, hinr]
  simp_rw [hlog1, hlog2, hlog3]
  have h1 : (∑ k : Fin N, (μC k.succ - μC k.castSucc) * J1 k) +
      (∑ k : Fin N, (μD - μT) * J1 k) =
      - ∑ k : Fin N, J1 k * (μC k.castSucc + μT - μC k.succ - μD) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h3 : (∑ k : Fin (N + 1), ((k : ℝ) * μP + μS) * J3 k) -
      (∑ k : Fin (N + 1), μC k * J3 k) =
      - ∑ k : Fin (N + 1), J3 k * (μC k - (k : ℝ) * μP - μS) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- At any strictly positive steady state of the enlarged mass-action ODE system, the
$\mathrm{ATP}/(\mathrm{ADP}\cdot P)$ ratio equals $e^{E_D + E_P - E_T}$. -/
theorem steadyState_atp_ratio {α : ℝ} (hα : 0 < α) (E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) (hn : ∀ i, 0 < n i)
    (hss : enlargedVectorField α E E_T E_D E_P σ N n = 0) :
    atpConc n / (phosphateConc n * adpConc n) = Real.exp (E_D + E_P - E_T) := by
  have hpair := chemicalPotential_pairing_eq α E E_T E_D E_P σ N n hn
  have hzero : (∑ i : Fin (N + 1) ⊕ Fin 4,
      (Real.log (n i) + gibbsEnergyVector σ E E_T E_D E_P N i) *
        (enlargedVectorField α E E_T E_D E_P σ N n i)) = 0 := by
    simp [hss]
  have hCpos : ∀ k, 0 < complexConc n k := fun k ↦ hn (Sum.inl k)
  have hTpos : 0 < atpConc n := hn (Sum.inr 0)
  have hDpos : 0 < adpConc n := hn (Sum.inr 1)
  have hPpos : 0 < phosphateConc n := hn (Sum.inr 2)
  have hSpos : 0 < freeLigandConc n := hn (Sum.inr 3)
  have ht1 : 0 ≤ ∑ k : Fin N, phosFlux α E E_T E_D n k *
      (Real.log (complexConc n k.castSucc * atpConc n * Real.exp E_T) -
        Real.log (complexConc n k.succ * adpConc n * Real.exp (E + E_D))) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hmul : phosFlux α E E_T E_D n k =
        α * (complexConc n k.castSucc * atpConc n * Real.exp E_T -
          complexConc n k.succ * adpConc n * Real.exp (E + E_D)) := by
      rw [phosFlux, completedPhosRate_def, completedDephosRate_def]
      ring
    rw [hmul, mul_assoc]
    exact mul_nonneg hα.le (mul_log_sub_nonneg (mul_pos (mul_pos (hCpos _) hTpos) (Real.exp_pos _))
      (mul_pos (mul_pos (hCpos _) hDpos) (Real.exp_pos _)))
  have ht2 : 0 ≤ hydrolysisFlux E_T E_D E_P n *
      (Real.log (atpConc n * Real.exp E_T) -
        Real.log (phosphateConc n * adpConc n * Real.exp (E_D + E_P))) := by
    have hsub : hydrolysisFlux E_T E_D E_P n =
        atpConc n * Real.exp E_T - phosphateConc n * adpConc n * Real.exp (E_D + E_P) := by
      rw [hydrolysisFlux, hydrolysisRate_def, synthesisRate_def]
      ring
    rw [hsub]
    exact mul_log_sub_nonneg (mul_pos hTpos (Real.exp_pos _))
      (mul_pos (mul_pos hPpos hDpos) (Real.exp_pos _))
  have ht3 : 0 ≤ ∑ k : Fin (N + 1), detachFlux E E_P σ n k *
      (Real.log (complexConc n k * Real.exp σ) -
        Real.log (phosphateConc n ^ (k : ℕ) * freeLigandConc n *
          Real.exp ((k : ℝ) * (E_P - E)))) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hsub : detachFlux E E_P σ n k =
        complexConc n k * Real.exp σ -
          phosphateConc n ^ (k : ℕ) * freeLigandConc n * Real.exp ((k : ℝ) * (E_P - E)) := by
      rw [detachFlux, completedDetachRate_def, completedAttachRate_def]
      ring
    rw [hsub]
    exact mul_log_sub_nonneg (mul_pos (hCpos k) (Real.exp_pos _))
      (mul_pos (mul_pos (pow_pos hPpos _) hSpos) (Real.exp_pos _))
  have ht2_zero : hydrolysisFlux E_T E_D E_P n *
      (Real.log (atpConc n * Real.exp E_T) -
        Real.log (phosphateConc n * adpConc n * Real.exp (E_D + E_P))) = 0 := by
    linarith
  have hsub2 : (atpConc n * Real.exp E_T - phosphateConc n * adpConc n * Real.exp (E_D + E_P)) *
      (Real.log (atpConc n * Real.exp E_T) -
        Real.log (phosphateConc n * adpConc n * Real.exp (E_D + E_P))) = 0 := by
    have hsub : hydrolysisFlux E_T E_D E_P n =
        atpConc n * Real.exp E_T - phosphateConc n * adpConc n * Real.exp (E_D + E_P) := by
      rw [hydrolysisFlux, hydrolysisRate_def, synthesisRate_def]
      ring
    rwa [← hsub]
  have heq := eq_of_mul_log_sub_eq_zero (mul_pos hTpos (Real.exp_pos _))
    (mul_pos (mul_pos hPpos hDpos) (Real.exp_pos _)) hsub2
  have hexp : Real.exp (E_D + E_P - E_T) = Real.exp (E_D + E_P) / Real.exp E_T := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  rw [hexp, div_eq_div_iff (mul_pos hPpos hDpos).ne' (Real.exp_ne_zero E_T)]
  linarith

end MassActionAndGibbs

/-! ### Conservation Laws along ODE Solutions -/

section ConservationLaws

/-- Total ligand concentration $\sum_{k=0}^N n_{C_k} + n_S$. -/
def totalLigands {N : ℕ} (n : EnlargedState N) : ℝ :=
  (∑ k : Fin (N + 1), complexConc n k) + freeLigandConc n

theorem totalLigands_def {N : ℕ} (n : EnlargedState N) :
    totalLigands n = (∑ k : Fin (N + 1), complexConc n k) + freeLigandConc n := rfl

/-- Total adenosine concentration $n_T + n_D$. -/
def totalAdenosine {N : ℕ} (n : EnlargedState N) : ℝ :=
  atpConc n + adpConc n

theorem totalAdenosine_def {N : ℕ} (n : EnlargedState N) :
    totalAdenosine n = atpConc n + adpConc n := rfl

/-- Conserved quantity $m_2^T n = 2 n_T + n_D + n_P + \sum_{k=0}^N k n_{C_k}$. -/
def m2Invariant {N : ℕ} (n : EnlargedState N) : ℝ :=
  2 * atpConc n + adpConc n + phosphateConc n + ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k

theorem m2Invariant_def {N : ℕ} (n : EnlargedState N) :
    m2Invariant n =
      2 * atpConc n + adpConc n + phosphateConc n + ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k :=
  rfl

/-- Total phosphate concentration $3 n_T + 2 n_D + n_P + \sum_{k=0}^N k n_{C_k}$. -/
def totalPhosphates {N : ℕ} (n : EnlargedState N) : ℝ :=
  3 * atpConc n + 2 * adpConc n + phosphateConc n + ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k

theorem totalPhosphates_def {N : ℕ} (n : EnlargedState N) :
    totalPhosphates n =
      3 * atpConc n + 2 * adpConc n + phosphateConc n +
        ∑ k : Fin (N + 1), (k : ℝ) * complexConc n k :=
  rfl

private lemma sum_complexConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) :
    (∑ k : Fin (N + 1), complexConc (enlargedVectorField α E E_T E_D E_P σ N n) k) =
      - ∑ k : Fin (N + 1), detachFlux E E_P σ n k := by
  have hsum_in : (∑ k : Fin (N + 1),
      (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0)) =
      ∑ k : Fin N, phosFlux α E E_T E_D n k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos', Nat.add_sub_cancel, Fin.eta]
  have hsum_out : (∑ k : Fin (N + 1),
      (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0)) =
      ∑ k : Fin N, phosFlux α E E_T E_D n k := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc,
      Fin.is_lt, Fin.eta]
  change (∑ k : Fin (N + 1),
      ((if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
       (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
       detachFlux E E_P σ n k)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_in, hsum_out, sub_self, zero_sub]

private lemma sum_weighted_complexConc_enlargedVectorField (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) :
    (∑ k : Fin (N + 1), (k : ℝ) * complexConc (enlargedVectorField α E E_T E_D E_P σ N n) k) =
      (∑ k : Fin N, phosFlux α E E_T E_D n k) -
        ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ n k := by
  have hsum_in : (∑ k : Fin (N + 1), (k : ℝ) *
      (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0)) =
      ∑ k : Fin N, ((k : ℝ) + 1) * phosFlux α E E_T E_D n k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, CharP.cast_eq_zero, lt_self_iff_false, ↓reduceDIte, mul_zero,
      zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.succ_pos', Nat.add_sub_cancel,
      Fin.eta]
  have hsum_out : (∑ k : Fin (N + 1), (k : ℝ) *
      (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0)) =
      ∑ k : Fin N, (k : ℝ) * phosFlux α E E_T E_D n k := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero, Fin.val_castSucc,
      Fin.is_lt, Fin.eta]
  have hcongr : (∑ k : Fin (N + 1),
      (k : ℝ) * complexConc (enlargedVectorField α E E_T E_D E_P σ N n) k) =
      ∑ k : Fin (N + 1),
        ((k : ℝ) * (if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
         (k : ℝ) * (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
         (k : ℝ) * detachFlux E E_P σ n k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (k : ℝ) *
        ((if hk0 : 0 < (k : ℕ) then phosFlux α E E_T E_D n ⟨k - 1, by omega⟩ else 0) -
         (if hkN : (k : ℕ) < N then phosFlux α E E_T E_D n ⟨k, hkN⟩ else 0) -
         detachFlux E E_P σ n k) = _
    ring
  have h12 : (∑ k : Fin N, ((k : ℝ) + 1) * phosFlux α E E_T E_D n k) -
      (∑ k : Fin N, (k : ℝ) * phosFlux α E E_T E_D n k) =
      ∑ k : Fin N, phosFlux α E E_T E_D n k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_in, hsum_out, h12]

private lemma hasDerivAt_coord {N : ℕ} {n : ℝ → EnlargedState N} {v : EnlargedState N} {t : ℝ}
    (h : HasDerivAt n v t) (i : Fin (N + 1) ⊕ Fin 4) :
    HasDerivAt (fun s ↦ n s i) (v i) t :=
  (PiLp.proj 2 (fun _ : Fin (N + 1) ⊕ Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h

private lemma is_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  intro t ht
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hab
  · have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
  · have hdiff : DifferentiableOn ℝ f (Set.Icc a b) :=
      fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
    have hf0 : ∀ x ∈ Set.Icc a b, fderivWithin ℝ f (Set.Icc a b) x = 0 := by
      intro x hx
      rw [(hderiv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab x hx)]
      simp
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hf0 ht
      (Set.left_mem_Icc.mpr hab.le)

/-- Ligand conservation: along any differentiable solution on `[a, b]`, total ligands
$\sum_{k=0}^N n_{C_k}(t) + n_S(t)$ remain constant. -/
theorem ligandConservation {α E E_T E_D E_P σ : ℝ} {N : ℕ} {a b : ℝ}
    {n : ℝ → EnlargedState N}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivAt n (enlargedVectorField α E E_T E_D E_P σ N (n t)) t) :
    ∀ t ∈ Set.Icc a b, totalLigands (n t) = totalLigands (n a) := by
  refine is_const_of_hasDerivAt_zero fun t ht ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin (N + 1), complexConc (n s) k)
      (∑ k : Fin (N + 1), complexConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) k) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_coord (hsol t ht) (Sum.inl k)
  have hS : HasDerivAt (fun s ↦ freeLigandConc (n s))
      (freeLigandConc (enlargedVectorField α E E_T E_D E_P σ N (n t))) t :=
    hasDerivAt_coord (hsol t ht) (Sum.inr 3)
  have hzero : (∑ k : Fin (N + 1), complexConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) k) +
      freeLigandConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) = 0 := by
    rw [sum_complexConc_enlargedVectorField]
    change - (∑ k : Fin (N + 1), detachFlux E E_P σ (n t) k) +
        (∑ k : Fin (N + 1), detachFlux E E_P σ (n t) k) = 0
    ring
  convert hsum.fun_add hS using 1
  · rfl
  · exact hzero.symm

/-- Adenosine conservation: along any differentiable solution on `[a, b]`, $n_T(t) + n_D(t)$
remains constant. -/
theorem adenosineConservation {α E E_T E_D E_P σ : ℝ} {N : ℕ} {a b : ℝ}
    {n : ℝ → EnlargedState N}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivAt n (enlargedVectorField α E E_T E_D E_P σ N (n t)) t) :
    ∀ t ∈ Set.Icc a b, totalAdenosine (n t) = totalAdenosine (n a) := by
  refine is_const_of_hasDerivAt_zero fun t ht ↦ ?_
  have hT := hasDerivAt_coord (hsol t ht) (Sum.inr 0)
  have hD := hasDerivAt_coord (hsol t ht) (Sum.inr 1)
  have hzero : atpConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) +
      adpConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) = 0 := by
    change (- hydrolysisFlux E_T E_D E_P (n t) - ∑ k : Fin N, phosFlux α E E_T E_D (n t) k) +
        (hydrolysisFlux E_T E_D E_P (n t) + ∑ k : Fin N, phosFlux α E E_T E_D (n t) k) = 0
    ring
  convert hT.fun_add hD using 1
  · rfl
  · exact hzero.symm

/-- Conservation of $m_2^T n(t) = 2 n_T(t) + n_D(t) + n_P(t) + \sum_{k=0}^N k n_{C_k}(t)$ along
any differentiable solution on `[a, b]`. -/
theorem m2Conservation {α E E_T E_D E_P σ : ℝ} {N : ℕ} {a b : ℝ}
    {n : ℝ → EnlargedState N}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivAt n (enlargedVectorField α E E_T E_D E_P σ N (n t)) t) :
    ∀ t ∈ Set.Icc a b, m2Invariant (n t) = m2Invariant (n a) := by
  refine is_const_of_hasDerivAt_zero fun t ht ↦ ?_
  have hT := (hasDerivAt_coord (hsol t ht) (Sum.inr 0)).const_mul 2
  have hD := hasDerivAt_coord (hsol t ht) (Sum.inr 1)
  have hP := hasDerivAt_coord (hsol t ht) (Sum.inr 2)
  have hC : HasDerivAt (fun s ↦ ∑ k : Fin (N + 1), (k : ℝ) * complexConc (n s) k)
      (∑ k : Fin (N + 1),
        (k : ℝ) * complexConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_coord (hsol t ht) (Sum.inl k)).const_mul (k : ℝ)
  have hzero : 2 * atpConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) +
      adpConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) +
      phosphateConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) +
      ∑ k : Fin (N + 1),
        (k : ℝ) * complexConc (enlargedVectorField α E E_T E_D E_P σ N (n t)) k = 0 := by
    rw [sum_weighted_complexConc_enlargedVectorField]
    change 2 * (- hydrolysisFlux E_T E_D E_P (n t) - ∑ k : Fin N, phosFlux α E E_T E_D (n t) k) +
        (hydrolysisFlux E_T E_D E_P (n t) + ∑ k : Fin N, phosFlux α E E_T E_D (n t) k) +
        (hydrolysisFlux E_T E_D E_P (n t) +
          ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ (n t) k) +
        ((∑ k : Fin N, phosFlux α E E_T E_D (n t) k) -
          ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ (n t) k) = 0
    ring
  convert ((hT.fun_add hD).fun_add hP).fun_add hC using 1
  · rfl
  · exact hzero.symm

/-- Total phosphate conservation: along any differentiable solution on `[a, b]`, the total
phosphate group concentration $3 n_T(t) + 2 n_D(t) + n_P(t) + \sum_{k=0}^N k n_{C_k}(t)$ remains
constant. -/
theorem phosphateConservation {α E E_T E_D E_P σ : ℝ} {N : ℕ} {a b : ℝ}
    {n : ℝ → EnlargedState N}
    (hsol : ∀ t ∈ Set.Icc a b, HasDerivAt n (enlargedVectorField α E E_T E_D E_P σ N (n t)) t) :
    ∀ t ∈ Set.Icc a b, totalPhosphates (n t) = totalPhosphates (n a) := by
  intro t ht
  have hm2 := m2Conservation hsol t ht
  have had := adenosineConservation hsol t ht
  rw [totalPhosphates_def, totalPhosphates_def]
  rw [m2Invariant_def, m2Invariant_def] at hm2
  rw [totalAdenosine_def, totalAdenosine_def] at had
  linarith

/-- Non-conservation counterexample for the swapped-coefficient phosphate expression
$n_T + 2 n_D + n_P + \sum_{k=0}^N k n_{C_k}$: its instantaneous time derivative equals
$2(e^{E_T} n_T - e^{E_D + E_P} n_P n_D)$, which is strictly positive at the unit state when
$E_T = 1, E_D = 0, E_P = 0$. -/
theorem line536_not_conserved :
    let n0 : EnlargedState 1 := mkEnlargedState (fun _ ↦ 1) 1 1 1 1
    let v0 := enlargedVectorField 1 1 1 0 0 0 1 n0
    atpConc v0 + 2 * adpConc v0 + phosphateConc v0 +
        ∑ k : Fin 2, (k : ℝ) * complexConc v0 k =
      2 * (Real.exp 1 - 1) ∧
    atpConc v0 + 2 * adpConc v0 + phosphateConc v0 +
        ∑ k : Fin 2, (k : ℝ) * complexConc v0 k ≠ 0 := by
  intro n0 v0
  have hval : atpConc v0 + 2 * adpConc v0 + phosphateConc v0 +
      ∑ k : Fin 2, (k : ℝ) * complexConc v0 k = 2 * (Real.exp 1 - 1) := by
    have hw := sum_weighted_complexConc_enlargedVectorField 1 1 1 0 0 0 1 n0
    change atpConc v0 + 2 * adpConc v0 + phosphateConc v0 +
        ∑ k : Fin 2, (k : ℝ) * complexConc v0 k = _
    rw [hw]
    simp only [v0, enlargedVectorField, atpConc_mk, adpConc_mk, phosphateConc_mk, hydrolysisFlux,
      hydrolysisRate_def, synthesisRate_def, phosFlux, completedPhosRate_def,
      completedDephosRate_def, complexConc_mk, n0]
    norm_num
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  linarith

end ConservationLaws

/-! ### Frozen-Reservoir Reduction and External Fluxes -/

section FrozenReservoir

/-- Effective lack-of-detailed-balance parameter
$\Delta(\overline{n}_T, \overline{n}_D, \overline{n}_P) = E_T - E_D - E_P +
\log\left(\frac{\overline{n}_T}{\overline{n}_P \overline{n}_D}\right)$ induced by frozen
reservoir concentrations. -/
noncomputable def reservoirDelta (E_T E_D E_P nT nD nP : ℝ) : ℝ :=
  E_T - E_D - E_P + Real.log (nT / (nP * nD))

theorem reservoirDelta_def (E_T E_D E_P nT nD nP : ℝ) :
    reservoirDelta E_T E_D E_P nT nD nP = E_T - E_D - E_P + Real.log (nT / (nP * nD)) := rfl

/-- Reduced phosphorylation rate $\overline{K}_1 = \alpha e^{E_T} \overline{n}_T$. -/
noncomputable def reducedPhosRate (α E_T nT : ℝ) : ℝ :=
  α * Real.exp E_T * nT

theorem reducedPhosRate_def (α E_T nT : ℝ) :
    reducedPhosRate α E_T nT = α * Real.exp E_T * nT := rfl

/-- Reduced dephosphorylation rate $\overline{K}_{-1} = \alpha e^{E + E_D} \overline{n}_D$. -/
noncomputable def reducedDephosRate (α E E_D nD : ℝ) : ℝ :=
  α * Real.exp (E + E_D) * nD

theorem reducedDephosRate_def (α E E_D nD : ℝ) :
    reducedDephosRate α E E_D nD = α * Real.exp (E + E_D) * nD := rfl

/-- Reduced detachment rate $\overline{K}_3 = e^\sigma$. -/
noncomputable def reducedDetachRate (σ : ℝ) : ℝ :=
  Real.exp σ

theorem reducedDetachRate_def (σ : ℝ) : reducedDetachRate σ = Real.exp σ := rfl

/-- Reduced attachment rate $\overline{K}_{-3}^{(k)} = e^{k(E_P - E)} \overline{n}_P^k$. -/
noncomputable def reducedAttachRate (E E_P nP : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) * (E_P - E)) * nP ^ k

theorem reducedAttachRate_def (E E_P nP : ℝ) (k : ℕ) :
    reducedAttachRate E E_P nP k = Real.exp ((k : ℝ) * (E_P - E)) * nP ^ k := rfl

/-- Wegscheider cycle product ratio of the reduced network around
$S \to C_k \to C_{k+1} \to S$. -/
noncomputable def reducedCycleRatio (α E E_T E_D E_P σ nT nD nP : ℝ) (k : ℕ) : ℝ :=
  (reducedAttachRate E E_P nP k * reducedPhosRate α E_T nT * reducedDetachRate σ) /
    (reducedDetachRate σ * reducedDephosRate α E E_D nD * reducedAttachRate E E_P nP (k + 1))

theorem reducedCycleRatio_def (α E E_T E_D E_P σ nT nD nP : ℝ) (k : ℕ) :
    reducedCycleRatio α E E_T E_D E_P σ nT nD nP k =
      (reducedAttachRate E E_P nP k * reducedPhosRate α E_T nT * reducedDetachRate σ) /
        (reducedDetachRate σ * reducedDephosRate α E E_D nD * reducedAttachRate E E_P nP (k + 1)) :=
  rfl

/-- For any positive frozen concentrations $(\overline{n}_T, \overline{n}_D, \overline{n}_P)$, the
reduced cycle ratio equals $e^{\Delta(\overline{n}_T, \overline{n}_D, \overline{n}_P)}$. -/
theorem reducedCycleRatio_eq_exp {α : ℝ} (hα : α ≠ 0) (E E_T E_D E_P σ : ℝ)
    {nT nD nP : ℝ} (hnT : 0 < nT) (hnD : 0 < nD) (hnP : 0 < nP) (k : ℕ) :
    reducedCycleRatio α E E_T E_D E_P σ nT nD nP k =
      Real.exp (reservoirDelta E_T E_D E_P nT nD nP) := by
  have hexp_delta : Real.exp (reservoirDelta E_T E_D E_P nT nD nP) =
      Real.exp (E_T - E_D - E_P) * (nT / (nP * nD)) := by
    rw [reservoirDelta_def, Real.exp_add, Real.exp_log (div_pos hnT (mul_pos hnP hnD))]
  rw [reducedCycleRatio_def, reducedAttachRate_def, reducedAttachRate_def, reducedPhosRate_def,
    reducedDephosRate_def, reducedDetachRate_def, hexp_delta]
  have hk1 : Real.exp (((k + 1 : ℕ) : ℝ) * (E_P - E)) =
      Real.exp ((k : ℝ) * (E_P - E)) * Real.exp (E_P - E) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hE1 : Real.exp (E_T - E_D - E_P) = Real.exp E_T / (Real.exp E_D * Real.exp E_P) := by
    rw [sub_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_add, div_eq_mul_inv]
  have hE2 : Real.exp (E + E_D) = Real.exp E * Real.exp E_D := Real.exp_add E E_D
  have hE3 : Real.exp (E_P - E) = Real.exp E_P / Real.exp E := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  rw [hk1, pow_succ, hE1, hE2, hE3]
  have hne1 : Real.exp σ ≠ 0 := Real.exp_ne_zero σ
  have hne2 : Real.exp ((k : ℝ) * (E_P - E)) ≠ 0 := Real.exp_ne_zero _
  have hne3 : Real.exp E ≠ 0 := Real.exp_ne_zero E
  have hne4 : Real.exp E_D ≠ 0 := Real.exp_ne_zero E_D
  have hne5 : Real.exp E_P ≠ 0 := Real.exp_ne_zero E_P
  have hne6 : nP ^ k ≠ 0 := pow_ne_zero k hnP.ne'
  field_simp [hα, hnT.ne', hnD.ne', hnP.ne', hne1, hne2, hne3, hne4, hne5, hne6]

/-- The reduced chemical reaction network satisfies detailed balance if and only if
$\Delta(\overline{n}_T, \overline{n}_D, \overline{n}_P) = 0$. -/
theorem reducedCycleRatio_eq_one_iff {α : ℝ} (hα : α ≠ 0) (E E_T E_D E_P σ : ℝ)
    {nT nD nP : ℝ} (hnT : 0 < nT) (hnD : 0 < nD) (hnP : 0 < nP) (k : ℕ) :
    reducedCycleRatio α E E_T E_D E_P σ nT nD nP k = 1 ↔
      reservoirDelta E_T E_D E_P nT nD nP = 0 := by
  rw [reducedCycleRatio_eq_exp hα E E_T E_D E_P σ hnT hnD hnP k, Real.exp_eq_one_iff]

/-- Under $\overline{n}_P = e^{-E_P}$, $\overline{n}_D = e^{-E_D}$, $\overline{n}_T =
e^{\Delta - E_T}$, the reservoir parameter equals $\Delta$. -/
@[simp]
theorem reservoirDelta_eq_of_exp (E_T E_D E_P Δ : ℝ) :
    reservoirDelta E_T E_D E_P (Real.exp (Δ - E_T)) (Real.exp (-E_D)) (Real.exp (-E_P)) = Δ := by
  rw [reservoirDelta_def]
  have hdiv : Real.exp (Δ - E_T) / (Real.exp (-E_P) * Real.exp (-E_D)) =
      Real.exp (Δ - E_T + E_P + E_D) := by
    rw [← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hdiv, Real.log_exp]
  ring

/-- Under $\overline{n}_T = e^{\Delta - E_T}$, $\overline{K}_1$ coincides with
`phosphorylationRate α Δ`. -/
@[simp]
theorem reducedPhosRate_eq_phosphorylationRate (α E_T Δ : ℝ) :
    reducedPhosRate α E_T (Real.exp (Δ - E_T)) = phosphorylationRate α Δ := by
  rw [reducedPhosRate_def, phosphorylationRate_def, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Under $\overline{n}_D = e^{-E_D}$, $\overline{K}_{-1}$ coincides with
`dephosphorylationRate α E`. -/
@[simp]
theorem reducedDephosRate_eq_dephosphorylationRate (α E E_D : ℝ) :
    reducedDephosRate α E E_D (Real.exp (-E_D)) = dephosphorylationRate α E := by
  rw [reducedDephosRate_def, dephosphorylationRate_def, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- $\overline{K}_3$ coincides with `detachmentRate σ`. -/
@[simp]
theorem reducedDetachRate_eq_detachmentRate (σ : ℝ) :
    reducedDetachRate σ = detachmentRate σ := rfl

/-- Under $\overline{n}_P = e^{-E_P}$, $\overline{K}_{-3}^{(k)}$ coincides with
`attachmentRate E k`. -/
@[simp]
theorem reducedAttachRate_eq_attachmentRate (E E_P : ℝ) (k : ℕ) :
    reducedAttachRate E E_P (Real.exp (-E_P)) k = attachmentRate E k := by
  rw [reducedAttachRate_def, attachmentRate_def, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- External $\mathrm{ATP}$ reservoir flux $J_T^{\mathrm{ext}}(n)$ balancing $\mathrm{ATP}$
consumption in `\eqref{ode completed fluxes}`. -/
noncomputable def externalATPFlux (α E E_T E_D E_P : ℝ) {N : ℕ} (n : EnlargedState N) : ℝ :=
  hydrolysisFlux E_T E_D E_P n + ∑ k : Fin N, phosFlux α E E_T E_D n k

/-- External $\mathrm{ADP}$ reservoir flux $J_D^{\mathrm{ext}}(n)$ balancing $\mathrm{ADP}$
production in `\eqref{ode completed fluxes}`. -/
noncomputable def externalADPFlux (α E E_T E_D E_P : ℝ) {N : ℕ} (n : EnlargedState N) : ℝ :=
  - hydrolysisFlux E_T E_D E_P n - ∑ k : Fin N, phosFlux α E E_T E_D n k

/-- External phosphate reservoir flux $J_P^{\mathrm{ext}}(n)$ balancing $P$ production in
`\eqref{ode completed fluxes}`. -/
noncomputable def externalPhosphateFlux (E E_T E_D E_P σ : ℝ) {N : ℕ}
    (n : EnlargedState N) : ℝ :=
  - hydrolysisFlux E_T E_D E_P n - ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ n k

/-- Adding $J_T^{\mathrm{ext}}(n)$ keeps $\mathrm{ATP}$ concentration constant in time. -/
theorem atp_balance_with_externalFlux (α E E_T E_D E_P σ : ℝ) (N : ℕ) (n : EnlargedState N) :
    atpConc (enlargedVectorField α E E_T E_D E_P σ N n) +
      externalATPFlux α E E_T E_D E_P n = 0 := by
  change (- hydrolysisFlux E_T E_D E_P n - ∑ k : Fin N, phosFlux α E E_T E_D n k) +
      (hydrolysisFlux E_T E_D E_P n + ∑ k : Fin N, phosFlux α E E_T E_D n k) = 0
  ring

/-- Adding $J_D^{\mathrm{ext}}(n)$ keeps $\mathrm{ADP}$ concentration constant in time. -/
theorem adp_balance_with_externalFlux (α E E_T E_D E_P σ : ℝ) (N : ℕ) (n : EnlargedState N) :
    adpConc (enlargedVectorField α E E_T E_D E_P σ N n) +
      externalADPFlux α E E_T E_D E_P n = 0 := by
  change (hydrolysisFlux E_T E_D E_P n + ∑ k : Fin N, phosFlux α E E_T E_D n k) +
      (- hydrolysisFlux E_T E_D E_P n - ∑ k : Fin N, phosFlux α E E_T E_D n k) = 0
  ring

/-- Adding $J_P^{\mathrm{ext}}(n)$ keeps inorganic phosphate concentration constant in time. -/
theorem phosphate_balance_with_externalFlux (α E E_T E_D E_P σ : ℝ) (N : ℕ)
    (n : EnlargedState N) :
    phosphateConc (enlargedVectorField α E E_T E_D E_P σ N n) +
      externalPhosphateFlux E E_T E_D E_P σ n = 0 := by
  change (hydrolysisFlux E_T E_D E_P n + ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ n k) +
      (- hydrolysisFlux E_T E_D E_P n - ∑ k : Fin (N + 1), (k : ℝ) * detachFlux E E_P σ n k) = 0
  ring

/-- Reservoir-coupled state with complex concentrations $e^{-(\sigma + k E)}$, $n_T =
e^{\Delta - E_T}$, $n_D = e^{-E_D}$, $n_P = e^{-E_P}$, and $n_S = 1$. -/
noncomputable def reservoirState (σ E E_T E_D E_P Δ : ℝ) (N : ℕ) : EnlargedState N :=
  mkEnlargedState (fun k ↦ Real.exp (- (σ + (k : ℝ) * E)))
    (Real.exp (Δ - E_T)) (Real.exp (- E_D)) (Real.exp (- E_P)) 1

/-- Finite-sum formula for $J_T^{\mathrm{ext}}$ evaluated at `reservoirState`. -/
theorem externalATPFlux_reservoirState_eq_sum (α E E_T E_D E_P σ Δ : ℝ) (N : ℕ) :
    externalATPFlux α E E_T E_D E_P (reservoirState σ E E_T E_D E_P Δ N) =
      (Real.exp Δ - 1) *
        (1 + α * Real.exp (-σ) * ∑ k : Fin N, Real.exp (-(k : ℝ) * E)) := by
  rw [externalATPFlux, hydrolysisFlux, hydrolysisRate_def, synthesisRate_def]
  simp only [reservoirState, atpConc_mk, phosphateConc_mk, adpConc_mk, phosFlux,
    completedPhosRate_def, completedDephosRate_def, complexConc_mk, Fin.val_castSucc, Fin.val_succ]
  have hh1 : Real.exp E_T * Real.exp (Δ - E_T) = Real.exp Δ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh2 : Real.exp (E_D + E_P) * Real.exp (-E_P) * Real.exp (-E_D) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : E_D + E_P + -E_P + -E_D = 0 := by ring
    rw [h0, Real.exp_zero]
  have hp : ∀ k : Fin N,
      α * Real.exp E_T * Real.exp (-(σ + (k : ℝ) * E)) * Real.exp (Δ - E_T) -
          α * Real.exp (E + E_D) * Real.exp (-(σ + ((k : ℕ) + 1 : ℕ) * E)) * Real.exp (-E_D) =
        (Real.exp Δ - 1) * (α * Real.exp (-σ) * Real.exp (-(k : ℝ) * E)) := by
    intro k
    have ht1 : Real.exp E_T * Real.exp (-(σ + (k : ℝ) * E)) * Real.exp (Δ - E_T) =
        Real.exp Δ * (Real.exp (-σ) * Real.exp (-(k : ℝ) * E)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have ht2 : Real.exp (E + E_D) * Real.exp (-(σ + ((k : ℕ) + 1 : ℕ) * E)) * Real.exp (-E_D) =
        Real.exp (-σ) * Real.exp (-(k : ℝ) * E) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      α * Real.exp E_T * Real.exp (-(σ + (k : ℝ) * E)) * Real.exp (Δ - E_T) -
          α * Real.exp (E + E_D) * Real.exp (-(σ + ((k : ℕ) + 1 : ℕ) * E)) * Real.exp (-E_D)
        = α * (Real.exp E_T * Real.exp (-(σ + (k : ℝ) * E)) * Real.exp (Δ - E_T)) -
            α * (Real.exp (E + E_D) * Real.exp (-(σ + ((k : ℕ) + 1 : ℕ) * E)) *
              Real.exp (-E_D)) := by ring
      _ = α * (Real.exp Δ * (Real.exp (-σ) * Real.exp (-(k : ℝ) * E))) -
            α * (Real.exp (-σ) * Real.exp (-(k : ℝ) * E)) := by rw [ht1, ht2]
      _ = (Real.exp Δ - 1) * (α * Real.exp (-σ) * Real.exp (-(k : ℝ) * E)) := by ring
  rw [hh1, hh2]
  simp_rw [hp, ← Finset.mul_sum]
  ring

/-- Closed-form geometric evaluation of $J_T^{\mathrm{ext}}$ at `reservoirState` for $E \neq 0$. -/
theorem externalATPFlux_reservoirState_eq (α : ℝ) {E : ℝ} (hE : E ≠ 0)
    (E_T E_D E_P σ Δ : ℝ) (N : ℕ) :
    externalATPFlux α E E_T E_D E_P (reservoirState σ E E_T E_D E_P Δ N) =
      (Real.exp Δ - 1) *
        (1 + α * Real.exp (-σ) * ((1 - Real.exp (-(N : ℝ) * E)) / (1 - Real.exp (-E)))) := by
  rw [externalATPFlux_reservoirState_eq_sum]
  have hr : Real.exp (-E) ≠ 1 := by
    intro h
    exact hE (by linarith [Real.exp_injective (by simpa using h : Real.exp (-E) = Real.exp 0)])
  have hsum : (∑ k : Fin N, Real.exp (-(k : ℝ) * E)) =
      (1 - Real.exp (-(N : ℝ) * E)) / (1 - Real.exp (-E)) := by
    have h1 : (∑ k : Fin N, Real.exp (-(k : ℝ) * E)) =
        ∑ k ∈ Finset.range N, (Real.exp (-E)) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h1, geom_sum_eq hr, ← Real.exp_nat_mul]
    have hpow : Real.exp ((N : ℝ) * -E) = Real.exp (-(N : ℝ) * E) := by congr 1; ring
    have h1r : 1 - Real.exp (-E) ≠ 0 := fun h ↦ hr (by linarith)
    have hr1 : Real.exp (-E) - 1 ≠ 0 := sub_ne_zero.mpr hr
    rw [hpow]
    field_simp
    ring
  rw [hsum]

/-- Strict positivity $J_T^{\mathrm{ext}} > 0$ at `reservoirState` when $\alpha > 0$ and
$\Delta > 0$. -/
theorem externalATPFlux_reservoirState_pos {α : ℝ} (hα : 0 < α) (E E_T E_D E_P σ : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    0 < externalATPFlux α E E_T E_D E_P (reservoirState σ E E_T E_D E_P Δ N) := by
  rw [externalATPFlux_reservoirState_eq_sum]
  have h1 : 0 < Real.exp Δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ)
  have h2 : 0 ≤ ∑ k : Fin N, Real.exp (-(k : ℝ) * E) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h3 : 0 < 1 + α * Real.exp (-σ) * ∑ k : Fin N, Real.exp (-(k : ℝ) * E) := by positivity
  exact mul_pos h1 h3

/-- Exact relation $J_D^{\mathrm{ext}} = -J_T^{\mathrm{ext}}$. -/
theorem externalADPFlux_eq_neg_externalATPFlux (α E E_T E_D E_P : ℝ) {N : ℕ}
    (n : EnlargedState N) :
    externalADPFlux α E E_T E_D E_P n = - externalATPFlux α E E_T E_D E_P n := by
  rw [externalADPFlux, externalATPFlux]
  ring

/-- Closed-form geometric evaluation of $J_D^{\mathrm{ext}}$ at `reservoirState` for $E \neq 0$. -/
theorem externalADPFlux_reservoirState_eq (α : ℝ) {E : ℝ} (hE : E ≠ 0)
    (E_T E_D E_P σ Δ : ℝ) (N : ℕ) :
    externalADPFlux α E E_T E_D E_P (reservoirState σ E E_T E_D E_P Δ N) =
      (1 - Real.exp Δ) *
        (1 + α * Real.exp (-σ) * ((1 - Real.exp (-(N : ℝ) * E)) / (1 - Real.exp (-E)))) := by
  rw [externalADPFlux_eq_neg_externalATPFlux, externalATPFlux_reservoirState_eq α hE]
  ring

/-- Strict negativity $J_D^{\mathrm{ext}} < 0$ at `reservoirState` when $\alpha > 0$ and
$\Delta > 0$. -/
theorem externalADPFlux_reservoirState_neg {α : ℝ} (hα : 0 < α) (E E_T E_D E_P σ : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    externalADPFlux α E E_T E_D E_P (reservoirState σ E E_T E_D E_P Δ N) < 0 := by
  rw [externalADPFlux_eq_neg_externalATPFlux]
  exact neg_neg_of_pos (externalATPFlux_reservoirState_pos hα E E_T E_D E_P σ hΔ N)

/-- Exact evaluation $J_P^{\mathrm{ext}} = 1 - e^\Delta$ at `reservoirState`. -/
theorem externalPhosphateFlux_reservoirState_eq (E E_T E_D E_P σ Δ : ℝ) (N : ℕ) :
    externalPhosphateFlux E E_T E_D E_P σ (reservoirState σ E E_T E_D E_P Δ N) =
      1 - Real.exp Δ := by
  rw [externalPhosphateFlux, hydrolysisFlux, hydrolysisRate_def, synthesisRate_def]
  simp only [reservoirState, atpConc_mk, phosphateConc_mk, adpConc_mk, detachFlux,
    completedDetachRate_def, completedAttachRate_def, complexConc_mk, freeLigandConc_mk, mul_one]
  have hh1 : Real.exp E_T * Real.exp (Δ - E_T) = Real.exp Δ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh2 : Real.exp (E_D + E_P) * Real.exp (-E_P) * Real.exp (-E_D) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : E_D + E_P + -E_P + -E_D = 0 := by ring
    rw [h0, Real.exp_zero]
  have hd : ∀ k : Fin (N + 1),
      Real.exp σ * Real.exp (-(σ + (k : ℝ) * E)) -
        Real.exp ((k : ℝ) * (E_P - E)) * Real.exp (-E_P) ^ (k : ℕ) = 0 := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    have hexp : σ + -(σ + (k : ℝ) * E) = (k : ℝ) * (E_P - E) + (k : ℝ) * -E_P := by ring
    rw [hexp, sub_self]
  simp_rw [hd, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [hh1, hh2]
  ring

/-- Strict negativity $J_P^{\mathrm{ext}} < 0$ at `reservoirState` when $\Delta > 0$. -/
theorem externalPhosphateFlux_reservoirState_neg (E E_T E_D E_P σ : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    externalPhosphateFlux E E_T E_D E_P σ (reservoirState σ E E_T E_D E_P Δ N) < 0 := by
  rw [externalPhosphateFlux_reservoirState_eq]
  linarith [Real.one_lt_exp_iff.mpr hΔ]

end FrozenReservoir

end Papers.arxiv_2508_19983
