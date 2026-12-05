module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06419.BornMachine
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Periodic and Causal 1D Ising Models, MPS Rank Bounds, and KL Chain-Rule Characterization

This module formalizes the periodic (`cycle(n)`) and causal (`path(n)`) one-dimensional Ising
models from Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training of matrix product
state probabilistic models* (`arXiv:2505.06419v1`), proving constructive MPS Born-machine rank
bounds (`r_max ≤ 2` for `p_causal` and `r_max ≤ 4` for `p*`), positive total-variation separation,
and the complete Appendix A Kullback–Leibler chain-rule decomposition characterizing the causality
trap.

## Main declarations

- `pathIsingEnergy`, `cycleIsingEnergy`, `cycleIsingEnergy_eq_pathIsingEnergy_add_boundary`,
  `periodicIsingPartFun`, `periodicIsingDist`, `causalIsingPartFun`, `causalIsingDist`,
  `causalIsingDistUnit`: 1D path and cycle Ising energies, boundary-edge decomposition, and
  Boltzmann distributions `p*` and `p_causal`.
- `constInteriorRank`, `causalIsingMPS`, `periodicIsingMPS`,
  `isBornMachineRepresentable_causalIsingDist`, `isBornMachineRepresentable_periodicIsingDist`,
  `finTvDist_periodicIsingDist_causalIsingDist_three_one_pos`: explicit MPS representations with
  `r_max ≤ 2` and `r_max ≤ 4`, plus strict total-variation separation at `n = 3, β = 1`.
- `boundaryInteriorEquiv`, `boundaryMarginal`, `interiorCondDist`, `condKLDiv`,
  `discreteKLDiv_eq_boundary_add_condKLDiv`,
  `interiorCondDist_causalIsingDist_eq_periodicIsingDist`,
  `condKLDiv_periodicIsingDist_causalIsingDist_eq_zero`,
  `discreteKLDiv_periodicIsingDist_causalIsingDist_eq`,
  `discreteKLDiv_periodicIsingDist_causalIsingDist_sub_mutualInfo`: exact KL divergence chain rule
  `D_KL(p* ∥ p) = D_z(p) + D_{w|z}(p)`, vanishing conditional divergence `D_{w|z}(p_causal) = 0`,
  uniform single-site boundary marginals, and the exact mutual-information gap identity.
- `mutualInfoRV_boundary_eq_ofReal_discreteKLDiv`, `mutualInfoRV_boundary_periodicIsingDist`,
  `causalIsingPartFun_add_two_eq`, `boundaryMarginal_causalIsingDist_eq`,
  `tendsto_discreteKLDiv_periodicIsing_causalIsing_sub_mutualInfo`: canonical bridge to
  `InformationTheory.mutualInfoRV`, exact closed-form causal boundary marginal
  `(1 + (-tanh β)^(m + 1) s_1 s_2) / 4`, and `m → ∞` asymptotic convergence of
  `D_KL(p* ∥ p_causal) - I_{p*}(X_0; X_{m + 1})` to `0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
- `\label{fig:TV of GD}` (Section II.A): `finTvDist_periodicIsingDist_causalIsingDist_pos`,
  `finTvDist_periodicIsingDist_causalIsingDist_three_one_pos`.
- `\label{sec: experiment setting}` (Section II.B):
  - `\label{eqn: periodic model}` (`r_max ≤ 4`): `cycleIsingEnergy`, `periodicIsingPartFun`,
    `periodicIsingDist`, `periodicIsingMPS`, `isBornMachineRepresentable_periodicIsingDist`.
  - `\label{eqn: best causal model}` (`r_max ≤ 2`): `pathIsingEnergy`,
    `cycleIsingEnergy_eq_pathIsingEnergy_add_boundary`, `causalIsingPartFun`, `causalIsingDist`,
    `causalIsingDistUnit`, `causalIsingMPS`, `isBornMachineRepresentable_causalIsingDist`,
    `isBornMachineRepresentable_causalIsingDistUnit`.
- `\label{appendix: KL analysis}` (Appendix A):
  - `\label{eqn: KL divergence decomposition}`: `boundaryInteriorEquiv`, `boundaryMarginal`,
    `interiorCondDist`, `condKLDiv`, `discreteKLDiv_eq_boundary_add_condKLDiv`.
  - `\label{eqn: causal model KL}`: `interiorCondDist_causalIsingDist_eq_periodicIsingDist`,
    `condKLDiv_periodicIsingDist_causalIsingDist_eq_zero`,
    `discreteKLDiv_periodicIsingDist_causalIsingDist_eq`,
    `discreteKLDiv_periodicIsingDist_causalIsingDist_sub_mutualInfo`,
    `mutualInfoRV_boundary_eq_ofReal_discreteKLDiv`, `mutualInfoRV_boundary_periodicIsingDist`,
    `causalIsingPartFun_add_two_eq`, `boundaryMarginal_causalIsingDist_eq`,
    `tendsto_discreteKLDiv_periodicIsing_causalIsing_sub_mutualInfo`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators
open TensorTrain MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. One-dimensional periodic (`cycle(n)`) and causal (`path(n)`) Ising models -/

section OneDimIsing

/-- Open-chain nearest-neighbor Ising interaction sum
`∑_{i = 0}^{n - 2} spinVal(x_i) * spinVal(x_{i + 1})` over `path(n)`. -/
def pathIsingEnergy {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin (n - 1), spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩)

theorem pathIsingEnergy_def {n : ℕ} (x : Fin n → Fin 2) :
    pathIsingEnergy x =
      ∑ i : Fin (n - 1), spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩) := rfl
@[simp, grind =] theorem pathIsingEnergy_zero (x : Fin 0 → Fin 2) : pathIsingEnergy x = 0 := by
  simp [pathIsingEnergy_def]
@[simp, grind =] theorem pathIsingEnergy_one (x : Fin 1 → Fin 2) : pathIsingEnergy x = 0 := by
  simp [pathIsingEnergy_def]
@[simp, grind =] theorem pathIsingEnergy_flipSpinConfig {n : ℕ} (x : Fin n → Fin 2) :
    pathIsingEnergy (flipSpinConfig x) = pathIsingEnergy x := by
  simp only [pathIsingEnergy_def, flipSpinConfig_apply, spinVal_flipSpin, neg_mul_neg]

/-- Periodic nearest-neighbor Ising interaction sum
`∑_{i = 0}^{n - 1} spinVal(x_i) * spinVal(x_{(i + 1) mod n})` over `cycle(n)`. -/
def cycleIsingEnergy {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, spinVal (x i) * spinVal (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

theorem cycleIsingEnergy_def {n : ℕ} (x : Fin n → Fin 2) :
    cycleIsingEnergy x =
      ∑ i : Fin n,
        spinVal (x i) * spinVal (x ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := rfl
@[simp, grind =] theorem cycleIsingEnergy_zero (x : Fin 0 → Fin 2) : cycleIsingEnergy x = 0 := by
  simp [cycleIsingEnergy_def]
@[simp, grind =] theorem cycleIsingEnergy_flipSpinConfig {n : ℕ} (x : Fin n → Fin 2) :
    cycleIsingEnergy (flipSpinConfig x) = cycleIsingEnergy x := by
  simp only [cycleIsingEnergy_def, flipSpinConfig_apply, spinVal_flipSpin, neg_mul_neg]

/-- **Cycle-to-path boundary-edge decomposition**: for every `n ≥ 1` (`0 < n`), `cycleIsingEnergy x`
splits into `pathIsingEnergy x` plus the wrap-around boundary interaction `x_{n - 1} x_0`. -/
theorem cycleIsingEnergy_eq_pathIsingEnergy_add_boundary {n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin 2) :
    cycleIsingEnergy x =
      pathIsingEnergy x + spinVal (x ⟨n - 1, by omega⟩) * spinVal (x ⟨0, hn⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cycleIsingEnergy_def, Fin.sum_univ_castSucc, pathIsingEnergy_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmod : (i.1 + 1) % (m + 1) = i.1 + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ i.2)
    congr 2
    exact congr_arg x (Fin.ext (by simp only [Fin.val_castSucc]; exact hmod))
  · simp only [Fin.val_last, Nat.mod_self]; rfl

/-- Partition function `Z*(n, β) = ∑_{z ∈ {0, 1}^n} exp(-β * cycleIsingEnergy(z))` of the periodic
1D Ising model. -/
noncomputable def periodicIsingPartFun (n : ℕ) (β : ℝ) : ℝ :=
  ∑ z : Fin n → Fin 2, Real.exp (-β * cycleIsingEnergy z)

theorem periodicIsingPartFun_def (n : ℕ) (β : ℝ) :
    periodicIsingPartFun n β = ∑ z : Fin n → Fin 2, Real.exp (-β * cycleIsingEnergy z) := rfl

/-- Strict positivity of `periodicIsingPartFun n β` for all `n : ℕ` and `β : ℝ`. -/
theorem periodicIsingPartFun_pos (n : ℕ) (β : ℝ) : 0 < periodicIsingPartFun n β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Periodic 1D Ising probability distribution
`p*(x) = exp(-β * cycleIsingEnergy(x)) / periodicIsingPartFun n β`. -/
noncomputable def periodicIsingDist (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) : ℝ :=
  Real.exp (-β * cycleIsingEnergy x) / periodicIsingPartFun n β

theorem periodicIsingDist_def (n : ℕ) (β : ℝ) :
    periodicIsingDist n β =
      fun x ↦ Real.exp (-β * cycleIsingEnergy x) / periodicIsingPartFun n β := rfl
@[simp, grind =] theorem periodicIsingDist_apply (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    periodicIsingDist n β x =
      Real.exp (-β * cycleIsingEnergy x) / periodicIsingPartFun n β := rfl

/-- Every configuration `x` has strictly positive probability under `periodicIsingDist n β`. -/
theorem periodicIsingDist_pos (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    0 < periodicIsingDist n β x :=
  div_pos (Real.exp_pos _) (periodicIsingPartFun_pos n β)

/-- `periodicIsingDist n β` is a valid probability distribution on `Fin n → Fin 2`. -/
theorem isProbDist_periodicIsingDist (n : ℕ) (β : ℝ) : IsProbDist (periodicIsingDist n β) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ (periodicIsingDist_pos n β x).le, ?_⟩
  simp only [periodicIsingDist_apply, ← Finset.sum_div, ← periodicIsingPartFun_def]
  exact div_self (periodicIsingPartFun_pos n β).ne'

/-- Global spin-flip symmetry of `periodicIsingDist`. -/
@[grind =] theorem periodicIsingDist_flipSpinConfig (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    periodicIsingDist n β (flipSpinConfig x) = periodicIsingDist n β x := by
  simp [periodicIsingDist_apply]

/-- Partition function `Z_causal(n, β) = ∑_{z ∈ {0, 1}^n} exp(-β * pathIsingEnergy(z))` of the
open-chain (causal) 1D Ising model. -/
noncomputable def causalIsingPartFun (n : ℕ) (β : ℝ) : ℝ :=
  ∑ z : Fin n → Fin 2, Real.exp (-β * pathIsingEnergy z)

theorem causalIsingPartFun_def (n : ℕ) (β : ℝ) :
    causalIsingPartFun n β = ∑ z : Fin n → Fin 2, Real.exp (-β * pathIsingEnergy z) := rfl

/-- Strict positivity of `causalIsingPartFun n β` for all `n : ℕ` and `β : ℝ`. -/
theorem causalIsingPartFun_pos (n : ℕ) (β : ℝ) : 0 < causalIsingPartFun n β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Open-chain (causal) 1D Ising probability distribution
`p_causal(x; β) = exp(-β * pathIsingEnergy(x)) / causalIsingPartFun n β`. -/
noncomputable def causalIsingDist (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) : ℝ :=
  Real.exp (-β * pathIsingEnergy x) / causalIsingPartFun n β

theorem causalIsingDist_def (n : ℕ) (β : ℝ) :
    causalIsingDist n β =
      fun x ↦ Real.exp (-β * pathIsingEnergy x) / causalIsingPartFun n β := rfl
@[simp, grind =] theorem causalIsingDist_apply (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    causalIsingDist n β x =
      Real.exp (-β * pathIsingEnergy x) / causalIsingPartFun n β := rfl

/-- Every configuration `x` has strictly positive probability under `causalIsingDist n β`. -/
theorem causalIsingDist_pos (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    0 < causalIsingDist n β x :=
  div_pos (Real.exp_pos _) (causalIsingPartFun_pos n β)

/-- `causalIsingDist n β` is a valid probability distribution on `Fin n → Fin 2`. -/
theorem isProbDist_causalIsingDist (n : ℕ) (β : ℝ) : IsProbDist (causalIsingDist n β) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ (causalIsingDist_pos n β x).le, ?_⟩
  simp only [causalIsingDist_apply, ← Finset.sum_div, ← causalIsingPartFun_def]
  exact div_self (causalIsingPartFun_pos n β).ne'

/-- Global spin-flip symmetry of `causalIsingDist`. -/
@[grind =] theorem causalIsingDist_flipSpinConfig (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    causalIsingDist n β (flipSpinConfig x) = causalIsingDist n β x := by
  simp [causalIsingDist_apply]

/-- Unit-temperature causal 1D Ising distribution
`p_causal(x) ∝ exp(-∑_{(i, j) ∈ path(n)} x_i x_j)`. -/
noncomputable def causalIsingDistUnit (n : ℕ) (x : Fin n → Fin 2) : ℝ :=
  causalIsingDist n 1 x

theorem causalIsingDistUnit_def (n : ℕ) : causalIsingDistUnit n = causalIsingDist n 1 := rfl
@[simp, grind =] theorem causalIsingDistUnit_apply (n : ℕ) (x : Fin n → Fin 2) :
    causalIsingDistUnit n x = causalIsingDist n 1 x := rfl

/-- Strict positivity of `causalIsingDistUnit n x`. -/
theorem causalIsingDistUnit_pos (n : ℕ) (x : Fin n → Fin 2) : 0 < causalIsingDistUnit n x :=
  causalIsingDist_pos n 1 x

/-- `causalIsingDistUnit n` is a valid probability distribution on `Fin n → Fin 2`. -/
theorem isProbDist_causalIsingDistUnit (n : ℕ) : IsProbDist (causalIsingDistUnit n) :=
  isProbDist_causalIsingDist n 1

end OneDimIsing

/-! ### 2. Constructive MPS Born-machine rank bounds (`r_max ≤ 2` and `r_max ≤ 4`) and TV gap -/

section IsingMPSRepresentability

/-- Open-boundary bond-rank function equal to `1` at the boundaries `0` and `n`, and `q` on every
interior bond `0 < k < n`. -/
def constInteriorRank (n q : ℕ) (k : Fin (n + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = n then 1 else q

theorem constInteriorRank_def (n q : ℕ) (k : Fin (n + 1)) :
    constInteriorRank n q k = if k.1 = 0 ∨ k.1 = n then 1 else q := rfl
@[simp, grind =] theorem constInteriorRank_zero (n q : ℕ) : constInteriorRank n q 0 = 1 := by
  simp [constInteriorRank]
@[simp, grind =] theorem constInteriorRank_last (n q : ℕ) :
    constInteriorRank n q (Fin.last n) = 1 := by simp [constInteriorRank]

theorem constInteriorRank_interior {n q : ℕ} {k : Fin (n + 1)} (hk0 : 0 < k.1) (hkn : k.1 < n) :
    constInteriorRank n q k = q := by
  simp [constInteriorRank, hk0.ne', hkn.ne]

/-- Left boundary `NeZero` instance for `constInteriorRank`. -/
instance instNeZeroConstInteriorRankZero (n q : ℕ) : NeZero (constInteriorRank n q 0) :=
  ⟨by simp⟩

/-- Right boundary `NeZero` instance for `constInteriorRank`. -/
instance instNeZeroConstInteriorRankLast (n q : ℕ) : NeZero (constInteriorRank n q (Fin.last n)) :=
  ⟨by simp⟩

/-- `constInteriorRank n q` satisfies `IsOpenBoundaryRank`. -/
theorem isOpenBoundaryRank_constInteriorRank (n q : ℕ) :
    IsOpenBoundaryRank (constInteriorRank n q) :=
  ⟨constInteriorRank_zero n q, constInteriorRank_last n q⟩

/-- Maximal internal rank of `constInteriorRank n q` is at most `q`. -/
theorem maxInternalRank_constInteriorRank_le (n q : ℕ) :
    maxInternalRank (constInteriorRank n q) ≤ q := by
  rw [maxInternalRank_le_iff]; intro k hk0 hkn; rw [constInteriorRank_interior hk0 hkn]

private def automatonState {n q : ℕ} (hn : 0 < n) (init : Fin 2 → Fin q)
    (step : Fin q → Fin 2 → Fin q) (x : Fin n → Fin 2) : ℕ → Fin q
  | 0 => init (x ⟨0, hn⟩)
  | k + 1 =>
    if hk : k + 1 < n then step (automatonState hn init step x k) (x ⟨k + 1, hk⟩)
    else automatonState hn init step x k

private lemma eval_of_automaton_cores {n q : ℕ} (hn : 2 ≤ n)
    (T : TTDecomposition n (fun _ ↦ 2) (constInteriorRank n q) ℝ)
    (init : Fin 2 → Fin q) (step : Fin q → Fin 2 → Fin q)
    (edgeWt : Fin q → Fin 2 → ℝ) (lastWt : Fin q → Fin 2 → ℝ)
    (h0_core : ∀ (s : Fin 2) (ω : Fin (constInteriorRank n q ⟨1, by omega⟩)),
      T.cores ⟨0, by omega⟩ ⟨0, by simp⟩ s ω = if ω.1 = (init s).1 then 1 else 0)
    (hmid_core : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n)
      (α : Fin (constInteriorRank n q ⟨k, by omega⟩)) (s : Fin 2)
      (ω : Fin (constInteriorRank n q ⟨k + 1, by omega⟩)),
      let hα : α.1 < q := by
        have hr : constInteriorRank n q ⟨k, by omega⟩ = q :=
          constInteriorRank_interior (by simp; omega) (by simp; omega)
        omega
      T.cores ⟨k, by omega⟩ α s ω =
        if ω.1 = (step ⟨α.1, hα⟩ s).1 then edgeWt ⟨α.1, hα⟩ s else 0)
    (hlast_core : ∀ (α : Fin (constInteriorRank n q (⟨n - 1, by omega⟩ : Fin n).castSucc))
      (s : Fin 2) (ω : Fin (constInteriorRank n q (⟨n - 1, by omega⟩ : Fin n).succ)),
      let hα : α.1 < q := by
        have hr : constInteriorRank n q (⟨n - 1, by omega⟩ : Fin n).castSucc = q :=
          constInteriorRank_interior (by simp; omega) (by simp; omega)
        omega
      T.cores ⟨n - 1, by omega⟩ α s ω = lastWt ⟨α.1, hα⟩ s)
    (x : Fin n → Fin 2) :
    T.eval x =
      (∏ i : Fin (n - 2),
        edgeWt (automatonState (by omega) init step x i.1) (x ⟨i.1 + 1, by omega⟩)) *
      lastWt (automatonState (by omega) init step x (n - 2)) (x ⟨n - 1, by omega⟩) := by
  have hn0 : 0 < n := by omega
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
      (ω : Fin (constInteriorRank n q ⟨k, Nat.lt_succ_of_le hkn.le⟩)),
      T.prefixMat k hkn.le x ⟨0, NeZero.pos (constInteriorRank n q 0)⟩ ω =
        if ω.1 = (automatonState hn0 init step x (k - 1)).1 then
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 2) ↦ i.1 + 1 < k),
            edgeWt (automatonState hn0 init step x i.1) (x ⟨i.1 + 1, by omega⟩)
        else 0 := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      intro ω
      by_cases hk0 : k = 0
      · subst hk0
        rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
          TTDecomposition.slice_apply]
        have hc := h0_core (x ⟨0, hn0⟩) ω
        simp only [Nat.sub_self, automatonState] at hc ⊢
        rw [hc]
        have hemp : (Finset.univ.filter fun i : Fin (n - 2) ↦ i.1 + 1 < 1) = ∅ := by ext i; simp
        rw [hemp, Finset.prod_empty]
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hklt : k < n := Nat.lt_of_succ_lt hkn
        have hrk : constInteriorRank n q ⟨k, Nat.lt_succ_of_le hklt.le⟩ = q :=
          constInteriorRank_interior (by simp; omega) (by simp; omega)
        let σ₀ : Fin q := automatonState hn0 init step x (k - 1)
        let α₀ : Fin (constInteriorRank n q ⟨k, Nat.lt_succ_of_le hklt.le⟩) :=
          ⟨σ₀.1, by rw [hrk]; exact σ₀.2⟩
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.sum_eq_single α₀]
        · rw [ih hk1' hklt α₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            TTDecomposition.slice_apply, hmid_core k hk1' hkn α₀ (x ⟨k, hklt⟩) ω]
          have hstep_eq : automatonState hn0 init step x k = step σ₀ (x ⟨k, hklt⟩) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp [automatonState, hklt, σ₀]
          rw [Nat.add_sub_cancel, hstep_eq]
          have hα₀_eq : (⟨α₀.1, by omega⟩ : Fin q) = σ₀ := Fin.ext rfl
          by_cases hmatch : ω.1 = (step σ₀ (x ⟨k, hklt⟩)).1
          · simp only [hα₀_eq, hmatch, ↓reduceIte]
            have hfilt : (Finset.univ.filter fun i : Fin (n - 2) ↦ i.1 + 1 < k + 1) =
                insert ⟨k - 1, by omega⟩
                  (Finset.univ.filter fun i : Fin (n - 2) ↦ i.1 + 1 < k) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Fin.ext_iff]; omega
            have hnot : (⟨k - 1, by omega⟩ : Fin (n - 2)) ∉
                Finset.univ.filter (fun i : Fin (n - 2) ↦ i.1 + 1 < k) := by simp; omega
            rw [hfilt, Finset.prod_insert hnot, mul_comm]
            congr 1; exact congr_arg₂ edgeWt rfl (congr_arg x (Fin.ext (by dsimp; omega)))
          · simp only [hα₀_eq, hmatch, ↓reduceIte, mul_zero]
        · intro α _ hα
          have hne : α.1 ≠ (automatonState hn0 init step x (k - 1)).1 :=
            fun heq ↦ hα (Fin.ext heq)
          rw [ih hk1' hklt α, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ α₀))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [TTDecomposition.eval_eq_last_core]
  have hrm : constInteriorRank (m + 2) q ⟨m + 1, by omega⟩ = q :=
    constInteriorRank_interior (by simp) (by simp)
  let σ_last : Fin q := automatonState hn0 init step x m
  let α_last : Fin (constInteriorRank (m + 2) q ⟨m + 1, by omega⟩) :=
    ⟨σ_last.1, by rw [hrm]; exact σ_last.2⟩
  rw [Finset.sum_eq_single α_last]
  · rw [hpref (m + 1) (by omega) (by omega) α_last]
    have hmatch_last : α_last.1 = (automatonState hn0 init step x (m + 1 - 1)).1 := rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmatch_last h]
    congr 1
    · have hfilt_all :
          (Finset.univ.filter fun i : Fin (m + 2 - 2) ↦ i.1 + 1 < m + 1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ Nat.succ_lt_succ i.2
      rw [hfilt_all]
    · exact hlast_core α_last (x (Fin.last (m + 1))) _
  · intro α _ hα
    have hne : α.1 ≠ (automatonState hn0 init step x (m + 1 - 1)).1 :=
      fun heq ↦ hα (Fin.ext heq)
    rw [hpref (m + 1) (by omega) (by omega) α, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ α_last))

/-- Explicit open-boundary MPS of internal bond rank `2` whose squared amplitude equals the
unnormalized causal 1D Ising Boltzmann weight `exp(-β * pathIsingEnergy x)`. -/
noncomputable def causalIsingMPS (n : ℕ) (β : ℝ) :
    TTDecomposition n (fun _ ↦ 2) (constInteriorRank n 2) ℝ where
  cores p α s ω :=
    if h0 : p.1 = 0 then
      if p.1 + 1 = n then 1 else if ω.1 = s.1 then 1 else 0
    else
      have hα : α.1 < 2 := by
        have hr : constInteriorRank n 2 p.castSucc = 2 :=
          constInteriorRank_interior (Nat.pos_of_ne_zero h0) p.2
        have := α.2; omega
      if p.1 + 1 = n then Real.exp (-(β / 2) * (spinVal ⟨α.1, hα⟩ * spinVal s))
      else if ω.1 = s.1 then Real.exp (-(β / 2) * (spinVal ⟨α.1, hα⟩ * spinVal s)) else 0

/-- Evaluating `causalIsingMPS n β` at `x` yields `exp(-(β / 2) * pathIsingEnergy x)` for all
`n : ℕ` and `β : ℝ`. -/
theorem eval_causalIsingMPS (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    (causalIsingMPS n β).eval x = Real.exp (-(β / 2) * pathIsingEnergy x) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp [TTDecomposition.eval_def]
    · simp [causalIsingMPS, TTDecomposition.eval_def]
  · rw [eval_of_automaton_cores hn2 (causalIsingMPS n β) id (fun _ s ↦ s)
        (fun α s ↦ Real.exp (-(β / 2) * (spinVal α * spinVal s)))
        (fun α s ↦ Real.exp (-(β / 2) * (spinVal α * spinVal s)))
        (fun s ω ↦ by simp [causalIsingMPS, show ¬ (0 + 1 = n) by omega])
        (fun k hk1 hk2 α s ω ↦ by
          simp [causalIsingMPS, show k ≠ 0 by omega, show ¬ (k + 1 = n) by omega])
        (fun α s ω ↦ by
          simp [causalIsingMPS, show n - 1 ≠ 0 by omega, show n - 1 + 1 = n by omega])]
    have hstate : ∀ (k : ℕ) (hk : k < n),
        automatonState (by omega) (id : Fin 2 → Fin 2) (fun _ s ↦ s) x k = x ⟨k, hk⟩ := by
      intro k hk; induction k with | zero => rfl | succ k _ => simp [automatonState, hk]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [pathIsingEnergy_def]
    change (∑ i : Fin m, -(β / 2) * (spinVal (automatonState (by omega) id (fun _ s ↦ s) x i.1) *
        spinVal (x ⟨i.1 + 1, by omega⟩))) +
      -(β / 2) * (spinVal (automatonState (by omega) id (fun _ s ↦ s) x m) *
        spinVal (x ⟨m + 1, by omega⟩)) =
      -(β / 2) * ∑ i : Fin (m + 1), spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩)
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstate i.1 (by omega)]; rfl
    · rw [hstate m (by omega)]; rfl

/-- The Born machine normalization constant of `causalIsingMPS n β` equals
`causalIsingPartFun n β`. -/
theorem bornNormConst_causalIsingMPS (n : ℕ) (β : ℝ) :
    bornNormConst (causalIsingMPS n β) = causalIsingPartFun n β := by
  rw [bornNormConst_def, causalIsingPartFun_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [eval_causalIsingMPS, sq, ← Real.exp_add]; congr 1; ring

/-- The Born machine probability distribution of `causalIsingMPS n β` equals
`causalIsingDist n β`. -/
theorem bornMachineDist_causalIsingMPS (n : ℕ) (β : ℝ) :
    bornMachineDist (causalIsingMPS n β) = causalIsingDist n β := by
  ext x
  rw [bornMachineDist_apply, causalIsingDist_apply, bornNormConst_causalIsingMPS,
    eval_causalIsingMPS, sq, ← Real.exp_add]
  congr 2; ring

/-- **Causal 1D Ising Born-machine rank bound (`r_max ≤ 2`)**: for every `n : ℕ` and inverse
temperature `β : ℝ`, `causalIsingDist n β` is representable by an open-boundary MPS Born machine
with maximal internal bond rank at most `2`. -/
theorem isBornMachineRepresentable_causalIsingDist (n : ℕ) (β : ℝ) :
    IsBornMachineRepresentable n 2 (causalIsingDist n β) :=
  IsBornMachineRepresentable.of_mps (causalIsingMPS n β)
    (constInteriorRank_zero n 2) (constInteriorRank_last n 2)
    (maxInternalRank_constInteriorRank_le n 2)
    (by rw [bornNormConst_causalIsingMPS]; exact causalIsingPartFun_pos n β)
    (bornMachineDist_causalIsingMPS n β)

/-- Specialization of `isBornMachineRepresentable_causalIsingDist` to `causalIsingDistUnit n`. -/
theorem isBornMachineRepresentable_causalIsingDistUnit (n : ℕ) :
    IsBornMachineRepresentable n 2 (causalIsingDistUnit n) := by
  rw [causalIsingDistUnit_def]; exact isBornMachineRepresentable_causalIsingDist n 1

/-- Explicit open-boundary MPS of internal bond rank `4` carrying
`(x_0, x_i) ∈ Fin 2 × Fin 2 ≃ Fin 4` across interior bonds so that its squared amplitude equals
`exp(-β * cycleIsingEnergy x)`. -/
noncomputable def periodicIsingMPS (n : ℕ) (β : ℝ) :
    TTDecomposition n (fun _ ↦ 2) (constInteriorRank n 4) ℝ where
  cores p α s ω :=
    let e24 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    if h0 : p.1 = 0 then
      if p.1 + 1 = n then Real.exp (-(β / 2) * (spinVal s * spinVal s))
      else if ω.1 = (e24 (s, s)).1 then 1 else 0
    else
      have hα : α.1 < 4 := by
        have hr : constInteriorRank n 4 p.castSucc = 4 :=
          constInteriorRank_interior (Nat.pos_of_ne_zero h0) p.2
        have := α.2; omega
      let pair : Fin 2 × Fin 2 := e24.symm ⟨α.1, hα⟩
      if p.1 + 1 = n then
        Real.exp (-(β / 2) * (spinVal pair.2 * spinVal s + spinVal s * spinVal pair.1))
      else if ω.1 = (e24 (pair.1, s)).1 then
        Real.exp (-(β / 2) * (spinVal pair.2 * spinVal s))
      else 0

/-- Evaluating `periodicIsingMPS n β` at `x` yields `exp(-(β / 2) * cycleIsingEnergy x)` for all
`n : ℕ` and `β : ℝ`. -/
theorem eval_periodicIsingMPS (n : ℕ) (β : ℝ) (x : Fin n → Fin 2) :
    (periodicIsingMPS n β).eval x = Real.exp (-(β / 2) * cycleIsingEnergy x) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp [TTDecomposition.eval_def]
    · simp [periodicIsingMPS, TTDecomposition.eval_def, cycleIsingEnergy_def]
  · let e24 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let init4 : Fin 2 → Fin 4 := fun s ↦ e24 (s, s)
    let step4 : Fin 4 → Fin 2 → Fin 4 := fun α s ↦ e24 ((e24.symm α).1, s)
    rw [eval_of_automaton_cores hn2 (periodicIsingMPS n β) init4 step4
        (fun α s ↦ Real.exp (-(β / 2) * (spinVal (e24.symm α).2 * spinVal s)))
        (fun α s ↦ Real.exp (-(β / 2) *
          (spinVal (e24.symm α).2 * spinVal s + spinVal s * spinVal (e24.symm α).1)))
        (fun s ω ↦ by simp [periodicIsingMPS, init4, e24, show ¬ (0 + 1 = n) by omega])
        (fun k hk1 hk2 α s ω ↦ by
          simp [periodicIsingMPS, step4, e24, show k ≠ 0 by omega, show ¬ (k + 1 = n) by omega])
        (fun α s ω ↦ by
          simp [periodicIsingMPS, e24, show n - 1 ≠ 0 by omega, show n - 1 + 1 = n by omega])]
    have hstate : ∀ (k : ℕ) (hk : k < n),
        automatonState (by omega) init4 step4 x k = e24 (x ⟨0, by omega⟩, x ⟨k, hk⟩) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [automatonState, hk, ↓reduceDIte, ih (Nat.lt_of_succ_lt hk), step4,
          Equiv.symm_apply_apply]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [cycleIsingEnergy_eq_pathIsingEnergy_add_boundary (by omega), mul_add]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [pathIsingEnergy_def]
    have hlast_st : automatonState (by omega) init4 step4 x (m + 2 - 2) =
        e24 (x ⟨0, by omega⟩, x ⟨m, by omega⟩) := hstate m (by omega)
    have h1 : (∑ i : Fin (m + 2 - 2), -(β / 2) *
          (spinVal (e24.symm (automatonState (by omega) init4 step4 x i.1)).2 *
            spinVal (x ⟨i.1 + 1, by omega⟩))) =
        -(β / 2) * ∑ i : Fin m, spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstate i.1 (by omega), Equiv.symm_apply_apply]
    have h2 : (∑ i : Fin (m + 2 - 1),
          spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩)) =
        (∑ i : Fin m, spinVal (x ⟨i.1, by omega⟩) * spinVal (x ⟨i.1 + 1, by omega⟩)) +
          spinVal (x ⟨m, by omega⟩) * spinVal (x ⟨m + 2 - 1, by omega⟩) :=
      Fin.sum_univ_castSucc _
    rw [h1, h2, hlast_st, Equiv.symm_apply_apply]; ring

/-- The Born machine normalization constant of `periodicIsingMPS n β` equals
`periodicIsingPartFun n β`. -/
theorem bornNormConst_periodicIsingMPS (n : ℕ) (β : ℝ) :
    bornNormConst (periodicIsingMPS n β) = periodicIsingPartFun n β := by
  rw [bornNormConst_def, periodicIsingPartFun_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [eval_periodicIsingMPS, sq, ← Real.exp_add]; congr 1; ring

/-- The Born machine probability distribution of `periodicIsingMPS n β` equals
`periodicIsingDist n β`. -/
theorem bornMachineDist_periodicIsingMPS (n : ℕ) (β : ℝ) :
    bornMachineDist (periodicIsingMPS n β) = periodicIsingDist n β := by
  ext x
  rw [bornMachineDist_apply, periodicIsingDist_apply, bornNormConst_periodicIsingMPS,
    eval_periodicIsingMPS, sq, ← Real.exp_add]
  congr 2; ring

/-- **Periodic 1D Ising Born-machine rank bound (`r_max ≤ 4`)**: for every `n : ℕ` and inverse
temperature `β : ℝ`, `periodicIsingDist n β` is representable by an open-boundary MPS Born machine
with maximal internal bond rank at most `4`. -/
theorem isBornMachineRepresentable_periodicIsingDist (n : ℕ) (β : ℝ) :
    IsBornMachineRepresentable n 4 (periodicIsingDist n β) :=
  IsBornMachineRepresentable.of_mps (periodicIsingMPS n β)
    (constInteriorRank_zero n 4) (constInteriorRank_last n 4)
    (maxInternalRank_constInteriorRank_le n 4)
    (by rw [bornNormConst_periodicIsingMPS]; exact periodicIsingPartFun_pos n β)
    (bornMachineDist_periodicIsingMPS n β)

/-- Non-degeneracy separation on `3` sites: for every nonzero inverse temperature `β ≠ 0`,
`periodicIsingDist 3 β ≠ causalIsingDist 3 β`. -/
theorem periodicIsingDist_three_ne_causalIsingDist {β : ℝ} (hβ : β ≠ 0) :
    periodicIsingDist 3 β ≠ causalIsingDist 3 β := by
  let xA : Fin 3 → Fin 2 := fun i ↦ if i.1 = 1 then 0 else 1
  let xB : Fin 3 → Fin 2 := fun i ↦ if i.1 = 2 then 0 else 1
  have hcyc : cycleIsingEnergy xA = cycleIsingEnergy xB := by
    simp only [cycleIsingEnergy_def, Fin.sum_univ_three]; norm_num [xA, xB]
  have hper_eq : periodicIsingDist 3 β xA = periodicIsingDist 3 β xB := by
    simp only [periodicIsingDist_apply, hcyc]
  have hpathA : pathIsingEnergy xA = -2 := by
    rw [pathIsingEnergy_def]
    change ∑ i : Fin 2, spinVal (xA ⟨i.1, by omega⟩) * spinVal (xA ⟨i.1 + 1, by omega⟩) = -2
    rw [Fin.sum_univ_two]; norm_num [xA]
  have hpathB : pathIsingEnergy xB = 0 := by
    rw [pathIsingEnergy_def]
    change ∑ i : Fin 2, spinVal (xB ⟨i.1, by omega⟩) * spinVal (xB ⟨i.1 + 1, by omega⟩) = 0
    rw [Fin.sum_univ_two]; norm_num [xB]
  have hcausal_ne : causalIsingDist 3 β xA ≠ causalIsingDist 3 β xB := by
    simp only [causalIsingDist_apply, hpathA, hpathB]; intro heq
    have harg_eq := Real.exp_injective ((div_left_inj₀ (causalIsingPartFun_pos 3 β).ne').mp heq)
    exact hβ (by linarith)
  intro hdist_eq; apply hcausal_ne; rw [← hdist_eq, hper_eq]

/-- Strict positivity of the total variation distance between `periodicIsingDist 3 β` and
`causalIsingDist 3 β` for every `β ≠ 0`. -/
theorem finTvDist_periodicIsingDist_causalIsingDist_pos {β : ℝ} (hβ : β ≠ 0) :
    0 < finTvDist (periodicIsingDist 3 β) (causalIsingDist 3 β) :=
  lt_of_le_of_ne (finTvDist_nonneg _ _)
    (ne_comm.mpr (finTvDist_eq_zero_iff.not.mpr (periodicIsingDist_three_ne_causalIsingDist hβ)))

/-- Concrete separation witness at `n = 3, β = 1`: `periodicIsingDist 3 1 ≠ causalIsingDist 3 1`. -/
theorem periodicIsingDist_three_one_ne_causalIsingDist :
    periodicIsingDist 3 1 ≠ causalIsingDist 3 1 :=
  periodicIsingDist_three_ne_causalIsingDist one_ne_zero

/-- Concrete total-variation separation witness at `n = 3, β = 1`:
`0 < finTvDist (periodicIsingDist 3 1) (causalIsingDist 3 1)`. -/
theorem finTvDist_periodicIsingDist_causalIsingDist_three_one_pos :
    0 < finTvDist (periodicIsingDist 3 1) (causalIsingDist 3 1) :=
  finTvDist_periodicIsingDist_causalIsingDist_pos one_ne_zero

end IsingMPSRepresentability

/-! ### 3. Appendix A: KL chain-rule decomposition and boundary-marginal characterization -/

section KLChainRuleCausalityTrap

/-- Equivalence splitting an `(m + 2)`-site binary configuration `Fin (m + 2) → Fin 2` into its
boundary spin pair `z = (x_0, x_{m + 1}) ∈ Fin 2 × Fin 2` and interior spin configuration
`w ∈ Fin m → Fin 2`. -/
def boundaryInteriorEquiv (m : ℕ) :
    ((Fin 2 × Fin 2) × (Fin m → Fin 2)) ≃ (Fin (m + 2) → Fin 2) where
  toFun zw i :=
    if _ : i.1 = 0 then zw.1.1
    else if _ : i.1 = m + 1 then zw.1.2
    else zw.2 ⟨i.1 - 1, by omega⟩
  invFun x := ((x 0, x (Fin.last (m + 1))), fun j ↦ x ⟨j.1 + 1, by omega⟩)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Prod.ext (Prod.ext (by simp) (by simp [Fin.last])) (funext fun j ↦ by simp [j.2.ne])
  right_inv x := funext fun i ↦ by
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]; exact congr_arg x (Fin.ext h0.symm)
    · by_cases hm : i.1 = m + 1
      · simp only [hm, ↓reduceDIte]; exact congr_arg x (Fin.ext (by simp [Fin.last, hm]))
      · simp only [h0, hm, ↓reduceDIte]; exact congr_arg x (Fin.ext (by dsimp; omega))

@[simp] theorem boundaryInteriorEquiv_zero {m : ℕ} (a : Fin 2 × Fin 2) (w : Fin m → Fin 2) :
    boundaryInteriorEquiv m (a, w) 0 = a.1 := by simp [boundaryInteriorEquiv]

@[simp] theorem boundaryInteriorEquiv_last {m : ℕ} (a : Fin 2 × Fin 2) (w : Fin m → Fin 2) :
    boundaryInteriorEquiv m (a, w) (Fin.last (m + 1)) = a.2 := by
  simp [boundaryInteriorEquiv, Fin.last]

@[simp] theorem boundaryInteriorEquiv_mid {m : ℕ} (a : Fin 2 × Fin 2) (w : Fin m → Fin 2)
    (j : Fin m) : boundaryInteriorEquiv m (a, w) ⟨j.1 + 1, by omega⟩ = w j := by
  simp [boundaryInteriorEquiv, j.2.ne]

/-- Boundary marginal `p_z(a) = ∑_w p(boundaryInteriorEquiv m (a, w))` on `(x_0, x_{m + 1})`. -/
def boundaryMarginal {m : ℕ} (p : (Fin (m + 2) → Fin 2) → ℝ) (a : Fin 2 × Fin 2) : ℝ :=
  ∑ w : Fin m → Fin 2, p (boundaryInteriorEquiv m (a, w))

/-- Conditional distribution `p_{w | z = a}(w) = p(boundaryInteriorEquiv m (a, w)) / p_z(a)` of
interior spins `w` given boundary spins `z = a`. -/
noncomputable def interiorCondDist {m : ℕ} (p : (Fin (m + 2) → Fin 2) → ℝ)
    (a : Fin 2 × Fin 2) (w : Fin m → Fin 2) : ℝ :=
  p (boundaryInteriorEquiv m (a, w)) / boundaryMarginal p a

/-- Conditional KL divergence
`D_{w | z}(p* ∥ p) = ∑_a p*_z(a) D_KL(p*_{w | z = a} ∥ p_{w | z = a})`. -/
noncomputable def condKLDiv {m : ℕ} (pStar p : (Fin (m + 2) → Fin 2) → ℝ) : ℝ :=
  ∑ a : Fin 2 × Fin 2,
    boundaryMarginal pStar a * discreteKLDiv (interiorCondDist pStar a) (interiorCondDist p a)

/-- **KL Chain-Rule Decomposition (`\label{eqn: KL divergence decomposition}`)**: for any two
distributions `p*, p` on `Fin (m + 2) → Fin 2` with `p*` supported inside the positive locus of
`p`, `D_KL(p* ∥ p) = D_KL(p*_z ∥ p_z) + D_{w | z}(p* ∥ p)`. -/
theorem discreteKLDiv_eq_boundary_add_condKLDiv {m : ℕ} {pStar p : (Fin (m + 2) → Fin 2) → ℝ}
    (hpStar_nonneg : ∀ x, 0 ≤ pStar x) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hsupp : ∀ x, pStar x ≠ 0 → 0 < p x) :
    discreteKLDiv pStar p =
      discreteKLDiv (boundaryMarginal pStar) (boundaryMarginal p) + condKLDiv pStar p := by
  have hm_pos : ∀ a : Fin 2 × Fin 2, boundaryMarginal pStar a ≠ 0 → 0 < boundaryMarginal p a := by
    intro a ha
    have hex : ∃ w : Fin m → Fin 2, pStar (boundaryInteriorEquiv m (a, w)) ≠ 0 := by
      by_contra! hall; exact ha (by simp [boundaryMarginal, hall])
    obtain ⟨w₀, hw₀⟩ := hex
    exact Finset.sum_pos' (fun _ _ ↦ hp_nonneg _) ⟨w₀, Finset.mem_univ w₀, hsupp _ hw₀⟩
  rw [discreteKLDiv_eq_sum, ← (boundaryInteriorEquiv m).sum_comp, Fintype.sum_prod_type,
    discreteKLDiv_eq_sum, condKLDiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : boundaryMarginal pStar a = 0
  · have hzero : ∀ w : Fin m → Fin 2, pStar (boundaryInteriorEquiv m (a, w)) = 0 := fun w ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hpStar_nonneg _).mp ha w (Finset.mem_univ w)
    simp [ha, hzero]
  · have hma_pos : 0 < boundaryMarginal p a := hm_pos a ha
    simp only [discreteKLDiv_eq_sum, Finset.mul_sum]
    have hsplit_a : boundaryMarginal pStar a *
        Real.log (boundaryMarginal pStar a / boundaryMarginal p a) =
        ∑ w : Fin m → Fin 2, pStar (boundaryInteriorEquiv m (a, w)) *
          Real.log (boundaryMarginal pStar a / boundaryMarginal p a) := by
      rw [boundaryMarginal, Finset.sum_mul]
    rw [hsplit_a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : pStar (boundaryInteriorEquiv m (a, w)) = 0
    · simp [hw, interiorCondDist]
    · have hpw_pos : 0 < p (boundaryInteriorEquiv m (a, w)) := hsupp _ hw
      simp only [interiorCondDist]
      have hdiv_eq :
          (pStar (boundaryInteriorEquiv m (a, w)) / boundaryMarginal pStar a) /
            (p (boundaryInteriorEquiv m (a, w)) / boundaryMarginal p a) =
          (pStar (boundaryInteriorEquiv m (a, w)) / p (boundaryInteriorEquiv m (a, w))) /
            (boundaryMarginal pStar a / boundaryMarginal p a) := by
        field_simp [ha, hma_pos.ne', hpw_pos.ne']
      rw [hdiv_eq, Real.log_div (div_ne_zero hw hpw_pos.ne') (div_ne_zero ha hma_pos.ne')]
      field_simp [ha]; ring

/-- On every boundary configuration `a = (x_0, x_{m + 1})`, the causal Ising model and periodic
Ising model share the exact same conditional distribution over interior spins `w`. -/
theorem interiorCondDist_causalIsingDist_eq_periodicIsingDist (m : ℕ) (β : ℝ)
    (a : Fin 2 × Fin 2) :
    interiorCondDist (causalIsingDist (m + 2) β) a =
      interiorCondDist (periodicIsingDist (m + 2) β) a := by
  funext w
  let cB : ℝ := Real.exp (-β * (spinVal a.2 * spinVal a.1))
  have hrel : ∀ u : Fin m → Fin 2,
      periodicIsingDist (m + 2) β (boundaryInteriorEquiv m (a, u)) =
        (causalIsingPartFun (m + 2) β / periodicIsingPartFun (m + 2) β * cB) *
          causalIsingDist (m + 2) β (boundaryInteriorEquiv m (a, u)) := fun u ↦ by
    have h0 : boundaryInteriorEquiv m (a, u) ⟨0, Nat.zero_lt_succ (m + 1)⟩ = a.1 :=
      boundaryInteriorEquiv_zero a u
    have hlast : boundaryInteriorEquiv m (a, u)
        ⟨(m + 1).succ - 1, Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one⟩ = a.2 :=
      boundaryInteriorEquiv_last a u
    simp only [periodicIsingDist_apply, causalIsingDist_apply,
      cycleIsingEnergy_eq_pathIsingEnergy_add_boundary (Nat.zero_lt_succ (m + 1)), h0, hlast]
    rw [show -β * (pathIsingEnergy (boundaryInteriorEquiv m (a, u)) + spinVal a.2 * spinVal a.1) =
        -β * pathIsingEnergy (boundaryInteriorEquiv m (a, u)) + (-β * (spinVal a.2 * spinVal a.1))
        by ring, Real.exp_add]
    dsimp only [cB]
    field_simp [(causalIsingPartFun_pos (m + 2) β).ne', (periodicIsingPartFun_pos (m + 2) β).ne']
  have hmarg_rel : boundaryMarginal (periodicIsingDist (m + 2) β) a =
      (causalIsingPartFun (m + 2) β / periodicIsingPartFun (m + 2) β * cB) *
        boundaryMarginal (causalIsingDist (m + 2) β) a := by
    simp only [boundaryMarginal, hrel, ← Finset.mul_sum]
  have hscale_ne : causalIsingPartFun (m + 2) β / periodicIsingPartFun (m + 2) β * cB ≠ 0 :=
    mul_ne_zero (div_ne_zero (causalIsingPartFun_pos _ _).ne' (periodicIsingPartFun_pos _ _).ne')
      (Real.exp_pos _).ne'
  simp only [interiorCondDist, hrel w, hmarg_rel, mul_div_mul_left _ _ hscale_ne]

/-- **Vanishing Conditional KL Divergence (`D_{w | z}(p_causal) = 0`)**: because the periodic and
causal Ising models have identical interior conditionals given `(x_0, x_{m + 1})`, the conditional
KL divergence vanishes identically. -/
theorem condKLDiv_periodicIsingDist_causalIsingDist_eq_zero (m : ℕ) (β : ℝ) :
    condKLDiv (periodicIsingDist (m + 2) β) (causalIsingDist (m + 2) β) = 0 := by
  simp only [condKLDiv, interiorCondDist_causalIsingDist_eq_periodicIsingDist,
    discreteKLDiv_self, mul_zero, Finset.sum_const_zero]

/-- **Exact KL Gap of the Causal Model (`D_KL(p* ∥ p_causal) = D_z(p_causal)`)**: the entire
population NLL gap between the periodic Ising model `p*` and the causal Ising model `p_causal`
equals the boundary-marginal KL divergence `D_KL(p*_z ∥ (p_causal)_z)`. -/
theorem discreteKLDiv_periodicIsingDist_causalIsingDist_eq (m : ℕ) (β : ℝ) :
    discreteKLDiv (periodicIsingDist (m + 2) β) (causalIsingDist (m + 2) β) =
      discreteKLDiv (boundaryMarginal (periodicIsingDist (m + 2) β))
        (boundaryMarginal (causalIsingDist (m + 2) β)) := by
  rw [discreteKLDiv_eq_boundary_add_condKLDiv
      (fun x ↦ (periodicIsingDist_pos (m + 2) β x).le)
      (fun x ↦ (causalIsingDist_pos (m + 2) β x).le)
      (fun x _ ↦ causalIsingDist_pos (m + 2) β x),
    condKLDiv_periodicIsingDist_causalIsingDist_eq_zero, add_zero]

/-- Global spin-flip symmetry of `boundaryMarginal` for any spin-flip invariant distribution `p`. -/
theorem boundaryMarginal_flipSpin {m : ℕ} {p : (Fin (m + 2) → Fin 2) → ℝ}
    (hsym : ∀ x, p (flipSpinConfig x) = p x) (a : Fin 2 × Fin 2) :
    boundaryMarginal p (flipSpin a.1, flipSpin a.2) = boundaryMarginal p a := by
  simp only [boundaryMarginal]
  let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
    { toFun := flipSpinConfig, invFun := flipSpinConfig
      left_inv := flipSpinConfig_flipSpinConfig, right_inv := flipSpinConfig_flipSpinConfig }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcfg : boundaryInteriorEquiv m ((flipSpin a.1, flipSpin a.2), e w) =
      flipSpinConfig (boundaryInteriorEquiv m (a, w)) := funext fun i ↦ by
    rw [flipSpinConfig_apply]; dsimp only [boundaryInteriorEquiv, Equiv.coe_fn_mk, e]
    split_ifs <;> simp only [flipSpinConfig_apply]
  rw [hcfg, hsym]

/-- Under any spin-flip invariant probability distribution `p` on `Fin (m + 2) → Fin 2`, both
boundary single-site marginals equal `1 / 2` for every spin `s ∈ Fin 2`. -/
theorem siteZero_and_last_marginal_eq_half {m : ℕ} {p : (Fin (m + 2) → Fin 2) → ℝ}
    (hp : IsProbDist p) (hsym : ∀ x, p (flipSpinConfig x) = p x) (s : Fin 2) :
    (∑ t : Fin 2, boundaryMarginal p (s, t) = 1 / 2) ∧
      (∑ t : Fin 2, boundaryMarginal p (t, s) = 1 / 2) := by
  have htot : ∑ a : Fin 2 × Fin 2, boundaryMarginal p a = 1 := by
    simp only [boundaryMarginal]
    rw [← Fintype.sum_prod_type (f := fun zw ↦ p (boundaryInteriorEquiv m zw)),
      (boundaryInteriorEquiv m).sum_comp, hp.sum_eq_one]
  have hfst : ∑ t : Fin 2, boundaryMarginal p (s, t) = 1 / 2 := by
    have h1 : boundaryMarginal p (flipSpin s, 1) = boundaryMarginal p (s, 0) :=
      boundaryMarginal_flipSpin hsym (s, 0)
    have h0 : boundaryMarginal p (flipSpin s, 0) = boundaryMarginal p (s, 1) :=
      boundaryMarginal_flipSpin hsym (s, 1)
    have hflip : ∑ t : Fin 2, boundaryMarginal p (flipSpin s, t) =
        ∑ t : Fin 2, boundaryMarginal p (s, t) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h1, h0, add_comm]
    have hsum2 : (∑ t : Fin 2, boundaryMarginal p (s, t)) +
        (∑ t : Fin 2, boundaryMarginal p (flipSpin s, t)) = 1 := by
      rw [Fintype.sum_prod_type] at htot
      fin_cases s <;>
        simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          flipSpin_zero, flipSpin_one] at htot ⊢ <;> linarith
    linarith
  have hsnd : ∑ t : Fin 2, boundaryMarginal p (t, s) = 1 / 2 := by
    have h1 : boundaryMarginal p (1, flipSpin s) = boundaryMarginal p (0, s) :=
      boundaryMarginal_flipSpin hsym (0, s)
    have h0 : boundaryMarginal p (0, flipSpin s) = boundaryMarginal p (1, s) :=
      boundaryMarginal_flipSpin hsym (1, s)
    have hflip : ∑ t : Fin 2, boundaryMarginal p (t, flipSpin s) =
        ∑ t : Fin 2, boundaryMarginal p (t, s) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h1, h0, add_comm]
    have hsum2 : (∑ t : Fin 2, boundaryMarginal p (t, s)) +
        (∑ t : Fin 2, boundaryMarginal p (t, flipSpin s)) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm] at htot
      fin_cases s <;>
        simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          flipSpin_zero, flipSpin_one] at htot ⊢ <;> linarith
    linarith
  exact ⟨hfst, hsnd⟩

private lemma boundaryMarginal_le_one {m : ℕ} {p : (Fin (m + 2) → Fin 2) → ℝ}
    (hp : IsProbDist p) (a : Fin 2 × Fin 2) : boundaryMarginal p a ≤ 1 := by
  have htot : ∑ b : Fin 2 × Fin 2, boundaryMarginal p b = 1 := by
    simp only [boundaryMarginal]
    rw [← Fintype.sum_prod_type (f := fun zw ↦ p (boundaryInteriorEquiv m zw)),
      (boundaryInteriorEquiv m).sum_comp, hp.sum_eq_one]
  rw [← htot]
  exact Finset.single_le_sum (f := boundaryMarginal p)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hp.nonneg _) (Finset.mem_univ a)

/-- Product of uniform single-site boundary marginals `(1 / 4)` on `Fin 2 × Fin 2`. -/
noncomputable def uniformBoundaryProd (_a : Fin 2 × Fin 2) : ℝ := 1 / 4

/-- **Boundary Mutual-Information Comparison Identity (`\label{eqn: causal model KL}`)**:
because `p*` and `p_causal` both have uniform single-site marginals `(1/2, 1/2)` at sites `0` and
`m + 1`, the difference between `D_KL(p* ∥ p_causal)` and the boundary mutual information
`I_{p*}(X_0; X_{m + 1}) = D_KL(p*_z ∥ p*_{x_0} ⊗ p*_{x_{m + 1}})` equals
`∑_a p*_z(a) log((1 / 4) / (p_causal)_z(a))`. -/
theorem discreteKLDiv_periodicIsingDist_causalIsingDist_sub_mutualInfo (m : ℕ) (β : ℝ) :
    discreteKLDiv (periodicIsingDist (m + 2) β) (causalIsingDist (m + 2) β) -
        discreteKLDiv (boundaryMarginal (periodicIsingDist (m + 2) β)) uniformBoundaryProd =
      ∑ a : Fin 2 × Fin 2,
        boundaryMarginal (periodicIsingDist (m + 2) β) a *
          Real.log ((1 / 4 : ℝ) / boundaryMarginal (causalIsingDist (m + 2) β) a) := by
  rw [discreteKLDiv_periodicIsingDist_causalIsingDist_eq, discreteKLDiv_eq_sum,
    discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp_pos : 0 < boundaryMarginal (periodicIsingDist (m + 2) β) a :=
    Finset.sum_pos (fun _ _ ↦ periodicIsingDist_pos _ _ _) Finset.univ_nonempty
  have hq_pos : 0 < boundaryMarginal (causalIsingDist (m + 2) β) a :=
    Finset.sum_pos (fun _ _ ↦ causalIsingDist_pos _ _ _) Finset.univ_nonempty
  rw [← mul_sub, ← Real.log_div (div_ne_zero hp_pos.ne' hq_pos.ne')
    (div_ne_zero hp_pos.ne' (by dsimp [uniformBoundaryProd]; norm_num))]
  congr 2; dsimp only [uniformBoundaryProd]; field_simp [hp_pos.ne', hq_pos.ne']

/-- **Canonical `InformationTheory.mutualInfoRV` Bridge**: for any spin-flip invariant probability
distribution `p` on `Fin (m + 2) → Fin 2`, the measure-theoretic mutual information
`mutualInfoRV (fun x ↦ x 0) (fun x ↦ x (Fin.last (m + 1))) hp.toPMF.toMeasure` between boundary
spins `X_0` and `X_{m + 1}` equals `ENNReal.ofReal (discreteKLDiv (boundaryMarginal p)
uniformBoundaryProd)`. -/
theorem mutualInfoRV_boundary_eq_ofReal_discreteKLDiv {m : ℕ}
    {p : (Fin (m + 2) → Fin 2) → ℝ}
    (hp : IsProbDist p) (hsym : ∀ x, p (flipSpinConfig x) = p x) :
    InformationTheory.mutualInfoRV (fun x ↦ x 0) (fun x ↦ x (Fin.last (m + 1)))
        hp.toPMF.toMeasure =
      ENNReal.ofReal (discreteKLDiv (boundaryMarginal p) uniformBoundaryProd) := by
  let P : Measure (Fin (m + 2) → Fin 2) := hp.toPMF.toMeasure
  let f : (Fin (m + 2) → Fin 2) → Fin 2 × Fin 2 := fun x ↦ (x 0, x (Fin.last (m + 1)))
  have hf : Measurable f :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last (m + 1)))
  let ρ : Measure (Fin 2 × Fin 2) := P.map f
  have hprob_ρ : IsProbabilityMeasure ρ :=
    ⟨by simp [ρ, P, Measure.map_apply hf MeasurableSet.univ]⟩
  have hprob_fst : IsProbabilityMeasure ρ.fst :=
    ⟨by simp [Measure.fst_apply MeasurableSet.univ]⟩
  have hprob_snd : IsProbabilityMeasure ρ.snd :=
    ⟨by simp [Measure.snd_apply MeasurableSet.univ]⟩
  have hbm_nn : ∀ a : Fin 2 × Fin 2, 0 ≤ boundaryMarginal p a :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hp.nonneg _
  have hρ_apply : ∀ a : Fin 2 × Fin 2, ρ {a} = ENNReal.ofReal (boundaryMarginal p a) := fun a ↦ by
    rw [Measure.map_apply hf (measurableSet_singleton a), PMF.toMeasure_apply_fintype,
      ← (boundaryInteriorEquiv m).sum_comp, Fintype.sum_prod_type, boundaryMarginal,
      ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hp.nonneg _), Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmem : boundaryInteriorEquiv m (a, w) ∈ f ⁻¹' {a} := by simp [f]
      rw [Set.indicator_of_mem hmem, hp.toPMF_apply]
    · intro b _ hba
      refine Finset.sum_eq_zero fun w _ ↦ Set.indicator_of_notMem (by simp [f, hba]) _
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hρ_real : ∀ a : Fin 2 × Fin 2, ρ.real {a} = boundaryMarginal p a := fun a ↦ by
    rw [Measure.real, hρ_apply a, ENNReal.toReal_ofReal (hbm_nn a)]
  have hfst : ∀ s : Fin 2, ρ.fst {s} = ENNReal.ofReal (1 / 2) := fun s ↦ by
    rw [Measure.fst_apply (measurableSet_singleton s)]
    have hpre : (Prod.fst ⁻¹' ({s} : Set (Fin 2)) : Set (Fin 2 × Fin 2)) =
        {(s, 0)} ∪ {(s, 1)} := by ext ⟨u, v⟩; fin_cases v <;> simp [eq_comm]
    rw [hpre, measure_union (by simp) (measurableSet_singleton _), hρ_apply, hρ_apply,
      ← ENNReal.ofReal_add (hbm_nn _) (hbm_nn _)]
    have hm := (siteZero_and_last_marginal_eq_half hp hsym s).1
    rw [Fin.sum_univ_two] at hm; rw [hm]
  have hsnd : ∀ s : Fin 2, ρ.snd {s} = ENNReal.ofReal (1 / 2) := fun s ↦ by
    rw [Measure.snd_apply (measurableSet_singleton s)]
    have hpre : (Prod.snd ⁻¹' ({s} : Set (Fin 2)) : Set (Fin 2 × Fin 2)) =
        {(0, s)} ∪ {(1, s)} := by ext ⟨u, v⟩; fin_cases u <;> simp [eq_comm]
    rw [hpre, measure_union (by simp) (measurableSet_singleton _), hρ_apply, hρ_apply,
      ← ENNReal.ofReal_add (hbm_nn _) (hbm_nn _)]
    have hm := (siteZero_and_last_marginal_eq_half hp hsym s).2
    rw [Fin.sum_univ_two] at hm; rw [hm]
  have hprod : ∀ a : Fin 2 × Fin 2, (ρ.fst.prod ρ.snd) {a} = ENNReal.ofReal (1 / 4) := by
    rintro ⟨s₁, s₂⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst s₁, hsnd s₂,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hne : ∀ a : Fin 2 × Fin 2, (ρ.fst.prod ρ.snd) {a} ≠ 0 := fun a ↦ by rw [hprod a]; simp
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := ρ) (ν := ρ.fst.prod ρ.snd) hne,
    discreteKLDiv_eq_sum]
  congr 1
  have huniv1 : (ρ.fst.prod ρ.snd).real Set.univ = 1 := by simp [Measure.real]
  have huniv2 : ρ.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv1, huniv2, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod_real : (ρ.fst.prod ρ.snd).real {a} = uniformBoundaryProd a := by
    rw [Measure.real, hprod a, ENNReal.toReal_ofReal (by norm_num), uniformBoundaryProd]
  rw [hρ_real a, hprod_real]

/-- Specialization of `mutualInfoRV_boundary_eq_ofReal_discreteKLDiv` to `periodicIsingDist`:
under the canonical probability measure of `periodicIsingDist (m + 2) β`, the boundary mutual
information `I_{p*}(X_0; X_{m + 1})` equals `ENNReal.ofReal (discreteKLDiv (boundaryMarginal ...)
uniformBoundaryProd)`. -/
theorem mutualInfoRV_boundary_periodicIsingDist (m : ℕ) (β : ℝ) :
    InformationTheory.mutualInfoRV (fun x ↦ x 0) (fun x ↦ x (Fin.last (m + 1)))
        (isProbDist_periodicIsingDist (m + 2) β).toPMF.toMeasure =
      ENNReal.ofReal
        (discreteKLDiv (boundaryMarginal (periodicIsingDist (m + 2) β)) uniformBoundaryProd) :=
  mutualInfoRV_boundary_eq_ofReal_discreteKLDiv (isProbDist_periodicIsingDist (m + 2) β)
    (periodicIsingDist_flipSpinConfig (m + 2) β)

private lemma exp_neg_mul_spinVal_mul (β : ℝ) (s₁ s₂ : Fin 2) :
    Real.exp (-β * (spinVal s₁ * spinVal s₂)) =
      Real.cosh β * (1 + (-Real.tanh β) * (spinVal s₁ * spinVal s₂)) := by
  have hcosh : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, spinVal_zero, spinVal_one,
      Real.tanh_eq_sinh_div_cosh]
  · rw [show -β * (-1 * -1) = -β by ring, ← Real.cosh_sub_sinh]; field_simp [hcosh]; ring
  · rw [show -β * (-1 * 1) = β by ring, ← Real.cosh_add_sinh]; field_simp [hcosh]
  · rw [show -β * (1 * -1) = β by ring, ← Real.cosh_add_sinh]; field_simp [hcosh]
  · rw [show -β * (1 * 1) = -β by ring, ← Real.cosh_sub_sinh]; field_simp [hcosh]; ring

private lemma sum_exp_pathIsingEnergy_boundary (m : ℕ) (β : ℝ) (a : Fin 2 × Fin 2) :
    (∑ w : Fin m → Fin 2, Real.exp (-β * pathIsingEnergy (boundaryInteriorEquiv m (a, w)))) =
      (2 : ℝ) ^ m * (Real.cosh β) ^ (m + 1) *
        (1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal a.2)) := by
  induction m generalizing a with
  | zero =>
    have huniq : Unique (Fin 0 → Fin 2) := inferInstance
    rw [Fintype.sum_unique, pathIsingEnergy_def, Fin.sum_univ_one]
    have h0 : (⟨(0 : Fin (0 + 2 - 1)).1, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(0 : Fin (0 + 2 - 1)).1 + 1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    rw [h0, h1, boundaryInteriorEquiv_zero, boundaryInteriorEquiv_last, exp_neg_mul_spinVal_mul]
    simp
  | succ m ih =>
    let e : (Fin 2 × (Fin m → Fin 2)) ≃ (Fin (m + 1) → Fin 2) := Fin.snocEquiv (fun _ ↦ Fin 2)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (s : Fin 2) (u : Fin m → Fin 2),
        pathIsingEnergy (boundaryInteriorEquiv (m + 1) (a, e (s, u))) =
          pathIsingEnergy (boundaryInteriorEquiv m ((a.1, s), u)) +
            spinVal s * spinVal a.2 := fun s u ↦ by
      have hcast : ∀ q : Fin (m + 2),
          boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨q.1, by omega⟩ =
            boundaryInteriorEquiv m ((a.1, s), u) q := fun q ↦ by
        by_cases hq0 : q.1 = 0
        · rw [show (⟨q.1, _⟩ : Fin (m + 3)) = 0 from Fin.ext hq0,
            show q = 0 from Fin.ext hq0, boundaryInteriorEquiv_zero, boundaryInteriorEquiv_zero]
        · by_cases hqm : q.1 = m + 1
          · have hlast2 : (⟨q.1, by omega⟩ : Fin (m + 3)) =
                ⟨(Fin.last m).1 + 1, by omega⟩ := Fin.ext (by simp [Fin.last, hqm])
            rw [hlast2, boundaryInteriorEquiv_mid,
              show q = Fin.last (m + 1) from Fin.ext (by simp [Fin.last, hqm]),
              boundaryInteriorEquiv_last]
            exact @Fin.snoc_last m (fun _ ↦ Fin 2) s u
          · let j : Fin m := ⟨q.1 - 1, by omega⟩
            have hj1 : (⟨q.1, by omega⟩ : Fin (m + 3)) = ⟨j.castSucc.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            have hj2 : q = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hj1, boundaryInteriorEquiv_mid, hj2, boundaryInteriorEquiv_mid]
            exact @Fin.snoc_castSucc m (fun _ ↦ Fin 2) s u j
      have hsum_split : (∑ i : Fin (m + 1 + 2 - 1),
            spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨i.1, by omega⟩) *
              spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨i.1 + 1, by omega⟩)) =
          (∑ i : Fin (m + 1),
            spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨i.1, by omega⟩) *
              spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨i.1 + 1, by omega⟩)) +
            spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨m + 1, by omega⟩) *
              spinVal (boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨m + 1 + 1, by omega⟩) :=
        Fin.sum_univ_castSucc _
      rw [pathIsingEnergy_def, hsum_split, pathIsingEnergy_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcast ⟨i.1, by omega⟩, hcast ⟨i.1 + 1, by omega⟩]
      · have hlast_s : boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨m + 1, by omega⟩ = s :=
          (hcast ⟨m + 1, by omega⟩).trans (boundaryInteriorEquiv_last (a.1, s) u)
        have hlast_a : boundaryInteriorEquiv (m + 1) (a, e (s, u)) ⟨m + 1 + 1, by omega⟩ = a.2 :=
          boundaryInteriorEquiv_last a (e (s, u))
        rw [hlast_s, hlast_a]
    have hrow : ∀ s : Fin 2,
        (∑ u : Fin m → Fin 2,
          Real.exp (-β * pathIsingEnergy (boundaryInteriorEquiv (m + 1) (a, e (s, u))))) =
        ((2 : ℝ) ^ m * (Real.cosh β) ^ (m + 1) *
          (1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal s))) *
          (Real.cosh β * (1 + (-Real.tanh β) * (spinVal s * spinVal a.2))) := fun s ↦ by
      rw [← ih (a.1, s), ← exp_neg_mul_spinVal_mul β s a.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsplit s u, mul_add, Real.exp_add]
    simp_rw [hrow]; rw [Fin.sum_univ_two]; simp only [spinVal_zero, spinVal_one, pow_succ]; ring

/-- Closed-form partition function of the open-chain 1D Ising model on `m + 2` sites:
`Z_causal(m + 2, β) = 2^(m + 2) * (cosh β)^(m + 1)`. -/
theorem causalIsingPartFun_add_two_eq (m : ℕ) (β : ℝ) :
    causalIsingPartFun (m + 2) β = (2 : ℝ) ^ (m + 2) * (Real.cosh β) ^ (m + 1) := by
  rw [causalIsingPartFun_def, ← (boundaryInteriorEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [sum_exp_pathIsingEnergy_boundary, Fintype.sum_prod_type, Fin.sum_univ_two,
    spinVal_zero, spinVal_one, pow_succ]
  ring

/-- **Exact Boundary Marginal of the Causal 1D Ising Model**: on an open chain of length
`n = m + 2`, the joint marginal of `(X_0, X_{m + 1})` under `causalIsingDist (m + 2) β` equals
`(1 + (-tanh β)^(m + 1) * spinVal(a_1) * spinVal(a_2)) / 4`. -/
theorem boundaryMarginal_causalIsingDist_eq (m : ℕ) (β : ℝ) (a : Fin 2 × Fin 2) :
    boundaryMarginal (causalIsingDist (m + 2) β) a =
      (1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal a.2)) / 4 := by
  rw [boundaryMarginal, Finset.sum_congr rfl fun w _ ↦ causalIsingDist_apply (m + 2) β _,
    ← Finset.sum_div, sum_exp_pathIsingEnergy_boundary, causalIsingPartFun_add_two_eq]
  have hc : (2 : ℝ) ^ m * (Real.cosh β) ^ (m + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (Real.cosh_pos β).ne')
  have hden : (2 : ℝ) ^ (m + 2) * (Real.cosh β) ^ (m + 1) =
      ((2 : ℝ) ^ m * (Real.cosh β) ^ (m + 1)) * 4 := by
    rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ]; ring
  rw [hden, mul_div_mul_left _ _ hc]

private lemma abs_tanh_lt_one (β : ℝ) : |Real.tanh β| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos β),
    div_lt_one (Real.cosh_pos β), abs_lt]
  have h1 : 0 < Real.cosh β + Real.sinh β := by rw [Real.cosh_add_sinh]; exact Real.exp_pos β
  have h2 : 0 < Real.cosh β - Real.sinh β := by rw [Real.cosh_sub_sinh]; exact Real.exp_pos (-β)
  constructor <;> linarith

/-- **Asymptotic Justification of `\label{eqn: causal model KL}`**: as the interior chain length
`m → ∞`, the boundary correlation `(-tanh β)^(m + 1)` under `causalIsingDist (m + 2) β` decays
exponentially to `0`, so `D_KL(p* ∥ p_causal) - I_{p*}(X_0; X_{m + 1}) → 0`. -/
theorem tendsto_discreteKLDiv_periodicIsing_causalIsing_sub_mutualInfo (β : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        discreteKLDiv (periodicIsingDist (m + 2) β) (causalIsingDist (m + 2) β) -
          discreteKLDiv (boundaryMarginal (periodicIsingDist (m + 2) β)) uniformBoundaryProd)
      Filter.atTop (nhds 0) := by
  simp_rw [discreteKLDiv_periodicIsingDist_causalIsingDist_sub_mutualInfo]
  have hr : |-Real.tanh β| < 1 := by rw [abs_neg]; exact abs_tanh_lt_one β
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (-Real.tanh β) ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp (Filter.tendsto_add_atTop_nat 1)
  have hterm : ∀ a : Fin 2 × Fin 2,
      Filter.Tendsto
        (fun m : ℕ ↦
          boundaryMarginal (periodicIsingDist (m + 2) β) a *
            Real.log ((1 / 4 : ℝ) / boundaryMarginal (causalIsingDist (m + 2) β) a))
        Filter.atTop (nhds 0) := fun a ↦ by
    have hu : Filter.Tendsto
        (fun m : ℕ ↦ 1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal a.2))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hpow.mul_const (spinVal a.1 * spinVal a.2))
    have hratio_eq : ∀ m : ℕ,
        (1 / 4 : ℝ) / boundaryMarginal (causalIsingDist (m + 2) β) a =
          (1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal a.2))⁻¹ := fun m ↦ by
      have hpos : 0 < boundaryMarginal (causalIsingDist (m + 2) β) a :=
        Finset.sum_pos (fun _ _ ↦ causalIsingDist_pos _ _ _) Finset.univ_nonempty
      rw [boundaryMarginal_causalIsingDist_eq] at hpos ⊢
      have hden : 1 + (-Real.tanh β) ^ (m + 1) * (spinVal a.1 * spinVal a.2) ≠ 0 := by linarith
      field_simp [hden]
    have hinv : Filter.Tendsto
        (fun m : ℕ ↦ (1 / 4 : ℝ) / boundaryMarginal (causalIsingDist (m + 2) β) a)
        Filter.atTop (nhds 1) := by
      simp_rw [hratio_eq]; simpa using hu.inv₀ one_ne_zero
    have hlog : Filter.Tendsto
        (fun m : ℕ ↦ Real.log ((1 / 4 : ℝ) / boundaryMarginal (causalIsingDist (m + 2) β) a))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    refine squeeze_zero_norm (fun m ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hlog)
    have hp_nn : 0 ≤ boundaryMarginal (periodicIsingDist (m + 2) β) a :=
      Finset.sum_nonneg fun _ _ ↦ (periodicIsingDist_pos _ _ _).le
    rw [norm_mul, Real.norm_of_nonneg hp_nn]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (boundaryMarginal_le_one (isProbDist_periodicIsingDist (m + 2) β) a)
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simpa using ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))

end KLChainRuleCausalityTrap

end Papers.arxiv_2505_06419
