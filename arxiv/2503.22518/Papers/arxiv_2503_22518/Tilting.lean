module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.Lagrange
public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.WeightedSum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Arborescent Path Reduction and Exponential Tilting (`arXiv:2503.22518`)

Formalizes Section 3.3 of Hoogendijk, Kryven, and Versendaal (`arXiv:2503.22518`), developing
the permuted arborescent path lower bound, the exponential tilting objective `φ_j`, its
stationary minimizer `τ_j`, and exponential tilting of the shifted and perturbation lattice
distributions under `GlobalMGFSupportTwo` at any strictly positive `ρ ∈ Δ_m`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.permutedPathArborescence`,
  `Papers.arxiv_2503_22518.treeDerivative_permutedPath`,
  `Papers.arxiv_2503_22518.arborescent_path_lower_bound`:
  permuted path arborescence, exact tree derivative, and path product lower bound for
  `P(T = n)`.
- `Papers.arxiv_2503_22518.tiltingPhi`, `Papers.arxiv_2503_22518.tiltingMinimizer`,
  `Papers.arxiv_2503_22518.tiltedShiftedPMF`, `Papers.arxiv_2503_22518.tiltedPerturbationPMF`,
  `Papers.arxiv_2503_22518.weightedIntConvPMF_tilted_zero`:
  tilting objective `φ_j`, global minimizer `τ_j`, tilted integer distributions with zero
  weighted mean and positive weighted variance, and exact tilting factorization at `0`.

## Source correspondence

`mixing_in_multitype_bps.tex` (`\label{sec:proof}`, Section 3.3):
- Figure 1 (`\label{fig:tree}`, lines 338–350) and `\label{eq:lower_bound_arbo}`–
  `\label{eq:lower_bound_arbo_2}` (lines 330–393): `permutedPathArborescence`,
  `treeDerivative_permutedPath`,
  `coeff_prod_offspringPGF_mul_perturbation_eq_prod_weightedIntConvPMF`,
  `arborescent_path_lower_bound`.
- `\label{eq:tilting_function}`–`\label{eq:lower_bound_2}` (lines 394–459): `tiltingPhi`,
  `hasDerivAt_marginalMGF`, `hasDerivAt_tiltingPhi`, `tendsto_tiltingPhi_atTop`,
  `tendsto_tiltingPhi_atBot`, `exists_tiltingPhi_globalMin`, `tiltingMinimizer`,
  `deriv_tiltingPhi_tiltingMinimizer`, `tiltedShiftedPMF`, `tiltedPerturbationPMF`,
  `hasFiniteThirdMomentPMF_tiltedShiftedPMF`, `hasConsecutiveAtomsPMF_tiltedShiftedPMF`,
  `hasFiniteThirdMomentPMF_tiltedPerturbationPMF`,
  `sum_weights_mul_pmfIntMean_tiltedShiftedPMF_eq_zero`,
  `sum_weights_mul_pmfIntVar_tiltedShiftedPMF_pos`, `weightedIntConvPMF_tilted_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_22518
private lemma stdSimplex_sum_weights {m : ℕ} (p : StdSimplex ℝ (Fin m)) :
    ∑ i : Fin m, p.weights i = 1 :=
  (Finsupp.sum_fintype p.weights (fun _ x ↦ x) (fun _ ↦ rfl)).symm.trans p.total
private lemma hasSum_ofReal_one {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hsum : HasSum f 1) :
    HasSum (fun x ↦ ENNReal.ofReal (f x)) 1 := by
  refine ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp ?_); convert hsum using 1
  · ext x; exact Real.coe_toNNReal (f x) (hf x)
  · rfl

/-! ### 1. Permuted path arborescence and tree derivative -/

section PermutedPath
/-- Current vertex `σ(s)` along a permuted directed path on `Fin m`. -/
def pathCurr {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin (m - 1)) : Fin m :=
  σ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le m 1)⟩
/-- Next vertex `σ(s + 1)` along a permuted directed path on `Fin m`. -/
def pathNext {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin (m - 1)) : Fin m :=
  σ ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩
/-- Terminal vertex `σ(m - 1)` along a permuted directed path on `Fin m`. -/
def pathLast {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) : Fin m :=
  σ ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩

/-- The directed path arborescence `σ(m - 1) → σ(m - 2) → ... → σ(0) → 0` on `{0, 1, ..., m}`
induced by a permutation `σ : Equiv.Perm (Fin m)`. -/
def permutedPathArborescence {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Combinatorics.DirectedArborescence m where
  parent i := let s := σ.symm i
    if hs : s.val = 0 then 0 else ⟨(σ ⟨s.val - 1, by omega⟩).val + 1, by omega⟩
  acyclic i := by
    let step : Fin (m + 1) → Fin (m + 1) := fun v ↦ if hv : v.val = 0 then 0 else
      let s := σ.symm ⟨v.val - 1, by omega⟩
      if hs : s.val = 0 then 0 else ⟨(σ ⟨s.val - 1, by omega⟩).val + 1, by omega⟩
    have hstep_sigma : ∀ s : Fin m, step ⟨(σ s).val + 1, by omega⟩ =
        if hs : s.val = 0 then 0 else ⟨(σ ⟨s.val - 1, by omega⟩).val + 1, by omega⟩ := fun s ↦ by
      have hsub : (⟨(⟨(σ s).val + 1, by omega⟩ : Fin (m + 1)).val - 1, by simp⟩ : Fin m) = σ s :=
        Fin.ext (by simp)
      dsimp only [step]; simp only [show (⟨(σ s).val + 1, by omega⟩ : Fin (m + 1)).val ≠ 0 by simp,
        ↓reduceDIte, hsub, Equiv.symm_apply_apply]
    have hiter : ∀ (k : ℕ) (s : Fin m), k ≤ s.val → Nat.iterate step k ⟨(σ s).val + 1, by omega⟩ =
          ⟨(σ ⟨s.val - k, by omega⟩).val + 1, by omega⟩ := fun k ↦ by
      induction k with
      | zero => intro s _; simp
      | succ k ih =>
        intro s hks; rw [Function.iterate_succ_apply', ih s (by omega), hstep_sigma]
        simp only [show (⟨s.val - k, by omega⟩ : Fin m).val ≠ 0 by dsimp; omega,
          ↓reduceDIte, Nat.sub_sub]
    let s₀ := σ.symm i; refine ⟨s₀.val + 1, by omega, ?_⟩
    have h0 := hiter s₀.val s₀ le_rfl
    rw [show (⟨(σ s₀).val + 1, by omega⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp [s₀])] at h0
    rw [Function.iterate_succ_apply', h0]
    change step ⟨(σ ⟨s₀.val - s₀.val, by omega⟩).val + 1, by omega⟩ = 0; rw [hstep_sigma]; simp

/-- Explicit parent formula for `permutedPathArborescence σ`. -/
theorem permutedPathArborescence_parent_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (permutedPathArborescence σ).parent i = if hs : (σ.symm i).val = 0 then 0
      else ⟨(σ ⟨(σ.symm i).val - 1, by omega⟩).val + 1, by omega⟩ := rfl

/-- Exact evaluation of `Combinatorics.treeDerivative` on the permuted path arborescence
`σ(m - 1) → ... → σ(0) → 0`. -/
theorem treeDerivative_permutedPath {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (σ : Equiv.Perm (Fin m)) (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    Combinatorics.treeDerivative m (permutedPathArborescence σ).parent f =
      MvPowerSeries.pderiv (σ 0) (f 0) * (∏ s : Fin (m - 1),
          MvPowerSeries.pderiv (σ ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩)
            (f ⟨(σ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le m 1)⟩).val + 1,
              Nat.succ_lt_succ (σ _).isLt⟩)) *
        f ⟨(σ ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩).val + 1,
          Nat.succ_lt_succ (σ _).isLt⟩ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.pos m).ne'
  rw [Combinatorics.treeDerivative_def, Fin.prod_univ_succ]
  have hroot : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (permutedPathArborescence σ).parent i = 0) = {σ 0} := by
    ext i; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and,
      permutedPathArborescence_parent_apply, Finset.mem_singleton]
    split_ifs with hs
    · exact ⟨fun _ ↦ (Equiv.symm_apply_eq σ).mp (Fin.ext hs), fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), fun hi ↦ by subst hi; simp at hs⟩
  have hsucc : ∀ j : Fin (m' + 1), (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (permutedPathArborescence σ).parent i = (σ j).succ) =
      if hj : j.val + 1 < m' + 1 then {σ ⟨j.val + 1, hj⟩} else ∅ := fun j ↦ by
    ext i; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and,
      permutedPathArborescence_parent_apply]
    have hpre : (σ.symm i).val ≠ 0 →
        (⟨(σ ⟨(σ.symm i).val - 1, by omega⟩).val + 1, by omega⟩ : Fin (m' + 2)) = (σ j).succ →
        (σ.symm i).val = j.val + 1 := fun _ heq ↦ by
      have hval := congrArg Fin.val (σ.injective (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)) :
        (⟨(σ.symm i).val - 1, by omega⟩ : Fin (m' + 1)) = j)
      dsimp at hval; omega
    split_ifs with h0 hj hj2
    · exact ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp),
        fun hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; simp at h0⟩
    · exact ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), by simp⟩
    · rw [Finset.mem_singleton]
      exact ⟨fun heq ↦ (Equiv.symm_apply_eq σ).mp (Fin.ext (by dsimp; exact hpre h0 heq)),
        by rintro rfl; simp only [Equiv.symm_apply_apply]; rfl⟩
    · exact ⟨fun heq ↦ absurd (hpre h0 heq) (by omega), by simp⟩
  rw [hroot, ← Equiv.prod_comp σ (fun j : Fin (m' + 1) ↦ (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (permutedPathArborescence σ).parent i = j.succ).toList.foldr
      (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j.succ)), Fin.prod_univ_castSucc, ← mul_assoc]
  simp only [Finset.toList_singleton, List.foldr_cons, List.foldr_nil]
  congr 1; · congr 1; exact Finset.prod_congr rfl fun s _ ↦ by rw [hsucc]; simp; rfl
  · rw [hsucc]; simp; rfl

end PermutedPath

/-! ### 2. Size-biased offspring distributions and arborescent path lower bound -/

section ArborescentLowerBound

/-- Marginal mean `∑_{l=0}^∞ l P(X = l)` of a `ℕ`-valued probability mass function `ν`. -/
def marginalMean (ν : PMF ℕ) : ℝ := ∑' l : ℕ, (l : ℝ) * (ν l).toReal

theorem marginalMean_def (ν : PMF ℕ) : marginalMean ν = ∑' l : ℕ, (l : ℝ) * (ν l).toReal := rfl
private lemma summable_pmfNat_mul_exp_of_globalMGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) :
    Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (t * (l : ℝ)) := hμ.1 (fun _ ↦ t) k j
private lemma summable_pmfNat_mul_natCast_mul_exp {ν : PMF ℕ} {t : ℝ}
    (hsum : Summable fun l : ℕ ↦ (ν l).toReal * Real.exp ((t + 1) * (l : ℝ))) :
    Summable fun l : ℕ ↦ (ν l).toReal * (l : ℝ) * Real.exp (t * (l : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hsum
  have hl_le : (l : ℝ) ≤ Real.exp (l : ℝ) := by
    linarith [Real.add_one_le_exp (l : ℝ), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  calc (ν l).toReal * (l : ℝ) * Real.exp (t * (l : ℝ))
      ≤ (ν l).toReal * Real.exp (l : ℝ) * Real.exp (t * (l : ℝ)) := by gcongr
    _ = (ν l).toReal * Real.exp ((t + 1) * (l : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Summability of `l ↦ l * P(X_{k, j} = l)` under `GlobalMGFSupportTwo`. -/
theorem summable_marginalMean_of_globalMGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) :
    Summable fun l : ℕ ↦ (l : ℝ) * (μ k j l).toReal :=
  (summable_pmfNat_mul_natCast_mul_exp (t := 0) (by
    simpa [zero_add, one_mul] using summable_pmfNat_mul_exp_of_globalMGF hμ k j 1)).congr
    fun l ↦ by simp [mul_comm]

/-- Under `GlobalMGFSupportTwo`, every marginal mean `marginalMean (μ k j)` is strictly
positive. -/
theorem marginalMean_pos_of_globalMGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) : 0 < marginalMean (μ k j) := by
  have hle := (summable_marginalMean_of_globalMGF hμ k j).le_tsum 1
    (fun l _ ↦ mul_nonneg (Nat.cast_nonneg l) ENNReal.toReal_nonneg)
  rw [← marginalMean_def] at hle; simp only [Nat.cast_one, one_mul] at hle
  linarith [hμ.2 k j 1 (by decide)]

/-- Total probability mass of the size-biased distribution equals `1` in `ℝ≥0∞`. -/
theorem hasSum_sizeBiased_ennreal {ν : PMF ℕ} (hmean : 0 < marginalMean ν)
    (hsum : Summable fun l : ℕ ↦ (l : ℝ) * (ν l).toReal) : HasSum (fun l : ℕ ↦
      ENNReal.ofReal (((l + 1 : ℕ) : ℝ) * (ν (l + 1)).toReal / marginalMean ν)) 1 := by
  refine hasSum_ofReal_one (fun _ ↦ by positivity) ?_
  have h1 := ((summable_nat_add_iff 1).mpr hsum).hasSum.div_const (marginalMean ν)
  have hnum : (∑' l : ℕ, ((l + 1 : ℕ) : ℝ) * (ν (l + 1)).toReal) = marginalMean ν := by
    rw [marginalMean_def, hsum.tsum_eq_zero_add]; simp
  rwa [hnum, div_self hmean.ne'] at h1

/-- Size-biased marginal distribution `P(Y = l) = (l + 1) P(X = l + 1) / E[X]` associated to a
`ℕ`-valued probability mass function `ν` with finite strictly positive mean. -/
def sizeBiasedMarginalPMF (ν : PMF ℕ) (hmean : 0 < marginalMean ν)
    (hsum : Summable fun l : ℕ ↦ (l : ℝ) * (ν l).toReal) : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal (((l + 1 : ℕ) : ℝ) * (ν (l + 1)).toReal / marginalMean ν),
    hasSum_sizeBiased_ennreal hmean hsum⟩

@[simp, grind =]
theorem sizeBiasedMarginalPMF_apply_toReal (ν : PMF ℕ) (hmean : 0 < marginalMean ν)
    (hsum : Summable fun l : ℕ ↦ (l : ℝ) * (ν l).toReal) (l : ℕ) :
    (sizeBiasedMarginalPMF ν hmean hsum l).toReal =
      ((l + 1 : ℕ) : ℝ) * (ν (l + 1)).toReal / marginalMean ν :=
  ENNReal.toReal_ofReal (by positivity)

/-- `ℕ`-valued perturbation marginal distribution `Y_{k, j}` along the permuted path
`σ(m - 1) → ... → σ(0) → 0`: for `k = σ s` with `s < m - 1` and `j = σ (s + 1)`, `Y_{k, j}` is
the size-biased marginal distribution of `μ k j`; otherwise `Y_{k, j}` equals `μ k j`. -/
def perturbationNatPMF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (hμ : GlobalMGFSupportTwo μ) (σ : Equiv.Perm (Fin m)) (k j : Fin m) : PMF ℕ :=
  let s := σ.symm k
  if hs : s.val < m - 1 then if j = σ ⟨s.val + 1, by omega⟩ then
      sizeBiasedMarginalPMF (μ k j) (marginalMean_pos_of_globalMGF hμ k j)
        (summable_marginalMean_of_globalMGF hμ k j)
    else μ k j
  else μ k j

/-- Shifted `ℤ`-valued distribution `l ↦ (l : ℤ) + s` of a `ℕ`-valued PMF `ν` by offset `s : ℤ`
(used with `s = -1` on the diagonal `k = j` and `s = 0` off the diagonal `k ≠ j`, realizing
`X'_{k, j} = X_{k, j} - δ_{k, j}`). -/
def coordShiftPMF (ν : PMF ℕ) (s : ℤ) : PMF ℤ := ν.map (fun l : ℕ ↦ (l : ℤ) + s)

theorem coordShiftPMF_def (ν : PMF ℕ) (s : ℤ) :
    coordShiftPMF ν s = ν.map (fun l : ℕ ↦ (l : ℤ) + s) := rfl

@[simp, grind =]
theorem coordShiftPMF_apply_toReal (ν : PMF ℕ) (s x : ℤ) :
    (coordShiftPMF ν s x).toReal = if s ≤ x then (ν (x - s).toNat).toReal else 0 := by
  rw [coordShiftPMF_def, PMF.map_apply]; split_ifs with hx
  · rw [tsum_eq_single (x - s).toNat (fun l hl ↦ by simp [show x ≠ (l : ℤ) + s by omega]),
      ← show x = ((x - s).toNat : ℤ) + s by omega]; simp
  · rw [tsum_eq_zero_iff.mpr (fun l ↦ by simp [show x ≠ (l : ℤ) + s by omega]), ENNReal.toReal_zero]

/-- `ℤ`-valued embedding of the perturbation marginal distribution `perturbationNatPMF`. -/
def perturbationMarginalPMF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (hμ : GlobalMGFSupportTwo μ) (σ : Equiv.Perm (Fin m)) (k j : Fin m) : PMF ℤ :=
  coordShiftPMF (perturbationNatPMF μ hμ σ k j) 0
private lemma coeff_toMvPowerSeries_apply {m : ℕ} (j : Fin m) (w : PowerSeries ℝ)
    (α : Fin m →₀ ℕ) : MvPowerSeries.coeff α (w.toMvPowerSeries j) =
      if α = Finsupp.single j (α j) then PowerSeries.coeff (α j) w else 0 := by
  classical
  rw [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.coeff_rename]
  have hu_eq : ∀ u : Unit →₀ ℕ, Finsupp.mapDomain (fun _ : Unit ↦ j) u = α →
      α = Finsupp.single j (α j) ∧ u = Finsupp.single () (α j) := fun u hmap ↦ by
    have hsu : u = Finsupp.single () (u ()) := Finsupp.ext fun x ↦ by cases x; simp
    rw [hsu, Finsupp.mapDomain_single] at hmap
    have hj : u () = α j := by simpa using DFunLike.congr_fun hmap j
    exact ⟨hmap.symm.trans (congrArg (Finsupp.single j) hj), hj ▸ hsu⟩
  split_ifs with hd
  · rw [Finset.sum_eq_single (Finsupp.single () (α j))
      (fun u hu hne ↦ absurd (hu_eq u (by simpa using (Set.Finite.mem_toFinset _).mp hu)).2 hne)
      (fun hnot ↦ absurd (by rw [Set.Finite.mem_toFinset, Set.mem_preimage,
        Set.mem_singleton_iff, Finsupp.mapDomain_single]; exact hd.symm) hnot)]
    exact PowerSeries.coeff_coeToMvPowerSeries (α j)
  · exact Finset.sum_eq_zero fun u hu ↦
      absurd (hu_eq u (by simpa using (Set.Finite.mem_toFinset _).mp hu)).1 hd
private lemma pderiv_toMvPowerSeries_eq {m : ℕ} (j : Fin m) (w : PowerSeries ℝ) :
    MvPowerSeries.pderiv j (w.toMvPowerSeries j) = (PowerSeries.mk fun l : ℕ ↦
      ((l + 1 : ℕ) : ℝ) * PowerSeries.coeff (l + 1) w).toMvPowerSeries j := by
  ext d; rw [MvPowerSeries.coeff_pderiv, coeff_toMvPowerSeries_apply, coeff_toMvPowerSeries_apply,
    show ((d + Finsupp.single j 1 : Fin m →₀ ℕ) j) = d j + 1 by simp]
  have hiff : (d + Finsupp.single j 1 : Fin m →₀ ℕ) = Finsupp.single j (d j + 1) ↔
      d = Finsupp.single j (d j) := by rw [Finsupp.single_add]; exact add_left_inj _
  by_cases hd : d = Finsupp.single j (d j)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hd)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]; simp only [PowerSeries.coeff_mk]; push_cast; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hd (hiff.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hd h).elim), zero_mul]
private lemma pderiv_toMvPowerSeries_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (w : PowerSeries ℝ) : MvPowerSeries.pderiv i (w.toMvPowerSeries j) = 0 := by
  ext d; rw [MvPowerSeries.coeff_pderiv, coeff_toMvPowerSeries_apply, MvPowerSeries.coeff_zero]
  have hne : (d + Finsupp.single i 1 : Fin m →₀ ℕ) ≠
      Finsupp.single j ((d + Finsupp.single i 1 : Fin m →₀ ℕ) j) := fun heq ↦ by
    have hi := DFunLike.congr_fun heq i; simp [hij.symm] at hi
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]
private lemma pderiv_offspringPGF_eq_C_mul_prod {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (hμ : GlobalMGFSupportTwo μ) (k j' : Fin m) :
    MvPowerSeries.pderiv j' (offspringPGF μ k) = MvPowerSeries.C (marginalMean (μ k j')) *
        ∏ j : Fin m, (PowerSeries.mk fun l : ℕ ↦ (if j = j' then sizeBiasedMarginalPMF (μ k j')
            (marginalMean_pos_of_globalMGF hμ k j')
            (summable_marginalMean_of_globalMGF hμ k j') else μ k j) l |>.toReal
          ).toMvPowerSeries j := by
  rw [offspringPGF_eq_prod]; let g : Fin m → MvPowerSeries (Fin m) ℝ :=
    fun j ↦ (PowerSeries.mk fun l : ℕ ↦ (μ k j l).toReal).toMvPowerSeries j
  have hzero : MvPowerSeries.pderiv j' (∏ j ∈ Finset.univ.erase j', g j) = 0 := by
    have hind : ∀ s : Finset (Fin m), j' ∉ s → MvPowerSeries.pderiv j' (∏ j ∈ s, g j) = 0 := by
      intro s; induction s using Finset.induction with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hj'; rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_toMvPowerSeries_of_ne (fun h ↦ hj' (Finset.mem_insert.mpr (Or.inl h))),
          ih (fun h ↦ hj' (Finset.mem_insert_of_mem h))]; simp
    exact hind _ (Finset.notMem_erase j' Finset.univ)
  have hmean_pos := marginalMean_pos_of_globalMGF hμ k j'
  have hderiv_j' : MvPowerSeries.pderiv j' (g j') = MvPowerSeries.C (marginalMean (μ k j')) *
        (PowerSeries.mk fun l : ℕ ↦ (sizeBiasedMarginalPMF (μ k j') hmean_pos
            (summable_marginalMean_of_globalMGF hμ k j') l).toReal).toMvPowerSeries j' := by
    dsimp only [g]; rw [pderiv_toMvPowerSeries_eq]; ext d
    rw [MvPowerSeries.coeff_C_mul, coeff_toMvPowerSeries_apply, coeff_toMvPowerSeries_apply]
    split_ifs with hd
    · simp only [PowerSeries.coeff_mk, sizeBiasedMarginalPMF_apply_toReal]
      field_simp [hmean_pos.ne']
    · simp
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j'), Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, hzero, mul_zero, zero_add, mul_comm, hderiv_j', mul_assoc]
  congr 1; symm; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
  simp only [↓reduceIte]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, g]
private lemma coeff_prod_toMvPowerSeries_univ {m : ℕ} (g : Fin m → PowerSeries ℝ)
    (d : Fin m → ℕ) : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d)
      (∏ j : Fin m, (g j).toMvPowerSeries j) = ∏ j : Fin m, PowerSeries.coeff (d j) (g j) := by
  classical
  have hgen : ∀ (s : Finset (Fin m)) (α : Fin m →₀ ℕ),
      MvPowerSeries.coeff α (∏ j ∈ s, (g j).toMvPowerSeries j) =
        if ∀ j ∉ s, α j = 0 then ∏ j ∈ s, PowerSeries.coeff (α j) (g j) else 0 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro α; simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true,
        forall_true_left, MvPowerSeries.coeff_one]
      by_cases hα : α = 0; · subst hα; simp
      · simp [hα, show ¬ ∀ j : Fin m, α j = 0 from fun h ↦ hα (Finsupp.ext h)]
    | @insert a s ha ih =>
      intro α; rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
      let β₀ : Fin m →₀ ℕ := Finsupp.single a (α a); let γ₀ : Fin m →₀ ℕ := α - β₀
      have hsum0 : β₀ + γ₀ = α := Finsupp.ext fun j ↦ by by_cases hja : j = a <;> simp [hja, β₀, γ₀]
      have hsingle : ∀ p ∈ Finset.antidiagonal α, p ≠ (β₀, γ₀) →
          MvPowerSeries.coeff p.1 ((g a).toMvPowerSeries a) *
            MvPowerSeries.coeff p.2 (∏ j ∈ s, (g j).toMvPowerSeries j) = 0 := by
        intro p hp hne; rw [Finset.mem_antidiagonal] at hp; rw [coeff_toMvPowerSeries_apply, ih p.2]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hp1 : p.1 = β₀ := Finsupp.ext fun j ↦ by
            have h1j := DFunLike.congr_fun h1 j; by_cases hja : j = a
            · subst hja; have hpa := DFunLike.congr_fun hp j
              have hp2j := h2 j ha; simp only [β₀, Finsupp.single_eq_same]; dsimp at hpa; omega
            · simpa only [β₀, Finsupp.single_apply, Ne.symm hja, ↓reduceIte] using h1j
          exact Prod.ext hp1 (add_left_cancel (by rw [hp, hp1, hsum0]))
        all_goals simp
      rw [Finset.sum_eq_single (β₀, γ₀) hsingle (fun hnot ↦
        (hnot (Finset.mem_antidiagonal.mpr hsum0)).elim), coeff_toMvPowerSeries_apply, ih γ₀,
        ite_eq_left_iff.mpr (fun h ↦ (h (by simp [β₀])).elim), show β₀ a = α a by simp [β₀]]
      have hall_iff : (∀ j ∉ insert a s, α j = 0) ↔ (∀ j ∉ s, γ₀ j = 0) :=
        ⟨fun hall j hj ↦ by by_cases hja : j = a <;> simp_all [β₀, γ₀], fun hγ₀ j hj ↦ by
          simp only [Finset.mem_insert, not_or] at hj; simpa [β₀, γ₀, hj.1] using hγ₀ j hj.2⟩
      by_cases hall : ∀ j ∉ insert a s, α j = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (hall_iff.mp hall)).elim), Finset.prod_insert ha]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
          simp [β₀, γ₀, show j ≠ a from fun h ↦ ha (h ▸ hj)])
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hall h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hall (hall_iff.mpr h)).elim), mul_zero]
  simpa using hgen Finset.univ (Finsupp.equivFunOnFinite.symm d)
private noncomputable def localIntAdd (p q : PMF ℤ) : PMF ℤ := p.bind fun x ↦ q.map fun y ↦ x + y
private lemma localIntAdd_apply_toReal (p q : PMF ℤ) (z : ℤ) :
    (localIntAdd p q z).toReal = ∑' x : ℤ, (p x).toReal * (q (z - x)).toReal := by
  rw [localIntAdd, PMF.bind_apply]
  simp_rw [show ∀ x : ℤ, p x * (q.map fun y ↦ x + y) z = p x * q (z - x) from fun x ↦ by
    rw [PMF.map_apply, tsum_eq_single (z - x) (fun y hy ↦ by simp [show z ≠ x + y by omega])]; simp]
  rw [ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (p.apply_ne_top x) (q.apply_ne_top (z - x))]
  exact tsum_congr fun _ ↦ ENNReal.toReal_mul
private lemma charFun_localIntAdd (p q : PMF ℤ) (t : ℝ) :
    charFun ((localIntAdd p q).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t *
        charFun (q.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t := by
  have hcast : Measurable (fun x : ℤ ↦ (x : ℝ)) := measurable_of_countable _
  have hadd : Measurable (fun pair : ℤ × ℤ ↦ pair.1 + pair.2) := measurable_of_countable _
  have hmeas_eq : (localIntAdd p q).toMeasure =
      (p.toMeasure.prod q.toMeasure).map (fun pair : ℤ × ℤ ↦ pair.1 + pair.2) := by
    refine MeasureTheory.Measure.ext_of_singleton fun z ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
      Measure.map_apply hadd (measurableSet_singleton z),
      MeasureTheory.Measure.prod_apply (hadd (measurableSet_singleton z)),
      localIntAdd, PMF.bind_apply, MeasureTheory.lintegral_countable']; refine tsum_congr fun x ↦ ?_
    rw [mul_comm (p x), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]; congr 1
    rw [PMF.toMeasure_apply q _, PMF.map_apply]
    · exact tsum_congr fun y ↦ by by_cases hy : x + y = z <;> simp_all [eq_comm]
    · exact measurable_of_countable (Prod.mk x) (hadd (measurableSet_singleton z))
  rw [hmeas_eq, Measure.map_map hcast hadd, charFun_apply_real, charFun_apply_real,
    charFun_apply_real, integral_map (hcast.comp hadd).aemeasurable (by fun_prop),
    integral_map hcast.aemeasurable (by fun_prop), integral_map hcast.aemeasurable (by fun_prop)]
  simp only [Function.comp_def]
  rw [MeasureTheory.integral_prod _ ((integrable_const (1 : ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun pair ↦ by
      rw [show (t : ℂ) * (((pair.1 + pair.2 : ℤ) : ℝ) : ℂ) * Complex.I =
        ((t * ((pair.1 + pair.2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]))]
  simp_rw [show ∀ x : ℤ, (fun y : ℤ ↦ Complex.exp ((t : ℂ) * (((x + y : ℤ) : ℝ) : ℂ) * Complex.I)) =
    fun y : ℤ ↦ Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * ((y : ℝ) : ℂ) * Complex.I) from fun x ↦ funext fun y ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_mul_const]
private noncomputable def localIntFinProd : {m : ℕ} → (Fin m → PMF ℤ) → PMF ℤ
  | 0, _ => PMF.pure 0
  | m + 1, f => localIntAdd (localIntFinProd (fun k : Fin m ↦ f k.castSucc)) (f (Fin.last m))
private lemma charFun_localIntFinProd {m : ℕ} (f : Fin m → PMF ℤ) (t : ℝ) :
    charFun ((localIntFinProd f).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      ∏ k : Fin m, charFun ((f k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t := by
  induction m with
  | zero => rw [localIntFinProd, charFun_apply_real,
      integral_map (measurable_of_countable _).aemeasurable (by fun_prop), PMF.toMeasure_pure]; simp
  | succ m ih => rw [localIntFinProd, charFun_localIntAdd, ih, Fin.prod_univ_castSucc]
private noncomputable def localWeightedIntConvPMF {m : ℕ} (μ ν : Fin m → PMF ℤ)
    (n : Fin m → ℕ) : PMF ℤ := let e := Fintype.equivFin (Σ k : Fin m, Fin (n k))
  localIntAdd (localIntFinProd (fun i : Fin (Fintype.card (Σ k : Fin m, Fin (n k))) ↦
    μ (e.symm i).1)) (localIntFinProd ν)
private lemma weightedIntConvPMF_eq_localWeightedIntConvPMF {m : ℕ}
    (μ ν : Fin m → PMF ℤ) (n : Fin m → ℕ) :
    ProbabilityTheory.weightedIntConvPMF μ ν n = localWeightedIntConvPMF μ ν n := by
  ext z; let e := Fintype.equivFin (Σ k : Fin m, Fin (n k))
  have hchar : ∀ t : ℝ,
      charFun ((ProbabilityTheory.weightedIntConvPMF μ ν n).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
        charFun ((localWeightedIntConvPMF μ ν n).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t := by
    intro t; rw [ProbabilityTheory.charFun_weightedIntConvPMF, localWeightedIntConvPMF,
      charFun_localIntAdd, charFun_localIntFinProd, charFun_localIntFinProd]; congr 1
    rw [Fintype.prod_equiv e.symm (fun i ↦ charFun ((μ (e.symm i).1).toMeasure.map
        (fun x : ℤ ↦ (x : ℝ))) t) (fun p : Σ k : Fin m, Fin (n k) ↦
        charFun ((μ p.1).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t) (fun _ ↦ rfl), Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun k _ ↦ by simp
  have h1 := ProbabilityTheory.ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun
    (ProbabilityTheory.weightedIntConvPMF μ ν n).toMeasure measurable_id z
  have h2 := ProbabilityTheory.ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun
    (localWeightedIntConvPMF μ ν n).toMeasure measurable_id z
  have hset : {ω : ℤ | ω = z} = ({z} : Set ℤ) := by ext x; simp
  simp only [id_eq, hset, measureReal_def, PMF.toMeasure_apply_singleton _ z
    (measurableSet_singleton z)] at h1 h2
  refine (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top (ProbabilityTheory.weightedIntConvPMF μ ν n) z)
    (PMF.apply_ne_top (localWeightedIntConvPMF μ ν n) z)).mp (Complex.ofReal_injective ?_)
  rw [h1, h2]; congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ congrArg _ (hchar t)
private lemma localIntAdd_shift_powerSeries (p q : PowerSeries ℝ) (s₁ s₂ : ℤ) (P Q : PMF ℤ)
    (hP : ∀ z : ℤ, (P z).toReal = if s₁ ≤ z then PowerSeries.coeff (z - s₁).toNat p else 0)
    (hQ : ∀ z : ℤ, (Q z).toReal = if s₂ ≤ z then PowerSeries.coeff (z - s₂).toNat q else 0)
    (z : ℤ) : (localIntAdd P Q z).toReal =
      if s₁ + s₂ ≤ z then PowerSeries.coeff (z - (s₁ + s₂)).toNat (p * q) else 0 := by
  rw [localIntAdd_apply_toReal]; split_ifs with hz
  · set n : ℕ := (z - (s₁ + s₂)).toNat with hn; rw [PowerSeries.coeff_mul]
    have htsum : (∑' x : ℤ, (P x).toReal * (Q (z - x)).toReal) =
        ∑ x ∈ (Finset.range (n + 1)).image (fun a : ℕ ↦ s₁ + (a : ℤ)),
          (P x).toReal * (Q (z - x)).toReal := by
      refine tsum_eq_sum fun x hx ↦ ?_; rw [hP x, hQ (z - x)]; split_ifs with h1 h2
      · exact False.elim (hx (Finset.mem_image.mpr
          ⟨(x - s₁).toNat, Finset.mem_range.mpr (by rw [hn]; omega), by omega⟩))
      all_goals simp
    rw [htsum, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_bij (fun a _ ↦ (a, n - a))
      (fun a ha ↦ Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp ha; omega))
      (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1)
      (fun ab hab ↦ ⟨ab.1, Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hab; omega),
        by have := Finset.mem_antidiagonal.mp hab; exact Prod.ext rfl (by dsimp; omega)⟩)
      (fun a ha ↦ ?_)
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); rw [hP, hQ]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega : s₁ ≤ s₁ + (a : ℤ))).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (by rw [hn] at ha_le; omega : s₂ ≤ z - (s₁ + (a : ℤ)))).elim),
      show (s₁ + (a : ℤ) - s₁).toNat = a by omega,
      show z - (s₁ + (a : ℤ)) - s₂ = ((n - a : ℕ) : ℤ) by rw [hn]; omega, Int.toNat_natCast]
  · rw [show (fun x : ℤ ↦ (P x).toReal * (Q (z - x)).toReal) = fun _ ↦ 0 from funext fun x ↦ by
      rw [hP x, hQ (z - x)]; split_ifs with h1 h2; · exfalso; linarith
      all_goals simp, tsum_zero]
private lemma localIntFinProd_shift_apply :
    ∀ {m : ℕ} (P : Fin m → PMF ℤ) (g : Fin m → PowerSeries ℝ) (s : Fin m → ℤ),
      (∀ k z, (P k z).toReal = if s k ≤ z then PowerSeries.coeff (z - s k).toNat (g k) else 0) →
      ∀ z : ℤ, (localIntFinProd P z).toReal = if ∑ k : Fin m, s k ≤ z then
            PowerSeries.coeff (z - ∑ k : Fin m, s k).toNat (∏ k : Fin m, g k) else 0
  | 0, _, _, _, _, z => by
    simp only [localIntFinProd, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
      sub_zero, PowerSeries.coeff_one]; by_cases hz : z = 0; · subst hz; simp
    · rw [show (PMF.pure (0 : ℤ) z).toReal = 0 by simp [PMF.pure_apply, hz]]
      split_ifs with hle; · have := Int.toNat_of_nonneg hle; omega
      all_goals rfl
  | m + 1, P, g, s, hP, z => by
    rw [localIntFinProd, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    exact localIntAdd_shift_powerSeries _ _ (∑ k : Fin m, s k.castSucc) (s (Fin.last m)) _ _
      (localIntFinProd_shift_apply (fun k ↦ P k.castSucc) (fun k ↦ g k.castSucc)
        (fun k ↦ s k.castSucc) (fun k ↦ hP k.castSucc)) (hP (Fin.last m)) z
private lemma prod_equiv_sigma_fst {m : ℕ} {M : Type*} [CommMonoid M] (d : Fin m → ℕ)
    (f : Fin m → M) : (∏ i : Fin (Fintype.card (Σ k : Fin m, Fin (d k))),
      f ((Fintype.equivFin (Σ k : Fin m, Fin (d k))).symm i).1) = ∏ k : Fin m, f k ^ (d k) := by
  rw [Fintype.prod_equiv (Fintype.equivFin (Σ k : Fin m, Fin (d k))).symm
    (fun i ↦ f ((Fintype.equivFin (Σ k : Fin m, Fin (d k))).symm i).1)
    (fun p : Σ k : Fin m, Fin (d k) ↦ f p.1) (fun _ ↦ rfl), Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun k _ ↦ by simp
private lemma weightedIntConvPMF_coordShift_zero {m : ℕ} (f g : Fin m → PMF ℕ)
    (j : Fin m) (d : Fin m → ℕ) :
    (ProbabilityTheory.weightedIntConvPMF (fun k ↦ coordShiftPMF (f k) (if k = j then -1 else 0))
      (fun k ↦ coordShiftPMF (g k) 0) d 0).toReal =
      PowerSeries.coeff (d j) ((∏ k : Fin m, (PowerSeries.mk fun l ↦ (f k l).toReal) ^ (d k)) *
          (∏ k : Fin m, PowerSeries.mk fun l ↦ (g k l).toReal)) := by
  rw [weightedIntConvPMF_eq_localWeightedIntConvPMF, localWeightedIntConvPMF]
  let e := Fintype.equivFin (Σ k : Fin m, Fin (d k))
  have h1 := localIntFinProd_shift_apply
    (fun i ↦ coordShiftPMF (f (e.symm i).1) (if (e.symm i).1 = j then -1 else 0))
    (fun i ↦ PowerSeries.mk fun l ↦ (f (e.symm i).1 l).toReal)
    (fun i ↦ if (e.symm i).1 = j then (-1 : ℤ) else 0)
    (fun _ z ↦ by rw [coordShiftPMF_apply_toReal]; split_ifs <;> simp [PowerSeries.coeff_mk])
  have h2 := localIntFinProd_shift_apply (fun k ↦ coordShiftPMF (g k) 0)
    (fun k ↦ PowerSeries.mk fun l ↦ (g k l).toReal) (fun _ ↦ 0)
    (fun k z ↦ by rw [coordShiftPMF_apply_toReal]; split_ifs <;> simp [PowerSeries.coeff_mk])
  have hsum_s : (∑ i : Fin (Fintype.card (Σ k : Fin m, Fin (d k))),
      if (e.symm i).1 = j then (-1 : ℤ) else 0) = -(d j : ℤ) := by
    rw [Fintype.sum_equiv e.symm (fun i ↦ if (e.symm i).1 = j then (-1 : ℤ) else 0)
      (fun p : Σ k : Fin m, Fin (d k) ↦ if p.1 = j then (-1 : ℤ) else 0) (fun _ ↦ rfl),
      Fintype.sum_sigma, Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  rw [localIntAdd_shift_powerSeries _ _ _ _ _ _ h1 h2 0,
    prod_equiv_sigma_fst d (fun k ↦ PowerSeries.mk fun l ↦ (f k l).toReal)]
  simp only [Finset.sum_const_zero, add_zero, hsum_s, sub_neg_eq_add, zero_add]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))).elim),
    Int.toNat_natCast]
private lemma coeff_prod_gen_eq_prod_weightedIntConvPMF {m : ℕ}
    (f g : Fin m → Fin m → PMF ℕ) (d : Fin m → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d) ((∏ k : Fin m, (∏ j : Fin m,
          (PowerSeries.mk fun l : ℕ ↦ (f k j l).toReal).toMvPowerSeries j) ^ (d k)) *
        (∏ k : Fin m, ∏ j : Fin m,
          (PowerSeries.mk fun l : ℕ ↦ (g k j l).toReal).toMvPowerSeries j)) =
      ∏ j : Fin m, (ProbabilityTheory.weightedIntConvPMF
          (fun k ↦ coordShiftPMF (f k j) (if k = j then -1 else 0))
          (fun k ↦ coordShiftPMF (g k j) 0) d 0).toReal := by
  let F : Fin m → Fin m → PowerSeries ℝ := fun k j ↦ PowerSeries.mk fun l ↦ (f k j l).toReal
  let G : Fin m → Fin m → PowerSeries ℝ := fun k j ↦ PowerSeries.mk fun l ↦ (g k j l).toReal
  have hcomb : (∏ k : Fin m, (∏ j : Fin m, (F k j).toMvPowerSeries j) ^ (d k)) *
        (∏ k : Fin m, ∏ j : Fin m, (G k j).toMvPowerSeries j) =
      ∏ j : Fin m, ((∏ k : Fin m, F k j ^ (d k)) * (∏ k : Fin m, G k j)).toMvPowerSeries j := by
    rw [show (∏ k : Fin m, (∏ j : Fin m, (F k j).toMvPowerSeries j) ^ (d k)) =
      ∏ j : Fin m, ∏ k : Fin m, ((F k j).toMvPowerSeries j) ^ (d k) by
        simp_rw [← Finset.prod_pow]; exact Finset.prod_comm,
      Finset.prod_comm (f := fun k j ↦ (G k j).toMvPowerSeries j), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [map_mul, map_prod, map_prod]
    exact congrArg (· * _) (Finset.prod_congr rfl fun k _ ↦ by rw [map_pow])
  change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d)
    ((∏ k : Fin m, (∏ j : Fin m, (F k j).toMvPowerSeries j) ^ (d k)) *
      (∏ k : Fin m, ∏ j : Fin m, (G k j).toMvPowerSeries j)) = _
  rw [hcomb, coeff_prod_toMvPowerSeries_univ]; exact Finset.prod_congr rfl fun j _ ↦
    (weightedIntConvPMF_coordShift_zero (fun k ↦ f k j) (fun k ↦ g k j) j d).symm

/-- Exact coefficient identity expressing the `d`-th coefficient of the product of offspring PGFs
and path-perturbation PGFs as the coordinate-wise product of zero-atom probabilities of
`weightedIntConvPMF`. -/
theorem coeff_prod_offspringPGF_mul_perturbation_eq_prod_weightedIntConvPMF {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (hμ : GlobalMGFSupportTwo μ)
    (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d) ((∏ k : Fin m, offspringPGF μ k ^ (d k)) *
        (∏ k : Fin m, ∏ j : Fin m, (PowerSeries.mk fun l : ℕ ↦
          (perturbationNatPMF μ hμ σ k j l).toReal).toMvPowerSeries j)) = ∏ j : Fin m,
      (ProbabilityTheory.weightedIntConvPMF (fun k ↦ coordShiftPMF (μ k j) (if k = j then -1 else
        0))
        (fun k ↦ perturbationMarginalPMF μ hμ σ k j) d 0).toReal := by
  simp_rw [offspringPGF_eq_prod, perturbationMarginalPMF]
  generalize perturbationNatPMF μ hμ σ = P; exact coeff_prod_gen_eq_prod_weightedIntConvPMF μ P d
private lemma mvPowerSeries_coeff_nonneg_of_mul {m : ℕ} {f g : MvPowerSeries (Fin m) ℝ}
    (hf : ∀ α, 0 ≤ MvPowerSeries.coeff α f) (hg : ∀ α, 0 ≤ MvPowerSeries.coeff α g)
    (α : Fin m →₀ ℕ) : 0 ≤ MvPowerSeries.coeff α (f * g) := by
  classical
  rw [MvPowerSeries.coeff_mul]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hf _) (hg _)
private lemma mvPowerSeries_coeff_nonneg_of_pow {m : ℕ} {f : MvPowerSeries (Fin m) ℝ}
    (hf : ∀ α, 0 ≤ MvPowerSeries.coeff α f) :
    ∀ (k : ℕ) (α : Fin m →₀ ℕ), 0 ≤ MvPowerSeries.coeff α (f ^ k)
  | 0, α => by rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> norm_num
  | k + 1, α =>
    pow_succ f k ▸ mvPowerSeries_coeff_nonneg_of_mul (mvPowerSeries_coeff_nonneg_of_pow hf k) hf α
private lemma mvPowerSeries_coeff_nonneg_of_foldr_pderiv {m : ℕ} (l : List (Fin m))
    {f : MvPowerSeries (Fin m) ℝ} (hf : ∀ α, 0 ≤ MvPowerSeries.coeff α f) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) f) := by
  induction l generalizing α with
  | nil => exact hf α
  | cons i l ih =>
    rw [List.foldr_cons, MvPowerSeries.coeff_pderiv]; exact mul_nonneg (ih _) (by positivity)
private lemma mvPowerSeries_coeff_nonneg_of_finset_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m) ℝ) (hf : ∀ i α, 0 ≤ MvPowerSeries.coeff α (f i))
    (α : Fin m →₀ ℕ) : 0 ≤ MvPowerSeries.coeff α (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty => rw [Finset.prod_empty, MvPowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; exact mvPowerSeries_coeff_nonneg_of_mul (hf a) ih α
private lemma treeDerivative_permutedPath_eval {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ) (p : StdSimplex ℝ (Fin m)) (σ : Equiv.Perm (Fin m))
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) (g : Fin m → Fin m → PMF ℕ)
    (hg_step : ∀ s : Fin (m - 1),
      MvPowerSeries.pderiv (pathNext σ s) (offspringPGF μ (pathCurr σ s)) =
        MvPowerSeries.C (marginalMean (μ (pathCurr σ s) (pathNext σ s))) * ∏ j : Fin m,
          (PowerSeries.mk fun l : ℕ ↦ (g (pathCurr σ s) j l).toReal).toMvPowerSeries j)
    (hg_last : ∀ j : Fin m, g (pathLast σ) j = μ (pathLast σ) j) :
    Combinatorics.treeDerivative m (permutedPathArborescence σ).parent
      (Fin.cons (∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k)
        (fun i ↦ offspringPGF μ i ^ (n i))) = MvPowerSeries.C (p.weights (σ 0) *
          (∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ)) *
          (∏ s : Fin (m - 1), marginalMean (μ (pathCurr σ s) (pathNext σ s)))) *
        ((∏ k : Fin m, offspringPGF μ k ^ (n k - 1)) * (∏ k : Fin m, ∏ j : Fin m,
          (PowerSeries.mk fun l : ℕ ↦ (g k j l).toReal).toMvPowerSeries j)) := by
  have hm0 : m ≠ 0 := (NeZero.pos m).ne'; let f : Fin (m + 1) → MvPowerSeries (Fin m) ℝ :=
    Fin.cons (∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k)
      (fun i ↦ offspringPGF μ i ^ (n i))
  let P_g : Fin m → MvPowerSeries (Fin m) ℝ := fun k ↦
    ∏ j : Fin m, (PowerSeries.mk fun l : ℕ ↦ (g k j l).toReal).toMvPowerSeries j
  have hf0_deriv : MvPowerSeries.pderiv (σ 0) (f 0) = MvPowerSeries.C (p.weights (σ 0)) := by
    dsimp only [f]; rw [Fin.cons_zero, map_sum, Finset.sum_eq_single (σ 0)]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_C,
        MvPowerSeries.pderiv_X_self]; ring
    · intro k _ hk; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_C,
        MvPowerSeries.pderiv_X_of_ne hk]; ring
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hfs_deriv : ∀ s : Fin (m - 1), MvPowerSeries.pderiv (pathNext σ s)
        (f ⟨(pathCurr σ s).val + 1, Nat.succ_lt_succ (pathCurr σ s).isLt⟩) =
      MvPowerSeries.C ((n (pathCurr σ s) : ℝ) * marginalMean (μ (pathCurr σ s) (pathNext σ s))) *
        (offspringPGF μ (pathCurr σ s) ^ (n (pathCurr σ s) - 1) * P_g (pathCurr σ s)) := fun s ↦ by
    set k := pathCurr σ s; change MvPowerSeries.pderiv (pathNext σ s) (offspringPGF μ k ^ (n k)) = _
    rw [MvPowerSeries.pderiv_pow, hg_step s,
      show ((n k : ℕ) : MvPowerSeries (Fin m) ℝ) = MvPowerSeries.C (n k : ℝ) by ext d; simp,
      map_mul]; ring
  have hflast : f ⟨(pathLast σ).val + 1, Nat.succ_lt_succ (pathLast σ).isLt⟩ =
        offspringPGF μ (pathLast σ) ^ (n (pathLast σ) - 1) * P_g (pathLast σ) := by
    set k := pathLast σ; change offspringPGF μ k ^ (n k) = _
    rw [show n k = (n k - 1) + 1 from (Nat.sub_add_cancel (hn k)).symm, pow_succ,
      offspringPGF_eq_prod]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [hg_last j])
  have hsplit_sigma : ∀ (h : Fin m → MvPowerSeries (Fin m) ℝ),
      (∏ s : Fin (m - 1), h (pathCurr σ s)) * h (pathLast σ) = ∏ k : Fin m, h k := fun h ↦ by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [← Equiv.prod_comp σ h, Fin.prod_univ_castSucc (f := fun i : Fin (m' + 1) ↦ h (σ i))]; rfl
  change Combinatorics.treeDerivative m (permutedPathArborescence σ).parent f = _
  rw [treeDerivative_permutedPath, hf0_deriv]
  change _ * (∏ s : Fin (m - 1), MvPowerSeries.pderiv (pathNext σ s)
      (f ⟨(pathCurr σ s).val + 1, Nat.succ_lt_succ (pathCurr σ s).isLt⟩)) *
    f ⟨(pathLast σ).val + 1, Nat.succ_lt_succ (pathLast σ).isLt⟩ = _
  simp_rw [hfs_deriv, map_mul]
  rw [hflast, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← map_mul, ← map_mul, show ∀ c₀ c₁ c₂ a₁ a₂ b₁ b₂ : MvPowerSeries (Fin m) ℝ,
      c₀ * ((c₁ * c₂) * (a₁ * b₁)) * (a₂ * b₂) = (c₀ * c₁ * c₂) * ((a₁ * a₂) * (b₁ * b₂)) from
      fun _ _ _ _ _ _ _ ↦ by ring,
    hsplit_sigma (fun k ↦ offspringPGF μ k ^ (n k - 1)), hsplit_sigma P_g,
    ← map_prod, ← map_prod, ← map_mul, ← map_mul]

/-- **Arborescent path lower bound.** Dropping all directed arborescences other than
`permutedPathArborescence σ` in `mul_totalProgenyProb_eq_sum_arborescence` yields a lower bound on
`totalProgenyProb μ p n` in terms of `p.weights (σ 0) / n (σ ⟨m - 1, _⟩)`, the path product of
marginal means, and the coordinate-wise zero-atom probabilities of `weightedIntConvPMF`. -/
theorem arborescent_path_lower_bound {m : ℕ} [NeZero m] (μ : Fin m → Fin m → PMF ℕ)
    (hμ : GlobalMGFSupportTwo μ) (p : StdSimplex ℝ (Fin m))
    (σ : Equiv.Perm (Fin m)) (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (p.weights (σ 0) / (n (σ ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩) : ℝ)) *
      (∏ s : Fin (m - 1), marginalMean (μ (σ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le m 1)⟩)
            (σ ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩))) *
      (∏ j : Fin m, (ProbabilityTheory.weightedIntConvPMF
          (fun k ↦ coordShiftPMF (μ k j) (if k = j then -1 else 0))
          (fun k ↦ perturbationMarginalPMF μ hμ σ k j)
          (fun k ↦ n k - 1) 0).toReal) ≤ totalProgenyProb μ p n := by
  have hm0 : m ≠ 0 := (NeZero.pos m).ne'; let f : Fin (m + 1) → MvPowerSeries (Fin m) ℝ :=
    Fin.cons (∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k)
      (fun i ↦ offspringPGF μ i ^ (n i))
  let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hf_nonneg : ∀ (r : Fin (m + 1)) (β : Fin m →₀ ℕ), 0 ≤ MvPowerSeries.coeff β (f r) :=
    Fin.cases (fun β ↦ by
      dsimp only [f]; rw [Fin.cons_zero, map_sum]; refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [MvPowerSeries.coeff_C_mul]; refine mul_nonneg (p.weights_nonneg k) ?_
      rw [MvPowerSeries.coeff_X]; split_ifs <;> norm_num) fun i β ↦ by
      dsimp only [f]; rw [Fin.cons_succ]; exact mvPowerSeries_coeff_nonneg_of_pow
        (fun γ ↦ by rw [coeff_offspringPGF]; exact ENNReal.toReal_nonneg) (n i) β
  have hsingle_le : MvPowerSeries.coeff α
        (Combinatorics.treeDerivative m (permutedPathArborescence σ).parent f) ≤
      (∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ p n := by
    rw [mul_totalProgenyProb_eq_sum_arborescence μ (fun i j ↦ hμ.2 i j 0 (by decide)) p n hn,
      map_sum]
    refine Finset.single_le_sum (f := fun T : Combinatorics.DirectedArborescence m ↦
        MvPowerSeries.coeff α (Combinatorics.treeDerivative m T.parent f))
      (fun T _ ↦ ?_) (Finset.mem_univ (permutedPathArborescence σ))
    rw [Combinatorics.treeDerivative_def]; exact mvPowerSeries_coeff_nonneg_of_finset_prod
      Finset.univ _ (fun r γ ↦ mvPowerSeries_coeff_nonneg_of_foldr_pderiv _ (hf_nonneg r) γ) α
  have htree_eval := treeDerivative_permutedPath_eval μ p σ n hn (perturbationNatPMF μ hμ σ)
    (fun s ↦ by
      rw [pderiv_offspringPGF_eq_C_mul_prod μ hμ (pathCurr σ s) (pathNext σ s)]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      dsimp only [perturbationNatPMF, pathCurr, pathNext]
      simp only [Equiv.symm_apply_apply, s.isLt, ↓reduceDIte]
      by_cases hj : j = σ ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩
      · subst hj; rfl
      · simp only [hj, ↓reduceIte])
    (fun j ↦ by dsimp only [perturbationNatPMF, pathLast]; simp)
  change MvPowerSeries.coeff α (Combinatorics.treeDerivative m (permutedPathArborescence σ).parent
        (Fin.cons (∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k)
          (fun i ↦ offspringPGF μ i ^ (n i)))) ≤ _ at hsingle_le
  rw [htree_eval, MvPowerSeries.coeff_C_mul,
    show α = Finsupp.equivFunOnFinite.symm (fun k ↦ n k - 1) by ext k; simp [α],
    coeff_prod_offspringPGF_mul_perturbation_eq_prod_weightedIntConvPMF] at hsingle_le
  have hprod_n_eq : (∏ i : Fin m, (n i : ℝ)) =
        (∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ)) * (n (pathLast σ) : ℝ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [← Equiv.prod_comp σ (fun i : Fin (m' + 1) ↦ (n i : ℝ)),
      Fin.prod_univ_castSucc (f := fun i : Fin (m' + 1) ↦ (n (σ i) : ℝ))]; rfl
  have hlast_pos : 0 < (n (pathLast σ) : ℝ) := Nat.cast_pos.mpr (by have := hn (pathLast σ); omega)
  have hprefix_pos : 0 < ∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ) :=
    Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (by have := hn (pathCurr σ s); omega)
  rw [hprod_n_eq] at hsingle_le
  have hlast_def : pathLast σ = σ ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ := rfl
  rw [← hlast_def]
  refine le_of_mul_le_mul_left ?_ (mul_pos hprefix_pos hlast_pos)
  calc (∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ)) * (n (pathLast σ) : ℝ) *
        ((p.weights (σ 0) / (n (pathLast σ) : ℝ)) *
          (∏ s : Fin (m - 1), marginalMean (μ (pathCurr σ s) (pathNext σ s))) *
          (∏ j : Fin m, (ProbabilityTheory.weightedIntConvPMF
            (fun k ↦ coordShiftPMF (μ k j) (if k = j then -1 else 0))
            (fun k ↦ perturbationMarginalPMF μ hμ σ k j)
            (fun k ↦ n k - 1) 0).toReal))
      = ((p.weights (σ 0) * ∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ)) *
          ∏ s : Fin (m - 1), marginalMean (μ (pathCurr σ s) (pathNext σ s))) *
        ∏ j : Fin m, (ProbabilityTheory.weightedIntConvPMF
          (fun k ↦ coordShiftPMF (μ k j) (if k = j then -1 else 0))
          (fun k ↦ perturbationMarginalPMF μ hμ σ k j)
          (fun k ↦ n k - 1) 0).toReal := by
        field_simp [hlast_pos.ne']
    _ ≤ (∏ s : Fin (m - 1), (n (pathCurr σ s) : ℝ)) * (n (pathLast σ) : ℝ) *
          totalProgenyProb μ p n := hsingle_le

end ArborescentLowerBound

/-! ### 3. Tilting function `φ_j`, stationary minimizer `τ_j`, and exponential tilting -/

section ExponentialTilting

/-- Exponential tilting objective
`φ_j(λ) = ∏_{k=1}^m (E[exp(λ X'_{k, j})])^{ρ_k}` where `X'_{k, j} = X_{k, j} - δ_{k, j}`. -/
def tiltingPhi {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (ρ : StdSimplex ℝ (Fin m))
    (j : Fin m) (lam : ℝ) : ℝ := ∏ k : Fin m,
  (marginalMGF (μ k j) lam * Real.exp ((if k = j then (-1 : ℝ) else 0) * lam)) ^ (ρ.weights k)

theorem tiltingPhi_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (ρ : StdSimplex ℝ (Fin m))
    (j : Fin m) (lam : ℝ) : tiltingPhi μ ρ j lam = ∏ k : Fin m, (marginalMGF (μ k j) lam *
      Real.exp ((if k = j then (-1 : ℝ) else 0) * lam)) ^ (ρ.weights k) := rfl
private lemma marginalMGF_mul_exp_shift_eq_tsum {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (k j : Fin m) (s lam : ℝ) : marginalMGF (μ k j) lam * Real.exp (s * lam) =
      ∑' l : ℕ, (μ k j l).toReal * Real.exp (lam * ((l : ℝ) + s)) := by
  rw [marginalMGF_def, ← tsum_mul_right]
  exact tsum_congr fun _ ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma summable_shifted_exp_of_globalMGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (s lam : ℝ) :
    Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam * ((l : ℝ) + s)) :=
  ((summable_pmfNat_mul_exp_of_globalMGF hμ k j lam).mul_right
    (Real.exp (s * lam))).congr fun _ ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Strict positivity of `marginalMGF (μ k j) lam * exp(s * lam)` under
`GlobalMGFSupportTwo`. -/
theorem marginalMGF_mul_exp_shift_pos {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (s lam : ℝ) :
    0 < marginalMGF (μ k j) lam * Real.exp (s * lam) := by
  rw [marginalMGF_mul_exp_shift_eq_tsum]; have h0 :=
    (summable_shifted_exp_of_globalMGF hμ k j s lam).le_tsum 0 (fun _ _ ↦ by positivity)
  linarith [mul_pos (hμ.2 k j 0 (by decide)) (Real.exp_pos (lam * (((0 : ℕ) : ℝ) + s)))]

/-- Under `GlobalMGFSupportTwo`, `tiltingPhi μ ρ j lam > 0` for all `lam : ℝ`. -/
theorem tiltingPhi_pos {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (j : Fin m) (lam : ℝ) : 0 < tiltingPhi μ ρ j lam :=
  Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (marginalMGF_mul_exp_shift_pos hμ k j _ lam) _

/-- Differentiability of `marginalMGF (μ k j)` on `ℝ` with derivative
`∑' l : ℕ, (μ k j l).toReal * l * exp(t l)`. -/
theorem hasDerivAt_marginalMGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) : HasDerivAt (marginalMGF (μ k j))
      (∑' l : ℕ, (μ k j l).toReal * (l : ℝ) * Real.exp (t * (l : ℝ))) t := by
  have ht_mem : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun l : ℕ ↦ fun z : ℝ ↦ (μ k j l).toReal * Real.exp (z * (l : ℝ)))
    (g' := fun l : ℕ ↦ fun z : ℝ ↦ (μ k j l).toReal * (l : ℝ) * Real.exp (z * (l : ℝ)))
    (t := Set.Ioo (t - 1) (t + 1)) (summable_pmfNat_mul_exp_of_globalMGF hμ k j (|t| + 2))
    isOpen_Ioo isPreconnected_Ioo (fun l y _ ↦ ?_) (fun l y hy ↦ ?_) ht_mem
    (summable_pmfNat_mul_exp_of_globalMGF hμ k j t) ht_mem
  · simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((by simpa using (hasDerivAt_id y).mul_const (l : ℝ) :
        HasDerivAt (fun z : ℝ ↦ z * (l : ℝ)) (l : ℝ) y).exp.const_mul (μ k j l).toReal)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hl_le : (l : ℝ) ≤ Real.exp (l : ℝ) := by
      linarith [Real.add_one_le_exp (l : ℝ), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    have hprod_le : y * (l : ℝ) + (l : ℝ) ≤ (|t| + 2) * (l : ℝ) := by
      have := hy.2; nlinarith [le_abs_self t, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    calc (μ k j l).toReal * (l : ℝ) * Real.exp (y * (l : ℝ))
        ≤ (μ k j l).toReal * Real.exp (y * (l : ℝ) + (l : ℝ)) := by
          rw [add_comm (y * (l : ℝ)), Real.exp_add, ← mul_assoc]; gcongr
      _ ≤ (μ k j l).toReal * Real.exp ((|t| + 2) * (l : ℝ)) := by gcongr

/-- Differentiability of `tiltingPhi μ ρ j` on `ℝ`. -/
theorem hasDerivAt_tiltingPhi {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    HasDerivAt (tiltingPhi μ ρ j) (tiltingPhi μ ρ j t * ∑ k : Fin m, ρ.weights k *
      ((∑' l : ℕ, (μ k j l).toReal * ((l : ℝ) + (if k = j then (-1 : ℝ) else 0)) *
          Real.exp (t * ((l : ℝ) + (if k = j then (-1 : ℝ) else 0)))) /
        (marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t)))) t := by
  let s : Fin m → ℝ := fun k ↦ if k = j then (-1 : ℝ) else 0
  let M : Fin m → ℝ → ℝ := fun k lam ↦ marginalMGF (μ k j) lam * Real.exp (s k * lam)
  let M' : Fin m → ℝ := fun k ↦
    ∑' l : ℕ, (μ k j l).toReal * ((l : ℝ) + s k) * Real.exp (t * ((l : ℝ) + s k))
  have hM0_pos : ∀ k : Fin m, 0 < marginalMGF (μ k j) t := fun k ↦ by
    simpa using marginalMGF_mul_exp_shift_pos hμ k j 0 t
  have hterm : ∀ k : Fin m, HasDerivAt (fun lam : ℝ ↦ Real.log (M k lam)) (M' k / M k t) t := by
    intro k; have hlog_eq : (fun lam : ℝ ↦ Real.log (M k lam)) =
        fun lam : ℝ ↦ Real.log (marginalMGF (μ k j) lam) + s k * lam := funext fun lam ↦ by
      have hpos0 : 0 < marginalMGF (μ k j) lam := by
        simpa using marginalMGF_mul_exp_shift_pos hμ k j 0 lam
      dsimp only [M]; rw [Real.log_mul hpos0.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hd := ((hasDerivAt_marginalMGF hμ k j t).log (hM0_pos k).ne').add
      ((hasDerivAt_id t).const_mul (s k))
    simp only [mul_one] at hd; rw [hlog_eq]; convert hd using 1; · rfl
    have hsum1 := summable_pmfNat_mul_natCast_mul_exp
      (summable_pmfNat_mul_exp_of_globalMGF hμ k j (t + 1))
    have hsum2 := (summable_pmfNat_mul_exp_of_globalMGF hμ k j t).mul_right (s k)
    have hnum : M' k = ((∑' l : ℕ, (μ k j l).toReal * (l : ℝ) * Real.exp (t * (l : ℝ))) +
        marginalMGF (μ k j) t * s k) * Real.exp (s k * t) := by
      dsimp only [M']; rw [add_mul, ← tsum_mul_right, marginalMGF_def, ← tsum_mul_right,
        ← tsum_mul_right, ← (hsum1.mul_right _).tsum_add (hsum2.mul_right _)]
      exact tsum_congr fun l ↦ by
        rw [show t * ((l : ℝ) + s k) = t * (l : ℝ) + s k * t by ring, Real.exp_add]; ring
    rw [hnum]; dsimp only [M]; field_simp [(hM0_pos k).ne', Real.exp_ne_zero (s k * t)]
    simp_rw [mul_comm (t : ℝ) _]
  have hsum : HasDerivAt (fun lam : ℝ ↦ ∑ k : Fin m, ρ.weights k * Real.log (M k lam))
      (∑ k : Fin m, ρ.weights k * (M' k / M k t)) t := by
    convert HasDerivAt.sum (u := Finset.univ) fun k _ ↦ (hterm k).const_mul (ρ.weights k) using 1
    ext lam; simp [M]
  have hfun_eq : (fun lam : ℝ ↦ Real.exp (∑ k : Fin m, ρ.weights k * Real.log (M k lam))) =
      tiltingPhi μ ρ j := funext fun lam ↦ by
    rw [tiltingPhi_def, Real.exp_sum]; exact Finset.prod_congr rfl fun k _ ↦ by
      rw [Real.rpow_def_of_pos (marginalMGF_mul_exp_shift_pos hμ k j (s k) lam), mul_comm]
  have hexp := hsum.exp; rw [hfun_eq] at hexp; convert hexp using 1; rw [← hfun_eq, mul_comm]
private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))
        (fun _ hi ↦ hfg _ (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
private lemma exists_const_mul_diag_factor_le_tiltingPhi {m : ℕ}
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (ρ : StdSimplex ℝ (Fin m)) (j : Fin m) : ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ,
      C * (marginalMGF (μ j j) lam * Real.exp (-lam)) ^ (ρ.weights j) ≤ tiltingPhi μ ρ j lam := by
  have hfac : ∀ k : Fin m, ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ,
      c ≤ (marginalMGF (μ k j) lam * Real.exp ((if k = j then (-1 : ℝ) else 0) * lam)) ^
        (ρ.weights k) := fun k ↦ by
    let l₀ : ℕ := if k = j then 1 else 0
    have hl₀_pos : 0 < (μ k j l₀).toReal := by
      by_cases hkj : k = j
      · subst hkj; simp [l₀, hμ.2 _ _ 1 (by decide)]
      · simp [l₀, hkj, hμ.2 k j 0 (by decide)]
    refine ⟨(μ k j l₀).toReal ^ (ρ.weights k), Real.rpow_pos_of_pos hl₀_pos _, fun lam ↦
      Real.rpow_le_rpow hl₀_pos.le ?_ (ρ.weights_nonneg k)⟩
    rw [marginalMGF_mul_exp_shift_eq_tsum]; have hle :=
      (summable_shifted_exp_of_globalMGF hμ k j (if k = j then (-1 : ℝ) else 0) lam).le_tsum
        l₀ (fun _ _ ↦ by positivity)
    have hexp0 : lam * ((l₀ : ℝ) + (if k = j then (-1 : ℝ) else 0)) = 0 := by
      by_cases hkj : k = j <;> simp [l₀, hkj]
    rwa [hexp0, Real.exp_zero, mul_one] at hle
  choose c hc_pos hc_le using hfac
  refine ⟨∏ k ∈ Finset.univ.erase j, c k, Finset.prod_pos fun k _ ↦ hc_pos k, fun lam ↦ ?_⟩
  rw [tiltingPhi_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  simp only [↓reduceIte, neg_one_mul]; rw [← neg_one_mul]; exact mul_le_mul_of_nonneg_left
    (finset_prod_le_prod _ _ _ (fun k _ ↦ (hc_pos k).le) (fun k _ ↦ hc_le k lam))
    (Real.rpow_pos_of_pos (marginalMGF_mul_exp_shift_pos hμ j j (-1) lam) _).le

/-- Coercivity at `+∞`: `tiltingPhi μ ρ j lam → +∞` as `lam → +∞` when `0 < ρ.weights k`. -/
theorem tendsto_tiltingPhi_atTop {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    Tendsto (tiltingPhi μ ρ j) atTop atTop := by
  obtain ⟨C, hC_pos, hphi_ge⟩ := exists_const_mul_diag_factor_le_tiltingPhi hμ ρ j
  have h_ge : ∀ᶠ lam : ℝ in atTop,
      (μ j j 2).toReal * Real.exp lam ≤ marginalMGF (μ j j) lam * Real.exp (-lam) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam _
    rw [show -lam = (-1 : ℝ) * lam by ring, marginalMGF_mul_exp_shift_eq_tsum]
    have h2 := (summable_shifted_exp_of_globalMGF hμ j j (-1) lam).le_tsum 2
      (fun _ _ ↦ by positivity)
    rwa [show lam * ((2 : ℕ) + (-1 : ℝ)) = lam by push_cast; ring] at h2
  exact tendsto_atTop_mono hphi_ge (((tendsto_rpow_atTop (hρ_pos j)).comp (tendsto_atTop_mono' atTop
    h_ge (Real.tendsto_exp_atTop.const_mul_atTop (hμ.2 j j 2 (by decide))))).const_mul_atTop
    hC_pos)

/-- Coercivity at `-∞`: `tiltingPhi μ ρ j lam → +∞` as `lam → -∞` when `0 < ρ.weights k`. -/
theorem tendsto_tiltingPhi_atBot {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    Tendsto (tiltingPhi μ ρ j) atBot atTop := by
  obtain ⟨C, hC_pos, hphi_ge⟩ := exists_const_mul_diag_factor_le_tiltingPhi hμ ρ j
  have h_ge : ∀ lam : ℝ,
      (μ j j 0).toReal * Real.exp (-lam) ≤ marginalMGF (μ j j) lam * Real.exp (-lam) := fun lam ↦ by
    rw [show -lam = (-1 : ℝ) * lam by ring, marginalMGF_mul_exp_shift_eq_tsum]
    simpa [show lam * ((0 : ℕ) + (-1 : ℝ)) = (-1 : ℝ) * lam by push_cast; ring] using
      (summable_shifted_exp_of_globalMGF hμ j j (-1) lam).le_tsum 0 (fun _ _ ↦ by positivity)
  exact tendsto_atTop_mono hphi_ge (((tendsto_rpow_atTop (hρ_pos j)).comp (tendsto_atTop_mono h_ge
    ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop
      (hμ.2 j j 0 (by decide))))).const_mul_atTop hC_pos)

/-- Existence of a global minimizer on `ℝ` for `tiltingPhi μ ρ j`. -/
theorem exists_tiltingPhi_globalMin {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    ∃ t : ℝ, ∀ lam : ℝ, tiltingPhi μ ρ j t ≤ tiltingPhi μ ρ j lam := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((tendsto_tiltingPhi_atTop hμ ρ hρ_pos j).eventually_ge_atTop (tiltingPhi μ ρ j 0))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
    ((tendsto_tiltingPhi_atBot hμ ρ hρ_pos j).eventually_ge_atTop (tiltingPhi μ ρ j 0))
  let R : ℝ := max |R₁| |R₂|; obtain ⟨t, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨by simp [R], by simp [R]⟩⟩ : (Set.Icc (-R) R).Nonempty)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tiltingPhi hμ ρ j x).continuousAt
      ).continuousOn
  refine ⟨t, fun lam ↦ ?_⟩; by_cases hlam : lam ∈ Set.Icc (-R) R
  · exact ht_min hlam
  · have h0_le : tiltingPhi μ ρ j t ≤ tiltingPhi μ ρ j 0 := ht_min ⟨by simp [R], by simp [R]⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam; rcases hlam with hlt | hgt
    · exact h0_le.trans (hR₂ lam (by linarith [neg_abs_le R₂, le_max_right |R₁| |R₂|]))
    · exact h0_le.trans (hR₁ lam (by linarith [le_abs_self R₁, le_max_left |R₁| |R₂|]))

/-- Global minimizer `τ_j ∈ ℝ` of the tilting function `tiltingPhi μ ρ j`. -/
def tiltingMinimizer {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) : ℝ :=
  Classical.choose (exists_tiltingPhi_globalMin hμ ρ hρ_pos j)

/-- Global minimality of `tiltingMinimizer μ ρ j`. -/
theorem tiltingMinimizer_le {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) (lam : ℝ) :
    tiltingPhi μ ρ j (tiltingMinimizer hμ ρ hρ_pos j) ≤ tiltingPhi μ ρ j lam :=
  Classical.choose_spec (exists_tiltingPhi_globalMin hμ ρ hρ_pos j) lam

/-- First-order stationarity `deriv (tiltingPhi μ ρ j) (τ_j) = 0` at the global minimizer. -/
theorem deriv_tiltingPhi_tiltingMinimizer {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    deriv (tiltingPhi μ ρ j) (tiltingMinimizer hμ ρ hρ_pos j) = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall (tiltingMinimizer_le hμ ρ hρ_pos j))

/-- Exponential moment `∑_{x ∈ ℤ} q(x) exp(t x)` of a `ℤ`-valued probability mass function `q`. -/
def intMGF (q : PMF ℤ) (t : ℝ) : ℝ := ∑' x : ℤ, (q x).toReal * Real.exp (t * (x : ℝ))

/-- Total probability mass of the exponentially tilted distribution equals `1` in `ℝ≥0∞`. -/
theorem hasSum_tiltedInt_ennreal {q : PMF ℤ} {t : ℝ}
    (hsum : Summable fun x : ℤ ↦ (q x).toReal * Real.exp (t * (x : ℝ))) (hpos : 0 < intMGF q t) :
    HasSum (fun x : ℤ ↦ ENNReal.ofReal ((q x).toReal * Real.exp (t * (x : ℝ)) / intMGF q t)) 1 := by
  refine hasSum_ofReal_one (fun _ ↦ by positivity) ?_; have h1 := hsum.hasSum.div_const (intMGF q t)
  change HasSum _ ((intMGF q t) / (intMGF q t)) at h1; rwa [div_self hpos.ne'] at h1

/-- Exponentially tilted `ℤ`-valued probability mass function `q_t(x) = q(x) exp(t x) / M_q(t)`. -/
def tiltedIntPMF (q : PMF ℤ) (t : ℝ)
    (hsum : Summable fun x : ℤ ↦ (q x).toReal * Real.exp (t * (x : ℝ)))
    (hpos : 0 < intMGF q t) : PMF ℤ :=
  ⟨fun x ↦ ENNReal.ofReal ((q x).toReal * Real.exp (t * (x : ℝ)) / intMGF q t),
    hasSum_tiltedInt_ennreal hsum hpos⟩

@[simp, grind =]
theorem tiltedIntPMF_apply_toReal (q : PMF ℤ) (t : ℝ)
    (hsum : Summable fun x : ℤ ↦ (q x).toReal * Real.exp (t * (x : ℝ)))
    (hpos : 0 < intMGF q t) (x : ℤ) : (tiltedIntPMF q t hsum hpos x).toReal =
      (q x).toReal * Real.exp (t * (x : ℝ)) / intMGF q t := ENNReal.toReal_ofReal (by positivity)
private lemma coordShiftPMF_comp_apply (ν : PMF ℕ) (s : ℤ) (g : ℤ → ℝ) (l : ℕ) :
    (coordShiftPMF ν s ((l : ℤ) + s)).toReal * g ((l : ℤ) + s) = (ν l).toReal * g ((l : ℤ) + s)
      := by
  rw [coordShiftPMF_apply_toReal, ite_eq_left_iff.mpr (fun h ↦ (h (by omega : s ≤ (l : ℤ) +
    s)).elim),
    show ((l : ℤ) + s - s).toNat = l by omega]
private lemma summable_coordShiftPMF_iff (ν : PMF ℕ) (s : ℤ) (g : ℤ → ℝ) :
    (Summable fun x : ℤ ↦ (coordShiftPMF ν s x).toReal * g x) ↔
      Summable fun l : ℕ ↦ (ν l).toReal * g ((l : ℤ) + s) := by
  have hinj : Function.Injective (fun l : ℕ ↦ (l : ℤ) + s) := fun _ _ h ↦ by dsimp at h; omega
  rw [← hinj.summable_iff fun x hx ↦ by
    rw [coordShiftPMF_apply_toReal]
    simp [show ¬ s ≤ x from fun _ ↦ hx ⟨(x - s).toNat, by dsimp; omega⟩]]
  exact summable_congr (coordShiftPMF_comp_apply ν s g)
private lemma tsum_coordShiftPMF_eq (ν : PMF ℕ) (s : ℤ) (g : ℤ → ℝ) :
    (∑' x : ℤ, (coordShiftPMF ν s x).toReal * g x) = ∑' l : ℕ, (ν l).toReal * g ((l : ℤ) + s) := by
  have hinj : Function.Injective (fun l : ℕ ↦ (l : ℤ) + s) := fun _ _ h ↦ by dsimp at h; omega
  rw [← hinj.tsum_eq fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hs_le : s ≤ x := by by_contra hns; apply hx; rw [coordShiftPMF_apply_toReal]; simp [hns]
    exact ⟨(x - s).toNat, by dsimp; omega⟩]
  exact tsum_congr (coordShiftPMF_comp_apply ν s g)

/-- Summability of `x ↦ P(X_{k, j} + s = x) exp(t x)` on `ℤ`. -/
theorem summable_coordShiftPMF_exp {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (s : ℤ) (t : ℝ) :
    Summable fun x : ℤ ↦ (coordShiftPMF (μ k j) s x).toReal * Real.exp (t * (x : ℝ)) := by
  rw [summable_coordShiftPMF_iff]
  exact (summable_shifted_exp_of_globalMGF hμ k j (s : ℝ) t).congr fun l ↦ by push_cast; rfl

/-- Exact formula `M_{X_{k, j} + s}(t) = M_{X_{k, j}}(t) exp(s t)`. -/
theorem intMGF_coordShiftPMF_eq {m : ℕ} {μ : Fin m → Fin m → PMF ℕ} (k j : Fin m) (s : ℤ) (t : ℝ) :
    intMGF (coordShiftPMF (μ k j) s) t = marginalMGF (μ k j) t * Real.exp ((s : ℝ) * t) := by
  rw [intMGF, tsum_coordShiftPMF_eq, marginalMGF_mul_exp_shift_eq_tsum]
  exact tsum_congr fun l ↦ by push_cast; rfl

/-- Exponentially tilted shifted offspring marginal distribution `\widehat{X}'_{k, j}` on `ℤ`,
where `X'_{k, j} = X_{k, j} - δ_{k, j}`. -/
def tiltedShiftedPMF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) : PMF ℤ :=
  tiltedIntPMF (coordShiftPMF (μ k j) (if k = j then -1 else 0)) t
    (summable_coordShiftPMF_exp hμ k j _ t)
    (by rw [intMGF_coordShiftPMF_eq k j]; exact marginalMGF_mul_exp_shift_pos hμ k j _ t)

/-- Evaluation of `tiltedShiftedPMF` at `x : ℤ`. -/
theorem tiltedShiftedPMF_apply_toReal {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) (x : ℤ) :
    (tiltedShiftedPMF hμ k j t x).toReal =
      (coordShiftPMF (μ k j) (if k = j then -1 else 0) x).toReal * Real.exp (t * (x : ℝ)) /
        (marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t)) := by
  rw [tiltedShiftedPMF, tiltedIntPMF_apply_toReal]
  congr 1; rw [intMGF_coordShiftPMF_eq k j]; by_cases hkj : k = j <;> simp [hkj]
private lemma summable_perturbationNat_exp {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (σ : Equiv.Perm (Fin m)) (k j : Fin m) (t : ℝ) :
    Summable fun l : ℕ ↦ (perturbationNatPMF μ hμ σ k j l).toReal * Real.exp (t * (l : ℝ)) := by
  dsimp only [perturbationNatPMF]; split_ifs with hs hj
  · have hsum1 := summable_pmfNat_mul_natCast_mul_exp
      (summable_pmfNat_mul_exp_of_globalMGF hμ k j (t + 1))
    refine ((((summable_nat_add_iff 1).mpr hsum1).mul_right (Real.exp (-t))).div_const
      (marginalMean (μ k j))).congr fun l ↦ ?_; rw [sizeBiasedMarginalPMF_apply_toReal,
      show ((μ k j (l + 1)).toReal * ((l + 1 : ℕ) : ℝ) * Real.exp (t * ((l + 1 : ℕ) : ℝ))) *
          Real.exp (-t) / marginalMean (μ k j) =
        (((l + 1 : ℕ) : ℝ) * (μ k j (l + 1)).toReal / marginalMean (μ k j)) *
          (Real.exp (t * ((l + 1 : ℕ) : ℝ)) * Real.exp (-t)) by ring,
      ← Real.exp_add, show t * ((l + 1 : ℕ) : ℝ) + -t = t * (l : ℝ) by push_cast; ring]
  all_goals exact summable_pmfNat_mul_exp_of_globalMGF hμ k j t

/-- Summability of the exponential moment of `perturbationMarginalPMF`. -/
theorem summable_perturbationMarginalPMF_exp {m : ℕ}
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (σ : Equiv.Perm (Fin m)) (k j : Fin m) (t : ℝ) : Summable fun x : ℤ ↦
      (perturbationMarginalPMF μ hμ σ k j x).toReal * Real.exp (t * (x : ℝ)) := by
  rw [perturbationMarginalPMF, summable_coordShiftPMF_iff]
  exact (summable_perturbationNat_exp hμ σ k j t).congr fun l ↦ by simp

/-- Positivity of the exponential moment of `perturbationMarginalPMF`. -/
theorem intMGF_perturbationMarginalPMF_pos {m : ℕ}
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (σ : Equiv.Perm (Fin m)) (k j : Fin m) (t : ℝ) :
    0 < intMGF (perturbationMarginalPMF μ hμ σ k j) t := by
  have h0 := (summable_perturbationMarginalPMF_exp hμ σ k j t).le_tsum 0 (fun _ _ ↦ by positivity)
  rw [perturbationMarginalPMF, coordShiftPMF_apply_toReal] at h0
  simp only [sub_zero, le_refl, ↓reduceIte, Int.toNat_zero, Int.cast_zero, mul_zero,
    Real.exp_zero, mul_one] at h0; have hpos0 : 0 < (perturbationNatPMF μ hμ σ k j 0).toReal := by
    dsimp only [perturbationNatPMF]; split_ifs with hs hj
    · rw [sizeBiasedMarginalPMF_apply_toReal]
      exact div_pos (mul_pos (by positivity) (hμ.2 k j 1 (by decide)))
        (marginalMean_pos_of_globalMGF hμ k j)
    all_goals exact hμ.2 k j 0 (by decide)
  rw [intMGF, perturbationMarginalPMF]; linarith

/-- Exponentially tilted perturbation distribution `\widehat{Y}_{k, j}` on `ℤ`. -/
def tiltedPerturbationPMF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (σ : Equiv.Perm (Fin m)) (k j : Fin m) (t : ℝ) : PMF ℤ :=
  tiltedIntPMF (perturbationMarginalPMF μ hμ σ k j) t
    (summable_perturbationMarginalPMF_exp hμ σ k j t)
    (intMGF_perturbationMarginalPMF_pos hμ σ k j t)
private lemma hasFiniteThirdMomentPMF_tiltedIntPMF {q : PMF ℤ} {t : ℝ}
    (hsum1 : Summable fun x : ℤ ↦ (q x).toReal * Real.exp ((t + 1) * (x : ℝ)))
    (hsum2 : Summable fun x : ℤ ↦ (q x).toReal * Real.exp ((t - 1) * (x : ℝ)))
    (hsum : Summable fun x : ℤ ↦ (q x).toReal * Real.exp (t * (x : ℝ))) (hpos : 0 < intMGF q t) :
    ProbabilityTheory.HasFiniteThirdMomentPMF (tiltedIntPMF q t hsum hpos) := by
  rw [ProbabilityTheory.hasFiniteThirdMomentPMF_iff]; let M : ℝ := intMGF q t
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((hsum1.add hsum2).mul_left (6 / M))
  have habs3 : |(x : ℝ)| ^ 3 ≤ 6 * (Real.exp (x : ℝ) + Real.exp (-(x : ℝ))) := by
    have h4 := Real.sum_le_exp_of_nonneg (abs_nonneg (x : ℝ)) 4
    rw [show (∑ i ∈ Finset.range 4, |(x : ℝ)| ^ i / i.factorial) =
      1 + |(x : ℝ)| + |(x : ℝ)| ^ 2 / 2 + |(x : ℝ)| ^ 3 / 6 by
        simp [Finset.sum_range_succ, Nat.factorial]] at h4
    have habs_le : Real.exp |(x : ℝ)| ≤ Real.exp (x : ℝ) + Real.exp (-(x : ℝ)) := by
      rcases le_total 0 (x : ℝ) with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(x : ℝ))]
      · rw [abs_of_nonpos hx]; linarith [Real.exp_pos (x : ℝ)]
    have h1 : 0 ≤ (1 : ℝ) + |(x : ℝ)| + |(x : ℝ)| ^ 2 / 2 := by positivity
    nlinarith
  rw [tiltedIntPMF_apply_toReal]; calc (q x).toReal * Real.exp (t * (x : ℝ)) / M * |(x : ℝ)| ^ 3
      = ((q x).toReal / M) * (Real.exp (t * (x : ℝ)) * |(x : ℝ)| ^ 3) := by ring
    _ ≤ ((q x).toReal / M) * (6 * (Real.exp ((t + 1) * (x : ℝ)) + Real.exp ((t - 1) * (x : ℝ)))) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left habs3 (Real.exp_pos _).le).trans_eq
          (by rw [show (t + 1) * (x : ℝ) = t * (x : ℝ) + (x : ℝ) by ring,
            show (t - 1) * (x : ℝ) = t * (x : ℝ) + -(x : ℝ) by ring,
            Real.exp_add, Real.exp_add]; ring)) (div_nonneg ENNReal.toReal_nonneg hpos.le)
    _ = (6 / M) * ((q x).toReal * Real.exp ((t + 1) * (x : ℝ)) +
          (q x).toReal * Real.exp ((t - 1) * (x : ℝ))) := by ring

/-- Finite third absolute moment for `tiltedShiftedPMF`. -/
theorem hasFiniteThirdMomentPMF_tiltedShiftedPMF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) :
    ProbabilityTheory.HasFiniteThirdMomentPMF (tiltedShiftedPMF hμ k j t) :=
  hasFiniteThirdMomentPMF_tiltedIntPMF (summable_coordShiftPMF_exp hμ k j _ (t + 1))
    (summable_coordShiftPMF_exp hμ k j _ (t - 1)) (summable_coordShiftPMF_exp hμ k j _ t)
    (by rw [intMGF_coordShiftPMF_eq k j]; exact marginalMGF_mul_exp_shift_pos hμ k j _ t)

/-- Consecutive atoms for `tiltedShiftedPMF` (`-1, 0` when `k = j` and `0, 1` when `k ≠ j`). -/
theorem hasConsecutiveAtomsPMF_tiltedShiftedPMF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) :
    ProbabilityTheory.HasConsecutiveAtomsPMF (tiltedShiftedPMF hμ k j t) := by
  rw [ProbabilityTheory.hasConsecutiveAtomsPMF_iff]; refine ⟨if k = j then -1 else 0, ?_, ?_⟩
  · rw [tiltedShiftedPMF_apply_toReal, coordShiftPMF_apply_toReal]
    have hM := marginalMGF_mul_exp_shift_pos hμ k j (if k = j then (-1 : ℝ) else 0) t
    have h0 := hμ.2 k j 0 (by decide)
    simp only [le_refl, ↓reduceIte, sub_self, Int.toNat_zero]; positivity
  · rw [tiltedShiftedPMF_apply_toReal, coordShiftPMF_apply_toReal]
    have hM := marginalMGF_mul_exp_shift_pos hμ k j (if k = j then (-1 : ℝ) else 0) t
    have h1 := hμ.2 k j 1 (by decide)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), show
      ((if k = j then (-1 : ℤ) else 0) + 1 - (if k = j then (-1 : ℤ) else 0)).toNat = 1 by omega]
    positivity

/-- Finite third absolute moment for `tiltedPerturbationPMF`. -/
theorem hasFiniteThirdMomentPMF_tiltedPerturbationPMF {m : ℕ}
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (σ : Equiv.Perm (Fin m)) (k j : Fin m) (t : ℝ) :
    ProbabilityTheory.HasFiniteThirdMomentPMF (tiltedPerturbationPMF hμ σ k j t) :=
  hasFiniteThirdMomentPMF_tiltedIntPMF (summable_perturbationMarginalPMF_exp hμ σ k j (t + 1))
    (summable_perturbationMarginalPMF_exp hμ σ k j (t - 1))
    (summable_perturbationMarginalPMF_exp hμ σ k j t) (intMGF_perturbationMarginalPMF_pos hμ σ k
      j t)
private lemma pmfIntMean_tiltedShiftedPMF_eq {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (k j : Fin m) (t : ℝ) :
    ProbabilityTheory.pmfIntMean (tiltedShiftedPMF hμ k j t) =
      (∑' l : ℕ, (μ k j l).toReal * ((l : ℝ) + (if k = j then (-1 : ℝ) else 0)) *
          Real.exp (t * ((l : ℝ) + (if k = j then (-1 : ℝ) else 0)))) /
        (marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t)) := by
  change (∑' x : ℤ, (tiltedShiftedPMF hμ k j t x).toReal * (x : ℝ)) = _
  simp_rw [show ∀ x : ℤ, (tiltedShiftedPMF hμ k j t x).toReal * (x : ℝ) =
    (coordShiftPMF (μ k j) (if k = j then -1 else 0) x).toReal * (Real.exp (t * (x : ℝ)) *
      (x : ℝ) / (marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t))) from
    fun x ↦ by rw [tiltedShiftedPMF_apply_toReal]; ring]
  rw [tsum_coordShiftPMF_eq, ← tsum_div_const]
  exact tsum_congr fun l ↦ by by_cases hkj : k = j <;> simp [hkj] <;> ring

/-- Weighted mean-zero stationarity `∑_{k=1}^m ρ_k E[\widehat{X}'_{k, j}] = 0` at `τ_j`. -/
theorem sum_weights_mul_pmfIntMean_tiltedShiftedPMF_eq_zero {m : ℕ}
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (ρ : StdSimplex ℝ (Fin m)) (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    ∑ k : Fin m, ρ.weights k *
      ProbabilityTheory.pmfIntMean (tiltedShiftedPMF hμ k j (tiltingMinimizer hμ ρ hρ_pos j)) =
        0 := by
  let t := tiltingMinimizer hμ ρ hρ_pos j; have hderiv := (hasDerivAt_tiltingPhi hμ ρ j t).deriv
  rw [deriv_tiltingPhi_tiltingMinimizer hμ ρ hρ_pos j] at hderiv
  rcases mul_eq_zero.mp hderiv.symm with h0 | h0
  · exact absurd h0 (tiltingPhi_pos hμ ρ j t).ne'
  · simpa only [pmfIntMean_tiltedShiftedPMF_eq hμ] using h0

/-- Positivity of the ρ-weighted tilted variance `∑_{k=1}^m ρ_k Var[\widehat{X}'_{k, j}] > 0`. -/
theorem sum_weights_mul_pmfIntVar_tiltedShiftedPMF_pos {m : ℕ} [NeZero m]
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (ρ : StdSimplex ℝ (Fin m)) (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (j : Fin m) :
    0 < ∑ k : Fin m, ρ.weights k *
      ProbabilityTheory.pmfIntVar (tiltedShiftedPMF hμ k j (tiltingMinimizer hμ ρ hρ_pos j)) :=
  Finset.sum_pos (fun k _ ↦ mul_pos (hρ_pos k)
    (ProbabilityTheory.pmfIntVar_pos_of_hasConsecutiveAtoms
    (hasFiniteThirdMomentPMF_tiltedShiftedPMF hμ k j _)
    (hasConsecutiveAtomsPMF_tiltedShiftedPMF hμ k j _))) Finset.univ_nonempty
private lemma tiltedIntPMF_rel (q : PMF ℤ) (t : ℝ)
    (hsum : Summable fun x : ℤ ↦ (q x).toReal * Real.exp (t * (x : ℝ)))
    (hpos : 0 < intMGF q t) (x : ℤ) : (q x).toReal =
      intMGF q t * Real.exp (-t * (x : ℝ)) * (tiltedIntPMF q t hsum hpos x).toReal := by
  rw [tiltedIntPMF_apply_toReal]
  have hexp : Real.exp (-t * (x : ℝ)) * Real.exp (t * (x : ℝ)) = 1 := by rw [← Real.exp_add]; simp
  calc (q x).toReal = (q x).toReal * (Real.exp (-t * (x : ℝ)) * Real.exp (t * (x : ℝ))) := by
        rw [hexp, mul_one]
    _ = intMGF q t * Real.exp (-t * (x : ℝ)) *
          ((q x).toReal * Real.exp (t * (x : ℝ)) / intMGF q t) := by field_simp [hpos.ne']
private lemma localIntAdd_tilted_rel {P₁ P₂ P₁' P₂' : PMF ℤ} (t C₁ C₂ : ℝ)
    (h1 : ∀ x : ℤ, (P₁ x).toReal = C₁ * Real.exp (-t * (x : ℝ)) * (P₁' x).toReal)
    (h2 : ∀ x : ℤ, (P₂ x).toReal = C₂ * Real.exp (-t * (x : ℝ)) * (P₂' x).toReal) (z : ℤ) :
    (localIntAdd P₁ P₂ z).toReal =
      (C₁ * C₂) * Real.exp (-t * (z : ℝ)) * (localIntAdd P₁' P₂' z).toReal := by
  rw [localIntAdd_apply_toReal, localIntAdd_apply_toReal, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_; rw [h1 x, h2 (z - x)]
  have hexp : Real.exp (-t * (x : ℝ)) * Real.exp (-t * ((z - x : ℤ) : ℝ)) =
      Real.exp (-t * (z : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  linear_combination C₁ * C₂ * (P₁' x).toReal * (P₂' (z - x)).toReal * hexp
private lemma localIntFinProd_tilted_rel : ∀ {m : ℕ} (P P' : Fin m → PMF ℤ) (C : Fin m → ℝ) (t : ℝ),
      (∀ k x, (P k x).toReal = C k * Real.exp (-t * (x : ℝ)) * (P' k x).toReal) →
      ∀ z : ℤ, (localIntFinProd P z).toReal =
          (∏ k : Fin m, C k) * Real.exp (-t * (z : ℝ)) * (localIntFinProd P' z).toReal
  | 0, _, _, _, _, _, z => by
    simp only [localIntFinProd, Finset.univ_eq_empty, Finset.prod_empty, one_mul, PMF.pure_apply]
    by_cases hz : z = 0 <;> simp [hz]
  | m + 1, P, P', C, t, hrel, z => by rw [localIntFinProd, localIntFinProd, Fin.prod_univ_castSucc,
      localIntAdd_tilted_rel t (∏ k : Fin m, C k.castSucc) (C (Fin.last m))
        (localIntFinProd_tilted_rel (fun k ↦ P k.castSucc) (fun k ↦ P' k.castSucc)
          (fun k ↦ C k.castSucc) t (fun k x ↦ hrel k.castSucc x)) (hrel (Fin.last m)) z]

/-- **Exact exponential tilting identity at `0`.** Tilting both the shifted coordinate
distributions `coordShiftPMF (μ k j) (if k = j then -1 else 0)` and the perturbation
distributions `perturbationMarginalPMF μ hμ σ k j` by `t : ℝ` factors out the exact exponential
moment prefactor with unit weight on the zero-sum hyperplane. -/
theorem weightedIntConvPMF_tilted_zero {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (hμ : GlobalMGFSupportTwo μ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) (d : Fin m → ℕ) (t : ℝ) :
    (ProbabilityTheory.weightedIntConvPMF (fun k ↦ coordShiftPMF (μ k j) (if k = j then -1 else 0))
      (fun k ↦ perturbationMarginalPMF μ hμ σ k j) d 0).toReal = (∏ k : Fin m,
        (marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t)) ^ (d k)) *
        (∏ k : Fin m, intMGF (perturbationMarginalPMF μ hμ σ k j) t) *
        (ProbabilityTheory.weightedIntConvPMF (fun k ↦ tiltedShiftedPMF hμ k j t)
          (fun k ↦ tiltedPerturbationPMF hμ σ k j t) d 0).toReal := by
  rw [weightedIntConvPMF_eq_localWeightedIntConvPMF, weightedIntConvPMF_eq_localWeightedIntConvPMF,
    localWeightedIntConvPMF, localWeightedIntConvPMF]
  let e := Fintype.equivFin (Σ k : Fin m, Fin (d k)); let C₁ : Fin m → ℝ := fun k ↦
    marginalMGF (μ k j) t * Real.exp ((if k = j then (-1 : ℝ) else 0) * t)
  have h1 := localIntFinProd_tilted_rel
    (fun i ↦ coordShiftPMF (μ (e.symm i).1 j) (if (e.symm i).1 = j then -1 else 0))
    (fun i ↦ tiltedShiftedPMF hμ (e.symm i).1 j t) (fun i ↦ C₁ (e.symm i).1) t (fun i x ↦ by
      rw [tiltedIntPMF_rel _ t (summable_coordShiftPMF_exp hμ (e.symm i).1 j _ t)
        (by
          rw [intMGF_coordShiftPMF_eq (e.symm i).1 j]
          exact marginalMGF_mul_exp_shift_pos hμ _ j _ t) x]
      congr 2; dsimp only [C₁]; rw [intMGF_coordShiftPMF_eq (e.symm i).1 j]
      by_cases hkj : (e.symm i).1 = j <;> simp [hkj])
  have h2 := localIntFinProd_tilted_rel
    (fun k ↦ perturbationMarginalPMF μ hμ σ k j) (fun k ↦ tiltedPerturbationPMF hμ σ k j t)
    (fun k ↦ intMGF (perturbationMarginalPMF μ hμ σ k j) t) t
    (fun k x ↦ tiltedIntPMF_rel _ t (summable_perturbationMarginalPMF_exp hμ σ k j t)
      (intMGF_perturbationMarginalPMF_pos hμ σ k j t) x)
  have hres := localIntAdd_tilted_rel t (∏ i, C₁ (e.symm i).1)
    (∏ k : Fin m, intMGF (perturbationMarginalPMF μ hμ σ k j) t) h1 h2 0
  rw [prod_equiv_sigma_fst d C₁] at hres; simpa [C₁] using hres

end ExponentialTilting

end Papers.arxiv_2503_22518
