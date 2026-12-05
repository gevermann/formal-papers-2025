module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import PaperLib.Analysis.Bochner.CramerWold
public import PaperLib.Analysis.Bochner.PontryaginSeparation
public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Probability.SingularSPDE.RoughTaylorCalc

/-!
# Core Definitions for Quantitative Cramér–Wold Bounds in Zolotarev Distances

Shared definitions and foundational API for the formalization of Sergey G. Bobkov and
Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745`).

## Main declarations

- `Papers.arxiv_2506_17745.multiIndexLen`, `multiIndexFact`, `multiIndexPow`, `partialDeriv`:
  multi-index length `|α|`, factorial `α!`, monomial `x^α`, and mixed partial derivative `D^α u`
  on `EuclideanSpace ℝ (Fin d)` defined via `iteratedFDeriv`.
- `Papers.arxiv_2506_17745.signedIntegral`, `tvNorm`, `signedScale`, `signedMeasureOfDensity`:
  integration, total variation norm, dilation pushforward, and density construction for finite
  signed Borel measures on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2506_17745.HasMomentBound`, `HasMomentBoundSM`, `HasZeroMomentsUpTo`,
  `HasEqualMomentsUpTo`: moment classes `𝔓_q(b)` and vanishing/matching mixed moment conditions.
- `Papers.arxiv_2506_17745.zolotarevESeminorm`, `zolotarevSeminorm`,
  `zolotarevTruncESeminorm`, `zolotarevTruncSeminorm`, `zolotarevEDist`, `zolotarevDist`,
  `zolotarevEDist1D`, `zolotarevDist1D`, `maxSlicedZolotarevEDist`, `maxSlicedZolotarevDist`:
  extended-real and real-valued Zolotarev semi-norms, compactly supported truncations, and
  max-sliced Zolotarev distances.
- `Papers.arxiv_2506_17745.unitBallVol`, `zolotarevBeta`, `wassersteinBeta`,
  `fourierTransformCW`: unit-ball volume `ω_d`, Cramér–Wold exponents `β`, and the paper's
  Fourier transform normalization `û(t) = ∫ e^{i ⟨t, x⟩} u(x) dx`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Sections 1, 2, 3, 5, 6:
  moment classes `𝔓_q(b)`, Zolotarev distance `(1.3)`, Zolotarev semi-norm `(2.1)`, moment
  condition `(2.2)`, truncated semi-norm `(5.2)`, and Fourier transform `(6.1)`.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators
open MeasureTheory Set Filter

/-! ### Multi-indices and mixed partial derivatives on `EuclideanSpace ℝ (Fin d)` -/

/-- Length `|α| = ∑ i, α i` of a multi-index `α : Fin d → ℕ`. -/
def multiIndexLen {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, α i

theorem multiIndexLen_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexLen α = ∑ i : Fin d, α i := by
  rw [multiIndexLen]

@[simp]
theorem multiIndexLen_zero {d : ℕ} : multiIndexLen (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexLen]

@[simp]
theorem multiIndexLen_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexLen (α + β) = multiIndexLen α + multiIndexLen β := by
  simp [multiIndexLen, Finset.sum_add_distrib]

@[simp]
theorem multiIndexLen_single {d : ℕ} (i : Fin d) (m : ℕ) :
    multiIndexLen (Function.update (0 : Fin d → ℕ) i m) = m := by
  classical
  simp [multiIndexLen, Function.update_apply]

/-- Factorial `α! = ∏ i, (α i)!` of a multi-index `α : Fin d → ℕ`. -/
def multiIndexFact {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, (α i).factorial

theorem multiIndexFact_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFact α = ∏ i : Fin d, (α i).factorial := by
  rw [multiIndexFact]

theorem multiIndexFact_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFact α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

@[simp]
theorem multiIndexFact_zero {d : ℕ} : multiIndexFact (0 : Fin d → ℕ) = 1 := by
  simp [multiIndexFact]

/-- Monomial `x^α = ∏ i, (x i)^(α i)` for `x ∈ EuclideanSpace ℝ (Fin d)`. -/
def multiIndexPow {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, (x i) ^ (α i)

theorem multiIndexPow_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    multiIndexPow x α = ∏ i : Fin d, (x i) ^ (α i) := by
  rw [multiIndexPow]

@[simp]
theorem multiIndexPow_zero_index {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexPow x 0 = 1 := by
  simp [multiIndexPow]

theorem multiIndexPow_add_index {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d → ℕ) :
    multiIndexPow x (α + β) = multiIndexPow x α * multiIndexPow x β := by
  simp only [multiIndexPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem multiIndexPow_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    multiIndexPow (c • x) α = c ^ (multiIndexLen α) * multiIndexPow x α := by
  simp only [multiIndexPow, multiIndexLen, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem abs_multiIndexPow_le_norm_pow {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    |multiIndexPow x α| ≤ ‖x‖ ^ (multiIndexLen α) := by
  rw [multiIndexPow, multiIndexLen, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) (α i)

theorem abs_multiIndexPow_le_one_of_norm_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1) (α : Fin d → ℕ) : |multiIndexPow x α| ≤ 1 := by
  calc |multiIndexPow x α|
      ≤ ‖x‖ ^ (multiIndexLen α) := abs_multiIndexPow_le_norm_pow x α
    _ ≤ 1 ^ (multiIndexLen α) := pow_le_pow_left₀ (norm_nonneg x) hx _
    _ = 1 := one_pow _

theorem contDiff_multiIndexPow {d : ℕ} (α : Fin d → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α) := by
  classical
  unfold multiIndexPow
  have h : ∀ s : Finset (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (x i) ^ (α i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (((EuclideanSpace.proj a).contDiff).pow (α a)).mul ih
  exact h Finset.univ

/-- Canonical ordered list of coordinate indices repeating each `i : Fin d` exactly `α i` times. -/
def multiIndexList {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) i

theorem multiIndexList_length {d : ℕ} (α : Fin d → ℕ) :
    (multiIndexList α).length = multiIndexLen α := by
  simp only [multiIndexList, multiIndexLen, List.length_flatMap, List.length_replicate,
    Fin.sum_univ_def]

theorem multiIndexList_count {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (multiIndexList α).count i = α i := by
  classical
  simp only [multiIndexList, List.count_flatMap, Function.comp_def, List.count_replicate]
  have hsum :
      ((List.finRange d).map fun j ↦ if j == i then α j else 0).sum =
        ∑ j : Fin d, if j = i then α j else 0 := by
    rw [Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases hji : j = i <;> simp [hji]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i α]
  simp

/-- Canonical tuple of standard basis vectors in `EuclideanSpace ℝ (Fin d)` corresponding to `α`,
repeating `EuclideanSpace.single i 1` exactly `α i` times. -/
noncomputable def basisTuple {d : ℕ} (α : Fin d → ℕ) :
    Fin (multiIndexLen α) → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ EuclideanSpace.single
    ((multiIndexList α).get (k.cast (multiIndexList_length α).symm)) 1

theorem basisTuple_def {d : ℕ} (α : Fin d → ℕ) :
    basisTuple α = fun k ↦ EuclideanSpace.single
      ((multiIndexList α).get (k.cast (multiIndexList_length α).symm)) 1 := by
  unfold basisTuple
  rfl

/-- Mixed partial derivative `D^α u(x)` on `EuclideanSpace ℝ (Fin d)` defined via `iteratedFDeriv`
evaluated on `basisTuple α`. -/
noncomputable def partialDeriv {d : ℕ} (α : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (multiIndexLen α) u x (basisTuple α)

theorem partialDeriv_def {d : ℕ} (α : Fin d → ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α u x = iteratedFDeriv ℝ (multiIndexLen α) u x (basisTuple α) := by
  rw [partialDeriv]

@[simp]
theorem partialDeriv_zero_index {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialDeriv 0 u x = u x := by
  rw [partialDeriv]
  have h : ∀ (n : ℕ) (_ : n = 0) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ n u x v = u x := by
    rintro _ rfl v
    exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := u) (x := x) (m := v)
  exact h _ multiIndexLen_zero _

theorem partialDeriv_zero_fun {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_neg {d : ℕ} (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ -u y) x = -partialDeriv α u x := by
  change iteratedFDeriv ℝ (multiIndexLen α) (-u) x (basisTuple α) = -partialDeriv α u x
  rw [iteratedFDeriv_neg_apply]
  rfl

theorem partialDeriv_const_mul {d : ℕ} (α : Fin d → ℕ) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (multiIndexLen α) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ c * u y) x = c * partialDeriv α u x := by
  have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (x := x) (i := multiIndexLen α)
    (hu.contDiffAt (x := x)) (a := c)
  have h' := congrArg (fun L ↦ L (basisTuple α)) h
  have hfun : (fun y ↦ c * u y) = c • u := rfl
  rw [partialDeriv, hfun]
  simpa [partialDeriv, smul_eq_mul] using h'

theorem partialDeriv_add {d : ℕ} (α : Fin d → ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (multiIndexLen α) u) (hv : ContDiff ℝ (multiIndexLen α) v)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ u y + v y) x = partialDeriv α u x + partialDeriv α v x := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (x := x) (i := multiIndexLen α)
    (hu.contDiffAt (x := x)) (hv.contDiffAt (x := x))
  have h' := congrArg (fun L ↦ L (basisTuple α)) h
  have hfun : (fun y ↦ u y + v y) = u + v := rfl
  rw [partialDeriv, hfun]
  simpa [partialDeriv] using h'

theorem partialDeriv_sub {d : ℕ} (α : Fin d → ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (multiIndexLen α) u) (hv : ContDiff ℝ (multiIndexLen α) v)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ u y - v y) x = partialDeriv α u x - partialDeriv α v x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (x := x) (i := multiIndexLen α)
    (hu.contDiffAt (x := x)) (hv.contDiffAt (x := x))
  have h' := congrArg (fun L ↦ L (basisTuple α)) h
  have hfun : (fun y ↦ u y - v y) = u - v := rfl
  rw [partialDeriv, hfun]
  simpa [partialDeriv] using h'

theorem contDiff_partialDeriv {d : ℕ} {m k : ℕ} (α : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ((m + multiIndexLen α : ℕ) : WithTop ℕ∞) u) (hk : k ≤ m) :
    ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (partialDeriv α u) := by
  have hle : ((k : ℕ) : WithTop ℕ∞) + ((multiIndexLen α : ℕ) : WithTop ℕ∞) ≤
      ((m + multiIndexLen α : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right hk (multiIndexLen α)
  have h1 : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ (multiIndexLen α) u) :=
    (hu.of_le hle).iteratedFDeriv_right le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiIndexLen α) ↦
    EuclideanSpace ℝ (Fin d)) ℝ (basisTuple α)).contDiff.comp h1

theorem partialDeriv_comp_add_right {d : ℕ} (α : Fin d → ℕ) (a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ u (y + a)) x = partialDeriv α u (x + a) := by
  simp only [partialDeriv, iteratedFDeriv_comp_add_right]

theorem partialDeriv_comp_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (multiIndexLen α) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ u (c • y)) x = c ^ (multiIndexLen α) * partialDeriv α u (c • x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hcomp : iteratedFDeriv ℝ (multiIndexLen α) (u ∘ L) x =
      (iteratedFDeriv ℝ (multiIndexLen α) u (L x)).compContinuousLinearMap fun _ ↦ L :=
    L.iteratedFDeriv_comp_right hu x (by simp)
  have h' := congrArg (fun M ↦ M (basisTuple α)) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h'
  simpa [partialDeriv, Function.comp_def] using h'

/-- Any index tuple `idx : Fin m → Fin d` with coordinate multiplicities `α` evaluates
`iteratedFDeriv ℝ m u x` to `partialDeriv α u x` when `u` is `C^m`. -/
theorem iteratedFDeriv_eq_partialDeriv_of_count {d m : ℕ} (α : Fin d → ℕ)
    (hα : multiIndexLen α = m) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ m u)
    (x : EuclideanSpace ℝ (Fin d)) (idx : Fin m → Fin d)
    (hcount : ∀ i : Fin d, (Finset.univ.filter fun k : Fin m ↦ idx k = i).card = α i) :
    iteratedFDeriv ℝ m u x (fun k ↦ EuclideanSpace.single (idx k) 1) = partialDeriv α u x := by
  classical
  subst hα
  let g : Fin (multiIndexLen α) → Fin d :=
    fun k ↦ (multiIndexList α).get (k.cast (multiIndexList_length α).symm)
  have hg_count : ∀ i : Fin d,
      (Finset.univ.filter fun k : Fin (multiIndexLen α) ↦ g k = i).card = α i := by
    intro i
    rw [← multiIndexList_count α i]
    have hcard : (multiIndexList α).count i =
        ((List.finRange (multiIndexList α).length).filter
          fun k ↦ ((multiIndexList α).get k == i)).length := by
      rw [List.count_eq_length_filter]
      conv_lhs => rw [← List.ofFn_get (l := multiIndexList α)]
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    rw [hcard, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine Finset.card_bij (fun k _ ↦ k.cast (multiIndexList_length α).symm) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
      exact hk
    · intro k₁ _ k₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      refine ⟨k.cast (multiIndexList_length α), ?_, by ext; rfl⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      exact hk
  have hfiber : ∀ i : Fin d,
      Fintype.card {k : Fin (multiIndexLen α) // g k = i} =
        Fintype.card {k : Fin (multiIndexLen α) // idx k = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype, hg_count i, hcount i]
  let σ : Equiv.Perm (Fin (multiIndexLen α)) :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight fun i ↦ Fintype.equivOfCardEq (hfiber i)).trans
        (Equiv.sigmaFiberEquiv idx))
  have hidxσ : ∀ k : Fin (multiIndexLen α), idx (σ k) = g k := by
    intro k
    have hval : σ k = (Fintype.equivOfCardEq (hfiber (g k)) ⟨k, rfl⟩).1 := rfl
    rw [hval]
    exact (Fintype.equivOfCardEq (hfiber (g k)) ⟨k, rfl⟩).2
  have hperm := ProbabilityTheory.iteratedFDeriv_comp_perm hu x σ
    (fun k ↦ EuclideanSpace.single (idx k) 1)
  rw [← hperm, partialDeriv]
  congr 1
  funext k
  simp [basisTuple, g, hidxσ k]

/-! ### Signed measures: integration, total variation norm, scaling, densities -/

/-- Integral of `u : α → ℝ` against a signed measure `s`, defined via its Jordan decomposition. -/
noncomputable def signedIntegral {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (u : α → ℝ) : ℝ :=
  ∫ x, u x ∂s.toJordanDecomposition.posPart - ∫ x, u x ∂s.toJordanDecomposition.negPart

theorem signedIntegral_def {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (u : α → ℝ) :
    signedIntegral s u =
      ∫ x, u x ∂s.toJordanDecomposition.posPart - ∫ x, u x ∂s.toJordanDecomposition.negPart := by
  rw [signedIntegral]

/-- Total variation norm `‖s‖_TV = |s|(univ)` of a finite signed measure `s`. -/
noncomputable def tvNorm {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) : ℝ :=
  s.totalVariation.real Set.univ

theorem tvNorm_def {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    tvNorm s = s.totalVariation.real Set.univ := by
  rw [tvNorm]

theorem tvNorm_nonneg {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    0 ≤ tvNorm s :=
  measureReal_nonneg

@[simp]
theorem tvNorm_zero {α : Type*} [MeasurableSpace α] :
    tvNorm (0 : SignedMeasure α) = 0 := by
  simp [tvNorm, SignedMeasure.totalVariation_zero]

@[simp]
theorem tvNorm_neg {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    tvNorm (-s) = tvNorm s := by
  simp [tvNorm, SignedMeasure.totalVariation_neg]

theorem signedIntegral_zero_fun {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    signedIntegral s (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [signedIntegral]

theorem signedIntegral_zero_measure {α : Type*} [MeasurableSpace α] (u : α → ℝ) :
    signedIntegral (0 : SignedMeasure α) u = 0 := by
  simp [signedIntegral, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]

theorem signedIntegral_neg_measure {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (u : α → ℝ) :
    signedIntegral (-s) u = -signedIntegral s u := by
  simp only [signedIntegral, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]
  ring

theorem signedIntegral_neg_fun {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (u : α → ℝ) :
    signedIntegral s (fun x ↦ -u x) = -signedIntegral s u := by
  simp only [signedIntegral, integral_neg]
  ring

theorem signedIntegral_const_mul {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (c : ℝ) (u : α → ℝ) :
    signedIntegral s (fun x ↦ c * u x) = c * signedIntegral s u := by
  simp only [signedIntegral, integral_const_mul]
  ring

theorem signedIntegral_add {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {u v : α → ℝ}
    (hu : Integrable u s.totalVariation) (hv : Integrable v s.totalVariation) :
    signedIntegral s (fun x ↦ u x + v x) = signedIntegral s u + signedIntegral s v := by
  have htv : s.totalVariation =
      s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := rfl
  rw [htv] at hu hv
  simp only [signedIntegral]
  rw [integral_add hu.left_of_add_measure hv.left_of_add_measure,
    integral_add hu.right_of_add_measure hv.right_of_add_measure]
  ring

theorem signedIntegral_sub {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {u v : α → ℝ}
    (hu : Integrable u s.totalVariation) (hv : Integrable v s.totalVariation) :
    signedIntegral s (fun x ↦ u x - v x) = signedIntegral s u - signedIntegral s v := by
  have htv : s.totalVariation =
      s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := rfl
  rw [htv] at hu hv
  simp only [signedIntegral]
  rw [integral_sub hu.left_of_add_measure hv.left_of_add_measure,
    integral_sub hu.right_of_add_measure hv.right_of_add_measure]
  ring

theorem signedIntegral_const {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) (c : ℝ) :
    signedIntegral s (fun _ ↦ c) = c * s Set.univ := by
  simp only [signedIntegral, integral_const, smul_eq_mul]
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real s MeasurableSet.univ]
  ring

theorem abs_signedIntegral_le {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {u : α → ℝ} (hu : Integrable u s.totalVariation) :
    |signedIntegral s u| ≤ ∫ x, |u x| ∂s.totalVariation := by
  have htv : s.totalVariation =
      s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := rfl
  rw [htv] at hu ⊢
  have hpos : Integrable (fun x ↦ |u x|) s.toJordanDecomposition.posPart :=
    hu.left_of_add_measure.abs
  have hneg : Integrable (fun x ↦ |u x|) s.toJordanDecomposition.negPart :=
    hu.right_of_add_measure.abs
  rw [signedIntegral, integral_add_measure hpos hneg]
  calc |∫ x, u x ∂s.toJordanDecomposition.posPart - ∫ x, u x ∂s.toJordanDecomposition.negPart|
      ≤ |∫ x, u x ∂s.toJordanDecomposition.posPart| +
          |∫ x, u x ∂s.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ x, |u x| ∂s.toJordanDecomposition.posPart) +
          (∫ x, |u x| ∂s.toJordanDecomposition.negPart) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs

theorem totalVariation_toSignedMeasure_sub_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ≤ μ + ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  obtain ⟨P, hP, hPpos, hPneg, hpos_eq, hneg_eq⟩ := s.toJordanDecomposition_spec
  have hpos_le : s.toJordanDecomposition.posPart ≤ μ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [hpos_eq, s.toMeasureOfZeroLE_apply hPpos hP hA]
    have hPA : MeasurableSet (P ∩ A) := hP.inter hA
    have hs : s (P ∩ A) = μ.real (P ∩ A) - ν.real (P ∩ A) := by
      simp [s, Measure.toSignedMeasure_apply, hPA]
    have hle : s (P ∩ A) ≤ μ.real A := by
      rw [hs]
      have h1 : μ.real (P ∩ A) ≤ μ.real A := measureReal_mono Set.inter_subset_right
      have h2 : 0 ≤ ν.real (P ∩ A) := measureReal_nonneg
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
    exact ENNReal.coe_le_coe.mpr (Subtype.mk_le_mk.mpr hle)
  have hneg_le : s.toJordanDecomposition.negPart ≤ ν := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [hneg_eq, s.toMeasureOfLEZero_apply hPneg hP.compl hA]
    have hPA : MeasurableSet (Pᶜ ∩ A) := hP.compl.inter hA
    have hs : -s (Pᶜ ∩ A) = ν.real (Pᶜ ∩ A) - μ.real (Pᶜ ∩ A) := by
      simp [s, Measure.toSignedMeasure_apply, hPA]
    have hle : -s (Pᶜ ∩ A) ≤ ν.real A := by
      rw [hs]
      have h1 : ν.real (Pᶜ ∩ A) ≤ ν.real A := measureReal_mono Set.inter_subset_right
      have h2 : 0 ≤ μ.real (Pᶜ ∩ A) := measureReal_nonneg
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν A),
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
    exact ENNReal.coe_le_coe.mpr (Subtype.mk_le_mk.mpr hle)
  exact add_le_add hpos_le hneg_le

theorem signedIntegral_toSignedMeasure_sub {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α → ℝ}
    (hμ : Integrable u μ) (hν : Integrable u ν) :
    signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) u =
      (∫ x, u x ∂μ) - ∫ x, u x ∂ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  have hpos_eq : s.toJordanDecomposition.posPart + ν = s.toJordanDecomposition.negPart + μ := by
    ext A hA
    have h1 : s.toJordanDecomposition.posPart.real A -
        s.toJordanDecomposition.negPart.real A = μ.real A - ν.real A := by
      rw [← SignedMeasure.apply_eq_posPart_real_sub_negPart_real s hA]
      simp [s, Measure.toSignedMeasure_apply, hA]
    have h3 : (s.toJordanDecomposition.posPart + ν).real A =
        (s.toJordanDecomposition.negPart + μ).real A := by
      simp only [Measure.real] at h1 ⊢
      simp only [FunLike.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h3
  have hle := totalVariation_toSignedMeasure_sub_le μ ν
  have hs_int : Integrable u s.totalVariation := (hμ.add_measure hν).mono_measure hle
  have hpos_int : Integrable u s.toJordanDecomposition.posPart := hs_int.left_of_add_measure
  have hneg_int : Integrable u s.toJordanDecomposition.negPart := hs_int.right_of_add_measure
  have hint_eq : ∫ x, u x ∂(s.toJordanDecomposition.posPart + ν) =
      ∫ x, u x ∂(s.toJordanDecomposition.negPart + μ) := by rw [hpos_eq]
  rw [integral_add_measure hpos_int hν, integral_add_measure hneg_int hμ] at hint_eq
  rw [signedIntegral]
  linarith

/-- Dilation pushforward `s_ε` of a signed measure `s` under `x ↦ ε • x`. -/
noncomputable def signedScale {d : ℕ} (ε : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  (s.toJordanDecomposition.posPart.map (fun x ↦ ε • x)).toSignedMeasure -
    (s.toJordanDecomposition.negPart.map (fun x ↦ ε • x)).toSignedMeasure

theorem signedScale_def {d : ℕ} (ε : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    signedScale ε s =
      (s.toJordanDecomposition.posPart.map (fun x ↦ ε • x)).toSignedMeasure -
        (s.toJordanDecomposition.negPart.map (fun x ↦ ε • x)).toSignedMeasure := by
  rw [signedScale]

/-- Signed measure `w dx` on `EuclideanSpace ℝ (Fin d)` associated to an integrable density `w`. -/
noncomputable def signedMeasureOfDensity {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Integrable w volume) : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      _ < ⊤ := hw.2
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (-w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
      _ < ⊤ := hw.2
  (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)).toSignedMeasure -
    (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)).toSignedMeasure

theorem signedIntegral_signedMeasureOfDensity {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Integrable w volume) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (huw : Integrable (fun x ↦ u x * w x) volume)
    (hu_meas : AEStronglyMeasurable u volume) :
    signedIntegral (signedMeasureOfDensity hw) u = ∫ x, u x * w x := by
  have hpos_fin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      _ < ⊤ := hw.2
  have hneg_fin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (-w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
      _ < ⊤ := hw.2
  have hw_meas : AEMeasurable w volume := hw.aemeasurable
  have hw_pos_asm : AEStronglyMeasurable (fun x ↦ max (w x) 0) volume :=
    (hw_meas.max aemeasurable_const).aestronglyMeasurable
  have hw_neg_asm : AEStronglyMeasurable (fun x ↦ max (-w x) 0) volume :=
    (hw_meas.neg.max aemeasurable_const).aestronglyMeasurable
  have h1_int : Integrable (fun x ↦ max (w x) 0 * u x) volume := by
    refine huw.norm.mono' (hw_pos_asm.mul hu_meas) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, mul_comm |u x|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h2_int : Integrable (fun x ↦ max (-w x) 0 * u x) volume := by
    refine huw.norm.mono' (hw_neg_asm.mul hu_meas) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, mul_comm |u x|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hw_neg_meas : AEMeasurable (fun x ↦ -w x) volume := hw_meas.neg
  have h1 : Integrable u (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)) := by
    refine (integrable_withDensity_iff_integrable_smul₀ (f := fun x ↦ (max (w x) 0).toNNReal)
      (hw_meas.max aemeasurable_const).real_toNNReal).mpr ?_
    simpa [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (le_max_right _ _)] using h1_int
  have h2 : Integrable u (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)) := by
    refine (integrable_withDensity_iff_integrable_smul₀ (f := fun x ↦ (max (-w x) 0).toNNReal)
      (hw_neg_meas.max aemeasurable_const).real_toNNReal).mpr ?_
    simpa [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (le_max_right _ _)] using h2_int
  have h1_eq : (fun x ↦ (ENNReal.ofReal (max (w x) 0)).toReal • u x) =
      fun x ↦ max (w x) 0 * u x := by
    funext x; rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  have h2_eq : (fun x ↦ (ENNReal.ofReal (max (-w x) 0)).toReal • u x) =
      fun x ↦ max (-w x) 0 * u x := by
    funext x; rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  rw [signedMeasureOfDensity, signedIntegral_toSignedMeasure_sub _ _ h1 h2,
    integral_withDensity_eq_integral_toReal_smul₀ (hw_meas.max aemeasurable_const).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
      (hw_neg_meas.max aemeasurable_const).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    h1_eq, h2_eq, ← integral_sub h1_int h2_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hwx : 0 ≤ w x
  · rw [max_eq_left hwx, max_eq_right (by linarith)]; ring
  · push Not at hwx
    rw [max_eq_right hwx.le, max_eq_left (by linarith)]; ring

theorem tvNorm_signedMeasureOfDensity_le {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Integrable w volume) :
    tvNorm (signedMeasureOfDensity hw) ≤ ∫ x, |w x| := by
  have hpos_fin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      _ < ⊤ := hw.2
  have hneg_fin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (max (-w x) 0)
        ≤ ∫⁻ x, ‖w x‖ₑ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
      _ < ⊤ := hw.2
  have hle := totalVariation_toSignedMeasure_sub_le
    (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0))
    (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0))
  have htv : tvNorm (signedMeasureOfDensity hw) ≤
      (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)).real Set.univ +
        (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)).real Set.univ := by
    rw [tvNorm, signedMeasureOfDensity]
    calc ((volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)).toSignedMeasure -
            (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)).toSignedMeasure
          ).totalVariation.real Set.univ
        ≤ ((volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)) +
            (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0))).real Set.univ :=
          ENNReal.toReal_mono (measure_ne_top _ _) (hle Set.univ)
      _ = _ := by
          rw [Measure.real, FunLike.coe_add, Pi.add_apply,
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          rfl
  have hw_meas : AEMeasurable w volume := hw.aemeasurable
  have hw_pos_asm : AEStronglyMeasurable (fun x ↦ max (w x) 0) volume :=
    (hw_meas.max aemeasurable_const).aestronglyMeasurable
  have hw_neg_asm : AEStronglyMeasurable (fun x ↦ max (-w x) 0) volume :=
    (hw_meas.neg.max aemeasurable_const).aestronglyMeasurable
  have h1 : (volume.withDensity fun x ↦ ENNReal.ofReal (max (w x) 0)).real Set.univ =
      ∫ x, max (w x) 0 := by
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      hw_pos_asm).symm
  have h2 : (volume.withDensity fun x ↦ ENNReal.ofReal (max (-w x) 0)).real Set.univ =
      ∫ x, max (-w x) 0 := by
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      hw_neg_asm).symm
  have hi1 : Integrable (fun x ↦ max (w x) 0) volume :=
    hw.norm.mono' hw_pos_asm
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hi2 : Integrable (fun x ↦ max (-w x) 0) volume :=
    hw.norm.mono' hw_neg_asm
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  rw [h1, h2, ← integral_add hi1 hi2] at htv
  refine htv.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  by_cases hwx : 0 ≤ w x
  · rw [max_eq_left hwx, max_eq_right (by linarith), abs_of_nonneg hwx]; ring
  · push Not at hwx
    rw [max_eq_right hwx.le, max_eq_left (by linarith), abs_of_neg hwx]; ring

/-! ### Moment classes and test-function classes -/

/-- Moment class `𝔓_q(b)`: probability measures `μ` on `EuclideanSpace ℝ (Fin d)` with
`∫ ‖x‖^q dμ ≤ b^q`. -/
def HasMomentBound {d : ℕ} (q b : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) μ ∧
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂μ ≤ b ^ q

@[simp]
theorem hasMomentBound_iff {d : ℕ} (q b : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasMomentBound q b μ ↔
      IsProbabilityMeasure μ ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) μ ∧
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂μ ≤ b ^ q := by
  rw [HasMomentBound]

/-- Finite `q`-th absolute moment for a signed measure `s`. -/
def HasFiniteMomentSM {d : ℕ} (q : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) s.totalVariation

@[simp]
theorem hasFiniteMomentSM_iff {d : ℕ} (q : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentSM q s ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) s.totalVariation := by
  rw [HasFiniteMomentSM]

/-- `q`-th absolute moment bound `∫ ‖x‖^q d|s| ≤ b^q` for a signed measure `s` (eq. `(5.1)`). -/
def HasMomentBoundSM {d : ℕ} (q b : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  HasFiniteMomentSM q s ∧
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂s.totalVariation ≤ b ^ q

@[simp]
theorem hasMomentBoundSM_iff {d : ℕ} (q b : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    HasMomentBoundSM q b s ↔
      HasFiniteMomentSM q s ∧
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂s.totalVariation ≤ b ^ q := by
  rw [HasMomentBoundSM]

/-- Vanishing mixed moments up to order `p - 1` for a signed measure `s` (eq. `(2.2)`):
`∫ x^α ds(x) = 0` for all `|α| ≤ p - 1`. -/
def HasZeroMomentsUpTo {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 →
    signedIntegral s (fun x ↦ multiIndexPow x α) = 0

@[simp]
theorem hasZeroMomentsUpTo_iff {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    HasZeroMomentsUpTo p s ↔
      ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 →
        signedIntegral s (fun x ↦ multiIndexPow x α) = 0 := by
  rw [HasZeroMomentsUpTo]

/-- Equal mixed moments up to order `p - 1` for two measures `μ, ν`. -/
def HasEqualMomentsUpTo {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 →
    ∫ x, multiIndexPow x α ∂μ = ∫ x, multiIndexPow x α ∂ν

@[simp]
theorem hasEqualMomentsUpTo_iff {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    HasEqualMomentsUpTo p μ ν ↔
      ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 →
        ∫ x, multiIndexPow x α ∂μ = ∫ x, multiIndexPow x α ∂ν := by
  rw [HasEqualMomentsUpTo]

/-- Smoothing kernel condition `(3.1)`: `κ` is supported on `B_1`, has total mass `1`, and has
vanishing mixed moments `∫ x^α dκ = 0` for `1 ≤ |α| ≤ p - 1`. -/
def IsSmoothingKernel {d : ℕ} (p : ℕ)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  κ.totalVariation (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 ∧
    κ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 ∧
    ∀ α : Fin d → ℕ, 1 ≤ multiIndexLen α → multiIndexLen α ≤ p - 1 →
      signedIntegral κ (fun x ↦ multiIndexPow x α) = 0

@[simp]
theorem isSmoothingKernel_iff {d : ℕ} (p : ℕ)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    IsSmoothingKernel p κ ↔
      κ.totalVariation (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 ∧
        κ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 ∧
        ∀ α : Fin d → ℕ, 1 ≤ multiIndexLen α → multiIndexLen α ≤ p - 1 →
          signedIntegral κ (fun x ↦ multiIndexPow x α) = 0 := by
  rw [IsSmoothingKernel]

/-- Test class for Zolotarev semi-norm of order `p` on `ℝ^d`: `C^p`-smooth functions `u` with
`|D^α u(x)| ≤ 1` for every multi-index `α` of length `p` (eq. `(2.4)`). -/
def HasBoundedPartialDeriv {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (p : ℕ∞) u ∧
    ∀ α : Fin d → ℕ, multiIndexLen α = p → ∀ x : EuclideanSpace ℝ (Fin d),
      |partialDeriv α u x| ≤ 1

@[simp]
theorem hasBoundedPartialDeriv_iff {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedPartialDeriv p u ↔
      ContDiff ℝ (p : ℕ∞) u ∧
        ∀ α : Fin d → ℕ, multiIndexLen α = p → ∀ x : EuclideanSpace ℝ (Fin d),
          |partialDeriv α u x| ≤ 1 := by
  rw [HasBoundedPartialDeriv]

/-- Vanishing derivatives at the origin up to order `p - 1` (eq. `(2.3)`). -/
def HasZeroJetAtZero {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 → partialDeriv α u 0 = 0

@[simp]
theorem hasZeroJetAtZero_iff {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasZeroJetAtZero p u ↔
      ∀ α : Fin d → ℕ, multiIndexLen α ≤ p - 1 → partialDeriv α u 0 = 0 := by
  rw [HasZeroJetAtZero]

/-- Compactly supported smooth test class `U_r` from Section 5: `C^∞`-smooth functions supported
on `B_r` satisfying `(2.3)` and `(2.4)`. -/
def IsCompactTestFun {d : ℕ} (p : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧
    (∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0) ∧
    HasZeroJetAtZero p u ∧
    HasBoundedPartialDeriv p u

@[simp]
theorem isCompactTestFun_iff {d : ℕ} (p : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompactTestFun p r u ↔
      ContDiff ℝ (⊤ : ℕ∞) u ∧
        (∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0) ∧
        HasZeroJetAtZero p u ∧
        HasBoundedPartialDeriv p u := by
  rw [IsCompactTestFun]

/-- One-dimensional test class for `ζ_p` on `ℝ`: `C^p`-smooth functions `v : ℝ → ℝ` with
`|v^(p)(t)| ≤ 1` for all `t ∈ ℝ`. -/
def HasBoundedDeriv1D (p : ℕ) (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ (p : ℕ∞) v ∧ ∀ t : ℝ, |iteratedDeriv p v t| ≤ 1

@[simp]
theorem hasBoundedDeriv1D_iff (p : ℕ) (v : ℝ → ℝ) :
    HasBoundedDeriv1D p v ↔ ContDiff ℝ (p : ℕ∞) v ∧ ∀ t : ℝ, |iteratedDeriv p v t| ≤ 1 := by
  rw [HasBoundedDeriv1D]

/-! ### Zolotarev semi-norms, truncated semi-norms, and distances -/

/-- Extended-real Zolotarev semi-norm `‖s‖_{ζ_p}` of order `p` on `ℝ^d` (eq. `(2.1)`). -/
noncomputable def zolotarevESeminorm {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : HasBoundedPartialDeriv p u),
    ENNReal.ofReal |signedIntegral s u|

theorem zolotarevESeminorm_def {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevESeminorm p s =
      ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : HasBoundedPartialDeriv p u),
        ENNReal.ofReal |signedIntegral s u| := by
  rw [zolotarevESeminorm]

/-- Real-valued Zolotarev semi-norm `‖s‖_{ζ_p}` of order `p` on `ℝ^d`. -/
noncomputable def zolotarevSeminorm {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (zolotarevESeminorm p s).toReal

theorem zolotarevSeminorm_def {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevSeminorm p s = (zolotarevESeminorm p s).toReal := by
  rw [zolotarevSeminorm]

theorem zolotarevSeminorm_nonneg {d : ℕ} (p : ℕ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ zolotarevSeminorm p s :=
  ENNReal.toReal_nonneg

/-- Extended-real truncated Zolotarev semi-norm `‖s‖_{ζ_p(r)}` over `U_r` (eq. `(5.2)`). -/
noncomputable def zolotarevTruncESeminorm {d : ℕ} (p : ℕ) (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsCompactTestFun p r u),
    ENNReal.ofReal |signedIntegral s u|

theorem zolotarevTruncESeminorm_def {d : ℕ} (p : ℕ) (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevTruncESeminorm p r s =
      ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsCompactTestFun p r u),
        ENNReal.ofReal |signedIntegral s u| := by
  rw [zolotarevTruncESeminorm]

/-- Real-valued truncated Zolotarev semi-norm `‖s‖_{ζ_p(r)}`. -/
noncomputable def zolotarevTruncSeminorm {d : ℕ} (p : ℕ) (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (zolotarevTruncESeminorm p r s).toReal

theorem zolotarevTruncSeminorm_def {d : ℕ} (p : ℕ) (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevTruncSeminorm p r s = (zolotarevTruncESeminorm p r s).toReal := by
  rw [zolotarevTruncSeminorm]

theorem zolotarevTruncSeminorm_nonneg {d : ℕ} (p : ℕ) (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ zolotarevTruncSeminorm p r s :=
  ENNReal.toReal_nonneg

/-- Extended-real Zolotarev distance `ζ_p(μ, ν) = ‖μ - ν‖_{ζ_p}` between finite measures
on `ℝ^d` (eq. `(1.3)`). -/
noncomputable def zolotarevEDist {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ≥0∞ :=
  zolotarevESeminorm p (μ.toSignedMeasure - ν.toSignedMeasure)

theorem zolotarevEDist_def {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    zolotarevEDist p μ ν = zolotarevESeminorm p (μ.toSignedMeasure - ν.toSignedMeasure) := by
  rw [zolotarevEDist]

/-- Real-valued Zolotarev distance `ζ_p(μ, ν)` between finite measures on `ℝ^d`. -/
noncomputable def zolotarevDist {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  (zolotarevEDist p μ ν).toReal

theorem zolotarevDist_def {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    zolotarevDist p μ ν = (zolotarevEDist p μ ν).toReal := by
  rw [zolotarevDist]

theorem zolotarevDist_nonneg {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ zolotarevDist p μ ν :=
  ENNReal.toReal_nonneg

/-- Extended-real one-dimensional Zolotarev distance `ζ_p(μ, ν)` on `ℝ`. -/
noncomputable def zolotarevEDist1D (p : ℕ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (v : ℝ → ℝ) (_ : HasBoundedDeriv1D p v),
    ENNReal.ofReal |∫ x, v x ∂μ - ∫ x, v x ∂ν|

theorem zolotarevEDist1D_def (p : ℕ) (μ ν : Measure ℝ) :
    zolotarevEDist1D p μ ν =
      ⨆ (v : ℝ → ℝ) (_ : HasBoundedDeriv1D p v),
        ENNReal.ofReal |∫ x, v x ∂μ - ∫ x, v x ∂ν| := by
  rw [zolotarevEDist1D]

/-- Real-valued one-dimensional Zolotarev distance `ζ_p(μ, ν)` on `ℝ`. -/
noncomputable def zolotarevDist1D (p : ℕ) (μ ν : Measure ℝ) : ℝ :=
  (zolotarevEDist1D p μ ν).toReal

theorem zolotarevDist1D_def (p : ℕ) (μ ν : Measure ℝ) :
    zolotarevDist1D p μ ν = (zolotarevEDist1D p μ ν).toReal := by
  rw [zolotarevDist1D]

theorem zolotarevDist1D_nonneg (p : ℕ) (μ ν : Measure ℝ) :
    0 ≤ zolotarevDist1D p μ ν :=
  ENNReal.toReal_nonneg

/-- Extended-real max-sliced Zolotarev distance `sup_{|θ| = 1} ζ_p(μ_θ, ν_θ)`. -/
noncomputable def maxSlicedZolotarevEDist {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (θ : EuclideanSpace ℝ (Fin d)) (_ : ‖θ‖ = 1),
    zolotarevEDist1D p (μ.directionalMarginal θ) (ν.directionalMarginal θ)

theorem maxSlicedZolotarevEDist_def {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    maxSlicedZolotarevEDist p μ ν =
      ⨆ (θ : EuclideanSpace ℝ (Fin d)) (_ : ‖θ‖ = 1),
        zolotarevEDist1D p (μ.directionalMarginal θ) (ν.directionalMarginal θ) := by
  rw [maxSlicedZolotarevEDist]

/-- Real-valued max-sliced Zolotarev distance `sup_{|θ| = 1} ζ_p(μ_θ, ν_θ)`. -/
noncomputable def maxSlicedZolotarevDist {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (maxSlicedZolotarevEDist p μ ν).toReal

theorem maxSlicedZolotarevDist_def {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    maxSlicedZolotarevDist p μ ν = (maxSlicedZolotarevEDist p μ ν).toReal := by
  rw [maxSlicedZolotarevDist]

theorem maxSlicedZolotarevDist_nonneg {d : ℕ} (p : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ maxSlicedZolotarevDist p μ ν :=
  ENNReal.toReal_nonneg

/-! ### Volumes, exponents, and Fourier transform normalization -/

/-- `d`-dimensional Lebesgue volume `ω_d` of the closed unit Euclidean ball `B_1 ⊆ ℝ^d`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  rw [unitBallVol]

theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [unitBallVol, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_closedBall_lt_top⟩
  exact Metric.measure_closedBall_pos volume 0 zero_lt_one

/-- Exponent `β = 2 / (2 + d q / (p (q - p)))` appearing in Theorem 1.2. -/
noncomputable def zolotarevBeta (d p : ℕ) (q : ℝ) : ℝ :=
  2 / (2 + (d : ℝ) * q / ((p : ℝ) * (q - (p : ℝ))))

theorem zolotarevBeta_def (d p : ℕ) (q : ℝ) :
    zolotarevBeta d p q = 2 / (2 + (d : ℝ) * q / ((p : ℝ) * (q - (p : ℝ)))) := by
  rw [zolotarevBeta]

theorem zolotarevBeta_pos {d p : ℕ} {q : ℝ} (hp : 1 ≤ p) (hq : (p : ℝ) < q) :
    0 < zolotarevBeta d p q := by
  rw [zolotarevBeta]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hqp : 0 < q - p := sub_pos.mpr hq
  have hq0 : 0 < q := lt_trans hp0 hq
  positivity

theorem zolotarevBeta_lt_one {d p : ℕ} {q : ℝ} (hd : 1 ≤ d) (hp : 1 ≤ p) (hq : (p : ℝ) < q) :
    zolotarevBeta d p q < 1 := by
  rw [zolotarevBeta]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hqp : 0 < q - p := sub_pos.mpr hq
  have hq0 : 0 < q := lt_trans hp0 hq
  have hpos : 0 < (d : ℝ) * q / ((p : ℝ) * (q - (p : ℝ))) := by positivity
  rw [div_lt_one (by linarith)]
  linarith

/-- Exponent `β = 2 / (2 + d q / (q - 1))` appearing in Theorem 1.1. -/
noncomputable def wassersteinBeta (d : ℕ) (q : ℝ) : ℝ :=
  2 / (2 + (d : ℝ) * q / (q - 1))

theorem wassersteinBeta_def (d : ℕ) (q : ℝ) :
    wassersteinBeta d q = 2 / (2 + (d : ℝ) * q / (q - 1)) := by
  rw [wassersteinBeta]

theorem wassersteinBeta_eq_zolotarevBeta_one (d : ℕ) (q : ℝ) :
    wassersteinBeta d q = zolotarevBeta d 1 q := by
  simp [wassersteinBeta, zolotarevBeta]

/-- Paper Fourier transform `û(t) = ∫_{ℝ^d} e^{i ⟨t, x⟩} u(x) dx` (eq. `(6.1)`). -/
noncomputable def fourierTransformCW {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (u x : ℂ)

theorem fourierTransformCW_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    fourierTransformCW u t =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (u x : ℂ) := by
  rw [fourierTransformCW]

end Papers.arxiv_2506_17745
