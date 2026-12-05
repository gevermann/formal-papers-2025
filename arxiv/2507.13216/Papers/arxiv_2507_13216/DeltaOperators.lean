module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.FormalOperators
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Differential Operators `δ_i` and Shifted Multi-Homogeneous Components

This module defines the combinatorial differential operators `iterPderiv`, `deltaOp` ($\delta_i$),
and `zShiftDeltaOp` ($z^w \delta_i$) from `lemDFbetaiF` (§3.3) and Appendix A of
Fauvet–Menous–Sauzin (`arXiv:2507.13216v2`), together with their monomial actions,
multi-homogeneity, formal continuity, and the expansion of `orderedForestOp`.

## Main declarations

- `pderivCount`, `pderivCountVec`, `gammaCoeff`: coordinate multiplicities and falling
  factorials $\Gamma(i, m)$.
- `iterPderiv`, `deltaOp`, `zShiftDeltaOp`: iterated partial derivatives, $0$-homogeneous
  operators $\delta_i$, and shifted operators $z^w \delta_i$.
- `deltaOp_monomial`, `isMultiHomogeneous_deltaOp`, `zShiftDeltaOp_eq_lsmul_deltaOp_of_nonneg`,
  `zShiftDeltaOp_monomial`, `isMultiHomogeneous_zShiftDeltaOp`, `continuous_zShiftDeltaOp`:
  monomial eigenvalues, homogeneity, and formal continuity.
- `orderedForestOp_eq_sum_iterPderiv`: decomposition of `orderedForestOp` into `iterPderiv`.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex`.

- §3.3: `deltaOp`, `gammaCoeff`, `deltaOp_monomial`.
- Appendix A: `pderivCount`, `gammaCoeff`, `deltaOp`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

private lemma pderiv_comm_series {ν : ℕ} (i j : Fin ν) (φ : FormalSeries ν) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j φ) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i φ) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hadd : d + Finsupp.single i 1 + Finsupp.single j 1 =
        d + Finsupp.single j 1 + Finsupp.single i 1 := by ac_rfl
    have hdi : (d + Finsupp.single j (1 : ℕ)) i = d i := by
      rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), add_zero]
    have hdj : (d + Finsupp.single i (1 : ℕ)) j = d j := by
      rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_zero]
    rw [hadd, hdi, hdj]
    ring

/-- Number of indices `r : R` mapped to coordinate `k` (`d_k = card (i⁻¹(k))`). -/
def pderivCount {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) (k : Fin ν) : ℕ :=
  (Finset.univ.filter fun r : R ↦ i r = k).card

theorem pderivCount_eq {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) (k : Fin ν) :
    pderivCount i k = (Finset.univ.filter fun r : R ↦ i r = k).card := by
  rw [pderivCount]

/-- Multi-index `(d_1, …, d_ν) ∈ ℕ^ν` counting preimages of `i : R → Fin ν`. -/
noncomputable def pderivCountVec {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) : Fin ν →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (pderivCount i)

/-- Falling-factorial factor `∏_k (m_k)↓(d_k)` appearing in `deltaOp i (z^m)`. -/
def gammaCoeff {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) (m : Fin ν →₀ ℕ) : ℕ :=
  ∏ k : Fin ν, Nat.descFactorial (m k) (Finset.univ.filter fun r : R ↦ i r = k).card

theorem gammaCoeff_def {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) (m : Fin ν →₀ ℕ) :
    gammaCoeff i m = ∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k) := by
  simp only [gammaCoeff, pderivCount]

theorem gammaCoeff_eq_zero_of_lt {ν : ℕ} {R : Type*} [Fintype R] {i : R → Fin ν}
    {m : Fin ν →₀ ℕ} {k : Fin ν} (hk : m k < pderivCount i k) : gammaCoeff i m = 0 := by
  rw [gammaCoeff_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Nat.descFactorial_eq_zero_iff_lt.mpr hk)

private noncomputable def iterPderivList {ν : ℕ} :
    List (Fin ν) → (Fin ν → ℕ) → FormalOp ν
  | [], _ => LinearMap.id
  | k :: ks, m => ((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ m k) ∘ₗ
      iterPderivList ks m

/-- Iterated partial differential operator `∏_{k=1}^ν ∂_k^{m_k}`. -/
noncomputable def iterPderiv {ν : ℕ} (m : Fin ν → ℕ) : FormalOp ν :=
  iterPderivList (List.finRange ν) m

/-- Zero-homogeneous operator `δ_i = (∏_{r ∈ R} z_{i(r)}) (∏_{r ∈ R} ∂_{i(r)})`
(`lemDFbetaiF`). -/
noncomputable def deltaOp {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) : FormalOp ν :=
  (Algebra.lsmul ℂ ℂ (FormalSeries ν) (MvPowerSeries.monomial (pderivCountVec i) (1 : ℂ))) ∘ₗ
    iterPderiv (pderivCount i)

/-- Truncated shifted operator `z^w δ_i` restricted to `ℂ[[z]]` (`0` if `w + d_i ∉ ℕ^ν`). -/
noncomputable def zShiftDeltaOp {ν : ℕ} {R : Type*} [Fintype R] (w : Fin ν → ℤ)
    (i : R → Fin ν) : FormalOp ν :=
  if _ : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ) then
    (Algebra.lsmul ℂ ℂ (FormalSeries ν)
      (MvPowerSeries.monomial
        (Finsupp.equivFunOnFinite.symm fun k ↦ (w k + (pderivCount i k : ℤ)).toNat)
        (1 : ℂ))) ∘ₗ
      iterPderiv (pderivCount i)
  else 0

theorem zShiftDeltaOp_eq_of_nonneg {ν : ℕ} {R : Type*} [Fintype R] {w : Fin ν → ℤ}
    {i : R → Fin ν} (hw : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ)) :
    zShiftDeltaOp w i =
      (Algebra.lsmul ℂ ℂ (FormalSeries ν)
        (MvPowerSeries.monomial
          (Finsupp.equivFunOnFinite.symm fun k ↦ (w k + (pderivCount i k : ℤ)).toNat)
          (1 : ℂ))) ∘ₗ
        iterPderiv (pderivCount i) := by
  rw [zShiftDeltaOp, dite_eq_left hw]

theorem zShiftDeltaOp_eq_zero_of_not_nonneg {ν : ℕ} {R : Type*} [Fintype R] {w : Fin ν → ℤ}
    {i : R → Fin ν} (hw : ¬ ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ)) :
    zShiftDeltaOp w i = 0 := by
  rw [zShiftDeltaOp, dite_eq_right hw]

private lemma pderiv_monomial_single {ν : ℕ} (k : Fin ν) (m : Fin ν →₀ ℕ) :
    MvPowerSeries.pderiv k (MvPowerSeries.monomial m (1 : ℂ)) =
      (m k : ℂ) • MvPowerSeries.monomial (m - Finsupp.single k 1) 1 := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial]
  by_cases hmk : 1 ≤ m k
  · have hiff : m - Finsupp.single k 1 = d ↔ m = d + Finsupp.single k 1 := by
      rw [Finsupp.ext_iff, Finsupp.ext_iff]
      refine forall_congr' fun j ↦ ?_
      rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hjk
      · subst hjk; omega
      · omega
    split_ifs with h1 h2 h2
    · have hmk' : d k + 1 = m k := by
        have := congrArg (fun f : Fin ν →₀ ℕ ↦ f k) h1
        simpa using this
      rw [← hmk']
      push_cast
      ring
    · exact absurd (hiff.mpr h1.symm).symm h2
    · exact absurd (hiff.mp h2.symm).symm h1
    · simp
  · have hm0 : m k = 0 := by omega
    have hne : m ≠ d + Finsupp.single k 1 := fun h ↦ by
      have := congrArg (fun f : Fin ν →₀ ℕ ↦ f k) h
      simp [hm0] at this
    rw [hm0, Nat.cast_zero, zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul]

private lemma pderiv_pow_monomial {ν : ℕ} (k : Fin ν) (c : ℕ) (m : Fin ν →₀ ℕ) :
    (((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ c)
      (MvPowerSeries.monomial m (1 : ℂ))) =
      (Nat.descFactorial (m k) c : ℂ) • MvPowerSeries.monomial (m - Finsupp.single k c) 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    change (Nat.descFactorial (m k) c : ℂ) •
      MvPowerSeries.pderiv k (MvPowerSeries.monomial (m - Finsupp.single k c) (1 : ℂ)) = _
    rw [pderiv_monomial_single, smul_smul, Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hsub : m - Finsupp.single k c - Finsupp.single k 1 = m - Finsupp.single k (c + 1) := by
      ext j
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [hsub]
    congr 1
    rw [Nat.descFactorial_succ]
    push_cast
    ring

private lemma pderiv_comm_pow {ν : ℕ} (j k : Fin ν) (c : ℕ) (φ : FormalSeries ν) :
    MvPowerSeries.pderiv j
        (((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ c) φ) =
      ((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ c)
        (MvPowerSeries.pderiv j φ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change MvPowerSeries.pderiv j (MvPowerSeries.pderiv k _) =
      MvPowerSeries.pderiv k _
    rw [pderiv_comm_series, ih]

private lemma pderiv_comp_iterPderivList {ν : ℕ} (j : Fin ν) :
    ∀ (ks : List (Fin ν)) (m : Fin ν → ℕ),
      (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) j).toLinearMap ∘ₗ iterPderivList ks m =
        iterPderivList ks m ∘ₗ (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) j).toLinearMap := by
  intro ks m
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    ext1 φ
    simp only [iterPderivList, LinearMap.comp_apply, Derivation.coeFn_coe]
    rw [pderiv_comm_pow]
    have h1 := LinearMap.congr_fun ih φ
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe] at h1
    rw [h1]

private lemma iterPderivList_add_single_eq_of_notMem {ν : ℕ} (j : Fin ν) :
    ∀ (ks : List (Fin ν)) (m : Fin ν → ℕ), j ∉ ks →
      iterPderivList ks (fun r ↦ m r + if j = r then 1 else 0) = iterPderivList ks m := by
  intro ks m hj
  induction ks with
  | nil => rfl
  | cons r rs ih =>
    simp only [iterPderivList]
    have hne : j ≠ r := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hjrs : j ∉ rs := fun h ↦ hj (List.mem_cons_of_mem _ h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, ih hjrs]

private lemma iterPderivList_comp_pderiv {ν : ℕ} (j : Fin ν) :
    ∀ (ks : List (Fin ν)) (m : Fin ν → ℕ), ks.Nodup → j ∈ ks →
      iterPderivList ks m ∘ₗ (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) j).toLinearMap =
        iterPderivList ks (fun k ↦ m k + if j = k then 1 else 0) := by
  intro ks m hnd hj
  induction ks with
  | nil => exact absurd hj List.not_mem_nil
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [iterPderivList]
    by_cases hjk : j = k
    · subst hjk
      have hconst := iterPderivList_add_single_eq_of_notMem j ks m hnd.1
      have hjj : (if j = j then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hjj, pow_succ, hconst, LinearMap.comp_assoc, ← pderiv_comp_iterPderivList]
      ext1 φ; rfl
    · have hjks : j ∈ ks := (List.mem_cons.mp hj).resolve_left hjk
      have hjk0 : (if j = k then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjk
      rw [hjk0, add_zero, LinearMap.comp_assoc, ih hnd.2 hjks]

theorem iterPderiv_comp_pderiv {ν : ℕ} (m : Fin ν → ℕ) (j : Fin ν) :
    iterPderiv m ∘ₗ (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) j).toLinearMap =
      iterPderiv (fun k ↦ m k + if j = k then 1 else 0) :=
  iterPderivList_comp_pderiv j (List.finRange ν) m (List.nodup_finRange ν) (List.mem_finRange j)

theorem iterPderiv_zero {ν : ℕ} :
    iterPderiv (fun _ : Fin ν ↦ 0) = LinearMap.id := by
  rw [iterPderiv]
  induction List.finRange ν with
  | nil => rfl
  | cons k ks ih =>
    simp only [iterPderivList, pow_zero, ih, LinearMap.comp_id]
    rfl

private lemma iterPderivList_monomial {ν : ℕ} (ks : List (Fin ν)) (c m : Fin ν →₀ ℕ)
    (hnd : ks.Nodup) :
    iterPderivList ks c (MvPowerSeries.monomial m (1 : ℂ)) =
      (∏ k ∈ ks.toFinset, Nat.descFactorial (m k) (c k) : ℂ) •
        MvPowerSeries.monomial (m - ∑ k ∈ ks.toFinset, Finsupp.single k (c k)) 1 := by
  induction ks with
  | nil => simp [iterPderivList]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    have hk_not : k ∉ ks.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [iterPderivList, LinearMap.comp_apply, ih hnd.2, map_smul, pderiv_pow_monomial, smul_smul,
      List.toFinset_cons, Finset.prod_insert hk_not, Finset.sum_insert hk_not]
    have hcoeff : (m - ∑ r ∈ ks.toFinset, Finsupp.single r (c r)) k = m k := by
      rw [Finsupp.tsub_apply, Finset.sum_apply']
      have h0 : ∑ r ∈ ks.toFinset, Finsupp.single r (c r) k = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxk : x ≠ k := fun h ↦ hk_not (h ▸ hx)
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxk]
      rw [h0, tsub_zero]
    rw [hcoeff]
    have hsub :
        (m - ∑ r ∈ ks.toFinset, Finsupp.single r (c r)) - Finsupp.single k (c k) =
          m - (Finsupp.single k (c k) + ∑ r ∈ ks.toFinset, Finsupp.single r (c r)) := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [hsub]
    congr 1
    ring

private lemma iterPderiv_monomial {ν : ℕ} (c : Fin ν → ℕ) (m : Fin ν →₀ ℕ) :
    iterPderiv c (MvPowerSeries.monomial m (1 : ℂ)) =
      (∏ k : Fin ν, Nat.descFactorial (m k) (c k) : ℂ) •
        MvPowerSeries.monomial (m - Finsupp.equivFunOnFinite.symm c) 1 := by
  have h := iterPderivList_monomial (List.finRange ν) (Finsupp.equivFunOnFinite.symm c) m
    (List.nodup_finRange ν)
  have hfs : (List.finRange ν).toFinset = Finset.univ := by
    ext x; simp
  rw [hfs] at h
  simp only [Finsupp.coe_equivFunOnFinite_symm] at h
  have hsum : (∑ k : Fin ν, Finsupp.single k (c k)) = Finsupp.equivFunOnFinite.symm c := by
    ext j; simp [Finset.sum_apply', Finsupp.single_apply]
  simpa [iterPderiv, hsum] using h

/-- Explicit action of `deltaOp i` on a monomial `z^m` (`lemDFbetaiF`). -/
theorem deltaOp_monomial {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) (m : Fin ν →₀ ℕ) :
    deltaOp i (MvPowerSeries.monomial m 1) =
      (gammaCoeff i m : ℂ) • MvPowerSeries.monomial m 1 := by
  rw [deltaOp, LinearMap.comp_apply, iterPderiv_monomial, map_smul, Algebra.lsmul_apply,
    smul_eq_mul, MvPowerSeries.monomial_mul_monomial, mul_one]
  change (∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k) : ℂ) •
      MvPowerSeries.monomial (pderivCountVec i + (m - pderivCountVec i)) 1 = _
  by_cases hle : ∀ k : Fin ν, pderivCount i k ≤ m k
  · have hadd : pderivCountVec i + (m - pderivCountVec i) = m := by
      ext k
      simp only [pderivCountVec, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.coe_equivFunOnFinite_symm]
      have hk := hle k
      omega
    rw [hadd]
    have hgam : (∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k)) = gammaCoeff i m := by
      simp only [gammaCoeff, pderivCount]
    rw [← Nat.cast_prod, hgam]
  · push Not at hle
    rcases hle with ⟨k₀, hk₀⟩
    have hg0 : gammaCoeff i m = 0 := by
      rw [gammaCoeff]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Nat.descFactorial_eq_zero_iff_lt.mpr hk₀)
    have hp0 : (∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k)) = 0 := by
      simpa [gammaCoeff, pderivCount] using hg0
    rw [← Nat.cast_prod, hp0, hg0, Nat.cast_zero, zero_smul, zero_smul]

/-- Each operator `deltaOp i` is `0`-homogeneous (`lemDFbetaiF`). -/
theorem isMultiHomogeneous_deltaOp {ν : ℕ} {R : Type*} [Fintype R] (i : R → Fin ν) :
    IsMultiHomogeneous (deltaOp i) 0 := by
  rw [isMultiHomogeneous_def]
  intro m
  refine ⟨(gammaCoeff i m : ℂ), ?_⟩
  have hnn : isShiftExponentNonneg m (0 : Fin ν → ℤ) := fun k ↦ by simp
  rw [dite_eq_left hnn, deltaOp_monomial, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  congr 2
  ext k
  have hk := shiftExponent_apply_of_nonneg hnn k
  simp only [Pi.zero_apply, add_zero] at hk
  exact Nat.cast_injective (R := ℤ) hk

/-- When `w ≥ 0` coordinatewise, `zShiftDeltaOp w i` factors as `z^w ∘ deltaOp i`. -/
theorem zShiftDeltaOp_eq_lsmul_deltaOp_of_nonneg {ν : ℕ} {R : Type*} [Fintype R]
    {w : Fin ν → ℤ} (hw : ∀ k : Fin ν, 0 ≤ w k) (i : R → Fin ν) :
    zShiftDeltaOp w i =
      (Algebra.lsmul ℂ ℂ (FormalSeries ν)
        (MvPowerSeries.monomial
          (Finsupp.equivFunOnFinite.symm fun k ↦ (w k).toNat) (1 : ℂ))) ∘ₗ
        deltaOp i := by
  have hnn : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ) := fun k ↦ by
    have := hw k; omega
  rw [zShiftDeltaOp, dite_eq_left hnn, deltaOp, ← LinearMap.comp_assoc]
  congr 1
  ext1 φ
  simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, ← mul_assoc,
    MvPowerSeries.monomial_mul_monomial, mul_one]
  congr 3
  ext k
  apply Nat.cast_injective (R := ℤ)
  simp only [pderivCountVec, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm]
  have hk := hw k
  have hk' := hnn k
  omega

/-- Action of `zShiftDeltaOp w i` on a monomial `z^m`. -/
theorem zShiftDeltaOp_monomial {ν : ℕ} {R : Type*} [Fintype R] {w : Fin ν → ℤ}
    {i : R → Fin ν} (hw : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ)) (m : Fin ν →₀ ℕ) :
    zShiftDeltaOp w i (MvPowerSeries.monomial m 1) =
      (gammaCoeff i m : ℂ) • MvPowerSeries.monomial (shiftExponent m w) 1 := by
  rw [zShiftDeltaOp, dite_eq_left hw, LinearMap.comp_apply, iterPderiv_monomial, map_smul,
    Algebra.lsmul_apply, smul_eq_mul, MvPowerSeries.monomial_mul_monomial, mul_one]
  by_cases hle : ∀ k : Fin ν, pderivCount i k ≤ m k
  · have hsh : isShiftExponentNonneg m w := fun k ↦ by
      have hk := hw k; have hlk := hle k; omega
    have hexp :
        (Finsupp.equivFunOnFinite.symm fun k ↦ (w k + (pderivCount i k : ℤ)).toNat) +
            (m - Finsupp.equivFunOnFinite.symm (pderivCount i)) =
          shiftExponent m w := by
      ext k
      apply Nat.cast_injective (R := ℤ)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm,
        shiftExponent_apply_of_nonneg hsh k]
      have hk := hw k; have hlk := hle k
      omega
    rw [hexp]
    have hgam : (∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k)) = gammaCoeff i m := by
      simp only [gammaCoeff, pderivCount]
    rw [← Nat.cast_prod, hgam]
  · push Not at hle
    rcases hle with ⟨k₀, hk₀⟩
    have hg0 : gammaCoeff i m = 0 := by
      rw [gammaCoeff]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Nat.descFactorial_eq_zero_iff_lt.mpr hk₀)
    have hp0 : (∏ k : Fin ν, Nat.descFactorial (m k) (pderivCount i k)) = 0 := by
      simpa [gammaCoeff, pderivCount] using hg0
    rw [← Nat.cast_prod, hp0, hg0, Nat.cast_zero, zero_smul, zero_smul]

/-- Each operator `zShiftDeltaOp w i` is `w`-homogeneous. -/
theorem isMultiHomogeneous_zShiftDeltaOp {ν : ℕ} {R : Type*} [Fintype R]
    (w : Fin ν → ℤ) (i : R → Fin ν) : IsMultiHomogeneous (zShiftDeltaOp w i) w := by
  rw [isMultiHomogeneous_def]
  intro m
  by_cases hw : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ)
  · refine ⟨(gammaCoeff i m : ℂ), ?_⟩
    rw [zShiftDeltaOp_monomial hw]
    by_cases hsh : isShiftExponentNonneg m w
    · rw [dite_eq_left hsh, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    · rw [dite_eq_right hsh]
      have hex : ∃ k : Fin ν, m k < pderivCount i k := by
        by_contra hno
        push Not at hno
        exact hsh fun k ↦ by have := hw k; have := hno k; omega
      rcases hex with ⟨k₀, hk₀⟩
      have hg0 : gammaCoeff i m = 0 := by
        rw [gammaCoeff]
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Nat.descFactorial_eq_zero_iff_lt.mpr hk₀)
      rw [hg0, Nat.cast_zero, zero_smul]
  · refine ⟨0, ?_⟩
    rw [zShiftDeltaOp, dite_eq_right hw, LinearMap.zero_apply]
    split_ifs <;> simp

/-- Each operator `zShiftDeltaOp w i` is continuous in `MvPowerSeries.WithPiTopology`. -/
theorem continuous_zShiftDeltaOp {ν : ℕ} {R : Type*} [Fintype R]
    (w : Fin ν → ℤ) (i : R → Fin ν) : Continuous (zShiftDeltaOp w i) := by
  by_cases hw : ∀ k : Fin ν, 0 ≤ w k + (pderivCount i k : ℤ)
  · rw [zShiftDeltaOp, dite_eq_left hw]
    have hiter : ∀ (ks : List (Fin ν)) (c : Fin ν → ℕ),
        Continuous (iterPderivList ks c) := by
      intro ks c
      induction ks with
      | nil => exact continuous_id
      | cons k ks ih =>
        have hpow : ∀ n : ℕ, Continuous
            ⇑((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ n) := by
          intro n
          induction n with
          | zero => exact continuous_id
          | succ n ihn =>
            have heq : ⇑((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ (n + 1)) =
                fun φ ↦ MvPowerSeries.pderiv k
                  (((MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) k).toLinearMap ^ n) φ) := by
              ext φ; rw [pow_succ', mul_apply_eq_comp]; rfl
            rw [heq]
            exact (continuous_pderiv k).comp ihn
        rw [iterPderivList, LinearMap.coe_comp]
        exact (hpow (c k)).comp ih
    exact (continuous_const.mul (continuous_id : Continuous fun φ : FormalSeries ν ↦ φ)).comp
      (hiter (List.finRange ν) (pderivCount i))
  · rw [zShiftDeltaOp, dite_eq_right hw]
    exact continuous_zero

private lemma linearMap_comp_sum {ι : Type*} (s : Finset ι) {ν : ℕ}
    (f : FormalOp ν) (g : ι → FormalOp ν) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext1 φ; simp [map_sum]

private lemma linearMap_sum_comp {ι : Type*} (s : Finset ι) {ν : ℕ}
    (f : ι → FormalOp ν) (g : FormalOp ν) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext1 φ; simp

/-- Decomposition of `NForest.orderedForestOp op l` into a finite sum of `lsmul` compositions
with iterated partial derivatives `iterPderiv (pderivCount i)` (`lemDFbetaiF`). -/
theorem orderedForestOp_eq_sum_iterPderiv {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) (l : List (NTree ν)) :
    NForest.orderedForestOp op l =
      ∑ i : Fin l.length → Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν)
          (∏ r : Fin l.length, op l[r] (MvPowerSeries.X (i r)))) ∘ₗ
          iterPderiv (pderivCount i) := by
  induction l with
  | nil =>
    rw [NForest.orderedForestOp_nil]
    let zeroFn : Fin ([] : List (NTree ν)).length → Fin ν := Fin.elim0
    rw [Finset.sum_eq_single zeroFn
      (fun f _ hne ↦ absurd (funext fun r ↦ Fin.elim0 (r.cast List.length_nil)) hne)
      (fun h ↦ absurd (Finset.mem_univ zeroFn) h)]
    have hcnt : pderivCount zeroFn = fun _ ↦ 0 := by
      funext k; simp [pderivCount]
    rw [hcnt, iterPderiv_zero, LinearMap.comp_id]
    ext1 φ
    simp [Finset.univ_eq_empty]
  | cons U rest ih =>
    rw [NForest.orderedForestOp_cons, ih]
    let e : (Fin (U :: rest).length → Fin ν) ≃ Fin ν × (Fin rest.length → Fin ν) :=
      { toFun := fun i ↦ (i 0, fun r ↦ i r.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun i ↦ funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearMap_sum_comp, linearMap_comp_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hmul :
        (Algebra.lsmul ℂ ℂ (FormalSeries ν) (op U (MvPowerSeries.X j))) ∘ₗ
          (Algebra.lsmul ℂ ℂ (FormalSeries ν)
            (∏ r : Fin rest.length, op rest[r] (MvPowerSeries.X (i' r)))) =
          Algebra.lsmul ℂ ℂ (FormalSeries ν)
            (∏ r : Fin (U :: rest).length,
              op (U :: rest)[r] (MvPowerSeries.X (e.symm (j, i') r))) := by
      ext1 φ
      simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, e,
        Equiv.coe_fn_symm_mk]
      rw [← mul_assoc]
      congr 1
      symm
      let fp : Fin (rest.length + 1) → FormalSeries ν :=
        fun r ↦ op (U :: rest)[r] (MvPowerSeries.X (e.symm (j, i') r))
      exact (Fin.prod_univ_succ fp).trans (by rfl)
    have hcnt : pderivCount (e.symm (j, i')) =
        fun k ↦ pderivCount i' k + if j = k then 1 else 0 := by
      funext k
      simp only [pderivCount]
      have hcard :
          (Finset.univ.filter fun r : Fin (U :: rest).length ↦ e.symm (j, i') r = k).card =
            (if j = k then 1 else 0) +
              (Finset.univ.filter fun r : Fin rest.length ↦ i' r = k).card := by
        change (Finset.univ.filter fun r : Fin (rest.length + 1) ↦
            Fin.cons (α := fun _ ↦ Fin ν) j i' r = k).card = _
        simp only [Finset.card_filter]
        exact Fin.sum_univ_succ _
      rw [hcard, add_comm]
    rw [LinearMap.comp_assoc, iterPderiv_comp_pderiv, ← hcnt, ← LinearMap.comp_assoc, hmul]

end

end Papers.arxiv_2507_13216
