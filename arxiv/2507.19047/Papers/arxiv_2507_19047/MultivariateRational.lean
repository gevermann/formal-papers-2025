module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19047.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Step Series and Recursive Structure

This module defines the multivariate step generating functions $A_d(x_1, \dots, x_d)$, their
diagonal specialization $x_i \mapsto q$ recovering $A_d(q)$, the embedding and shear ring
homomorphisms, and proves Lemma 3.4 (`lem:Ax:rec`) from Guru Sharan and Straub
(`arXiv:2507.19047`).

## Main declarations

- `mvStepSeries`, `mvStepSeries_def`, `coeff_mvStepSeries`, `constantCoeff_mvStepSeries`,
  `mvStepSeries_zero`
- `mvDiagEval`, `coeff_mvDiagEval`, `mvDiagEval_mvStepSeries`, `mvDiagEval_toMvPowerSeries`
- `mvInitSeries`, `coeff_mvInitSeries`, `mvInitSeries_toMvPowerSeries`
- `mvShearSeries`, `coeff_mvShearSeries`, `mvShearSeries_toMvPowerSeries`
- `mvStepSeries_rec` (Lemma 3.4, `\label{lem:Ax:rec}`)

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`
(`arXiv:2507.19047`): Section 3 (`sec:Ad`), `\label{eq:Ax:def}` and Lemma 3.4
(`\label{lem:Ax:rec}`).
-/

public section

namespace Papers.arxiv_2507_19047

open Finset
open scoped Polynomial

/-! ### Multivariate step series and diagonal specialization -/

/-- The multivariate step generating series $A_d(x_1, \dots, x_d)$ in
`MvPowerSeries (Fin d) R`. -/
def mvStepSeries (R : Type*) [Semiring R] (d : ℕ) : MvPowerSeries (Fin d) R :=
  fun e ↦ if IsStepTuple (fun i : Fin d ↦ e i) then 1 else 0

/-- Unfolding of `mvStepSeries`. -/
theorem mvStepSeries_def (R : Type*) [Semiring R] (d : ℕ) :
    mvStepSeries R d = fun e ↦ if IsStepTuple (fun i : Fin d ↦ e i) then 1 else 0 := by
  unfold mvStepSeries; rfl

/-- Coefficient extraction for `mvStepSeries`. -/
@[simp, grind =]
theorem coeff_mvStepSeries (R : Type*) [Semiring R] (d : ℕ) (e : Fin d →₀ ℕ) :
    MvPowerSeries.coeff e (mvStepSeries R d) =
      if IsStepTuple (fun i : Fin d ↦ e i) then 1 else 0 := by
  unfold mvStepSeries; rfl

/-- Constant coefficient of `mvStepSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_mvStepSeries (R : Type*) [Semiring R] (d : ℕ) :
    MvPowerSeries.constantCoeff (mvStepSeries R d) = 1 := by
  change MvPowerSeries.coeff (0 : Fin d →₀ ℕ) (mvStepSeries R d) = 1
  rw [coeff_mvStepSeries, ite_eq_left]
  exact (isStepTuple_def _).mpr fun i ↦ by simp

/-- $A_0() = 1$ in `MvPowerSeries (Fin 0) R`. -/
@[simp, grind =]
theorem mvStepSeries_zero (R : Type*) [Semiring R] : mvStepSeries R 0 = 1 := by
  ext e; classical
  obtain rfl : e = 0 := Subsingleton.elim e 0
  simp [MvPowerSeries.coeff_one]

private noncomputable def diagExponents (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun e ↦ ∑ i : Fin d, e i = n

private lemma mem_diagExponents {d n : ℕ} {e : Fin d →₀ ℕ} :
    e ∈ diagExponents d n ↔ ∑ i : Fin d, e i = n := by
  simp only [diagExponents, mem_filter, mem_map, Fintype.mem_piFinset, mem_range,
    Equiv.toEmbedding_apply]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨⟨fun i ↦ e i, fun i ↦ ?_, by simp⟩, hsum⟩⟩
  have hle : e i ≤ ∑ j : Fin d, e j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  dsimp only; omega

private lemma sum_diag_const {R : Type*} [Semiring R] (d n : ℕ) (F : MvPowerSeries (Fin d) R)
    (h0 : ∀ e : Fin d →₀ ℕ, e ≠ 0 → MvPowerSeries.coeff e F = 0) :
    (∑ e ∈ (Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).filter (fun e ↦ ∑ i, e i = n),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e) F) =
      if n = 0 then MvPowerSeries.constantCoeff F else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hset : ((Fintype.piFinset fun _ : Fin d ↦ range 1).filter
        (fun e ↦ ∑ i : Fin d, e i = 0)) = {fun _ ↦ 0} := by
      ext e
      simp only [mem_filter, Fintype.mem_piFinset, mem_range, sum_eq_zero_iff, mem_univ,
        true_implies, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ funext h, fun h ↦ ⟨fun i ↦ by simp [h], fun i ↦ by simp [h]⟩⟩
    rw [hset, sum_singleton, ite_eq_left rfl]
    have hzero : Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ 0) = 0 := by ext; simp
    rw [hzero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [ite_eq_right hn, sum_eq_zero]
    intro e he; simp only [mem_filter] at he
    apply h0; intro hz; apply hn
    have he0 : ∀ i : Fin d, e i = 0 := fun i ↦ by
      simpa using congr_arg (fun f : Fin d →₀ ℕ ↦ f i) hz
    simp [← he.2, he0]

/-- Diagonal specialization `MvPowerSeries (Fin d) R →+* PowerSeries R` sending $x_i \mapsto q$. -/
noncomputable def mvDiagEval {R : Type*} [Semiring R] (d : ℕ) :
    MvPowerSeries (Fin d) R →+* PowerSeries R where
  toFun F := PowerSeries.mk fun n ↦
    ∑ e ∈ (Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).filter (fun e ↦ ∑ i, e i = n),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e) F
  map_zero' := by ext n; simp
  map_one' := by
    ext n; classical
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [sum_diag_const _ _ _ fun e he ↦ by rw [MvPowerSeries.coeff_one, ite_eq_right he]]
    simp
  map_add' F G := by ext n; simp only [PowerSeries.coeff_mk, map_add, sum_add_distrib]
  map_mul' F G := by
    ext n; classical
    have hdiag (H : MvPowerSeries (Fin d) R) (m : ℕ) :
        (∑ e ∈ (Fintype.piFinset fun _ : Fin d ↦ range (m + 1)).filter (fun e ↦ ∑ i, e i = m),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e) H) =
        ∑ u ∈ diagExponents d m, MvPowerSeries.coeff u H := by
      rw [diagExponents, sum_filter, sum_filter, sum_map]; rfl
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, hdiag]
    simp_rw [MvPowerSeries.coeff_mul, sum_mul, mul_sum, ← sum_product']
    change (∑ x ∈ diagExponents d n, ∑ y ∈ antidiagonal x,
        MvPowerSeries.coeff y.1 F * MvPowerSeries.coeff y.2 G) =
      ∑ ab ∈ antidiagonal n, ∑ uv ∈ diagExponents d ab.1 ×ˢ diagExponents d ab.2,
        MvPowerSeries.coeff uv.1 F * MvPowerSeries.coeff uv.2 G
    rw [sum_sigma' (diagExponents d n) (fun x ↦ antidiagonal x)
        (fun _ y ↦ MvPowerSeries.coeff y.1 F * MvPowerSeries.coeff y.2 G),
      sum_sigma' (antidiagonal n) (fun ab ↦ diagExponents d ab.1 ×ˢ diagExponents d ab.2)
        (fun _ uv ↦ MvPowerSeries.coeff uv.1 F * MvPowerSeries.coeff uv.2 G)]
    refine sum_nbij' (fun x ↦ ⟨(∑ i : Fin d, x.2.1 i, ∑ i : Fin d, x.2.2 i), x.2⟩)
      (fun y ↦ ⟨y.2.1 + y.2.2, y.2⟩) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [mem_sigma, mem_diagExponents, mem_antidiagonal, mem_product] at hx ⊢
      refine ⟨?_, trivial, trivial⟩
      rw [← sum_add_distrib, ← hx.1]
      exact sum_congr rfl fun i _ ↦ congr_arg (fun f : Fin d →₀ ℕ ↦ f i) hx.2
    · simp only [mem_sigma, mem_antidiagonal, mem_product, mem_diagExponents] at hy ⊢
      refine ⟨?_, trivial⟩
      rw [← hy.1, ← hy.2.1, ← hy.2.2, ← sum_add_distrib]; rfl
    · simp only [mem_sigma, mem_diagExponents, mem_antidiagonal] at hx
      rcases x with ⟨a, uv⟩
      dsimp only
      congr 1
      exact hx.2
    · simp only [mem_sigma, mem_antidiagonal, mem_product, mem_diagExponents] at hy
      rcases y with ⟨ab, uv⟩
      dsimp only
      congr 1
      ext <;> dsimp only <;> [exact hy.2.1; exact hy.2.2]

/-- Coefficient extraction for `mvDiagEval`. -/
@[simp]
theorem coeff_mvDiagEval {R : Type*} [Semiring R] (d : ℕ) (F : MvPowerSeries (Fin d) R)
    (n : ℕ) :
    PowerSeries.coeff n (mvDiagEval d F) =
      ∑ e ∈ (Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).filter (fun e ↦ ∑ i, e i = n),
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm e) F := by
  dsimp [mvDiagEval]; exact PowerSeries.coeff_mk n _

/-- Diagonal specialization of `mvStepSeries R d` recovers `stepSeries R d`. -/
theorem mvDiagEval_mvStepSeries (R : Type*) [Semiring R] (d : ℕ) :
    mvDiagEval d (mvStepSeries R d) = stepSeries R d := by
  ext n
  rw [coeff_mvDiagEval, coeff_stepSeries, stepCount_def, stepTuples_def,
    Finset.card_filter, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [coeff_mvStepSeries]
  by_cases hsum : ∑ i : Fin d, u i = n <;> by_cases hstep : IsStepTuple u
  · simp [hsum, hstep]
  · simp [hsum, hstep]
  · simp [hsum]
  · simp [hsum]

/-- `mvDiagEval` restricts on multivariate polynomials to evaluation at $X_i = X$. -/
theorem mvDiagEval_toMvPowerSeries {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin d) R) :
    mvDiagEval d (p : MvPowerSeries (Fin d) R) =
      ((MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X) p : R[X]) : PowerSeries R) := by
  let lhs : MvPolynomial (Fin d) R →+* PowerSeries R :=
    (mvDiagEval d).comp MvPolynomial.coeToMvPowerSeries.ringHom
  let rhs : MvPolynomial (Fin d) R →+* PowerSeries R :=
    Polynomial.coeToPowerSeries.ringHom.comp
      (MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X)).toRingHom
  change lhs p = rhs p
  refine congr_arg (fun f : MvPolynomial (Fin d) R →+* PowerSeries R ↦ f p) ?_
  apply MvPolynomial.ringHom_ext
  · intro r; ext n; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, coeff_mvDiagEval,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.coeff_C]
    rw [sum_diag_const _ _ _ fun e he ↦ MvPowerSeries.coeff_C_of_ne_zero he r]
    simp
  · intro i; ext n; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, coeff_mvDiagEval,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst hn; rw [ite_eq_left rfl]
      have hmem : Pi.single i 1 ∈
          (Fintype.piFinset fun _ : Fin d ↦ range 2).filter (fun e ↦ ∑ j, e j = 1) := by
        simp only [mem_filter, Fintype.mem_piFinset, mem_range, sum_pi_single', mem_univ,
          ↓reduceIte, and_true]
        intro j; by_cases hj : j = i <;> simp [hj]
      rw [sum_eq_single (Pi.single i 1)]
      · rw [Finsupp.equivFunOnFinite_symm_single, MvPowerSeries.coeff_index_single_self_X]
      · intro e _ hne
        rw [MvPowerSeries.coeff_X, ite_eq_right]
        intro hsingle; apply hne
        have := congr_arg Finsupp.equivFunOnFinite hsingle
        simpa [Finsupp.equivFunOnFinite_single] using this
      · intro hnot; exact False.elim (hnot hmem)
    · rw [ite_eq_right hn, sum_eq_zero]
      intro e he; simp only [mem_filter] at he
      rw [MvPowerSeries.coeff_X, ite_eq_right]
      intro hsingle; apply hn
      rw [← he.2, ← show ∑ j : Fin d, (Finsupp.single i 1) j = 1 by simp]
      exact sum_congr rfl fun j _ ↦ by
        simpa using congr_arg (fun f : Fin d →₀ ℕ ↦ f j) hsingle

/-! ### Embedding, shear maps, and Lemma 3.4 -/

private noncomputable def restrictInit (d : ℕ) (e' : Fin (d + 1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ e' i.castSucc

private noncomputable def snocFinsupp {d : ℕ} (u : Fin d →₀ ℕ) (k : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ u i) k)

@[simp] private lemma restrictInit_apply {d : ℕ} (e' : Fin (d + 1) →₀ ℕ) (i : Fin d) :
    restrictInit d e' i = e' i.castSucc := rfl

@[simp] private lemma snocFinsupp_castSucc {d : ℕ} (u : Fin d →₀ ℕ) (k : ℕ) (i : Fin d) :
    snocFinsupp u k i.castSucc = u i := by simp [snocFinsupp]

@[simp] private lemma snocFinsupp_last {d : ℕ} (u : Fin d →₀ ℕ) (k : ℕ) :
    snocFinsupp u k (Fin.last d) = k := by simp [snocFinsupp]

@[simp] private lemma restrictInit_snoc {d : ℕ} (u : Fin d →₀ ℕ) (k : ℕ) :
    restrictInit d (snocFinsupp u k) = u := by ext i; simp

private lemma restrictInit_add {d : ℕ} (u' v' : Fin (d + 1) →₀ ℕ) :
    restrictInit d (u' + v') = restrictInit d u' + restrictInit d v' := by ext i; simp

private lemma restrictInit_zero (d : ℕ) : restrictInit d 0 = 0 := by ext i; simp

private lemma snocFinsupp_zero (d : ℕ) : snocFinsupp (0 : Fin d →₀ ℕ) 0 = 0 := by
  ext j; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

private lemma snocFinsupp_add {d : ℕ} (u₁ u₂ : Fin d →₀ ℕ) (k₁ k₂ : ℕ) :
    snocFinsupp u₁ k₁ + snocFinsupp u₂ k₂ = snocFinsupp (u₁ + u₂) (k₁ + k₂) := by
  ext j; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

private lemma snocFinsupp_eq_iff {d : ℕ} {e' : Fin (d + 1) →₀ ℕ} {u : Fin d →₀ ℕ} {k : ℕ} :
    e' = snocFinsupp u k ↔ e' (Fin.last d) = k ∧ restrictInit d e' = u :=
  ⟨fun h ↦ by subst h; simp, fun ⟨hl, hr⟩ ↦ by
    ext j; refine Fin.lastCases (by simp [hl]) (fun i ↦ by
      simpa [restrictInit] using congr_arg (fun f : Fin d →₀ ℕ ↦ f i) hr) j⟩

/-- Embedding `MvPowerSeries (Fin d) R →+* MvPowerSeries (Fin (d + 1)) R` with $x_{d+1}$ absent. -/
noncomputable def mvInitSeries (R : Type*) [Semiring R] (d : ℕ) :
    MvPowerSeries (Fin d) R →+* MvPowerSeries (Fin (d + 1)) R where
  toFun F e' :=
    if e' (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d e') F else 0
  map_zero' := by ext e'; change (if _ then _ else (0 : R)) = 0; simp
  map_one' := by
    ext e'; classical
    change (if e' (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d e') (1 : _) else 0) =
      MvPowerSeries.coeff e' 1
    simp only [MvPowerSeries.coeff_one]
    by_cases h0 : e' = 0
    · subst h0; simp [restrictInit_zero]
    · rw [ite_eq_right h0]
      split_ifs with hlast hr
      · exfalso; exact h0 ((snocFinsupp_eq_iff.mpr ⟨hlast, hr⟩).trans (snocFinsupp_zero d))
      · rfl
      · rfl
  map_add' F G := by
    ext e'
    change (if e' (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d e') (F + G) else 0) =
      (if e' (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d e') F else 0) +
      (if e' (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d e') G else 0)
    simp only [map_add]; split_ifs <;> simp
  map_mul' F G := by
    ext e'; classical
    let toSeries (H : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin (d + 1)) R := fun x ↦
      if x (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d x) H else 0
    have hto (H : MvPowerSeries (Fin d) R) (x : Fin (d + 1) →₀ ℕ) :
        MvPowerSeries.coeff x (toSeries H) =
          if x (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d x) H else 0 := rfl
    change toSeries (F * G) e' = MvPowerSeries.coeff e' (toSeries F * toSeries G)
    rw [MvPowerSeries.coeff_mul]
    simp_rw [hto]
    dsimp only [toSeries]
    by_cases hlast : e' (Fin.last d) = 0
    · rw [ite_eq_left hlast, MvPowerSeries.coeff_mul]
      let p : (Fin (d + 1) →₀ ℕ) × (Fin (d + 1) →₀ ℕ) → Prop :=
        fun x ↦ x.1 (Fin.last d) = 0 ∧ x.2 (Fin.last d) = 0
      have hfilt : (∑ x ∈ antidiagonal e',
          (if x.1 (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d x.1) F else 0) *
          (if x.2 (Fin.last d) = 0 then MvPowerSeries.coeff (restrictInit d x.2) G else 0)) =
          ∑ x ∈ (antidiagonal e').filter p,
            MvPowerSeries.coeff (restrictInit d x.1) F *
              MvPowerSeries.coeff (restrictInit d x.2) G := by
        rw [sum_filter]; refine sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp_all
      rw [hfilt]
      symm
      refine sum_nbij' (fun x ↦ (restrictInit d x.1, restrictInit d x.2))
        (fun y ↦ (snocFinsupp y.1 0, snocFinsupp y.2 0)) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
        (fun x hx ↦ ?_) (fun y _ ↦ by ext1 <;> simp) (fun _ _ ↦ rfl)
      · simp only [mem_filter, mem_antidiagonal] at hx ⊢; rw [← restrictInit_add, hx.1]
      · simp only [mem_antidiagonal, mem_filter, p] at hy ⊢
        refine ⟨?_, by simp, by simp⟩
        rw [snocFinsupp_add, add_zero, eq_comm, snocFinsupp_eq_iff]
        exact ⟨hlast, hy.symm⟩
      · simp only [mem_filter, mem_antidiagonal, p] at hx
        ext1 <;> exact (snocFinsupp_eq_iff.mpr ⟨by simp [hx.2.1, hx.2.2], rfl⟩).symm
    · rw [ite_eq_right hlast, sum_eq_zero]
      intro x hx; rw [mem_antidiagonal] at hx
      by_cases h1 : x.1 (Fin.last d) = 0
      · have h2 : x.2 (Fin.last d) ≠ 0 := fun h2 ↦ hlast <| by
          have := congr_arg (fun f : Fin (d + 1) →₀ ℕ ↦ f (Fin.last d)) hx
          simp only [Finsupp.add_apply] at this; omega
        simp [h1, h2]
      · simp [h1]

/-- Coefficient extraction for `mvInitSeries`. -/
@[simp]
theorem coeff_mvInitSeries (R : Type*) [Semiring R] (d : ℕ) (F : MvPowerSeries (Fin d) R)
    (e' : Fin (d + 1) →₀ ℕ) :
    MvPowerSeries.coeff e' (mvInitSeries R d F) =
      if e' (Fin.last d) = 0 then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ e' i.castSucc) F
      else 0 := by
  dsimp [mvInitSeries]; rfl

/-- `mvInitSeries` restricts on multivariate polynomials to `MvPolynomial.rename Fin.castSucc`. -/
theorem mvInitSeries_toMvPowerSeries {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin d) R) :
    mvInitSeries R d (p : MvPowerSeries (Fin d) R) =
      ((MvPolynomial.rename Fin.castSucc p : MvPolynomial (Fin (d + 1)) R) :
        MvPowerSeries (Fin (d + 1)) R) := by
  let lhs : MvPolynomial (Fin d) R →+* MvPowerSeries (Fin (d + 1)) R :=
    (mvInitSeries R d).comp MvPolynomial.coeToMvPowerSeries.ringHom
  let rhs : MvPolynomial (Fin d) R →+* MvPowerSeries (Fin (d + 1)) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.rename Fin.castSucc).toRingHom
  change lhs p = rhs p
  refine congr_arg (fun f : MvPolynomial (Fin d) R →+* MvPowerSeries (Fin (d + 1)) R ↦ f p) ?_
  apply MvPolynomial.ringHom_ext
  · intro r; ext e'; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, coeff_mvInitSeries,
      MvPowerSeries.coeff_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
    by_cases h0 : e' = 0
    · subst h0; simp [show (Finsupp.equivFunOnFinite.symm fun _ : Fin d ↦ 0) = 0 from by ext; simp]
    · rw [ite_eq_right h0]
      split_ifs with hlast hr
      · exfalso; exact h0 ((snocFinsupp_eq_iff.mpr ⟨hlast, hr⟩).trans (snocFinsupp_zero d))
      · rfl
      · rfl
  · intro i; ext e'; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, coeff_mvInitSeries,
      MvPowerSeries.coeff_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    have heq : (e' (Fin.last d) = 0 ∧ restrictInit d e' = Finsupp.single i 1) ↔
        e' = Finsupp.single i.castSucc 1 := by
      rw [← snocFinsupp_eq_iff]
      have hs : snocFinsupp (Finsupp.single i 1) 0 = Finsupp.single i.castSucc 1 := by
        ext j; refine Fin.lastCases (by simp [Fin.castSucc_ne_last i]) (fun k ↦ ?_) j
        simp [Finsupp.single_apply, (Fin.castSucc_injective _).eq_iff]
      rw [hs]
    change (if e' (Fin.last d) = 0 then if restrictInit d e' = Finsupp.single i 1 then 1 else 0
      else 0) = if e' = Finsupp.single i.castSucc 1 then 1 else 0
    by_cases h3 : e' = Finsupp.single i.castSucc 1
    · obtain ⟨h1, h2⟩ := heq.mpr h3
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    · simp only [ite_eq_right h3]
      by_cases h1 : e' (Fin.last d) = 0
      · have h2 : restrictInit d e' ≠ Finsupp.single i 1 := fun h2 ↦ h3 (heq.mp ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]

/-- Shear ring hom `MvPowerSeries (Fin (m + 1)) R →+* MvPowerSeries (Fin (m + 2)) R`
sending $x_{m+1} \mapsto x_{m+1} x_{m+2}$. -/
noncomputable def mvShearSeries (R : Type*) [Semiring R] (m : ℕ) :
    MvPowerSeries (Fin (m + 1)) R →+* MvPowerSeries (Fin (m + 2)) R where
  toFun F e' :=
    if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
      MvPowerSeries.coeff (restrictInit (m + 1) e') F
    else 0
  map_zero' := by ext e'; change (if _ then _ else (0 : R)) = 0; simp
  map_one' := by
    ext e'; classical
    change (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        MvPowerSeries.coeff (restrictInit (m + 1) e') (1 : _) else 0) =
      MvPowerSeries.coeff e' 1
    simp only [MvPowerSeries.coeff_one]
    by_cases h0 : e' = 0
    · subst h0; simp [restrictInit_zero]
    · rw [ite_eq_right h0]
      split_ifs with heq hr
      · exfalso; apply h0; ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [← heq]; simpa using congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) hr
        · simpa using congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f i) hr
      · rfl
      · rfl
  map_add' F G := by
    ext e'
    change (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        MvPowerSeries.coeff (restrictInit (m + 1) e') (F + G) else 0) =
      (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        MvPowerSeries.coeff (restrictInit (m + 1) e') F else 0) +
      (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        MvPowerSeries.coeff (restrictInit (m + 1) e') G else 0)
    simp only [map_add]; split_ifs <;> simp
  map_mul' F G := by
    ext e'; classical
    let toSeries (H : MvPowerSeries (Fin (m + 1)) R) : MvPowerSeries (Fin (m + 2)) R := fun x ↦
      if x (Fin.last m).castSucc = x (Fin.last (m + 1)) then
        MvPowerSeries.coeff (restrictInit (m + 1) x) H
      else 0
    have hto (H : MvPowerSeries (Fin (m + 1)) R) (x : Fin (m + 2) →₀ ℕ) :
        MvPowerSeries.coeff x (toSeries H) =
          if x (Fin.last m).castSucc = x (Fin.last (m + 1)) then
            MvPowerSeries.coeff (restrictInit (m + 1) x) H
          else 0 := rfl
    change toSeries (F * G) e' = MvPowerSeries.coeff e' (toSeries F * toSeries G)
    rw [MvPowerSeries.coeff_mul]
    simp_rw [hto]
    dsimp only [toSeries]
    by_cases heq : e' (Fin.last m).castSucc = e' (Fin.last (m + 1))
    · rw [ite_eq_left heq, MvPowerSeries.coeff_mul]
      let p : (Fin (m + 2) →₀ ℕ) × (Fin (m + 2) →₀ ℕ) → Prop :=
        fun x ↦ x.1 (Fin.last m).castSucc = x.1 (Fin.last (m + 1)) ∧
          x.2 (Fin.last m).castSucc = x.2 (Fin.last (m + 1))
      have hfilt : (∑ x ∈ antidiagonal e',
          (if x.1 (Fin.last m).castSucc = x.1 (Fin.last (m + 1)) then
            MvPowerSeries.coeff (restrictInit (m + 1) x.1) F else 0) *
          (if x.2 (Fin.last m).castSucc = x.2 (Fin.last (m + 1)) then
            MvPowerSeries.coeff (restrictInit (m + 1) x.2) G else 0)) =
          ∑ x ∈ (antidiagonal e').filter p,
            MvPowerSeries.coeff (restrictInit (m + 1) x.1) F *
              MvPowerSeries.coeff (restrictInit (m + 1) x.2) G := by
        rw [sum_filter]; refine sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp_all
      rw [hfilt]
      symm
      refine sum_nbij' (fun x ↦ (restrictInit (m + 1) x.1, restrictInit (m + 1) x.2))
        (fun y ↦ (snocFinsupp y.1 (y.1 (Fin.last m)), snocFinsupp y.2 (y.2 (Fin.last m))))
        (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
        (fun y _ ↦ by ext1 <;> simp) (fun _ _ ↦ rfl)
      · simp only [mem_filter, mem_antidiagonal] at hx ⊢; rw [← restrictInit_add, hx.1]
      · simp only [mem_antidiagonal, mem_filter, p] at hy ⊢
        refine ⟨?_, by simp, by simp⟩
        rw [snocFinsupp_add, eq_comm, snocFinsupp_eq_iff]
        refine ⟨?_, hy.symm⟩
        rw [← heq]
        simpa [restrictInit] using congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) hy.symm
      · simp only [mem_filter, mem_antidiagonal, p] at hx
        ext1 <;> exact (snocFinsupp_eq_iff.mpr ⟨by simp [hx.2.1, hx.2.2], rfl⟩).symm
    · rw [ite_eq_right heq, sum_eq_zero]
      intro x hx; rw [mem_antidiagonal] at hx
      by_cases h1 : x.1 (Fin.last m).castSucc = x.1 (Fin.last (m + 1))
      · have h2 : x.2 (Fin.last m).castSucc ≠ x.2 (Fin.last (m + 1)) := fun h2 ↦ heq <| by
          have ha := congr_arg (fun f : Fin (m + 2) →₀ ℕ ↦ f (Fin.last m).castSucc) hx
          have hb := congr_arg (fun f : Fin (m + 2) →₀ ℕ ↦ f (Fin.last (m + 1))) hx
          simp only [Finsupp.add_apply] at ha hb; omega
        simp [h1, h2]
      · simp [h1]

/-- Coefficient extraction for `mvShearSeries`. -/
@[simp]
theorem coeff_mvShearSeries (R : Type*) [Semiring R] (m : ℕ) (F : MvPowerSeries (Fin (m + 1)) R)
    (e' : Fin (m + 2) →₀ ℕ) :
    MvPowerSeries.coeff e' (mvShearSeries R m F) =
      if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) ↦ e' i.castSucc) F
      else 0 := by
  dsimp [mvShearSeries]; rfl

/-- `mvShearSeries` restricts on multivariate polynomials to substituting
$x_{m+1} \mapsto x_{m+1} x_{m+2}$. -/
theorem mvShearSeries_toMvPowerSeries {R : Type*} [CommSemiring R] (m : ℕ)
    (p : MvPolynomial (Fin (m + 1)) R) :
    mvShearSeries R m (p : MvPowerSeries (Fin (m + 1)) R) =
      ((MvPolynomial.aeval (fun i : Fin (m + 1) ↦
          if i = Fin.last m then
            MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
          else MvPolynomial.X i.castSucc) p : MvPolynomial (Fin (m + 2)) R) :
        MvPowerSeries (Fin (m + 2)) R) := by
  let lhs : MvPolynomial (Fin (m + 1)) R →+* MvPowerSeries (Fin (m + 2)) R :=
    (mvShearSeries R m).comp MvPolynomial.coeToMvPowerSeries.ringHom
  let g : Fin (m + 1) → MvPolynomial (Fin (m + 2)) R := fun i ↦
    if i = Fin.last m then
      MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
    else MvPolynomial.X i.castSucc
  let rhs : MvPolynomial (Fin (m + 1)) R →+* MvPowerSeries (Fin (m + 2)) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.aeval g).toRingHom
  change lhs p = rhs p
  refine congr_arg (fun f : MvPolynomial (Fin (m + 1)) R →+* MvPowerSeries (Fin (m + 2)) R ↦ f p) ?_
  apply MvPolynomial.ringHom_ext
  · intro r; ext e'; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, coeff_mvShearSeries,
      MvPowerSeries.coeff_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    by_cases h0 : e' = 0
    · subst h0
      simp [show (Finsupp.equivFunOnFinite.symm fun _ : Fin (m + 1) ↦ 0) = 0 from by ext; simp]
    · rw [ite_eq_right h0]
      split_ifs with heq hr
      · exfalso; apply h0; ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [← heq]; simpa using congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) hr
        · simpa using congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f i) hr
      · rfl
      · rfl
  · intro i; ext e'; classical
    simp only [lhs, rhs, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, coeff_mvShearSeries,
      MvPowerSeries.coeff_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, g]
    by_cases hi : i = Fin.last m
    · subst hi
      rw [ite_eq_left rfl, MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_X,
        MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial]
      have heq : (e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) ∧
          restrictInit (m + 1) e' = Finsupp.single (Fin.last m) 1) ↔
          e' = Finsupp.single (Fin.last m).castSucc 1 + Finsupp.single (Fin.last (m + 1)) 1 := by
        constructor
        · rintro ⟨h1, h2⟩
          ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · rw [← h1]
            simpa [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _).symm] using
              congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) h2
          · simpa [Finsupp.single_apply, (Fin.castSucc_injective _).eq_iff,
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k)] using
              congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) h2
        · rintro rfl
          refine ⟨by simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _)], ?_⟩
          ext k; simp [Finsupp.single_apply, (Fin.castSucc_injective _).eq_iff,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k)]
      change (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        if restrictInit (m + 1) e' = Finsupp.single (Fin.last m) 1 then 1 else 0 else 0) =
        if e' = Finsupp.single (Fin.last m).castSucc 1 + Finsupp.single (Fin.last (m + 1)) 1
        then 1 else 0
      by_cases h3 :
          e' = Finsupp.single (Fin.last m).castSucc 1 + Finsupp.single (Fin.last (m + 1)) 1
      · obtain ⟨h1, h2⟩ := heq.mpr h3
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right h3]
        by_cases h1 : e' (Fin.last m).castSucc = e' (Fin.last (m + 1))
        · have h2 : restrictInit (m + 1) e' ≠ Finsupp.single (Fin.last m) 1 :=
            fun h2 ↦ h3 (heq.mp ⟨h1, h2⟩)
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
    · rw [ite_eq_right hi, MvPolynomial.coe_X, MvPowerSeries.coeff_X]
      have heq : (e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) ∧
          restrictInit (m + 1) e' = Finsupp.single i 1) ↔
          e' = Finsupp.single i.castSucc 1 := by
        constructor
        · rintro ⟨h1, h2⟩; ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · rw [← h1]
            simpa [Finsupp.single_eq_of_ne (Ne.symm hi),
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm] using
              congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f (Fin.last m)) h2
          · simpa [Finsupp.single_apply, (Fin.castSucc_injective _).eq_iff] using
              congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) h2
        · rintro rfl
          have hne : (Fin.last m).castSucc ≠ i.castSucc :=
            fun h ↦ hi ((Fin.castSucc_injective _) h).symm
          refine ⟨by simp [Finsupp.single_eq_of_ne hne], ?_⟩
          ext k; simp [Finsupp.single_apply, (Fin.castSucc_injective _).eq_iff]
      change (if e' (Fin.last m).castSucc = e' (Fin.last (m + 1)) then
        if restrictInit (m + 1) e' = Finsupp.single i 1 then 1 else 0 else 0) =
        if e' = Finsupp.single i.castSucc 1 then 1 else 0
      by_cases h3 : e' = Finsupp.single i.castSucc 1
      · obtain ⟨h1, h2⟩ := heq.mpr h3
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right h3]
        by_cases h1 : e' (Fin.last m).castSucc = e' (Fin.last (m + 1))
        · have h2 : restrictInit (m + 1) e' ≠ Finsupp.single i 1 := fun h2 ↦ h3 (heq.mp ⟨h1, h2⟩)
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]

private lemma isStepTuple_snoc_iff {m : ℕ} (u : Fin (m + 2) → ℕ) :
    IsStepTuple u ↔
      IsStepTuple (fun j : Fin (m + 1) ↦ u j.castSucc) ∧
        u (Fin.last (m + 1)) ≤ u (Fin.last m).castSucc + 1 := by
  simp only [isStepTuple_def]
  exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩, fun ⟨hi, hl⟩ i ↦
    if h : i = Fin.last m then h ▸ hl else
      hi ⟨i.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h' ↦ h (Fin.ext h'))⟩⟩

/-- **Lemma 3.4** (`lem:Ax:rec`): Recursive identity for the multivariate step series
$(1 - x_{m+2}) A_{m+2}(x_1, \dots, x_{m+2}) = A_{m+1}(x_1, \dots, x_{m+1}) -
x_{m+2}^2 A_{m+1}(x_1, \dots, x_m, x_{m+1} x_{m+2})$. -/
theorem mvStepSeries_rec (R : Type*) [Ring R] (m : ℕ) :
    (1 - MvPowerSeries.X (Fin.last (m + 1))) * mvStepSeries R (m + 2) =
      mvInitSeries R (m + 1) (mvStepSeries R (m + 1)) -
        MvPowerSeries.X (Fin.last (m + 1)) ^ 2 * mvShearSeries R m (mvStepSeries R (m + 1)) := by
  ext e
  rw [sub_mul, one_mul, map_sub, map_sub, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul, one_mul, one_mul]
  simp only [coeff_mvStepSeries, coeff_mvInitSeries, coeff_mvShearSeries]
  have hsub (k : ℕ) (j : Fin (m + 2)) :
      (e - Finsupp.single (Fin.last (m + 1)) k) j =
        if j = Fin.last (m + 1) then e (Fin.last (m + 1)) - k else e j := by
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  have hc (k : ℕ) :
      (fun j : Fin (m + 1) ↦ (e - Finsupp.single (Fin.last (m + 1)) k) j.castSucc) =
        fun j : Fin (m + 1) ↦ e j.castSucc :=
    funext fun j ↦ by rw [hsub, ite_eq_right (Fin.castSucc_ne_last j)]
  have hc_init :
      (fun i : Fin (m + 1) ↦ (Finsupp.equivFunOnFinite.symm fun j : Fin (m + 1) ↦
          e j.castSucc) i) =
        fun j : Fin (m + 1) ↦ e j.castSucc := rfl
  have hc_shear (k : ℕ) :
      (fun i : Fin (m + 1) ↦ (Finsupp.equivFunOnFinite.symm fun j : Fin (m + 1) ↦
          (e - Finsupp.single (Fin.last (m + 1)) k) j.castSucc) i) =
        fun j : Fin (m + 1) ↦ e j.castSucc := by
    ext i
    change (e - Finsupp.single (Fin.last (m + 1)) k) i.castSucc = e i.castSucc
    rw [hsub, ite_eq_right (Fin.castSucc_ne_last i)]
  have hp (k : ℕ) :
      (e - Finsupp.single (Fin.last (m + 1)) k) (Fin.last m).castSucc =
        e (Fin.last m).castSucc := by
    rw [hsub, ite_eq_right (Fin.castSucc_ne_last _)]
  rcases hle0 : e (Fin.last (m + 1)) with _ | b
  · have hnot1 : ¬ Finsupp.single (Fin.last (m + 1)) 1 ≤ e := fun h ↦ by
      have := h (Fin.last (m + 1)); simp only [Finsupp.single_eq_same] at this; omega
    have hnot2 : ¬ Finsupp.single (Fin.last (m + 1)) 2 ≤ e := fun h ↦ by
      have := h (Fin.last (m + 1)); simp only [Finsupp.single_eq_same] at this; omega
    rw [ite_eq_right hnot1, ite_eq_right hnot2, sub_zero, sub_zero]
    simp only [isStepTuple_snoc_iff, hc_init, hle0]
    simp
  · rcases b with _ | c
    · have hle1 : Finsupp.single (Fin.last (m + 1)) 1 ≤ e :=
        Finsupp.single_le_iff.mpr (by omega)
      have hnot2 : ¬ Finsupp.single (Fin.last (m + 1)) 2 ≤ e := fun h ↦ by
        have := h (Fin.last (m + 1)); simp only [Finsupp.single_eq_same] at this; omega
      rw [ite_eq_left hle1, ite_eq_right hnot2, sub_zero]
      have hl1 : (e - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) (Fin.last (m + 1)) = 0 := by
        rw [hsub 1 (Fin.last (m + 1)), ite_eq_left rfl, hle0]
      simp only [isStepTuple_snoc_iff, hc 1, hp 1, hle0, hl1]
      simp
    · have hle1 : Finsupp.single (Fin.last (m + 1)) 1 ≤ e :=
        Finsupp.single_le_iff.mpr (by omega)
      have hle2 : Finsupp.single (Fin.last (m + 1)) 2 ≤ e :=
        Finsupp.single_le_iff.mpr (by omega)
      rw [ite_eq_left hle1, ite_eq_left hle2]
      have hl1 : (e - Finsupp.single (Fin.last (m + 1)) (1 : ℕ)) (Fin.last (m + 1)) = c + 1 := by
        rw [hsub 1 (Fin.last (m + 1)), ite_eq_left rfl, hle0]; omega
      have hl2 : (e - Finsupp.single (Fin.last (m + 1)) (2 : ℕ)) (Fin.last (m + 1)) = c := by
        rw [hsub 2 (Fin.last (m + 1)), ite_eq_left rfl, hle0]; omega
      simp only [isStepTuple_snoc_iff, hc 1, hc_shear 2, hp 1, hp 2, hle0, hl1, hl2]
      rw [ite_eq_right (by omega : c + 1 + 1 ≠ 0), zero_sub]
      by_cases hstep : IsStepTuple (fun j : Fin (m + 1) ↦ e j.castSucc)
      · simp only [hstep, true_and]
        by_cases heq : e (Fin.last m).castSucc = c
        · simp [heq]
        · rw [ite_eq_right heq, neg_zero]
          by_cases hle : c ≤ e (Fin.last m).castSucc
          · have h1 : c + 1 + 1 ≤ e (Fin.last m).castSucc + 1 := by omega
            have h2 : c + 1 ≤ e (Fin.last m).castSucc + 1 := by omega
            simp [h1, h2]
          · have h1 : ¬ (c + 1 + 1 ≤ e (Fin.last m).castSucc + 1) := by omega
            have h2 : ¬ (c + 1 ≤ e (Fin.last m).castSucc + 1) := by omega
            simp [h1, h2]
      · simp [hstep]

end Papers.arxiv_2507_19047
