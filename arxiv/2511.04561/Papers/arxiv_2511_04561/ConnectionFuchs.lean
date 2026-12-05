module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.ConnectionGauge

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Sphere

/-!
# Fuchs' Relation, Generic Residual Spectral Data, and Splitting Gap (`Section 1.3`, Part 2)

Formalization of the residue-sum and irreducibility results of Section 1.3 (`\label{resspecd}`,
lines 494–538) of Mattia Morbello's paper `arXiv:2511.04561` under standard Lean axioms:

- Global residue theorem for rational `1`-forms on `ℙ¹_ℂ`
  (`ratFuncOneForm_sum_residue_add_infty_eq_zero`),
- **Fuchs' relation (`Remark \label{fuchs}`):** `fuchs_relation`,
- Genericity (`IsGenericConnSpectralData`) & Remark 1.11 (`\label{remfuchs}`),
- Irreducibility (`Rank2MeromorphicConnection.IsIrreducible`),
- **Splitting gap bound (`splitting_gap_le_polarDegree_sub_two`)** and `deg D = 4` classification
  (`splitBundle_classification_deg_four`).

See `ConnectionSplitting.lean` for Proposition 1.13 (`\label{corO1}`).
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 4. Global Residue Theorem, Spectral Data & Fuchs' Relation (`Remark \label{fuchs}`) -/

section FuchsRelation

theorem ratFuncOneForm_coeff_infty_eventuallyEq (r : RatFunc ℂ) :
    (ratFuncOneForm r).coeff OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w : ℂ ↦ -(w ^ 2)⁻¹ * r.eval (RingHom.id ℂ) w⁻¹ := by
  have hev : ∀ᶠ w : ℂ in 𝓝[≠] 0, r.denom.eval w⁻¹ ≠ 0 := by
    have hfin : ({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0}).Finite := by
      have hroot : (r.denom.roots.toFinset : Set ℂ).Finite := r.denom.roots.toFinset.finite_toSet
      refine (hroot.image (·⁻¹)).subset fun w hw ↦ ?_
      exact ⟨w⁻¹, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hw.2), inv_inv w⟩
    exact mem_nhdsWithin.mpr ⟨({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0})ᶜ,
      hfin.isClosed.isOpen_compl, fun h ↦ h.1 rfl, fun w hw hbad ↦ hw.1 ⟨hw.2, hbad⟩⟩
  filter_upwards [hev, self_mem_nhdsWithin] with w hw (hw0 : w ≠ 0)
  rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul, Pi.mul_apply,
    Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hw0,
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hw)]
  have hdz : TauCeti.RiemannSurface.sphereCoordinateDifferential.coeff OnePoint.invChart w =
      -(w ^ 2)⁻¹ := by
    have he_aff : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
        IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
      simpa only [OnePoint.chartAt_coe] using
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ))
    have he_inv : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
        IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
      simpa only [OnePoint.chartAt_infty] using
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ))
    have hy_aff : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ OnePoint.affineChart.source := by simp
    have hy_inv : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ OnePoint.invChart.source := by simp [inv_ne_zero hw0]
    have hchg := TauCeti.RiemannSurface.OneForm.coeff_eq_coeff_mul_deriv
      TauCeti.RiemannSurface.sphereCoordinateDifferential he_aff he_inv hy_aff hy_inv
    have hinv_val : OnePoint.invChart ((w⁻¹ : ℂ) : OnePoint ℂ) = w := by
      rw [← OnePoint.invChart_symm_of_ne_zero hw0]
      exact OnePoint.invChart.right_inv (by simp)
    rw [hinv_val, TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, one_mul]
      at hchg
    rw [hchg, OnePoint.affineChart_comp_invChart_symm, deriv_inv]
  rw [hdz]; ring

/-- **Global residue theorem for rational `1`-forms on `ℙ¹_ℂ`:** if `S : Finset ℂ` contains all
finite poles of `r : RatFunc ℂ` (all roots of `r.denom`), then
`(∑ a ∈ S, Res_a(r dx)) + Res_∞(r dx) = 0`. -/
theorem ratFuncOneForm_sum_residue_add_infty_eq_zero (r : RatFunc ℂ) (S : Finset ℂ)
    (hS : ∀ z : ℂ, r.denom.eval z = 0 → z ∈ S) :
    (∑ a ∈ S, (ratFuncOneForm r).residue (a : OnePoint ℂ)) +
      (ratFuncOneForm r).residue ∞ = 0 := by
  classical
  let ω := ratFuncOneForm r
  have hω : ∀ x : OnePoint ℂ, ω.MeromorphicAt x := ratFuncOneForm_meromorphicAt r
  have hres_zero : ∀ z : ℂ, z ∉ S → ω.residue (z : OnePoint ℂ) = 0 := fun z hz ↦ by
    have hdz : r.denom.eval z ≠ 0 := fun h0 ↦ hz (hS z h0)
    have hmul : (RatFunc.X - RatFunc.C z) * r =
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C z) * r.num) /
          algebraMap ℂ[X] (RatFunc ℂ) r.denom := by
      conv_lhs =>
        rw [← RatFunc.num_div_denom r,
          show (RatFunc.X - RatFunc.C z : RatFunc ℂ) =
            algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C z) by simp]
      rw [mul_div_assoc', ← map_mul]
    have hev := ratFunc_eval_eq_div_of_ne_zero hmul hdz
    rw [show ω.residue (z : OnePoint ℂ) = (ratFuncOneForm r).residue (z : OnePoint ℂ) from rfl,
      ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
    simp [Polynomial.eval_mul]
  let S' : Finset (OnePoint ℂ) := S.map ⟨((↑) : ℂ → OnePoint ℂ), OnePoint.coe_injective⟩
  let T : Finset (OnePoint ℂ) := ω.divisor.support ∪ insert ∞ S'
  have hsum_T : ∑ x ∈ T, ω.residue x = 0 := by
    rw [← TauCeti.RiemannSurface.OneForm.sum_residue_sphere hω]
    exact (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦
      TauCeti.RiemannSurface.OneForm.residue_eq_zero_of_notMem_support hω hx).symm
  have hsum_ins : ∑ x ∈ insert ∞ S', ω.residue x = ∑ x ∈ T, ω.residue x := by
    refine Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact absurd (Finset.mem_insert_self _ _) hx
    | coe z =>
      exact hres_zero z fun hz ↦
        hx (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hz))
  have hinf_not : (∞ : OnePoint ℂ) ∉ S' := by simp [S']
  rw [← hsum_T, ← hsum_ins, Finset.sum_insert hinf_not, Finset.sum_map, add_comm]
  rfl

private theorem residue_infty_C_div_X (c : ℂ) :
    (ratFuncOneForm (RatFunc.C c / RatFunc.X)).residue ∞ = -c := by
  have hsum := ratFuncOneForm_sum_residue_add_infty_eq_zero (RatFunc.C c / RatFunc.X) {0}
    fun z hz ↦ by
      rw [Finset.mem_singleton]
      by_contra hz0
      exact (isRegAt_def z _).mp (isRegAt_div (isRegAt_const z c) (isRegAt_X z)
        (by rw [eval_X]; exact hz0)) hz
  rw [Finset.sum_singleton] at hsum
  have h0 : (ratFuncOneForm (RatFunc.C c / RatFunc.X)).residue ((0 : ℂ) : OnePoint ℂ) = c := by
    rw [show (RatFunc.C c / RatFunc.X : RatFunc ℂ) = RatFunc.C c / (RatFunc.X - RatFunc.C 0) by
      simp]
    exact residue_coe_C_div_X_sub 0 c
  rw [h0] at hsum; linear_combination hsum

private theorem ratFuncDeriv_C_mul_X_zpow_div (c : ℂ) (hc : c ≠ 0) (k : ℤ) :
    ratFuncDeriv (RatFunc.C c * (RatFunc.X : RatFunc ℂ) ^ k) /
      (RatFunc.C c * (RatFunc.X : RatFunc ℂ) ^ k) = RatFunc.C (k : ℂ) / RatFunc.X := by
  have hx := x_ne_zero; have hc0 := ratFunc_C_ne_zero hc
  have hpow : ∀ n : ℕ, ratFuncDeriv ((RatFunc.X : RatFunc ℂ) ^ n) =
      RatFunc.C (n : ℂ) * (RatFunc.X : RatFunc ℂ) ^ (n - 1) := fun n ↦ by
    rw [ratFuncDeriv_pow, ratFuncDeriv_X, mul_one, map_natCast]
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ratFuncDeriv_mul, ratFuncDeriv_C, zero_mul, zero_add,
      hpow n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp [hc0, hx, pow_ne_zero m hx]
  · rw [zpow_negSucc, ratFuncDeriv_mul, ratFuncDeriv_C, zero_mul, zero_add, ratFuncDeriv_inv,
      hpow (n + 1), Nat.add_sub_cancel]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, map_neg, map_add, map_natCast,
      map_one, pow_succ]
    field_simp [hc0, hx, pow_ne_zero n hx]

/-- **Fuchs' Relation (`Remark \label{fuchs}`, lines 512–515):** for every rank-2 meromorphic
connection `(E, D, ∇)` on `ℙ¹_ℂ` and every finite set `S : Finset ℂ` containing all finite poles
of `tr Ω₀` (for example all finite points in `C.divisor.support`), the sum of trace residues
(sums of residual eigenvalues `κ_a⁺ + κ_a⁻`) equals `-deg E`:
`(∑ a ∈ S, tr(Res_a Ω₀)) + tr(Res_∞ Ω_∞) = -deg E`. -/
theorem fuchs_relation (C : Rank2MeromorphicConnection) (S : Finset ℂ)
    (hS : ∀ z : ℂ, (Matrix.trace C.omega0).denom.eval z = 0 → z ∈ S) :
    (∑ a ∈ S, (connResAt C.omega0 (a : OnePoint ℂ)).trace) +
      (connResAt C.omegaInf ∞).trace = -(C.bundle.degree : ℂ) := by
  have htr_res : ∀ (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (x : OnePoint ℂ),
      (connResAt Ω x).trace = (ratFuncOneForm (Matrix.trace Ω)).residue x := fun Ω x ↦ by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, connResAt_apply, connResAt_apply,
      ratFuncOneForm_residue_add]
  have hglobal := ratFuncOneForm_sum_residue_add_infty_eq_zero (Matrix.trace C.omega0) S hS
  have hcompat_tr : Matrix.trace C.omega0 = Matrix.trace C.omegaInf +
      ratFuncDeriv (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det /
        (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det := by
    rw [C.compat]; exact trace_gaugeTransform C.bundle.cocycle C.omegaInf
  have hdet_mem : IsRegularOnOverlap
      (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det := by
    have h0 := C.bundle.detBundle.cocycle_mem
    rwa [Rank2BundleP1.detBundle_cocycle] at h0
  have hdet_inv : IsRegularOnOverlap
      ((C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)⁻¹ := by
    have h1 := C.bundle.detBundle.inv_mem
    rw [Rank2BundleP1.detBundle_cocycle] at h1
    simpa [Units.val_inv_eq_inv_val] using h1
  obtain ⟨c, hc, hdet_eq⟩ := unit_isRegularOnOverlap_eq_C_mul_X_zpow
    C.bundle.cocycle.det_ne_zero hdet_mem hdet_inv
  have hlog : ratFuncDeriv (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det /
      (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.C ((-(C.bundle.degree : ℤ)) : ℂ) / RatFunc.X := by
    have hm : ((C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det).intDegree =
        -C.bundle.degree := by rw [Rank2BundleP1.degree_def]; omega
    conv_lhs => rw [hdet_eq]
    rw [ratFuncDeriv_C_mul_X_zpow_div c hc, hm]; push_cast; rfl
  have hinf : (ratFuncOneForm (Matrix.trace C.omega0)).residue ∞ =
      (ratFuncOneForm (Matrix.trace C.omegaInf)).residue ∞ + (C.bundle.degree : ℂ) := by
    rw [hcompat_tr, hlog, ratFuncOneForm_residue_add, residue_infty_C_div_X]
    simp
  simp only [htr_res]
  linear_combination hglobal - hinf

/-- **Definition (`Section 1.3`, lines 516–520):** a collection of residual spectral pairs
`a ↦ (κ⁺(a), κ⁻(a))` over a finite polar support `S : Finset (OnePoint ℂ)` is *generic* if for
every sign choice `ε : OnePoint ℂ → Bool`, `∑_{a ∈ S} κ^{ε a}(a) ∉ ℤ`, and for every `a ∈ S`,
`κ⁺(a) - κ⁻(a) ∉ ℤ`. -/
def IsGenericConnSpectralData (S : Finset (OnePoint ℂ))
    (κPlus κMinus : OnePoint ℂ → ℂ) : Prop :=
  (∀ ε : OnePoint ℂ → Bool,
    ∀ n : ℤ, (∑ a ∈ S, if ε a then κPlus a else κMinus a) ≠ (n : ℂ)) ∧
  (∀ a ∈ S, ∀ n : ℤ, κPlus a - κMinus a ≠ (n : ℂ))

/-- **Remark 1.11 (`\label{remfuchs}`, lines 522–524):** shifting residual eigenvalues by integers
`κ_a^± ↦ κ_a^± + m_a^±` (`m_a^± ∈ ℤ`) preserves the genericity condition. -/
theorem isGenericConnSpectralData_shift_int {S : Finset (OnePoint ℂ)}
    {κPlus κMinus : OnePoint ℂ → ℂ} (hgen : IsGenericConnSpectralData S κPlus κMinus)
    (mPlus mMinus : OnePoint ℂ → ℤ) :
    IsGenericConnSpectralData S (fun a ↦ κPlus a + mPlus a) (fun a ↦ κMinus a + mMinus a) := by
  refine ⟨fun ε n h ↦ ?_, fun a ha n h ↦ ?_⟩
  · apply hgen.1 ε (n - ∑ a ∈ S, if ε a then mPlus a else mMinus a)
    have hsplit : (∑ a ∈ S, if ε a then κPlus a + (mPlus a : ℂ) else κMinus a + (mMinus a : ℂ)) =
        (∑ a ∈ S, if ε a then κPlus a else κMinus a) +
          ∑ a ∈ S, ((if ε a then mPlus a else mMinus a : ℤ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by cases ε a <;> simp
    rw [hsplit] at h; simp only [Int.cast_sub, Int.cast_sum]; linear_combination h
  · apply hgen.2 a ha (n - mPlus a + mMinus a)
    push_cast; linear_combination h

end FuchsRelation

/-! ### 5. Irreducibility, Splitting Gap Bound & Proposition 1.13 (`\label{corO1}`) -/

section IrreducibilityAndProp113

/-- **Definition (`Section 1.3`, line 521):** a rank-2 meromorphic connection `(E, D, ∇)` on `ℙ¹_ℂ`
is *irreducible* if there is no `∇`-invariant rank-1 subbundle `L ⊆ E` (equivalently, no nonzero
rational section `v : Fin 2 → RatFunc ℂ` with `∇₀ v = ω • v` for some `ω : RatFunc ℂ`). -/
def Rank2MeromorphicConnection.IsIrreducible (C : Rank2MeromorphicConnection) : Prop :=
  ¬ ∃ v : Fin 2 → RatFunc ℂ, v ≠ 0 ∧ ∃ ω : RatFunc ℂ, covariantDeriv C.omega0 v = ω • v

/-- Irreducibility is invariant under meromorphic gauge equivalence. -/
theorem meromorphicGaugeEquivConn_isIrreducible_iff {C C' : Rank2MeromorphicConnection}
    (h : MeromorphicGaugeEquivConn C C') : C.IsIrreducible ↔ C'.IsIrreducible := by
  have himp : ∀ {A B : Rank2MeromorphicConnection}, MeromorphicGaugeEquivConn A B →
      A.IsIrreducible → B.IsIrreducible := by
    intro A B hAB hA ⟨v, hv0, ω, hω⟩
    rw [meromorphicGaugeEquivConn_def] at hAB
    rcases hAB with ⟨Ψ₀, _, _, h0, _⟩
    apply hA
    refine ⟨((Ψ₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ v,
      fun h0' ↦ hv0 <| by
        have := congrArg (Matrix.mulVec (Ψ₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) h0'
        rw [Matrix.mulVec_mulVec, gl_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this,
      ω, ?_⟩
    have hcomp := covariantDeriv_cocycle_compat Ψ₀ B.omega0
      (((Ψ₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, gl_mul_inv, Matrix.one_mulVec, hω, ← h0] at hcomp
    have h2 := congrArg (Matrix.mulVec
      ((Ψ₀⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) hcomp.symm
    rw [Matrix.mulVec_mulVec, gl_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    exact h2
  exact ⟨himp h, himp (meromorphicGaugeEquivConn_symm h)⟩

theorem ratFuncOneForm_order_zero (x : OnePoint ℂ) :
    (ratFuncOneForm 0).order x = ⊤ := by
  rw [TauCeti.RiemannSurface.OneForm.order_def]
  have hev : (ratFuncOneForm 0).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)] fun _ ↦ (0 : ℂ) := by
    cases x with
    | coe a =>
      rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 0 a] with z hz
      rw [hz, ← map_zero RatFunc.C, eval_C]
    | infty =>
      rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
      filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq 0] with w hw
      rw [hw, ← map_zero RatFunc.C, eval_C, mul_zero]
  rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_const]; simp

private theorem ratFuncOneForm_order_ne_top {r : RatFunc ℂ} (hr : r ≠ 0) (x : OnePoint ℂ) :
    (ratFuncOneForm r).order x ≠ ⊤ := by
  rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.order_smul
    ((TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r).meromorphicAt_finitePart x)
    (TauCeti.RiemannSurface.meromorphicAt_sphereCoordinateDifferential x),
    ← TauCeti.RiemannSurface.MeromorphicFunction.order_apply]
  have h1 : TauCeti.RiemannSurface.MeromorphicFunction.order x
      (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv r) ≠ ⊤ :=
    (TauCeti.RiemannSurface.MeromorphicFunction.order x).ne_top_iff.mpr
      ((map_ne_zero_iff TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv
        (AlgEquiv.injective _)).mpr hr)
  have h2 : TauCeti.RiemannSurface.sphereCoordinateDifferential.order x ≠ ⊤ := by
    cases x with
    | coe z => simp [TauCeti.RiemannSurface.order_sphereCoordinateDifferential_coe]
    | infty => simp [TauCeti.RiemannSurface.order_sphereCoordinateDifferential_infty]
  exact WithTop.add_ne_top.mpr ⟨h1, h2⟩

private theorem ratFuncOneForm_divisor_degree {r : RatFunc ℂ} (hr : r ≠ 0) :
    TauCeti.AlgebraicGeometry.WeilDivisor.degree (ratFuncOneForm r).divisor = -2 :=
  (TauCeti.RiemannSurface.isCanonicalDivisor_divisor (ratFuncOneForm_meromorphicAt r)
    (fun x ↦ ratFuncOneForm_order_ne_top hr x)).degree_eq_neg_two_of_sphere

theorem eventually_denom_inv_ne_zero (r : RatFunc ℂ) :
    ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), r.denom.eval w⁻¹ ≠ 0 := by
  have hfin : ({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0}).Finite := by
    have hroot : (r.denom.roots.toFinset : Set ℂ).Finite := r.denom.roots.toFinset.finite_toSet
    refine (hroot.image (·⁻¹)).subset fun w hw ↦ ?_
    exact ⟨w⁻¹, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hw.2),
      inv_inv w⟩
  exact mem_nhdsWithin.mpr ⟨({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0})ᶜ,
    hfin.isClosed.isOpen_compl, fun h ↦ h.1 rfl, fun w hw hbad ↦ hw.1 ⟨hw.2, hbad⟩⟩

theorem ratFuncOneForm_order_X_zpow_mul_infty (k : ℤ) (s : RatFunc ℂ) :
    (ratFuncOneForm ((RatFunc.X : RatFunc ℂ) ^ k * s)).order ∞ =
      ((-k : ℤ) : WithTop ℤ) + (ratFuncOneForm s).order ∞ := by
  have hcoeff : (ratFuncOneForm ((RatFunc.X : RatFunc ℂ) ^ k * s)).coeff OnePoint.invChart =ᶠ[
      𝓝[≠] (0 : ℂ)] fun w : ℂ ↦ (w ^ (-k)) * (ratFuncOneForm s).coeff OnePoint.invChart w := by
    filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq ((RatFunc.X : RatFunc ℂ) ^ k * s),
      ratFuncOneForm_coeff_infty_eventuallyEq s, eventually_denom_inv_ne_zero s,
      self_mem_nhdsWithin] with w h1 h2 hds (hw : w ≠ 0)
    have hregX : IsRegAt w⁻¹ ((RatFunc.X : RatFunc ℂ) ^ k) :=
      isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) (isRegularOnOverlap_X_zpow k)
    have hevX : ((RatFunc.X : RatFunc ℂ) ^ k).eval (RingHom.id ℂ) w⁻¹ = w ^ (-k) := by
      rcases k with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast, show (RatFunc.X : RatFunc ℂ) ^ n =
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ n) by simp, RatFunc.eval_algebraMap]
        simp [inv_pow, _root_.zpow_neg]
      · rw [zpow_negSucc, show ((RatFunc.X : RatFunc ℂ) ^ (n + 1))⁻¹ =
          1 / (RatFunc.X : RatFunc ℂ) ^ (n + 1) from inv_eq_one_div _]
        have hdiv : (1 : RatFunc ℂ) / (RatFunc.X : RatFunc ℂ) ^ (n + 1) =
            algebraMap ℂ[X] (RatFunc ℂ) 1 /
              algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ (n + 1)) := by simp
        have hden : (Polynomial.X ^ (n + 1) : ℂ[X]).eval w⁻¹ ≠ 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero _ (inv_ne_zero hw)
        rw [(ratFunc_eval_eq_div_of_ne_zero hdiv hden).2, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X, inv_pow, one_div, inv_inv, Int.neg_negSucc, ← zpow_natCast]
    rw [h1, h2, eval_mul_of_isRegAt hregX ((isRegAt_def _ _).mpr hds), hevX]; ring
  rw [TauCeti.RiemannSurface.OneForm.order_def, TauCeti.RiemannSurface.OneForm.order_def,
    OnePoint.chartAt_infty, OnePoint.invChart_infty, meromorphicOrderAt_congr hcoeff]
  have hs_mer : MeromorphicAt ((ratFuncOneForm s).coeff OnePoint.invChart) 0 := by
    simpa [TauCeti.RiemannSurface.OneForm.meromorphicAt_def, OnePoint.chartAt_infty,
      OnePoint.invChart_infty] using ratFuncOneForm_meromorphicAt s ∞
  have hpow_mer : MeromorphicAt (fun w : ℂ ↦ w ^ (-k)) 0 :=
    (analyticAt_id.meromorphicAt).zpow (-k)
  rw [show (fun w : ℂ ↦ w ^ (-k) * (ratFuncOneForm s).coeff OnePoint.invChart w) =
      (fun w : ℂ ↦ w ^ (-k)) * (ratFuncOneForm s).coeff OnePoint.invChart from rfl,
    meromorphicOrderAt_mul hpow_mer hs_mer]
  congr 1
  have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - (0 : ℂ)) 0 := analyticAt_id.sub analyticAt_const
  have hpow_ord : meromorphicOrderAt ((fun w : ℂ ↦ w - (0 : ℂ)) ^ (-k)) 0 =
      ((-k : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_zpow hsub_an.meromorphicAt, meromorphicOrderAt_id_sub_const]; simp
  have heq : (fun w : ℂ ↦ w ^ (-k)) = (fun w : ℂ ↦ w - (0 : ℂ)) ^ (-k) := by
    ext w; change w ^ (-k) = (w - 0) ^ (-k); simp
  rw [heq]; exact hpow_ord

/-- **Splitting Gap Bound (helper for Proposition 1.13, `\label{corO1}`, lines 539–544):** if an
irreducible rank-2 meromorphic connection `(E, D, ∇)` lives on `splitBundle a b = O(a) ⊕ O(b)`
with `a ≤ b`, then `b - a ≤ deg D - 2`. -/
theorem splitting_gap_le_polarDegree_sub_two {C : Rank2MeromorphicConnection} {a b : ℤ}
    (hE : C.bundle = splitBundle a b) (hirr : C.IsIrreducible) :
    b - a ≤ (C.divisor.sum fun _ n ↦ (n : ℤ)) - 2 := by
  let r : RatFunc ℂ := C.omega0 0 1
  let s : RatFunc ℂ := C.omegaInf 0 1
  have hrs : r = (RatFunc.X : RatFunc ℂ) ^ (a - b) * s := by
    have hcomp := congrFun (congrFun C.compat 0) 1
    rw [hE] at hcomp
    have hcoc := splitBundle_cocycle_val a b
    have hcoci := splitBundle_cocycle_inv_val a b
    rw [gaugeTransform_def, hcoc, hcoci] at hcomp
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ratFuncDeriv_zero, mul_zero, zero_mul, add_zero, zero_add] at hcomp
    change r = (RatFunc.X : RatFunc ℂ) ^ a * s * (RatFunc.X : RatFunc ℂ) ^ (-b) at hcomp
    rw [hcomp, mul_comm ((RatFunc.X : RatFunc ℂ) ^ a) s, mul_assoc,
      ← zpow_add₀ x_ne_zero, mul_comm]; ring_nf
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hirr
    refine ⟨![0, 1], fun h0 ↦ one_ne_zero (congrFun h0 1), C.omega0 1 1, ?_⟩
    ext i; fin_cases i
    · simp only [covariantDeriv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        ratFuncDeriv_zero, mul_zero, mul_one, zero_add]
      exact hr0
    · simp [covariantDeriv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratFuncDeriv_one]
  have hs_ne : s ≠ 0 := fun hs0 ↦ hr_ne (by rw [hrs, hs0, mul_zero])
  have hdeg : TauCeti.AlgebraicGeometry.WeilDivisor.degree (ratFuncOneForm r).divisor = -2 :=
    ratFuncOneForm_divisor_degree hr_ne
  classical
  let S : Finset (OnePoint ℂ) := (ratFuncOneForm r).divisor.support ∪ C.divisor.support ∪ {∞}
  have hsum_r :
      (∑ x ∈ S, TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm r).divisor x) =
      -2 := by
    rw [← hdeg]
    change (∑ x ∈ S, (ratFuncOneForm r).divisor x) = (ratFuncOneForm r).divisor.sum fun _ n ↦ n
    rw [Finsupp.sum]
    refine (Finset.sum_subset (fun x hx ↦ ?_) fun x _ hx ↦ by simpa using hx).symm
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hsum_D : (∑ x ∈ S, (C.divisor x : ℤ)) = C.divisor.sum fun _ n ↦ (n : ℤ) := by
    rw [Finsupp.sum]
    refine (Finset.sum_subset (fun x hx ↦ ?_) fun x _ hx ↦ by
      have : C.divisor x = 0 := Finsupp.notMem_support_iff.mp hx; simp [this]).symm
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hinf_mem : (∞ : OnePoint ℂ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hbound_fin : ∀ x ∈ S.erase ∞, -(C.divisor x : ℤ) ≤
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm r).divisor x := fun x hx ↦ by
    cases x with
    | infty => exact absurd rfl (Finset.ne_of_mem_erase hx)
    | coe z =>
      have h1 := C.pole_bound_finite z 0 1
      rw [← TauCeti.RiemannSurface.OneForm.coe_coeff_divisor (ratFuncOneForm_meromorphicAt r)
        (ratFuncOneForm_order_ne_top hr_ne (z : OnePoint ℂ))] at h1
      exact WithTop.coe_le_coe.mp h1
  have hbound_inf : (b - a) - (C.divisor ∞ : ℤ) ≤
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm r).divisor ∞ := by
    have h1 := C.pole_bound_infty 0 1
    have h2 : (ratFuncOneForm r).order ∞ =
        ((b - a : ℤ) : WithTop ℤ) + (ratFuncOneForm s).order ∞ := by
      rw [hrs, ratFuncOneForm_order_X_zpow_mul_infty (a - b) s]; congr 2; omega
    rw [← TauCeti.RiemannSurface.OneForm.coe_coeff_divisor (ratFuncOneForm_meromorphicAt r)
        (ratFuncOneForm_order_ne_top hr_ne ∞),
      ← TauCeti.RiemannSurface.OneForm.coe_coeff_divisor (ratFuncOneForm_meromorphicAt s)
        (ratFuncOneForm_order_ne_top hs_ne ∞)] at h2
    rw [← TauCeti.RiemannSurface.OneForm.coe_coeff_divisor (ratFuncOneForm_meromorphicAt s)
        (ratFuncOneForm_order_ne_top hs_ne ∞)] at h1
    have h1' : -(C.divisor ∞ : ℤ) ≤
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm s).divisor ∞ :=
      WithTop.coe_le_coe.mp h1
    have h2' : TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm r).divisor ∞ =
        (b - a) + TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm s).divisor ∞ :=
      WithTop.coe_injective (by simpa [WithTop.coe_add] using h2)
    omega
  have hsum_le : (b - a) - (∑ x ∈ S, (C.divisor x : ℤ)) ≤
      ∑ x ∈ S, TauCeti.AlgebraicGeometry.WeilDivisor.coeff (ratFuncOneForm r).divisor x := by
    rw [← Finset.add_sum_erase _ _ hinf_mem, ← Finset.add_sum_erase _ _ hinf_mem]
    have hfin_le := Finset.sum_le_sum hbound_fin
    rw [Finset.sum_neg_distrib] at hfin_le
    linarith
  rw [hsum_r, hsum_D] at hsum_le; linarith

/-- **Splitting-type arithmetic for `deg D = 4` (helper for Proposition 1.13, `\label{corO1}`,
lines 539–544):** for an irreducible connection on `O(a) ⊕ O(b)` (`a ≤ b`) with `deg D = 4`, the
gap is at most `2`, so even-degree bundles are `O(k) ⊕ O(k)` or `O(k-1) ⊕ O(k+1)`, odd-degree
bundles are `O(k-1) ⊕ O(k)`, and degree `-1` forces `O(-1) ⊕ O`. -/
theorem splitBundle_classification_deg_four {C : Rank2MeromorphicConnection} {a b : ℤ}
    (hE : C.bundle = splitBundle a b) (hab : a ≤ b) (hirr : C.IsIrreducible)
    (hdegD : (C.divisor.sum fun _ n ↦ n) = 4) :
    b - a ≤ 2 ∧
    (∀ k : ℤ, a + b = 2 * k → (a = k ∧ b = k) ∨ (a = k - 1 ∧ b = k + 1)) ∧
    (∀ k : ℤ, a + b = 2 * k - 1 → a = k - 1 ∧ b = k) ∧
    (C.bundle.degree = -1 → a = -1 ∧ b = 0) := by
  have hdegZ : (C.divisor.sum fun _ n ↦ (n : ℤ)) = 4 := by
    rw [Finsupp.sum, ← Nat.cast_sum, show (∑ x ∈ C.divisor.support, C.divisor x) = 4 from hdegD]
    norm_num
  have hgap : b - a ≤ 2 := by
    have h := splitting_gap_le_polarDegree_sub_two hE hirr; omega
  refine ⟨hgap, fun k hk ↦ by omega, fun k hk ↦ by omega, fun hd ↦ ?_⟩
  rw [hE, splitBundle_degree] at hd; omega

theorem ratFuncOneForm_order_add_ge {r s : RatFunc ℂ} {x : OnePoint ℂ} {m : ℤ}
    (hr : (m : WithTop ℤ) ≤ (ratFuncOneForm r).order x)
    (hs : (m : WithTop ℤ) ≤ (ratFuncOneForm s).order x) :
    (m : WithTop ℤ) ≤ (ratFuncOneForm (r + s)).order x := by
  have hev : (ratFuncOneForm (r + s)).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
      ((ratFuncOneForm r).coeff (chartAt ℂ x) + (ratFuncOneForm s).coeff (chartAt ℂ x)) := by
    have h0 := TauCeti.RiemannSurface.OneForm.coeff_chartAt_eventuallyEq
      (ratFuncOneForm_add_eventuallyEq r s x)
    simpa [TauCeti.RiemannSurface.OneForm.coeff_add] using h0
  rw [TauCeti.RiemannSurface.OneForm.order_def, meromorphicOrderAt_congr hev]
  have hr_m := (TauCeti.RiemannSurface.OneForm.meromorphicAt_def (ratFuncOneForm r) x).mp
    (ratFuncOneForm_meromorphicAt r x)
  have hs_m := (TauCeti.RiemannSurface.OneForm.meromorphicAt_def (ratFuncOneForm s) x).mp
    (ratFuncOneForm_meromorphicAt s x)
  rw [TauCeti.RiemannSurface.OneForm.order_def] at hr hs
  exact le_trans (le_min hr hs) (meromorphicOrderAt_add hr_m hs_m)

theorem ratFuncOneForm_order_sub_ge {r s : RatFunc ℂ} {x : OnePoint ℂ} {m : ℤ}
    (hr : (m : WithTop ℤ) ≤ (ratFuncOneForm r).order x)
    (hs : (m : WithTop ℤ) ≤ (ratFuncOneForm s).order x) :
    (m : WithTop ℤ) ≤ (ratFuncOneForm (r - s)).order x := by
  rw [sub_eq_add_neg]; refine ratFuncOneForm_order_add_ge hr ?_
  have hev : (ratFuncOneForm (-s)).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
      fun z ↦ -((ratFuncOneForm s).coeff (chartAt ℂ x) z) := by
    have h0 := TauCeti.RiemannSurface.OneForm.coeff_chartAt_eventuallyEq
      (ratFuncOneForm_add_eventuallyEq s (-s) x)
    have hzero : (ratFuncOneForm (s + -s)).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
        fun _ ↦ (0 : ℂ) := by
      rw [add_neg_cancel]
      cases x with
      | coe a =>
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 0 a] with z hz
        rw [hz, ← map_zero RatFunc.C, eval_C]
      | infty =>
        rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
        filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq 0] with w hw
        rw [hw, ← map_zero RatFunc.C, eval_C, mul_zero]
    filter_upwards [h0, hzero] with z hz hz0
    rw [TauCeti.RiemannSurface.OneForm.coeff_add, Pi.add_apply] at hz
    have hsum : (ratFuncOneForm s).coeff (chartAt ℂ x) z +
        (ratFuncOneForm (-s)).coeff (chartAt ℂ x) z = 0 := hz.symm.trans hz0
    linear_combination hsum
  rw [TauCeti.RiemannSurface.OneForm.order_def, meromorphicOrderAt_congr hev,
    show (fun z ↦ -(ratFuncOneForm s).coeff (chartAt ℂ x) z) =
      -((ratFuncOneForm s).coeff (chartAt ℂ x)) from rfl, meromorphicOrderAt_neg]
  simpa [TauCeti.RiemannSurface.OneForm.order_def] using hs

theorem ratFuncOneForm_order_C_mul_ge (c : ℂ) {r : RatFunc ℂ} {x : OnePoint ℂ} {m : ℤ}
    (hr : (m : WithTop ℤ) ≤ (ratFuncOneForm r).order x) :
    (m : WithTop ℤ) ≤ (ratFuncOneForm (RatFunc.C c * r)).order x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, zero_mul, ratFuncOneForm_order_zero]; exact le_top
  · have hev : (ratFuncOneForm (RatFunc.C c * r)).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
        fun z ↦ c * (ratFuncOneForm r).coeff (chartAt ℂ x) z := by
      cases x with
      | coe a =>
        rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq (RatFunc.C c * r) a,
          ratFuncOneForm_coeff_affine_eventuallyEq r a,
          eventually_denom_ne_zero r a] with z h1 h2 hd
        rw [h1, h2, eval_mul_of_isRegAt (isRegAt_const z c) ((isRegAt_def z r).mpr hd), eval_C]
      | infty =>
        rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
        filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq (RatFunc.C c * r),
          ratFuncOneForm_coeff_infty_eventuallyEq r, eventually_denom_inv_ne_zero r] with w h1 h2 hd
        rw [h1, h2, eval_mul_of_isRegAt (isRegAt_const w⁻¹ c) ((isRegAt_def w⁻¹ r).mpr hd), eval_C]
        ring
    rw [TauCeti.RiemannSurface.OneForm.order_def, meromorphicOrderAt_congr hev,
      show (fun z ↦ c * (ratFuncOneForm r).coeff (chartAt ℂ x) z) =
        (fun _ ↦ c) * (ratFuncOneForm r).coeff (chartAt ℂ x) from rfl,
      meromorphicOrderAt_mul analyticAt_const.meromorphicAt
        ((TauCeti.RiemannSurface.OneForm.meromorphicAt_def (ratFuncOneForm r) x).mp
          (ratFuncOneForm_meromorphicAt r x)),
      meromorphicOrderAt_const]
    simp only [hc, ↓reduceIte, zero_add]
    simpa [TauCeti.RiemannSurface.OneForm.order_def] using hr

theorem ratFuncOneForm_order_mul_X_sub_finite (a z : ℂ) (k : ℤ) (r : RatFunc ℂ) :
    (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ k * r)).order (z : OnePoint ℂ) =
      (if z = a then (k : WithTop ℤ) else 0) + (ratFuncOneForm r).order (z : OnePoint ℂ) := by
  have hev : (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ k * r)).coeff OnePoint.affineChart =ᶠ[
      𝓝[≠] z] fun w ↦ (w - a) ^ k * (ratFuncOneForm r).coeff OnePoint.affineChart w := by
    have hne : ∀ᶠ w : ℂ in 𝓝[≠] z, w - a ≠ 0 := by
      by_cases hza : z = a
      · subst hza; filter_upwards [self_mem_nhdsWithin] with w hw; exact sub_ne_zero.mpr hw
      · exact nhdsWithin_le_nhds
          ((isOpen_ne.preimage (continuous_id.sub continuous_const)).mem_nhds
          (sub_ne_zero.mpr hza))
    filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq ((RatFunc.X - RatFunc.C a) ^ k * r) z,
      ratFuncOneForm_coeff_affine_eventuallyEq r z, eventually_denom_ne_zero r z, hne] with
      w h1 h2 hd hwa
    have hreg : IsRegAt w ((RatFunc.X - RatFunc.C a) ^ k) := by
      rcases k with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast,
          show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ n =
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ n) by simp]
        exact isRegAt_poly w ((Polynomial.X - Polynomial.C a) ^ n)
      · rw [zpow_negSucc, show ((RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (n + 1))⁻¹ =
          1 / (RatFunc.X - RatFunc.C a) ^ (n + 1) from inv_eq_one_div _]
        have hpoly : (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (n + 1) =
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ (n + 1)) := by simp
        refine isRegAt_div (isRegAt_one w) (hpoly ▸ isRegAt_poly w _) ?_
        rw [hpoly, RatFunc.eval_algebraMap]
        simpa using pow_ne_zero (n + 1) hwa
    have hevP : ((RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ k).eval (RingHom.id ℂ) w =
        (w - a) ^ k := by
      rcases k with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast, show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ n =
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ n) by simp,
          RatFunc.eval_algebraMap]; simp
      · rw [zpow_negSucc, show ((RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (n + 1))⁻¹ =
          1 / (RatFunc.X - RatFunc.C a) ^ (n + 1) from inv_eq_one_div _]
        have hdiv : (1 : RatFunc ℂ) / (RatFunc.X - RatFunc.C a) ^ (n + 1) =
            algebraMap ℂ[X] (RatFunc ℂ) 1 /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ (n + 1)) := by simp
        have hden : ((Polynomial.X - Polynomial.C a) ^ (n + 1) : ℂ[X]).eval w ≠ 0 := by
          simp [pow_ne_zero _ hwa]
        rw [(ratFunc_eval_eq_div_of_ne_zero hdiv hden).2]; simp [zpow_negSucc, one_div]
    rw [h1, h2, eval_mul_of_isRegAt hreg ((isRegAt_def w r).mpr hd), hevP]
  have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
  rw [TauCeti.RiemannSurface.OneForm.order_def, TauCeti.RiemannSurface.OneForm.order_def,
    OnePoint.chartAt_coe, OnePoint.affineChart_coe, meromorphicOrderAt_congr hev,
    show (fun w : ℂ ↦ (w - a) ^ k * (ratFuncOneForm r).coeff OnePoint.affineChart w) =
      (fun w : ℂ ↦ w - a) ^ k * (ratFuncOneForm r).coeff OnePoint.affineChart from rfl,
    meromorphicOrderAt_mul (hsub_an.meromorphicAt.zpow k)
      (by simpa [TauCeti.RiemannSurface.OneForm.meromorphicAt_def, OnePoint.chartAt_coe,
            OnePoint.affineChart_coe] using ratFuncOneForm_meromorphicAt r (z : OnePoint ℂ))]
  congr 1
  by_cases hza : z = a
  · subst hza
    rw [meromorphicOrderAt_zpow hsub_an.meromorphicAt, meromorphicOrderAt_id_sub_const]; simp
  · rw [meromorphicOrderAt_zpow hsub_an.meromorphicAt]
    have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 :=
      (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hsub_an.meromorphicAt).mp
        ⟨z - a, sub_ne_zero.mpr hza, hsub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    simp [hza, h0]

theorem ratFuncOneForm_order_inv_X_sub_finite (a z : ℂ) :
    (ratFuncOneForm ((RatFunc.X - RatFunc.C a)⁻¹)).order (z : OnePoint ℂ) =
      if z = a then (-1 : ℤ) else 0 := by
  have h := ratFuncOneForm_order_mul_X_sub_finite a z (-1) 1
  rw [_root_.zpow_neg_one, mul_one] at h; rw [h]
  have h1 : (ratFuncOneForm 1).order (z : OnePoint ℂ) = 0 := by
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    have hev : (ratFuncOneForm 1).coeff OnePoint.affineChart =ᶠ[𝓝[≠] z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 1 z] with w hw
      rw [hw, ← map_one RatFunc.C, eval_C]
    rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_const]
    simp only [one_ne_zero, ↓reduceIte]
  rw [h1, add_zero]
  split_ifs <;> rfl

theorem ratFuncOneForm_order_mul_ratio_infty (a : ℂ) (k : ℤ) (r : RatFunc ℂ) :
    (ratFuncOneForm (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ k * r)).order ∞ =
      (ratFuncOneForm r).order ∞ := by
  have hev : (ratFuncOneForm (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ k * r)).coeff
      OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w ↦ (1 - a * w) ^ k * (ratFuncOneForm r).coeff OnePoint.invChart w := by
    have hne : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 1 - a * w ≠ 0 :=
      nhdsWithin_le_nhds <| (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
        continuous_id))).mem_nhds (by simp)
    filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq
        (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ k * r),
      ratFuncOneForm_coeff_infty_eventuallyEq r, eventually_denom_inv_ne_zero r, hne,
      self_mem_nhdsWithin] with w h1 h2 hd h1aw (hw : w ≠ 0)
    have hrat_eq : ((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ) =
        1 - RatFunc.C a * (RatFunc.X : RatFunc ℂ)⁻¹ := by
      field_simp [x_ne_zero]
    have hreg1 : IsRegAt w⁻¹ ((RatFunc.X - RatFunc.C a) / RatFunc.X) := by
      rw [hrat_eq]
      exact isRegAt_sub (isRegAt_one _) (isRegAt_mul (isRegAt_const _ a)
        (isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) isRegularOnOverlap_X_inv))
    have hev1 : ((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ).eval (RingHom.id ℂ) w⁻¹ =
        1 - a * w := by
      rw [hrat_eq, eval_sub_of_isRegAt (isRegAt_one _) (isRegAt_mul (isRegAt_const _ a)
          (isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) isRegularOnOverlap_X_inv)),
        show (1 : RatFunc ℂ).eval (RingHom.id ℂ) w⁻¹ = 1 by rw [← map_one RatFunc.C, eval_C],
        eval_mul_of_isRegAt (isRegAt_const _ a)
          (isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) isRegularOnOverlap_X_inv), eval_C]
      have hinv : ((RatFunc.X : RatFunc ℂ)⁻¹).eval (RingHom.id ℂ) w⁻¹ = w := by
        have hdiv : (RatFunc.X : RatFunc ℂ)⁻¹ =
            algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
          rw [inv_eq_one_div, map_one, RatFunc.algebraMap_X]
        rw [(ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [hw])).2]; simp
      rw [hinv]
    have hregk : IsRegAt w⁻¹ (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ k) ∧
        (((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ) ^ k).eval (RingHom.id ℂ) w⁻¹ =
          (1 - a * w) ^ k := by
      have hpow_reg : ∀ n : ℕ, IsRegAt w⁻¹ (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ n) ∧
          (((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ) ^ n).eval (RingHom.id ℂ) w⁻¹ =
            (1 - a * w) ^ n := fun n ↦ by
        induction n with
        | zero =>
          exact ⟨by simpa using isRegAt_one w⁻¹, by
            rw [pow_zero, pow_zero, ← map_one RatFunc.C, eval_C]⟩
        | succ n ih =>
          rw [pow_succ, pow_succ]
          exact ⟨isRegAt_mul ih.1 hreg1, by rw [eval_mul_of_isRegAt ih.1 hreg1, ih.2, hev1]⟩
      rcases k with n | n
      · simpa using hpow_reg n
      · have hn := hpow_reg (n + 1)
        have hdiv_reg : IsRegAt w⁻¹ (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (n + 1))⁻¹ := by
          rw [show (((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ) ^ (n + 1))⁻¹ =
            1 / ((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (n + 1) from inv_eq_one_div _]
          exact isRegAt_div (isRegAt_one w⁻¹) hn.1 (by rw [hn.2]; exact pow_ne_zero _ h1aw)
        refine ⟨by simpa [zpow_negSucc] using hdiv_reg, ?_⟩
        have h1eq : (1 : RatFunc ℂ) = (((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (n + 1))⁻¹ *
            ((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (n + 1) := by
          have hnz : ((RatFunc.X - RatFunc.C a) / RatFunc.X : RatFunc ℂ) ^ (n + 1) ≠ 0 :=
            pow_ne_zero _ (div_ne_zero (ratFunc_X_sub_C_ne_zero a) x_ne_zero)
          exact (inv_mul_cancel₀ hnz).symm
        have hev' := congrArg (fun u : RatFunc ℂ ↦ u.eval (RingHom.id ℂ) w⁻¹) h1eq
        rw [show (1 : RatFunc ℂ).eval (RingHom.id ℂ) w⁻¹ = 1 by rw [← map_one RatFunc.C, eval_C],
          eval_mul_of_isRegAt hdiv_reg hn.1, hn.2] at hev'
        rw [zpow_negSucc, zpow_negSucc]
        exact eq_inv_of_mul_eq_one_left hev'.symm
    rw [h1, h2, eval_mul_of_isRegAt hregk.1 ((isRegAt_def _ _).mpr hd), hregk.2]; ring
  rw [TauCeti.RiemannSurface.OneForm.order_def, TauCeti.RiemannSurface.OneForm.order_def,
    OnePoint.chartAt_infty, OnePoint.invChart_infty, meromorphicOrderAt_congr hev]
  have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ (1 - a * w) ^ k) 0 := by
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ 1 - a * w) 0 :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    rcases k with n | n
    · exact hlin.pow n
    · have hinv : AnalyticAt ℂ (fun w : ℂ ↦ ((1 - a * w) ^ (n + 1))⁻¹) 0 :=
        (hlin.pow (n + 1)).inv (by simp)
      simpa only [zpow_negSucc] using hinv
  have hf_ord : meromorphicOrderAt (fun w : ℂ ↦ (1 - a * w) ^ k) 0 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hf_an.meromorphicAt).mp
      ⟨(1 - a * 0) ^ k, by simp, hf_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  rw [show (fun w : ℂ ↦ (1 - a * w) ^ k * (ratFuncOneForm r).coeff OnePoint.invChart w) =
      (fun w : ℂ ↦ (1 - a * w) ^ k) * (ratFuncOneForm r).coeff OnePoint.invChart from rfl,
    meromorphicOrderAt_mul hf_an.meromorphicAt
      (by simpa [TauCeti.RiemannSurface.OneForm.meromorphicAt_def, OnePoint.chartAt_infty,
            OnePoint.invChart_infty] using ratFuncOneForm_meromorphicAt r ∞),
    hf_ord, zero_add]

theorem ratFuncOneForm_order_ratio_deriv_infty (a : ℂ) :
    (0 : WithTop ℤ) ≤
      (ratFuncOneForm (RatFunc.C a / (RatFunc.X * (RatFunc.X - RatFunc.C a)))).order ∞ := by
  have hev : (ratFuncOneForm (RatFunc.C a / (RatFunc.X * (RatFunc.X - RatFunc.C a)))).coeff
      OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)] fun w : ℂ ↦ -a / (1 - a * w) := by
    have hne : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 1 - a * w ≠ 0 :=
      nhdsWithin_le_nhds <| (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
        continuous_id))).mem_nhds (by simp)
    filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq
        (RatFunc.C a / (RatFunc.X * (RatFunc.X - RatFunc.C a))), hne, self_mem_nhdsWithin] with
      w h1 h1aw (hw : w ≠ 0)
    have hdiv : (RatFunc.C a / (RatFunc.X * (RatFunc.X - RatFunc.C a)) : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C a) /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - Polynomial.C a)) := by simp
    have hden : (Polynomial.X * (Polynomial.X - Polynomial.C a) : ℂ[X]).eval w⁻¹ ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hsub : w⁻¹ - a ≠ 0 := fun h0 ↦ h1aw <| by
        have := congrArg (w * ·) h0; rw [mul_sub, mul_inv_cancel₀ hw, mul_zero] at this
        linear_combination this
      exact mul_ne_zero (inv_ne_zero hw) hsub
    rw [h1, (ratFunc_eval_eq_div_of_ne_zero hdiv hden).2]
    simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
    field_simp [hw, h1aw]
  rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
    meromorphicOrderAt_congr hev]
  exact (analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (by simp)).meromorphicOrderAt_nonneg

theorem ratFuncOneForm_order_inv_X_infty :
    ((-1 : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm ((RatFunc.X : RatFunc ℂ)⁻¹)).order ∞ := by
  have hev : (ratFuncOneForm ((RatFunc.X : RatFunc ℂ)⁻¹)).coeff OnePoint.invChart =ᶠ[
      𝓝[≠] (0 : ℂ)] fun w : ℂ ↦ (-1 : ℂ) * (w - 0) ^ (-1 : ℤ) := by
    filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq (RatFunc.X : RatFunc ℂ)⁻¹,
      self_mem_nhdsWithin] with w h1 (hw : w ≠ 0)
    have hinv : ((RatFunc.X : RatFunc ℂ)⁻¹).eval (RingHom.id ℂ) w⁻¹ = w := by
      have hdiv : (RatFunc.X : RatFunc ℂ)⁻¹ =
          algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
        rw [inv_eq_one_div, map_one, RatFunc.algebraMap_X]
      rw [(ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [hw])).2]; simp
    rw [h1, hinv]; simp only [sub_zero, _root_.zpow_neg_one]; field_simp [hw]
  have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - (0 : ℂ)) 0 := analyticAt_id.sub analyticAt_const
  rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
    meromorphicOrderAt_congr hev,
    show (fun w : ℂ ↦ (-1 : ℂ) * (w - 0) ^ (-1 : ℤ)) =
      (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ w - (0 : ℂ)) ^ (-1 : ℤ) from rfl,
    meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hsub_an.meromorphicAt.zpow (-1)),
    meromorphicOrderAt_const,
    meromorphicOrderAt_zpow hsub_an.meromorphicAt,
    meromorphicOrderAt_id_sub_const]
  simp

theorem order_le_succ_of_leading_residue_zero {r : RatFunc ℂ} {a : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hpole : (-(n : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm r).order (a : OnePoint ℂ))
    (hres : (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r)).residue
      (a : OnePoint ℂ) = 0) :
    (-((n - 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm r).order (a : OnePoint ℂ) := by
  let Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := !![r, 0; 0, 0]
  have hΩ_pole : ∀ i j,
      (-(n : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (Ω i j)).order (a : OnePoint ℂ) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hpole
    all_goals
      simp only [Ω, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, ratFuncOneForm_order_zero]
      exact le_top
  have hrem := conn_sub_connPrincipalPartAt_order_nonneg Ω a n hΩ_pole 0 0
  have hpp00 : (connPrincipalPartAt Ω a n) 0 0 =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ * RatFunc.C (connLaurentCoeffAt Ω a k 0 0) := by
    simp only [connPrincipalPartAt_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hcn : connLaurentCoeffAt Ω a n 0 0 = 0 := by
      simpa [connLaurentCoeffAt_def, connResAt_apply, Ω] using hres
    rw [hcn, map_zero, mul_zero, zero_add]
  have hpp_ord : (-((n - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (ratFuncOneForm ((connPrincipalPartAt Ω a n) 0 0)).order (a : OnePoint ℂ) := by
    rw [hpp00]
    have hsum : ∀ (s : Finset ℕ), (∀ k ∈ s, k ≤ n - 1) →
        (-((n - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
          (ratFuncOneForm (∑ k ∈ s, ((RatFunc.X - RatFunc.C a) ^ k)⁻¹ *
            RatFunc.C (connLaurentCoeffAt Ω a k 0 0))).order (a : OnePoint ℂ) := by
      intro s hs; classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, ratFuncOneForm_order_zero]; exact le_top
      | insert k s hks ih =>
        rw [Finset.sum_insert hks]
        refine ratFuncOneForm_order_add_ge ?_ (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
        rw [mul_comm]
        refine ratFuncOneForm_order_C_mul_ge _ ?_
        have hord := ratFuncOneForm_order_mul_X_sub_finite a a (-(k : ℤ)) 1
        simp only [_root_.zpow_neg, zpow_natCast, mul_one, ↓reduceIte] at hord
        have h1 : (ratFuncOneForm 1).order (a : OnePoint ℂ) = 0 := by
          rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe,
            OnePoint.affineChart_coe]
          have hev : (ratFuncOneForm 1).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a] fun _ ↦ (1 : ℂ) := by
            filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 1 a] with w hw
            rw [hw, ← map_one RatFunc.C, eval_C]
          rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_const]
          simp only [one_ne_zero, ↓reduceIte]
        rw [hord, h1, add_zero, WithTop.coe_le_coe]
        exact Int.neg_le_neg (Nat.cast_le.mpr (hs k (Finset.mem_insert_self k s)))
    exact hsum (Finset.Icc 1 (n - 1)) fun k hk ↦ (Finset.mem_Icc.mp hk).2
  have hreq : r = (Ω - connPrincipalPartAt Ω a n) 0 0 + (connPrincipalPartAt Ω a n) 0 0 := by
    simp [Ω]
  rw [hreq]
  exact ratFuncOneForm_order_add_ge
    (le_trans (WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))) hrem) hpp_ord

theorem ratFuncOneForm_order_infty_eq_zero (r : RatFunc ℂ) :
    (ratFuncOneForm r).order ∞ =
      (ratFuncOneForm (-(RatFunc.X ^ 2)⁻¹ * invInfEquiv r)).order ((0 : ℂ) : OnePoint ℂ) := by
  have hev : (ratFuncOneForm r).coeff OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      (ratFuncOneForm (-(RatFunc.X ^ 2)⁻¹ * invInfEquiv r)).coeff OnePoint.affineChart := by
    have hmob : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
        (invInfEquiv r).eval (RingHom.id ℂ) w = r.eval (RingHom.id ℂ) w⁻¹ := by
      filter_upwards [eventually_denom_inv_ne_zero r, self_mem_nhdsWithin] with w hdw (hw : w ≠ 0)
      rw [invInfEquiv_def]
      have h1 := (ratFunc_eval_mobiusAutOf (a := 0) (b := 1) (c := 1) (d := 0)
        (by norm_num : (0 : ℂ) * 0 - 1 * 1 ≠ 0) r (z := w) (by simp [hw])
        (by simpa [one_div] using hdw)).2
      simpa [one_div] using h1
    filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq r,
      ratFuncOneForm_coeff_affine_eventuallyEq (-(RatFunc.X ^ 2)⁻¹ * invInfEquiv r) 0,
      eventually_denom_ne_zero (invInfEquiv r) 0, hmob, self_mem_nhdsWithin] with
      w h1 h2 hdi hm (hw : w ≠ 0)
    have hdiv : (-(RatFunc.X ^ 2 : RatFunc ℂ)⁻¹) =
        algebraMap ℂ[X] (RatFunc ℂ) (-1) / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) := by
      rw [map_neg, map_one, map_pow, RatFunc.algebraMap_X, neg_div, one_div]
    have hden : (Polynomial.X ^ 2 : ℂ[X]).eval w ≠ 0 := by simp [hw]
    have hreg : IsRegAt w (-(RatFunc.X ^ 2 : RatFunc ℂ)⁻¹) :=
      (isRegAt_def w _).mpr (ratFunc_eval_eq_div_of_ne_zero hdiv hden).1
    have hev2 : (-(RatFunc.X ^ 2 : RatFunc ℂ)⁻¹).eval (RingHom.id ℂ) w = -(w ^ 2)⁻¹ := by
      rw [(ratFunc_eval_eq_div_of_ne_zero hdiv hden).2]; simp [neg_div, one_div]
    rw [h1, h2, eval_mul_of_isRegAt hreg ((isRegAt_def w _).mpr hdi), hev2, hm]
  rw [TauCeti.RiemannSurface.OneForm.order_def, TauCeti.RiemannSurface.OneForm.order_def,
    OnePoint.chartAt_infty, OnePoint.invChart_infty, OnePoint.chartAt_coe,
    OnePoint.affineChart_coe, meromorphicOrderAt_congr hev]


end IrreducibilityAndProp113

end Papers.arxiv_2511_04561
