module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v1),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log

import PaperLib.Probability.Moments.Isserlis
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Functional Ward Identity and Perturbative Master Equation

Formalizes the Appendix A Ward-identity derivation of the Master Equation (Eq. (228)) for
connected correlators of composite operators `O(x)` via `B(x)` and `α`, and constructs an
unconditional perturbative Gaussian QFT realization proving the Ward identity from Gaussian IBP.
All results hold under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2501_17138
open Finset MeasureTheory ProbabilityTheory MvPowerSeries
open scoped BigOperators Nat

/-! ### 1. Formal Source Variables and Generating Functional Algebra -/

section SourceVars
variable {V : Type*}
/-- Formal source variables on sites `V`: `J_φ(x)`, `J_B(x)`, `ρ(x)`, and `α`. -/
abbrev SourceVar (V : Type*) := V ⊕ V ⊕ V ⊕ Unit
/-- External source `J_φ(x)` coupled to `φ(x)`. -/
def jPhiVar (x : V) : SourceVar V := Sum.inl x
/-- External source `J_B(x)` coupled to `B(x)`. -/
def jBVar (x : V) : SourceVar V := Sum.inr (Sum.inl x)
/-- External source `ρ(x)` coupled to `O(x)`. -/
def rhoVar (x : V) : SourceVar V := Sum.inr (Sum.inr (Sum.inl x))
/-- Auxiliary coupling parameter `α`. -/
def alphaVar : SourceVar V := Sum.inr (Sum.inr (Sum.inr ()))
theorem jPhiVar_def (x : V) : jPhiVar x = Sum.inl x := by dsimp only [jPhiVar]
theorem jBVar_def (x : V) : jBVar x = Sum.inr (Sum.inl x) := by dsimp only [jBVar]
theorem rhoVar_def (x : V) : rhoVar x = Sum.inr (Sum.inr (Sum.inl x)) := by dsimp only [rhoVar]
theorem alphaVar_def : (alphaVar : SourceVar V) = Sum.inr (Sum.inr (Sum.inr ())) := by
  dsimp only [alphaVar]
@[simp] theorem jPhiVar_inj {x y : V} : jPhiVar x = jPhiVar y ↔ x = y := by simp [jPhiVar_def]
@[simp] theorem jBVar_inj {x y : V} : jBVar x = jBVar y ↔ x = y := by simp [jBVar_def]
@[simp] theorem rhoVar_inj {x y : V} : rhoVar x = rhoVar y ↔ x = y := by simp [rhoVar_def]
@[simp] theorem jPhiVar_ne_jBVar (x y : V) : jPhiVar x ≠ jBVar y := by simp [jPhiVar, jBVar]
@[simp] theorem jPhiVar_ne_rhoVar (x y : V) : jPhiVar x ≠ rhoVar y := by simp [jPhiVar, rhoVar]
@[simp] theorem jPhiVar_ne_alphaVar (x : V) : jPhiVar x ≠ alphaVar := by simp [jPhiVar, alphaVar]
@[simp] theorem jBVar_ne_rhoVar (x y : V) : jBVar x ≠ rhoVar y := by simp [jBVar, rhoVar]
@[simp] theorem jBVar_ne_alphaVar (x : V) : jBVar x ≠ alphaVar := by simp [jBVar, alphaVar]
@[simp] theorem rhoVar_ne_alphaVar (x : V) : rhoVar x ≠ alphaVar := by simp [rhoVar, alphaVar]
end SourceVars
section FormalExpLog
variable {σ R : Type*} [CommRing R] [Algebra ℚ R]
/-- Formal exponential `exp(u)` of a power series `u` with zero constant term. -/
noncomputable def seriesExp (u : MvPowerSeries σ R) : MvPowerSeries σ R :=
  PowerSeries.subst u (PowerSeries.exp R)
theorem seriesExp_def (u : MvPowerSeries σ R) :
    seriesExp u = PowerSeries.subst u (PowerSeries.exp R) := by dsimp only [seriesExp]
/-- Formal logarithm `log(1 + u)` for `u(0) = 0`. -/
noncomputable def seriesLogOneAdd (u : MvPowerSeries σ R) : MvPowerSeries σ R :=
  PowerSeries.subst u (PowerSeries.log R)
theorem seriesLogOneAdd_def (u : MvPowerSeries σ R) :
    seriesLogOneAdd u = PowerSeries.subst u (PowerSeries.log R) := by dsimp only [seriesLogOneAdd]
/-- Formal logarithm `log(z) = log(1 + (z - 1))` for `z(0) = 1`. -/
noncomputable def seriesLog (z : MvPowerSeries σ R) : MvPowerSeries σ R :=
  seriesLogOneAdd (z - 1)
theorem seriesLog_def (z : MvPowerSeries σ R) :
    seriesLog z = seriesLogOneAdd (z - 1) := by dsimp only [seriesLog]
@[simp] theorem constantCoeff_seriesExp {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) :
    constantCoeff (seriesExp u) = 1 := by
  rw [seriesExp_def, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu]; simp
@[simp] theorem constantCoeff_seriesLogOneAdd {u : MvPowerSeries σ R}
    (hu : constantCoeff u = 0) : constantCoeff (seriesLogOneAdd u) = 0 := by
  rw [seriesLogOneAdd_def,
    PowerSeries.constantCoeff_subst_eq_zero hu _ PowerSeries.constantCoeff_log]
@[simp] theorem constantCoeff_seriesLog {z : MvPowerSeries σ R} (hz : constantCoeff z = 1) :
    constantCoeff (seriesLog z) = 0 := by rw [seriesLog_def]; simp [hz]
theorem pderiv_seriesExp {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) (i : σ) :
    pderiv i (seriesExp u) = pderiv i u * seriesExp u := by
  rw [seriesExp_def, PowerSeries.pderiv_subst (.of_constantCoeff_zero hu),
    PowerSeries.derivative_exp, mul_comm]
theorem seriesExp_neg_mul_seriesExp {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) :
    seriesExp (-u) * seriesExp u = 1 := by
  have : HasUniqueDiv R := .of_module_rat R; refine pderiv.ext (fun i ↦ ?_) (by simp [hu])
  simp [Derivation.leibniz, pderiv_seriesExp (by simp [hu] : constantCoeff (-u) = 0),
    pderiv_seriesExp hu]; ring
theorem pderiv_seriesLogOneAdd_mul {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) (i : σ) :
    pderiv i (seriesLogOneAdd u) * (1 + u) = pderiv i u := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [seriesLogOneAdd_def, PowerSeries.pderiv_subst hs, mul_right_comm,
    show (1 + u : MvPowerSeries σ R) = PowerSeries.subst u (1 + PowerSeries.X : PowerSeries R)
      by rw [PowerSeries.subst_add hs, PowerSeries.subst_X hs, ← PowerSeries.coe_substAlgHom hs,
        map_one],
    ← PowerSeries.subst_mul hs, PowerSeries.derivative_log_mul_one_add_X,
    ← PowerSeries.coe_substAlgHom hs, map_one, one_mul]
theorem pderiv_seriesLog_mul {z : MvPowerSeries σ R} (hz : constantCoeff z = 1) (i : σ) :
    pderiv i (seriesLog z) * z = pderiv i z := by
  simpa [seriesLog_def] using
    pderiv_seriesLogOneAdd_mul (by simp [hz] : constantCoeff (z - 1) = 0) i
theorem subst_seriesExp {τ : Type*} {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) :
    subst a (seriesExp u) = seriesExp (subst a u) := by
  rw [seriesExp_def, MvPowerSeries.subst_powerSeriesSubst ha (.of_constantCoeff_zero hu),
    seriesExp_def]
theorem subst_seriesLog {τ : Type*} {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    {z : MvPowerSeries σ R} (hz : constantCoeff z = 1) :
    subst a (seriesLog z) = seriesLog (subst a z) := by
  rw [seriesLog_def, seriesLogOneAdd_def, MvPowerSeries.subst_powerSeriesSubst ha
    (.of_constantCoeff_zero (by simp [hz])), subst_sub ha, ← coe_substAlgHom ha, map_one,
    seriesLog_def, seriesLogOneAdd_def]
theorem rescaleAlgHom_seriesExp (a : σ → R) {u : MvPowerSeries σ R} (hu : constantCoeff u = 0) :
    rescaleAlgHom a (seriesExp u) = seriesExp (rescaleAlgHom a u) := by
  simp only [rescaleAlgHom_apply, rescale_eq_subst]; exact subst_seriesExp (HasSubst.smul_X a) hu
theorem rescaleAlgHom_seriesLog (a : σ → R) {z : MvPowerSeries σ R} (hz : constantCoeff z = 1) :
    rescaleAlgHom a (seriesLog z) = seriesLog (rescaleAlgHom a z) := by
  simp only [rescaleAlgHom_apply, rescale_eq_subst]; exact subst_seriesLog (HasSubst.smul_X a) hz
end FormalExpLog

/-! ### 2. Formal Ward Identity and General Master Equation (Appendix A) -/

section FormalMasterEquation
section
variable {σ R : Type*} [CommRing R]
/-- Iterated partial derivative `∂_{vs 0} ⋯ ∂_{vs (r-1)} f`. -/
noncomputable def iteratedPDeriv : ∀ {r : ℕ}, (Fin r → σ) → MvPowerSeries σ R → MvPowerSeries σ R
  | 0, _, f => f | _ + 1, vs, f => pderiv (vs 0) (iteratedPDeriv (fun i ↦ vs i.succ) f)
@[simp] theorem iteratedPDeriv_zero (vs : Fin 0 → σ) (f : MvPowerSeries σ R) :
    iteratedPDeriv vs f = f := by dsimp only [iteratedPDeriv]
@[simp] theorem iteratedPDeriv_succ {r : ℕ} (vs : Fin (r + 1) → σ) (f : MvPowerSeries σ R) :
    iteratedPDeriv vs f = pderiv (vs 0) (iteratedPDeriv (fun i ↦ vs i.succ) f) := by
  dsimp only [iteratedPDeriv]
theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext d; rcases eq_or_ne i j with rfl | hij; · rfl
  simp [coeff_pderiv, add_right_comm d (Finsupp.single j 1), hij, hij.symm]; ring
theorem pderiv_iteratedPDeriv_comm {r : ℕ} (v : σ) (vs : Fin r → σ) (f : MvPowerSeries σ R) :
    pderiv v (iteratedPDeriv vs f) = iteratedPDeriv vs (pderiv v f) := by
  induction r generalizing f with
  | zero => simp | succ _ ih => rw [iteratedPDeriv_succ, pderiv_comm, ih, ← iteratedPDeriv_succ]
theorem iterate_pderiv_iteratedPDeriv_comm {r : ℕ} (v : σ) (m : ℕ) (vs : Fin r → σ)
    (f : MvPowerSeries σ R) :
    (pderiv v)^[m] (iteratedPDeriv vs f) = iteratedPDeriv vs ((pderiv v)^[m] f) := by
  induction m generalizing f <;> simp [Function.iterate_succ_apply', pderiv_iteratedPDeriv_comm, *]
theorem iteratedPDeriv_add {r : ℕ} (vs : Fin r → σ) (f g : MvPowerSeries σ R) :
    iteratedPDeriv vs (f + g) = iteratedPDeriv vs f + iteratedPDeriv vs g := by
  induction r generalizing f g <;> simp [*]
theorem iteratedPDeriv_X_mul_of_forall_ne {r : ℕ} (w : σ) (vs : Fin r → σ)
    (hne : ∀ i, vs i ≠ w) (g : MvPowerSeries σ R) :
    iteratedPDeriv vs (X w * g) = X w * iteratedPDeriv vs g := by
  induction r generalizing g with | zero => simp | succ _ ih =>
    simp [ih _ (fun i ↦ hne i.succ), Derivation.leibniz, pderiv_X_of_ne (hne 0).symm]
theorem constantCoeff_iterate_pderiv (v : σ) (r : ℕ) (f : MvPowerSeries σ R) :
    constantCoeff ((pderiv v)^[r] f) = (r ! : R) * coeff (Finsupp.single v r) f := by
  classical
  induction r generalizing f with | zero => simp | succ r ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, ← Finsupp.single_add,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.factorial_succ]; push_cast; ring
theorem iterate_pderiv_X_mul (v : σ) {m : ℕ} (hm : 1 ≤ m) (g : MvPowerSeries σ R) :
    (pderiv v)^[m] (X v * g) =
      MvPowerSeries.C (m : R) * (pderiv v)^[m - 1] g + X v * (pderiv v)^[m] g := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rw [Nat.add_sub_cancel]; clear hm
  induction k with | zero => simp [Derivation.leibniz, pderiv_X_self, add_comm] | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Derivation.leibniz, pderiv_C, smul_zero,
      add_zero, Derivation.leibniz, pderiv_X_self]
    simp [Nat.cast_add, Function.iterate_succ_apply']; ring
theorem iterate_pderiv_neg_X_of_ne {v w : σ} (hvw : w ≠ v) {m : ℕ} (hm : 1 ≤ m) :
    (pderiv v)^[m] (-X w : MvPowerSeries σ R) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply, map_neg, pderiv_X_of_ne hvw, neg_zero]
  induction k <;> simp [Function.iterate_succ_apply', *]
private noncomputable def maskVec (p : σ → Prop) : σ → R :=
  fun s ↦ by classical exact if p s then 1 else 0
private lemma coeff_maskVec_eq (p : σ → Prop) (f : MvPowerSeries σ R) {d : σ →₀ ℕ}
    (hd : ∀ s, ¬ p s → d s = 0) : coeff d (rescaleAlgHom (maskVec p) f) = coeff d f := by
  classical
  rw [rescaleAlgHom_apply, coeff_rescale, Finsupp.prod, Finset.prod_eq_one fun s hs ↦ by
    simp [maskVec, by_contra fun h ↦ Finsupp.mem_support_iff.mp hs (hd s h)], one_mul]
private lemma pderiv_maskVec (p : σ → Prop) {v : σ} (hv : p v) (f : MvPowerSeries σ R) :
    pderiv v (rescaleAlgHom (maskVec p) f) = rescaleAlgHom (maskVec p) (pderiv v f) := by
  classical
  ext d; simp only [coeff_pderiv, rescaleAlgHom_apply, coeff_rescale]
  rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp),
    pow_one, show maskVec p v = (1 : R) by simp [maskVec, hv], mul_one, mul_assoc]
private lemma mask_X (p : σ → Prop) (s : σ) : rescaleAlgHom (maskVec p) (X s) =
    by classical exact if p s then (X s : MvPowerSeries σ R) else 0 := by
  classical
  ext d; by_cases hp : p s <;> by_cases hd : d = Finsupp.single s 1 <;>
    simp [rescaleAlgHom_apply, coeff_rescale, hp, hd, coeff_X, Finsupp.prod_single_index, maskVec]
end
section Restrictions
/-- Specialization `ρ = 0`, sending `W'_B[J_φ, J_B, ρ, α]` to `W_B[J_φ, J_B, α]` (Eq. (421)). -/
noncomputable def restrictRhoZero (V R : Type*) [CommRing R] :
    MvPowerSeries (SourceVar V) R →ₐ[R] MvPowerSeries (SourceVar V) R :=
  rescaleAlgHom (maskVec (fun s : SourceVar V ↦ ∀ x : V, s ≠ rhoVar x))
/-- Specialization `J_B = 0, α = 0`, sending `W'_B` to `W[J_φ, ρ]` (Eq. (422)). -/
noncomputable def restrictJBAlphaZero (V R : Type*) [CommRing R] :
    MvPowerSeries (SourceVar V) R →ₐ[R] MvPowerSeries (SourceVar V) R :=
  rescaleAlgHom (maskVec (fun s : SourceVar V ↦ (∀ x : V, s ≠ jBVar x) ∧ s ≠ alphaVar))
private noncomputable def alphaMap (V R : Type*) [CommRing R] : SourceVar V → PowerSeries R :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ PowerSeries.X)))
private lemma hasSubst_alphaMap (V R : Type*) [CommRing R] : HasSubst (alphaMap V R) :=
  HasSubst.sumElim .zero (.sumElim .zero (.sumElim .zero .X))
/-- Specialization `J_φ = J_B = ρ = 0` leaving `α` as a univariate formal power series. -/
noncomputable def restrictAlpha (V R : Type*) [CommRing R] :
    MvPowerSeries (SourceVar V) R →ₐ[R] PowerSeries R := substAlgHom (hasSubst_alphaMap V R)
variable {V R : Type*} [CommRing R]
@[simp] theorem restrictRhoZero_C (c : R) :
    restrictRhoZero V R (MvPowerSeries.C c) = MvPowerSeries.C c := AlgHom.commutes _ c
theorem restrictRhoZero_X_of_ne {s : SourceVar V} (hs : ∀ x, s ≠ rhoVar x) :
    restrictRhoZero V R (X s) = X s := by rw [restrictRhoZero, mask_X]; simp [hs]
@[simp] theorem restrictRhoZero_X_rhoVar (x : V) :
    restrictRhoZero V R (X (rhoVar x)) = 0 := by rw [restrictRhoZero, mask_X]; simp
@[simp] theorem restrictJBAlphaZero_C (c : R) :
    restrictJBAlphaZero V R (MvPowerSeries.C c) = MvPowerSeries.C c := AlgHom.commutes _ c
theorem restrictJBAlphaZero_X_of_ne {s : SourceVar V} (hs : (∀ x, s ≠ jBVar x) ∧ s ≠ alphaVar) :
    restrictJBAlphaZero V R (X s) = X s := by rw [restrictJBAlphaZero, mask_X]; simp [hs]
@[simp] theorem restrictJBAlphaZero_X_jBVar (x : V) :
    restrictJBAlphaZero V R (X (jBVar x)) = 0 := by rw [restrictJBAlphaZero, mask_X]; simp
@[simp] theorem restrictJBAlphaZero_X_alphaVar :
    restrictJBAlphaZero V R (X alphaVar) = 0 := by rw [restrictJBAlphaZero, mask_X]; simp
theorem coeff_restrictRhoZero_eq (f : MvPowerSeries (SourceVar V) R) {d : SourceVar V →₀ ℕ}
    (hd : ∀ x : V, d (rhoVar x) = 0) : coeff d (restrictRhoZero V R f) = coeff d f :=
  coeff_maskVec_eq _ f fun s _ ↦ by rcases s with x | x | x | ⟨⟩ <;> simp_all [rhoVar_def]
theorem coeff_restrictJBAlphaZero_eq (f : MvPowerSeries (SourceVar V) R) {d : SourceVar V →₀ ℕ}
    (hB : ∀ x : V, d (jBVar x) = 0) (ha : d alphaVar = 0) :
    coeff d (restrictJBAlphaZero V R f) = coeff d f :=
  coeff_maskVec_eq _ f fun s _ ↦ by
    rcases s with x | x | x | ⟨⟩ <;> simp_all [jBVar_def, alphaVar_def]
theorem coeff_restrictAlpha (f : MvPowerSeries (SourceVar V) R) (r : ℕ) :
    PowerSeries.coeff r (restrictAlpha V R f) = coeff (Finsupp.single alphaVar r) f := by
  classical
  rw [restrictAlpha, substAlgHom_apply, PowerSeries.coeff, coeff_subst (hasSubst_alphaMap V R),
    finsum_eq_single _ (Finsupp.single alphaVar r)]
  · rw [Finsupp.prod_single_index (by simp), show alphaMap V R alphaVar = PowerSeries.X from rfl,
      ← PowerSeries.coeff, PowerSeries.coeff_X_pow]; simp
  · intro e he; by_cases hs : ∃ s ∈ e.support, s ≠ alphaVar
    · obtain ⟨s, hs1, _⟩ := hs
      have hm : alphaMap V R s = 0 := by
        rcases s with x | x | x | ⟨⟩ <;> simp_all [alphaMap, alphaVar_def]
      rw [Finsupp.prod, Finset.prod_eq_zero hs1 (by simp [hm, Finsupp.mem_support_iff.mp hs1]),
        map_zero, smul_zero]
    · push Not at hs
      have hsing : e = Finsupp.single alphaVar (e alphaVar) :=
        Finsupp.support_subset_singleton.mp fun s m ↦ Finset.mem_singleton.mpr (hs s m)
      rw [hsing, Finsupp.prod_single_index (by simp), show alphaMap V R alphaVar = PowerSeries.X
        from rfl, ← PowerSeries.coeff, PowerSeries.coeff_X_pow, smul_eq_mul]
      simp [show r ≠ e alphaVar from fun h ↦ he (hsing.trans (congrArg _ h.symm))]
theorem restrictAlpha_restrictRhoZero (f : MvPowerSeries (SourceVar V) R) :
    restrictAlpha V R (restrictRhoZero V R f) = restrictAlpha V R f := by
  ext r; rw [coeff_restrictAlpha, coeff_restrictAlpha, coeff_restrictRhoZero_eq _ (by simp)]
theorem constantCoeff_restrictRhoZero (f : MvPowerSeries (SourceVar V) R) :
    constantCoeff (restrictRhoZero V R f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply]; exact coeff_restrictRhoZero_eq _ (fun _ ↦ rfl)
theorem constantCoeff_restrictJBAlphaZero (f : MvPowerSeries (SourceVar V) R) :
    constantCoeff (restrictJBAlphaZero V R f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_restrictJBAlphaZero_eq _ (fun _ ↦ rfl) rfl
theorem pderiv_jBVar_restrictRhoZero (x : V) (f : MvPowerSeries (SourceVar V) R) :
    pderiv (jBVar x) (restrictRhoZero V R f) = restrictRhoZero V R (pderiv (jBVar x) f) :=
  pderiv_maskVec _ (jBVar_ne_rhoVar x) f
theorem pderiv_alphaVar_restrictRhoZero (f : MvPowerSeries (SourceVar V) R) :
    pderiv alphaVar (restrictRhoZero V R f) = restrictRhoZero V R (pderiv alphaVar f) :=
  pderiv_maskVec _ (fun y ↦ (rhoVar_ne_alphaVar y).symm) f
theorem pderiv_rhoVar_restrictJBAlphaZero (x : V) (f : MvPowerSeries (SourceVar V) R) :
    pderiv (rhoVar x) (restrictJBAlphaZero V R f) = restrictJBAlphaZero V R (pderiv (rhoVar x) f) :=
  pderiv_maskVec _ ⟨fun y ↦ (jBVar_ne_rhoVar y x).symm, rhoVar_ne_alphaVar x⟩ f
theorem iteratedPDeriv_jBVar_restrictRhoZero {r : ℕ} (xs : Fin r → V)
    (f : MvPowerSeries (SourceVar V) R) : iteratedPDeriv (fun i ↦ jBVar (xs i))
      (restrictRhoZero V R f) = restrictRhoZero V R (iteratedPDeriv (fun i ↦ jBVar (xs i)) f) := by
  induction r generalizing f <;> simp [pderiv_jBVar_restrictRhoZero, *]
theorem iteratedPDeriv_rhoVar_restrictJBAlphaZero {r : ℕ} (xs : Fin r → V)
    (f : MvPowerSeries (SourceVar V) R) :
    iteratedPDeriv (fun i ↦ rhoVar (xs i)) (restrictJBAlphaZero V R f) =
      restrictJBAlphaZero V R (iteratedPDeriv (fun i ↦ rhoVar (xs i)) f) := by
  induction r generalizing f <;> simp [pderiv_rhoVar_restrictJBAlphaZero, *]
end Restrictions
variable {V R : Type*} [CommRing R]
/-- Formal Ward identity Eq. (417): `-J_B(x) = ∂_{J_B(x)} W' - α ∂_{ρ(x)} W'` for all `x`. -/
def SatisfiesWardIdentity (W' : MvPowerSeries (SourceVar V) R) : Prop :=
  ∀ x : V, -X (jBVar x) = pderiv (jBVar x) W' - X alphaVar * pderiv (rhoVar x) W'
theorem satisfiesWardIdentity_def (W' : MvPowerSeries (SourceVar V) R) : SatisfiesWardIdentity W' =
    (∀ x : V, -X (jBVar x) = pderiv (jBVar x) W' - X alphaVar * pderiv (rhoVar x) W') := by
  dsimp only [SatisfiesWardIdentity]
theorem satisfiesWardIdentity_iff {W' : MvPowerSeries (SourceVar V) R} : SatisfiesWardIdentity W' ↔
    ∀ x : V, -X (jBVar x) = pderiv (jBVar x) W' - X alphaVar * pderiv (rhoVar x) W' := by
  rw [satisfiesWardIdentity_def]
/-- Bridge from `Z = exp(-W)` (Eq. (415)) to Eq. (417) for `W' = -seriesLog Z`. -/
theorem satisfiesWardIdentity_of_Z_eq [Algebra ℚ R] {Z : MvPowerSeries (SourceVar V) R}
    (hZ₀ : constantCoeff Z = 1)
    (hZ : ∀ x : V, pderiv (jBVar x) Z = X alphaVar * pderiv (rhoVar x) Z + X (jBVar x) * Z) :
    SatisfiesWardIdentity (-seriesLog Z) := by
  rw [satisfiesWardIdentity_iff]; intro x
  refine (isUnit_iff_constantCoeff.mpr (by rw [hZ₀]; exact isUnit_one)).mul_left_inj.mp ?_
  simp only [map_neg, neg_mul, sub_mul, mul_assoc, pderiv_seriesLog_mul hZ₀]; rw [hZ x]; ring
/-- Connected `r`-point function of `B` as a formal power series in `α` (`J_φ = J_B = ρ = 0`). -/
noncomputable def connCorrB_series (W' : MvPowerSeries (SourceVar V) R) {r : ℕ}
    (xs : Fin r → V) : PowerSeries R :=
  (-1 : R) ^ (r - 1) • restrictAlpha V R (iteratedPDeriv (fun i ↦ jBVar (xs i)) W')
theorem connCorrB_series_def (W' : MvPowerSeries (SourceVar V) R) {r : ℕ} (xs : Fin r → V) :
    connCorrB_series W' xs = (-1 : R) ^ (r - 1) •
      restrictAlpha V R (iteratedPDeriv (fun i ↦ jBVar (xs i)) W') := by
  dsimp only [connCorrB_series]
@[simp] theorem coeff_connCorrB_series (W' : MvPowerSeries (SourceVar V) R) {r : ℕ}
    (xs : Fin r → V) (m : ℕ) : PowerSeries.coeff m (connCorrB_series W' xs) = (-1 : R) ^ (r - 1) *
      coeff (Finsupp.single alphaVar m) (iteratedPDeriv (fun i ↦ jBVar (xs i)) W') := by
  rw [connCorrB_series_def, map_smul, coeff_restrictAlpha, smul_eq_mul]
theorem connCorrB_series_restrictRhoZero (W' : MvPowerSeries (SourceVar V) R) {r : ℕ}
    (xs : Fin r → V) : connCorrB_series (restrictRhoZero V R W') xs = connCorrB_series W' xs := by
  rw [connCorrB_series_def, connCorrB_series_def, iteratedPDeriv_jBVar_restrictRhoZero,
    restrictAlpha_restrictRhoZero]
/-- Connected `r`-point function of `O` at `J_φ = J_B = ρ = α = 0`. -/
noncomputable def connCorrO (W' : MvPowerSeries (SourceVar V) R) {r : ℕ} (xs : Fin r → V) : R :=
  (-1 : R) ^ (r - 1) * constantCoeff (iteratedPDeriv (fun i ↦ rhoVar (xs i)) W')
theorem connCorrO_def (W' : MvPowerSeries (SourceVar V) R) {r : ℕ} (xs : Fin r → V) :
    connCorrO W' xs = (-1 : R) ^ (r - 1) *
      constantCoeff (iteratedPDeriv (fun i ↦ rhoVar (xs i)) W') := by dsimp only [connCorrO]
theorem connCorrO_restrictJBAlphaZero (W' : MvPowerSeries (SourceVar V) R) {r : ℕ}
    (xs : Fin r → V) : connCorrO (restrictJBAlphaZero V R W') xs = connCorrO W' xs := by
  rw [connCorrO_def, connCorrO_def, iteratedPDeriv_rhoVar_restrictJBAlphaZero,
    constantCoeff_restrictJBAlphaZero]
/-- Eq. (427): differentiating Eq. (417) once with respect to `α`. -/
theorem ward_pderiv_alpha {W' : MvPowerSeries (SourceVar V) R} (hW : SatisfiesWardIdentity W')
    (x : V) : 0 = pderiv alphaVar (pderiv (jBVar x) W') - pderiv (rhoVar x) W' -
      X alphaVar * pderiv alphaVar (pderiv (rhoVar x) W') := by
  have h := congrArg (pderiv alphaVar) (satisfiesWardIdentity_iff.mp hW x)
  simp only [map_neg, pderiv_X_of_ne (jBVar_ne_alphaVar x), neg_zero, map_sub,
    Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one] at h; rw [h]; ring
/-- Eq. (431): explicit `r = 1` Master Equation `∂_α ∂_{J_B(x)} W'|₀ = ∂_{ρ(x)} W'|₀`. -/
theorem ward_one_point {W' : MvPowerSeries (SourceVar V) R} (hW : SatisfiesWardIdentity W')
    (x : V) : constantCoeff (pderiv alphaVar (pderiv (jBVar x) W')) =
      constantCoeff (pderiv (rhoVar x) W') := by
  have h := (congrArg constantCoeff (ward_pderiv_alpha hW x)).symm; simpa [sub_eq_zero] using h
/-- Eqs. (435) & (439): boundary evaluations of the 1-point functions. -/
theorem ward_one_point_boundary {W' : MvPowerSeries (SourceVar V) R}
    (hW : SatisfiesWardIdentity W') (x : V) :
    constantCoeff (pderiv alphaVar (pderiv (jBVar x) (restrictRhoZero V R W'))) =
      constantCoeff (pderiv (rhoVar x) (restrictJBAlphaZero V R W')) := by
  rw [pderiv_jBVar_restrictRhoZero, pderiv_alphaVar_restrictRhoZero,
    constantCoeff_restrictRhoZero, pderiv_rhoVar_restrictJBAlphaZero,
    constantCoeff_restrictJBAlphaZero, ward_one_point hW x]
/-- Inductive descending-factorial Ward identity for mixed `(J_B, ρ)` derivatives. -/
theorem master_equation_descFactorial {W' : MvPowerSeries (SourceVar V) R}
    (hW : SatisfiesWardIdentity W') : ∀ (k m l : ℕ), k ≤ m → ∀ (xs : Fin k → V) (ys : Fin l → V),
      constantCoeff ((pderiv alphaVar)^[m] (iteratedPDeriv (fun i ↦ jBVar (xs i))
          (iteratedPDeriv (fun j ↦ rhoVar (ys j)) W'))) = (m.descFactorial k : R) *
        constantCoeff ((pderiv alphaVar)^[m - k] (iteratedPDeriv (fun i ↦ rhoVar (xs i))
          (iteratedPDeriv (fun j ↦ rhoVar (ys j)) W'))) := by
  have hz {n} (vs : Fin n → SourceVar V) : iteratedPDeriv vs (0 : MvPowerSeries (SourceVar V) R) =
      0 := by induction n <;> simp [*]
  have ha (m) (f g : MvPowerSeries (SourceVar V) R) : (pderiv alphaVar)^[m] (f + g) =
      (pderiv alphaVar)^[m] f + (pderiv alphaVar)^[m] g := by
    induction m generalizing f g <;> simp [Function.iterate_succ_apply', *]
  intro k; induction k with | zero => simp | succ k ih =>
    intro m l hkm xs ys; obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [iteratedPDeriv_succ, pderiv_iteratedPDeriv_comm, pderiv_iteratedPDeriv_comm,
      show pderiv (jBVar (xs 0)) W' = X alphaVar * pderiv (rhoVar (xs 0)) W' +
        (-X (jBVar (xs 0))) by rw [satisfiesWardIdentity_iff.mp hW (xs 0)]; ring,
      iteratedPDeriv_add, iteratedPDeriv_add,
      iteratedPDeriv_X_mul_of_forall_ne alphaVar _ (fun _ ↦ rhoVar_ne_alphaVar _),
      iteratedPDeriv_X_mul_of_forall_ne alphaVar _ (fun _ ↦ jBVar_ne_alphaVar _),
      ← pderiv_iteratedPDeriv_comm (rhoVar (xs 0)) _ W', ha, iterate_pderiv_iteratedPDeriv_comm,
      iterate_pderiv_iteratedPDeriv_comm,
      iterate_pderiv_neg_X_of_ne (R := R) (jBVar_ne_alphaVar (xs 0)) (by omega), hz, hz,
      add_zero, iterate_pderiv_X_mul alphaVar (by omega), Nat.add_sub_cancel]
    simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero]
    have hy : iteratedPDeriv (fun j ↦ rhoVar ((Fin.cons (xs 0) ys : Fin (l + 1) → V) j)) W' =
        pderiv (rhoVar (xs 0)) (iteratedPDeriv (fun j ↦ rhoVar (ys j)) W') := by
      rw [iteratedPDeriv_succ]; rfl
    have hr : iteratedPDeriv (fun i ↦ rhoVar (xs i)) (iteratedPDeriv (fun j ↦ rhoVar (ys j)) W') =
        iteratedPDeriv (fun i ↦ rhoVar (xs i.succ))
          (iteratedPDeriv (fun j ↦ rhoVar ((Fin.cons (xs 0) ys : Fin (l + 1) → V) j)) W') := by
      rw [iteratedPDeriv_succ (fun i ↦ rhoVar (xs i)), pderiv_iteratedPDeriv_comm, hy]
    simpa only [← hy, hr, Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← Nat.cast_mul,
      ← Nat.succ_descFactorial_succ] using congrArg (((m + 1 : ℕ) : R) * ·)
      (ih m (l + 1) (by omega) (fun i ↦ xs i.succ) (Fin.cons (xs 0) ys))
/-- Factorial form of the Master Equation over any commutative ring `R`. -/
theorem master_equation_factorial {W' : MvPowerSeries (SourceVar V) R}
    (hW : SatisfiesWardIdentity W') {r : ℕ} (xs : Fin r → V) :
    (-1 : R) ^ (r - 1) * constantCoeff ((pderiv alphaVar)^[r]
        (iteratedPDeriv (fun i ↦ jBVar (xs i)) W')) = (r ! : R) * connCorrO W' xs := by
  have h := master_equation_descFactorial hW r r 0 le_rfl xs Fin.elim0
  simp only [iteratedPDeriv_zero, Nat.descFactorial_self, Nat.sub_self, Function.iterate_zero,
    id_eq] at h; rw [h, connCorrO_def]; ring
/-- **General Master Equation (Eq. (228))** over any characteristic-zero field `K`. -/
theorem master_equation {K : Type*} [Field K] [CharZero K] {W' : MvPowerSeries (SourceVar V) K}
    (hW : SatisfiesWardIdentity W') {r : ℕ} (xs : Fin r → V) :
    (r ! : K)⁻¹ * (-1 : K) ^ (r - 1) * constantCoeff ((pderiv alphaVar)^[r]
        (iteratedPDeriv (fun i ↦ jBVar (xs i)) W')) = connCorrO W' xs := by
  rw [mul_assoc, master_equation_factorial hW xs, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_mul]
/-- Series-coefficient form of Eq. (228) over any `ℚ`-algebra `R`. -/
theorem coeff_connCorrB_series_eq_connCorrO [Algebra ℚ R] {W' : MvPowerSeries (SourceVar V) R}
    (hW : SatisfiesWardIdentity W') {r : ℕ} (xs : Fin r → V) :
    PowerSeries.coeff r (connCorrB_series W' xs) = connCorrO W' xs := by
  have hu : IsUnit (r ! : R) := by
    simpa using (IsUnit.mk0 (r ! : ℚ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))).map
      (algebraMap ℚ R)
  rw [← hu.mul_right_inj, coeff_connCorrB_series, mul_left_comm, ← constantCoeff_iterate_pderiv,
    master_equation_factorial hW xs]
/-- Derivative form of Eq. (228) on the `α`-series `connCorrB_series`. -/
theorem constantCoeff_iterate_deriv_connCorrB_series {K : Type*} [Field K] [CharZero K]
    {W' : MvPowerSeries (SourceVar V) K} (hW : SatisfiesWardIdentity W') {r : ℕ}
    (xs : Fin r → V) : (r ! : K)⁻¹ * PowerSeries.constantCoeff
      ((PowerSeries.derivative)^[r] (connCorrB_series W' xs)) = connCorrO W' xs := by
  rw [PowerSeries.constantCoeff_iterate_derivative, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_mul,
    coeff_connCorrB_series_eq_connCorrO hW xs]
end FormalMasterEquation

/-! ### 3. Constructive Gaussian Integration by Parts and Perturbative Realization -/

section GaussianIBP
/-- Every multivariate polynomial is `L¹`-integrable against any centered Gaussian `N(0, S)`. -/
theorem integrable_eval_multivariateGaussian_zero {V : Type*} [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (P : MvPolynomial V ℝ) :
    Integrable (fun x : EuclideanSpace ℝ V ↦ MvPolynomial.eval (fun i ↦ x i) P)
      (multivariateGaussian 0 S) := by
  have h (x : EuclideanSpace ℝ V) : MvPolynomial.eval (fun i ↦ x i) P = ∑ d ∈ P.support,
      P.coeff d * ∏ p ∈ Finset.univ.sigma (fun i ↦ Finset.range (d i)), x p.1 := by
    simp [MvPolynomial.eval_eq', Finset.prod_sigma]
  simp_rw [h]; exact integrable_finsetSum _ fun d _ ↦
    (integrable_prod_eval_multivariateGaussian_zero S _ Sigma.fst).const_mul (P.coeff d)
private lemma hasDerivAt_eval_update {V : Type*} [DecidableEq V] (b : V → ℝ) (i : V)
    (P : MvPolynomial V ℝ) (y : ℝ) : HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update
      b i t) P) (MvPolynomial.eval (Function.update b i y) (MvPolynomial.pderiv i P)) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const y a
  | add p q hp hq => exact ((hp.add hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
  | mul_X p j hp =>
    by_cases hj : j = i
    · subst hj; exact ((hp.mul (hasDerivAt_id y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp [add_comm, mul_comm])
    · simpa [hj, mul_comm] using hp.mul_const (b j)
/-- Multivariate Stein's lemma / Gaussian integration by parts for `x ~ N(0, I)`. -/
theorem integral_eval_mul_pderiv_multivariateGaussian_one {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (P : MvPolynomial V ℝ) :
    ∫ x : EuclideanSpace ℝ V, x i * MvPolynomial.eval (fun j ↦ x j) P
        ∂multivariateGaussian 0 1 =
      ∫ x : EuclideanSpace ℝ V, MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.pderiv i P)
        ∂multivariateGaussian 0 1 := by
  let μ : V → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let m2 := (WithLp.measurable_toLp 2 (V → ℝ)).aemeasurable (μ := Measure.pi μ)
  have hmeas : multivariateGaussian (0 : EuclideanSpace ℝ V) 1 =
      (Measure.pi μ).map (WithLp.toLp 2) := by
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
  have hcont (Q : MvPolynomial V ℝ) : Continuous fun x : EuclideanSpace ℝ V ↦
      MvPolynomial.eval (fun j ↦ x j) Q := by simp_rw [MvPolynomial.eval_eq']; fun_prop
  have hint (Q : MvPolynomial V ℝ) : Integrable (fun y : V → ℝ ↦ MvPolynomial.eval y Q)
      (Measure.pi μ) := (integrable_map_measure (hcont Q).aestronglyMeasurable m2).mp
      (hmeas ▸ integrable_eval_multivariateGaussian_zero 1 Q)
  have hae (Q : MvPolynomial V ℝ) : ∀ᵐ b ∂Measure.pi μ,
      Integrable (fun t ↦ MvPolynomial.eval (Function.update b i t) Q) (gaussianReal 0 1) :=
    (TauCeti.ae_memLp_pi_update μ i (memLp_one_iff_integrable.mpr (hint Q))).mono fun _ ↦
      memLp_one_iff_integrable.mp
  rw [show (fun x : EuclideanSpace ℝ V ↦ x i * MvPolynomial.eval (fun j ↦ x j) P) =
      fun x ↦ MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.X i * P) by ext x; simp,
    hmeas, integral_map m2 (hcont _).aestronglyMeasurable,
    integral_map m2 (hcont _).aestronglyMeasurable,
    ← TauCeti.integral_integral_update_pi μ i (hint _),
    ← TauCeti.integral_integral_update_pi μ i (hint _)]
  refine integral_congr_ae ?_
  filter_upwards [hae (MvPolynomial.X i * P), hae (MvPolynomial.pderiv i P)] with b h1 h2
  have hd : deriv (fun t ↦ MvPolynomial.eval (Function.update b i t) P) =
      fun y ↦ MvPolynomial.eval (Function.update b i y) (MvPolynomial.pderiv i P) :=
    funext fun y ↦ (hasDerivAt_eval_update b i P y).deriv
  simpa [hd] using TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _
    (fun y ↦ (hasDerivAt_eval_update b i P y).differentiableAt) (by simpa using h1) (hd ▸ h2)
end GaussianIBP
section PerturbativeRealization
variable {V : Type*}
/-- Normalized power composite operator `O(x) = φ(x)^n / n!` (Eq. (105)). -/
noncomputable def compositePowerMvPoly (n : ℕ) (x : V) : MvPolynomial V ℝ :=
  ((n ! : ℝ)⁻¹) • (MvPolynomial.X x ^ n)
theorem compositePowerMvPoly_def (n : ℕ) (x : V) : compositePowerMvPoly n x =
    ((n ! : ℝ)⁻¹) • (MvPolynomial.X x ^ n) := by dsimp only [compositePowerMvPoly]
/-- Polynomial ring in fields `(φ, B)` on spacetime sites `V`. -/
abbrev Poly2 (V : Type*) := MvPolynomial (V ⊕ V) ℝ
private abbrev PS2 (V : Type*) := MvPowerSeries (SourceVar V) (PowerSeries (Poly2 V))
private noncomputable def mc {σ A B : Type*} [Semiring A] [Semiring B] (L : A →+ B) :
    MvPowerSeries σ A →+ MvPowerSeries σ B :=
  { toFun := fun f d ↦ L (coeff d f), map_zero' := by ext d; exact map_zero L,
    map_add' := fun f g ↦ by ext d; exact map_add L (coeff d f) (coeff d g) }
private lemma mc_C {σ A B : Type*} [Semiring A] [Semiring B] (L : A →+ B) (a : A) :
    mc L (MvPowerSeries.C a : MvPowerSeries σ A) = MvPowerSeries.C (L a) := by classical
  ext d; change L (coeff d (MvPowerSeries.C a)) = coeff d (MvPowerSeries.C (L a))
  simp only [coeff_C]; split_ifs <;> simp
private lemma mc_pderiv {σ A B : Type*} [CommRing A] [CommRing B] (L : A →+ B) (v : σ)
    (f : MvPowerSeries σ A) : pderiv v (mc L f) = mc L (pderiv v f) := by
  ext d; change coeff d (pderiv v (mc L f)) = L (coeff d (pderiv v f))
  simp only [coeff_pderiv, ← Nat.cast_add_one, mul_comm, ← nsmul_eq_mul, map_nsmul]; rfl
private lemma mc_X_mul {σ A B : Type*} [Semiring A] [Semiring B] (L : A →+ B) (v : σ)
    (f : MvPowerSeries σ A) : mc L (X v * f) = X v * mc L f := by
  ext d; change L (coeff d (X v * f)) = coeff d (X v * mc L f)
  simp only [X_def, coeff_monomial_mul, one_mul]; split_ifs <;> [rfl; simp]
private lemma mc_leibniz {σ A : Type*} [CommRing A] (D : A →+ A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (f g : MvPowerSeries σ A) :
    mc D (f * g) = f * mc D g + mc D f * g := by classical
  ext d; change D (coeff d (f * g)) = coeff d (f * mc D g + mc D f * g)
  simp only [map_add, coeff_mul, map_sum, hD, Finset.sum_add_distrib]; rfl
private lemma mc_maskVec {σ A B : Type*} [CommRing A] [CommRing B] (L : A →+ B)
    (p : σ → Prop) (f : MvPowerSeries σ A) :
    mc L (rescaleAlgHom (maskVec p) f) = rescaleAlgHom (maskVec p) (mc L f) := by classical
  ext d; by_cases hd : ∀ s, ¬ p s → d s = 0
  · exact (congrArg L (coeff_maskVec_eq p f hd)).trans (coeff_maskVec_eq p (mc L f) hd).symm
  · push Not at hd; obtain ⟨s, hs, hds⟩ := hd
    change L (coeff d (rescaleAlgHom (maskVec p) f)) =
      coeff d (rescaleAlgHom (maskVec p) (mc L f))
    simp only [rescaleAlgHom_apply, coeff_rescale, Finsupp.prod]
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) (by simp [maskVec, hs, hds]),
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) (by simp [maskVec, hs, hds]),
      zero_mul, zero_mul, map_zero]
private lemma pderiv_inr_rename_inl (x : V) (Q : MvPolynomial V ℝ) :
    MvPolynomial.pderiv (Sum.inr x) (MvPolynomial.rename Sum.inl Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X p y hp => simp [Derivation.leibniz, hp,
      MvPolynomial.pderiv_X_of_ne (Sum.inl_ne_inr : Sum.inl y ≠ Sum.inr x)]
private noncomputable def renameInlHom (V : Type*) : MvPolynomial V ℝ →+* Poly2 V :=
  (MvPolynomial.rename Sum.inl : MvPolynomial V ℝ →ₐ[ℝ] Poly2 V).toRingHom
private noncomputable def expV0 (V_int : MvPolynomial V ℝ) : PowerSeries (MvPolynomial V ℝ) :=
  seriesExp (-(PowerSeries.X : PowerSeries (MvPolynomial V ℝ)) * PowerSeries.C V_int)
private lemma cc_expV0 (V_int : MvPolynomial V ℝ) : PowerSeries.constantCoeff (expV0 V_int) = 1 :=
  constantCoeff_seriesExp (by change PowerSeries.constantCoeff _ = 0; simp)
private noncomputable def intFactor (V_int : MvPolynomial V ℝ) : PS2 V :=
  MvPowerSeries.C (PowerSeries.map (renameInlHom V) (expV0 V_int))
private noncomputable abbrev cc2 {A : Type*} [Semiring A] (a : A) :
    MvPowerSeries (SourceVar V) (PowerSeries A) := MvPowerSeries.C (PowerSeries.C a)
private noncomputable def srcBExp [Fintype V] (O : V → MvPolynomial V ℝ) : PS2 V :=
  X alphaVar * ∑ y : V, cc2 (MvPolynomial.X (Sum.inr y) * MvPolynomial.rename Sum.inl (O y)) -
    ∑ y : V, X (jPhiVar y) * cc2 (MvPolynomial.X (Sum.inl y)) -
    ∑ y : V, X (jBVar y) * cc2 (MvPolynomial.X (Sum.inr y))
private noncomputable def srcExp [Fintype V] (O : V → MvPolynomial V ℝ) : PS2 V :=
  srcBExp O - ∑ y : V, X (rhoVar y) * cc2 (MvPolynomial.rename Sum.inl (O y))
private noncomputable def intSer [Fintype V] (V_int : MvPolynomial V ℝ)
    (O : V → MvPolynomial V ℝ) : PS2 V := intFactor V_int * seriesExp (srcExp O)
private noncomputable def phiSrcExp [Fintype V] (O : V → MvPolynomial V ℝ) :
    MvPowerSeries (SourceVar V) (PowerSeries (MvPolynomial V ℝ)) :=
  -∑ y : V, X (jPhiVar y) * cc2 (MvPolynomial.X y) - ∑ y : V, X (rhoVar y) * cc2 (O y)
private noncomputable def phiIntSer [Fintype V] (V_int : MvPolynomial V ℝ)
    (O : V → MvPolynomial V ℝ) : MvPowerSeries (SourceVar V) (PowerSeries (MvPolynomial V ℝ)) :=
  MvPowerSeries.C (expV0 V_int) * seriesExp (phiSrcExp O)
private noncomputable def pderivB (x : V) : PS2 V →+ PS2 V :=
  mc (mc (MvPolynomial.pderiv (Sum.inr x)).toAddMonoidHom)
private lemma pderivB_leibniz (x : V) (f g : PS2 V) :
    pderivB x (f * g) = f * pderivB x g + pderivB x f * g :=
  mc_leibniz _ (fun a b ↦ mc_leibniz _ (fun u v ↦ by simp [Derivation.leibniz, mul_comm]) a b) f g
private lemma pderivB_seriesExp (x : V) {u : PS2 V} (hu : constantCoeff u = 0) :
    pderivB x (seriesExp u) = pderivB x u * seriesExp u := by
  have : HasUniqueDiv (PowerSeries (Poly2 V)) := .of_module_rat _
  suffices h : pderivB x (seriesExp u) * seriesExp (-u) = pderivB x u by
    rw [← h, mul_assoc, seriesExp_neg_mul_seriesExp hu, mul_one]
  refine pderiv.ext (fun i ↦ ?_) ?_
  · rw [Derivation.leibniz, pderivB, mc_pderiv, pderiv_seriesExp hu, ← pderivB, pderivB_leibniz,
      pderivB, ← mc_pderiv, ← pderivB, pderiv_seriesExp (by simp [hu] : constantCoeff (-u) = 0),
      map_neg, smul_eq_mul]
    trans pderiv i (pderivB x u) * (seriesExp (-u) * seriesExp u); · ring
    rw [seriesExp_neg_mul_seriesExp hu, mul_one]
  · rw [map_mul, constantCoeff_seriesExp (by simp [hu] : constantCoeff (-u) = 0), mul_one]
    refine PowerSeries.ext (R := Poly2 V) fun k ↦ ?_
    change MvPolynomial.pderiv (Sum.inr x) (PowerSeries.coeff k (constantCoeff (seriesExp u))) =
      MvPolynomial.pderiv (Sum.inr x) (PowerSeries.coeff k (constantCoeff u))
    simp [constantCoeff_seriesExp hu, hu, PowerSeries.coeff_one]; split_ifs <;> simp
private noncomputable def evalInl (phi : V → ℝ) : Poly2 V →+* MvPolynomial V ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun i ↦ MvPolynomial.C (phi i)) MvPolynomial.X)
private lemma eval_evalInl (phi b : V → ℝ) (P : Poly2 V) :
    MvPolynomial.eval b (evalInl phi P) = MvPolynomial.eval (Sum.elim phi b) P := by
  induction P using MvPolynomial.induction_on with
  | C => simp [evalInl]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ s hp =>
    rw [map_mul, map_mul, hp]
    rcases s with i | j <;> simp [evalInl]
private lemma evalInl_pderiv (phi : V → ℝ) (x : V) (P : Poly2 V) :
    MvPolynomial.pderiv x (evalInl phi P) = evalInl phi (MvPolynomial.pderiv (Sum.inr x) P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp [evalInl]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ s hp => classical
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    rcases s with i | j <;> simp [evalInl, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl_ne_inr]
section GaussianMeasures
variable [Fintype V] [DecidableEq V]
/-- Free-field `φ ~ N(0, C)` Gaussian expectation of a polynomial `Q(φ)`. -/
noncomputable def phiExpectationPoly (C : Matrix V V ℝ) (Q : MvPolynomial V ℝ) : ℝ :=
  ∫ phi : EuclideanSpace ℝ V, MvPolynomial.eval (fun i ↦ phi i) Q ∂multivariateGaussian 0 C
theorem phiExpectationPoly_def (C : Matrix V V ℝ) (Q : MvPolynomial V ℝ) :
    phiExpectationPoly C Q = ∫ phi : EuclideanSpace ℝ V, MvPolynomial.eval (fun i ↦ phi i) Q
      ∂multivariateGaussian 0 C := by dsimp only [phiExpectationPoly]
/-- Product Gaussian expectation `E_{φ ~ N(0, C), B ~ N(0, I)}[P(φ, B)]`. -/
noncomputable def gaussianExpectationPoly (C : Matrix V V ℝ) (P : Poly2 V) : ℝ :=
  ∫ z : EuclideanSpace ℝ V × EuclideanSpace ℝ V,
    MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i) (fun i ↦ z.2 i)) P
      ∂((multivariateGaussian 0 C).prod (multivariateGaussian 0 1))
theorem gaussianExpectationPoly_def (C : Matrix V V ℝ) (P : Poly2 V) :
    gaussianExpectationPoly C P = ∫ z : EuclideanSpace ℝ V × EuclideanSpace ℝ V,
      MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i) (fun i ↦ z.2 i)) P
        ∂((multivariateGaussian 0 C).prod (multivariateGaussian 0 1)) := by
  dsimp only [gaussianExpectationPoly]
private lemma integrable_poly2 (C : Matrix V V ℝ) (P : Poly2 V) : Integrable (fun z :
    EuclideanSpace ℝ V × EuclideanSpace ℝ V ↦ MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i)
      (fun i ↦ z.2 i)) P) ((multivariateGaussian 0 C).prod (multivariateGaussian 0 1)) := by
  have h (z : EuclideanSpace ℝ V × EuclideanSpace ℝ V) : MvPolynomial.eval (Sum.elim
      (fun i ↦ z.1 i) (fun i ↦ z.2 i)) P = ∑ d ∈ P.support, P.coeff d * (MvPolynomial.eval
      (fun i ↦ z.1 i) (∏ i : V, MvPolynomial.X i ^ d (Sum.inl i)) * MvPolynomial.eval
      (fun j ↦ z.2 j) (∏ j : V, MvPolynomial.X j ^ d (Sum.inr j))) := by
    rw [MvPolynomial.eval_eq']; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.prod_sum_type]; simp [map_prod, map_pow]
  simp_rw [h]; exact integrable_finsetSum _ fun d _ ↦ ((integrable_eval_multivariateGaussian_zero
    C _).mul_prod (integrable_eval_multivariateGaussian_zero 1 _)).const_mul _
private lemma gExpPoly_X_mul (C : Matrix V V ℝ) (x : V) (P : Poly2 V) :
    gaussianExpectationPoly C (MvPolynomial.X (Sum.inr x) * P) =
      gaussianExpectationPoly C (MvPolynomial.pderiv (Sum.inr x) P) := by
  rw [gaussianExpectationPoly_def, gaussianExpectationPoly_def,
    integral_prod _ (integrable_poly2 C _), integral_prod _ (integrable_poly2 C _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun phi ↦ ?_)
  simp_rw [← eval_evalInl (fun i ↦ phi i), ← evalInl_pderiv]
  simpa [evalInl] using
    integral_eval_mul_pderiv_multivariateGaussian_one x (evalInl (fun i ↦ phi i) P)
private lemma gExpPoly_inl (C : Matrix V V ℝ) (Q : MvPolynomial V ℝ) :
    gaussianExpectationPoly C (MvPolynomial.rename Sum.inl Q) = phiExpectationPoly C Q := by
  rw [gaussianExpectationPoly_def, phiExpectationPoly_def]
  simpa [MvPolynomial.eval_rename, Function.comp_def, probReal_univ] using integral_prod_mul
    (fun phi : EuclideanSpace ℝ V ↦ MvPolynomial.eval (fun i ↦ phi i) Q)
    (fun _ : EuclideanSpace ℝ V ↦ (1 : ℝ)) (μ := multivariateGaussian 0 C)
    (ν := multivariateGaussian 0 1)
private noncomputable def phiExp (C : Matrix V V ℝ) : PowerSeries (MvPolynomial V ℝ) →+
    PowerSeries ℝ := mc ⟨⟨phiExpectationPoly C, by simp [phiExpectationPoly_def]⟩, fun P Q ↦ by
  simp only [phiExpectationPoly_def, map_add]; exact integral_add
    (integrable_eval_multivariateGaussian_zero C P) (integrable_eval_multivariateGaussian_zero C Q)⟩
private noncomputable def phiExpS (C : Matrix V V ℝ) : MvPowerSeries (SourceVar V) (PowerSeries
    (MvPolynomial V ℝ)) →+ MvPowerSeries (SourceVar V) (PowerSeries ℝ) := mc (phiExp C)
private noncomputable def gExp (C : Matrix V V ℝ) : PS2 V →+ MvPowerSeries (SourceVar V)
    (PowerSeries ℝ) := mc (mc ⟨⟨gaussianExpectationPoly C, by simp [gaussianExpectationPoly_def]⟩,
  fun P Q ↦ by simp only [gaussianExpectationPoly_def, map_add]
               exact integral_add (integrable_poly2 C P) (integrable_poly2 C Q)⟩)
section PerturbativeDefs
variable (C : Matrix V V ℝ) (V_int : MvPolynomial V ℝ) (O : V → MvPolynomial V ℝ)
/-- Perturbative normalization `∫ Dφ e^{-S}` as a formal power series in `ε`. -/
noncomputable def pertNormFactor : PowerSeries ℝ := phiExp C (expV0 V_int)
/-- Normalized generating functional `Z'_B[J_φ, J_B, ρ, α]` (Eq. (152) / Appendix A). -/
noncomputable def pertZ'B : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  MvPowerSeries.C (pertNormFactor C V_int)⁻¹ * gExp C (intSer V_int O)
/-- Connected generating functional `W'_B = -log Z'_B` (Eq. (415)). -/
noncomputable def pertW'B : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  -seriesLog (pertZ'B C V_int O)
/-- Generating functional `Z_B[J_φ, J_B, α]` (`ρ = 0`, Eq. (175)). -/
noncomputable def pertZ_B : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  MvPowerSeries.C (pertNormFactor C V_int)⁻¹ * gExp C (intFactor V_int * seriesExp (srcBExp O))
/-- Connected generating functional `W_B[J_φ, J_B, α] = -log Z_B` (Eq. (421)). -/
noncomputable def pertW_B : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  -seriesLog (pertZ_B C V_int O)
/-- Normalized generating functional `Z[J_φ, ρ]` of the original theory `S` (Eq. (152)). -/
noncomputable def pertZ : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  MvPowerSeries.C (pertNormFactor C V_int)⁻¹ * phiExpS C (phiIntSer V_int O)
/-- Connected generating functional `W[J_φ, ρ] = -log Z` of `S` (Eq. (422)). -/
noncomputable def pertW : MvPowerSeries (SourceVar V) (PowerSeries ℝ) :=
  -seriesLog (pertZ C V_int O)
theorem pertW'B_def : pertW'B C V_int O = -seriesLog (pertZ'B C V_int O) := by dsimp only [pertW'B]
theorem pertW_B_def : pertW_B C V_int O = -seriesLog (pertZ_B C V_int O) := by dsimp only [pertW_B]
theorem pertW_def : pertW C V_int O = -seriesLog (pertZ C V_int O) := by dsimp only [pertW]
@[simp] theorem constantCoeff_pertNormFactor :
    PowerSeries.constantCoeff (pertNormFactor C V_int) = 1 := by
  change phiExpectationPoly C (PowerSeries.constantCoeff (expV0 V_int)) = 1
  simp [cc_expV0, phiExpectationPoly_def, probReal_univ]
@[simp] theorem constantCoeff_pertZ'B : constantCoeff (pertZ'B C V_int O) = 1 := by
  have hcc : constantCoeff (gExp C (intSer V_int O)) = pertNormFactor C V_int := by
    ext k; change gaussianExpectationPoly C (PowerSeries.coeff k (constantCoeff (intFactor V_int *
      seriesExp (srcExp O)))) = phiExpectationPoly C (PowerSeries.coeff k (expV0 V_int))
    simp [constantCoeff_seriesExp (by simp [srcExp, srcBExp] : constantCoeff (srcExp O) = 0),
      intFactor, renameInlHom, gExpPoly_inl]
  dsimp only [pertZ'B]; rw [map_mul, constantCoeff_C, hcc, PowerSeries.inv_mul_cancel _ (by simp)]
/-- Constructive Gaussian-IBP proof of the generating-functional PDE Eq. (415) for `pertZ'B`. -/
theorem pderiv_jBVar_pertZ'B (x : V) : pderiv (jBVar x) (pertZ'B C V_int O) =
    X alphaVar * pderiv (rhoVar x) (pertZ'B C V_int O) + X (jBVar x) * pertZ'B C V_int O := by
  have hs0 : constantCoeff (srcExp O) = 0 := by simp [srcExp, srcBExp]
  have hIBP : gExp C (cc2 (MvPolynomial.X (Sum.inr x)) * intSer V_int O) =
      gExp C (pderivB x (intSer V_int O)) := by
    ext d k; change gaussianExpectationPoly C (PowerSeries.coeff k (coeff d _)) =
      gaussianExpectationPoly C (PowerSeries.coeff k (coeff d _))
    rw [cc2, coeff_C_mul, PowerSeries.coeff_C_mul, gExpPoly_X_mul]; rfl
  have hpC (a : Poly2 V) : pderivB x (cc2 a) = cc2 (MvPolynomial.pderiv (Sum.inr x) a) := by
    rw [cc2, pderivB, mc_C]; exact congrArg MvPowerSeries.C (mc_C (σ := Unit) _ a)
  have hpX (s) (u : PS2 V) : pderivB x (X s * u) = X s * pderivB x u := mc_X_mul _ s u
  have hpB : pderivB x (srcExp O) =
      X alphaVar * cc2 (MvPolynomial.rename Sum.inl (O x)) - X (jBVar x) := by
    classical simp [srcExp, srcBExp, hpX, hpC, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, pderiv_inr_rename_inl, apply_ite cc2]; simp [cc2]
  have hpIF : pderivB x (intFactor V_int) = 0 := by
    rw [intFactor, pderivB, mc_C, ← map_zero MvPowerSeries.C]
    exact congrArg MvPowerSeries.C <| PowerSeries.ext fun k ↦ by
      change MvPolynomial.pderiv (Sum.inr x) (PowerSeries.coeff k _) = 0
      rw [PowerSeries.coeff_map]; exact pderiv_inr_rename_inl x _
  have hp_int (s) : pderiv s (intSer V_int O) = pderiv s (srcExp O) * intSer V_int O := by
    rw [intSer, Derivation.leibniz, intFactor, pderiv_C, smul_zero, add_zero,
      pderiv_seriesExp hs0, smul_eq_mul]; ring
  have heq : pderivB x (intSer V_int O) = -(X alphaVar * pderiv (rhoVar x) (intSer V_int O)) -
      X (jBVar x) * intSer V_int O := by
    have hprho : pderiv (rhoVar x) (srcExp O) = -cc2 (MvPolynomial.rename Sum.inl (O x)) := by
      classical simp [srcExp, srcBExp, Derivation.leibniz, pderiv_X, Pi.single_apply, cc2,
        (rhoVar_ne_alphaVar x).symm]
    rw [hp_int, hprho, intSer, pderivB_leibniz, hpIF, zero_mul, add_zero,
      pderivB_seriesExp x hs0, hpB]; ring
  have hpjB : pderiv (jBVar x) (srcExp O) = -cc2 (MvPolynomial.X (Sum.inr x)) := by
    classical simp [srcExp, srcBExp, Derivation.leibniz, pderiv_X, Pi.single_apply, cc2,
      (jBVar_ne_alphaVar x).symm, fun y ↦ (jBVar_ne_rhoVar x y).symm]
  have hpde : pderiv (jBVar x) (gExp C (intSer V_int O)) = X alphaVar * pderiv (rhoVar x)
      (gExp C (intSer V_int O)) + X (jBVar x) * gExp C (intSer V_int O) := by
    rw [gExp, mc_pderiv, ← gExp, hp_int, hpjB, neg_mul, map_neg, hIBP, heq, map_sub, map_neg,
      gExp, mc_X_mul, ← mc_pderiv, mc_X_mul]; ring
  dsimp only [pertZ'B]
  simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, hpde]; ring
/-- Unconditional verification of Eq. (417): `pertW'B` satisfies `SatisfiesWardIdentity`. -/
theorem satisfiesWardIdentity_pertW'B : SatisfiesWardIdentity (pertW'B C V_int O) :=
  pertW'B_def C V_int O ▸ satisfiesWardIdentity_of_Z_eq (constantCoeff_pertZ'B C V_int O)
    (pderiv_jBVar_pertZ'B C V_int O)
/-- Eq. (421): `W'_B[J_φ, J_B, 0, α] = W_B[J_φ, J_B, α]`. -/
theorem restrictRhoZero_pertW'B :
    restrictRhoZero V (PowerSeries ℝ) (pertW'B C V_int O) = pertW_B C V_int O := by
  have hz : restrictRhoZero V (PowerSeries ℝ) (pertZ'B C V_int O) = pertZ_B C V_int O := by
    rw [pertZ'B, map_mul, restrictRhoZero_C, gExp, restrictRhoZero, ← mc_maskVec,
      ← restrictRhoZero, intSer, map_mul, intFactor, restrictRhoZero_C, restrictRhoZero,
      rescaleAlgHom_seriesExp _ (by simp [srcExp, srcBExp]), ← restrictRhoZero,
      show restrictRhoZero V (PowerSeries (Poly2 V)) (srcExp O) = srcBExp O by
        simp [srcExp, srcBExp, cc2, restrictRhoZero_X_of_ne (jPhiVar_ne_rhoVar _),
          restrictRhoZero_X_of_ne (jBVar_ne_rhoVar _),
          restrictRhoZero_X_of_ne (fun y ↦ (rhoVar_ne_alphaVar y).symm)]]; rfl
  rw [pertW'B_def, map_neg, restrictRhoZero, rescaleAlgHom_seriesLog _
    (constantCoeff_pertZ'B C V_int O), ← restrictRhoZero, hz, ← pertW_B_def]
/-- Eq. (422): `W'_B[J_φ, 0, ρ, 0] = W[J_φ, ρ]`. -/
theorem restrictJBAlphaZero_pertW'B :
    restrictJBAlphaZero V (PowerSeries ℝ) (pertW'B C V_int O) = pertW C V_int O := by
  let inlMap : MvPowerSeries (SourceVar V) (PowerSeries (MvPolynomial V ℝ)) →+* PS2 V :=
    MvPowerSeries.map (PowerSeries.map (renameInlHom V))
  have hsrc : restrictJBAlphaZero V (PowerSeries (Poly2 V)) (srcExp O) = inlMap (phiSrcExp O) := by
    simp [srcExp, srcBExp, phiSrcExp, restrictJBAlphaZero_X_of_ne ⟨jPhiVar_ne_jBVar _,
      jPhiVar_ne_alphaVar _⟩, restrictJBAlphaZero_X_of_ne ⟨fun y ↦ (jBVar_ne_rhoVar y _).symm,
      rhoVar_ne_alphaVar _⟩, inlMap, cc2, MvPowerSeries.map_C, renameInlHom]
  have hint : restrictJBAlphaZero V (PowerSeries (Poly2 V)) (intSer V_int O) =
      inlMap (phiIntSer V_int O) := by
    rw [intSer, map_mul, intFactor, restrictJBAlphaZero_C, restrictJBAlphaZero,
      rescaleAlgHom_seriesExp _ (by simp [srcExp, srcBExp]), ← restrictJBAlphaZero, hsrc,
      phiIntSer, map_mul, MvPowerSeries.map_C, seriesExp_def, seriesExp_def]
    dsimp only [inlMap]; rw [PowerSeries.map_subst (a := phiSrcExp O)
      (.of_constantCoeff_zero (by simp [phiSrcExp])), PowerSeries.map_exp]
  have hexpect (F) : gExp C (inlMap F) = phiExpS C F := by
    ext d k; change gaussianExpectationPoly C (PowerSeries.coeff k (coeff d (inlMap F))) =
      phiExpectationPoly C (PowerSeries.coeff k (coeff d F))
    simp only [inlMap, coeff_map, PowerSeries.coeff_map, renameInlHom]; exact gExpPoly_inl C _
  have hz : restrictJBAlphaZero V (PowerSeries ℝ) (pertZ'B C V_int O) = pertZ C V_int O := by
    rw [pertZ'B, map_mul, restrictJBAlphaZero_C, gExp, restrictJBAlphaZero, ← mc_maskVec,
      ← restrictJBAlphaZero, hint, ← gExp, hexpect]; rfl
  rw [pertW'B_def, map_neg, restrictJBAlphaZero, rescaleAlgHom_seriesLog _
    (constantCoeff_pertZ'B C V_int O), ← restrictJBAlphaZero, hz, ← pertW_def]
/-- **Perturbative Master Equation (Eq. (228))** for all `r : ℕ`, any propagator matrix `C`,
any polynomial interaction `V_int`, and any polynomial `O`. -/
theorem perturbative_master_equation {r : ℕ} (xs : Fin r → V) :
    PowerSeries.coeff r (connCorrB_series (pertW_B C V_int O) xs) =
      connCorrO (pertW C V_int O) xs := by
  rw [← restrictRhoZero_pertW'B C V_int O, connCorrB_series_restrictRhoZero,
    coeff_connCorrB_series_eq_connCorrO (satisfiesWardIdentity_pertW'B C V_int O) xs,
    ← restrictJBAlphaZero_pertW'B C V_int O, connCorrO_restrictJBAlphaZero]
/-- Perturbative Master Equation specialized to `O(x) = φ(x)^n / n!` (Eq. (105)). -/
theorem perturbative_master_equation_compositePower (n : ℕ) {r : ℕ} (xs : Fin r → V) :
    PowerSeries.coeff r (connCorrB_series (pertW_B C V_int (compositePowerMvPoly n)) xs) =
      connCorrO (pertW C V_int (compositePowerMvPoly n)) xs :=
  perturbative_master_equation C V_int (compositePowerMvPoly n) xs
end PerturbativeDefs
end GaussianMeasures
end PerturbativeRealization

/-! ### 4. Concrete Non-Degenerate Witness: `λφ⁴` Two-Point Correlator of `φ² / 2` -/

section ConcreteWitness
/-- Quartic `λφ⁴` interaction polynomial on `V = Fin 2`. -/
noncomputable def phi4Interaction (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (lam / 24) • (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4)
theorem phi4Interaction_def (lam : ℝ) : phi4Interaction lam =
    (lam / 24) • (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4) := by dsimp only [phi4Interaction]
/-- Non-degenerate 2-point correlator witness (`r = 2`, `O = φ² / 2`, `C = 1`, `xs = ![0, 0]`):
the `ε^0` term of `⟨O(0) O(0)⟩_c` equals `1 / 2`. -/
theorem connCorrO_phi4_two_point_constCoeff (lam : ℝ) :
    PowerSeries.constantCoeff (connCorrO (pertW (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (phi4Interaction lam) (compositePowerMvPoly 2)) ![0, 0]) = 1 / 2 := by
  let C1 : Matrix (Fin 2) (Fin 2) ℝ := 1; let Vint := phi4Interaction lam
  let O := compositePowerMvPoly (V := Fin 2) 2
  let Zc (c : PowerSeries (MvPolynomial (Fin 2) ℝ)) := MvPowerSeries.C (pertNormFactor C1 Vint)⁻¹ *
    phiExpS C1 (MvPowerSeries.C c * seriesExp (phiSrcExp O))
  have hcc (c) : constantCoeff (phiExpS C1 (MvPowerSeries.C c * seriesExp (phiSrcExp O))) =
      phiExp C1 c := by
    change phiExp C1 (constantCoeff (MvPowerSeries.C c * seriesExp (phiSrcExp O))) = _
    rw [map_mul, constantCoeff_C, constantCoeff_seriesExp (by simp [phiSrcExp]), mul_one]
  have hcc_eval (c) : PowerSeries.constantCoeff (constantCoeff (Zc c)) =
      phiExpectationPoly C1 (PowerSeries.constantCoeff c) := by
    rw [map_mul, constantCoeff_C, hcc, map_mul, PowerSeries.constantCoeff_inv,
      constantCoeff_pertNormFactor, inv_one, one_mul]; rfl
  have hz0 : constantCoeff (pertZ C1 Vint O) = 1 := by
    dsimp only [pertZ, phiIntSer]; rw [map_mul, constantCoeff_C, hcc, ← pertNormFactor,
      PowerSeries.inv_mul_cancel _ (by simp)]
  have hpz (c) : pderiv (rhoVar 0) (Zc c) = Zc (-(c * PowerSeries.C (O 0))) := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, phiExpS, mc_pderiv,
      Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_seriesExp (by simp [phiSrcExp]),
      (by classical simp [phiSrcExp, Derivation.leibniz, cc2] : pderiv (rhoVar 0) (phiSrcExp O) =
        -cc2 (O 0)), smul_eq_mul, cc2, ← map_neg MvPowerSeries.C, ← mul_assoc,
      ← map_mul MvPowerSeries.C, mul_neg]; rfl
  have hi (k : ℕ) : (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ k ∂multivariateGaussian 0 C1) =
      ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 := by
    have h := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      .one (i := 0)
    rw [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at h
    exact (h.map_eq ▸ integral_map (PiLp.continuous_apply 2 _ 0).measurable.aemeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ k).aestronglyMeasurable).symm
  have hm2 : phiExpectationPoly C1 (O 0) = 1 / 2 := by
    simp [phiExpectationPoly_def, O, compositePowerMvPoly_def, MvPolynomial.smul_eq_C_mul,
      integral_const_mul, hi 2, TauCeti.Probability.integral_sq_gaussianReal]
  have hm4 : phiExpectationPoly C1 (O 0 * O 0) = 3 / 4 := by
    have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp [phiExpectationPoly_def, O, compositePowerMvPoly_def, MvPolynomial.smul_eq_C_mul,
      mul_mul_mul_comm, ← pow_add, integral_const_mul, hi 4, h4]; norm_num
  have hlog1 : constantCoeff (pderiv (rhoVar 0) (seriesLog (pertZ C1 Vint O))) =
      constantCoeff (pderiv (rhoVar 0) (pertZ C1 Vint O)) := by
    simpa [hz0] using congrArg constantCoeff (pderiv_seriesLog_mul hz0 (rhoVar 0))
  have hlog2 := congrArg (constantCoeff ∘ pderiv (rhoVar 0)) (pderiv_seriesLog_mul hz0 (rhoVar 0))
  simp only [Function.comp_apply, Derivation.leibniz, map_add, map_mul, hz0, hlog1, smul_eq_mul,
    one_mul] at hlog2
  have hneg (Q) : phiExpectationPoly C1 (-Q) = -phiExpectationPoly C1 Q := by
    simp [phiExpectationPoly_def, integral_neg]
  rw [connCorrO_def, iteratedPDeriv_succ, iteratedPDeriv_succ, iteratedPDeriv_zero, pertW_def]
  simp only [Nat.add_one_sub_one, pow_one, map_neg, neg_mul, one_mul, neg_neg]
  change PowerSeries.constantCoeff (constantCoeff
    (pderiv (rhoVar 0) (pderiv (rhoVar 0) (seriesLog (pertZ C1 Vint O))))) = 1 / 2
  rw [eq_sub_of_add_eq' hlog2, map_sub, map_mul, show pertZ C1 Vint O = Zc (expV0 Vint) from rfl,
    hpz, hpz, hcc_eval, hcc_eval]
  simp only [map_neg, map_mul, neg_mul, neg_neg, cc_expV0, PowerSeries.constantCoeff_C, one_mul]
  rw [show phiExpectationPoly C1 (O 0 * O 0) = 3 / 4 from hm4,
    show phiExpectationPoly C1 (-O 0) = -(1 / 2) by rw [hneg, hm2]]
  norm_num
/-- Non-vanishing of the `λφ⁴` two-point connected correlator of `φ² / 2`. -/
theorem connCorrO_phi4_two_point_ne_zero (lam : ℝ) :
    connCorrO (pertW (1 : Matrix (Fin 2) (Fin 2) ℝ) (phi4Interaction lam)
      (compositePowerMvPoly 2)) ![0, 0] ≠ 0 := fun h ↦ by
  have hc := connCorrO_phi4_two_point_constCoeff lam; rw [h, map_zero] at hc; norm_num at hc
/-- Concrete Master Equation witness at `r = 2` on `λφ⁴`: the `α^2` Taylor coefficient of
`⟨B(0) B(0)⟩_c^{S_B}` equals `⟨O(0) O(0)⟩_c^S`, with `ε^0` term `1 / 2`. -/
theorem connCorrB_phi4_two_point_coeff_two (lam : ℝ) :
    PowerSeries.constantCoeff (PowerSeries.coeff 2 (connCorrB_series
      (pertW_B (1 : Matrix (Fin 2) (Fin 2) ℝ) (phi4Interaction lam)
        (compositePowerMvPoly 2)) ![0, 0])) = 1 / 2 := by
  rw [perturbative_master_equation, connCorrO_phi4_two_point_constCoeff]
end ConcreteWitness
end Papers.arxiv_2501_17138
