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

public import Papers.arxiv_2511_04561.Connections
public import Papers.arxiv_2511_04561.IrregularCurves

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Painlevé V Connections and Minimal Polar Divisors (`Section 2`, Definitions 2.1–2.2)

Formalization of Definitions 2.1 & 2.2 (`IsPainleveType`, `IsPVType`) and polar-divisor
minimality in Section 2 (`\label{PVconn}`) of Mattia Morbello's paper `arXiv:2511.04561`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `PVConfluence.lean` for Riccati foliations (Section 2.1), normal form and Okamoto divisor
(Section 2.2), and confluence / Okamoto moduli space (Section 2.3, Theorem 2.2, Corollary 2.3).
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 1. Painlevé-Type and PV-Type Connections (`Definitions 2.1 & 2.2`) -/

section PainlevePVType

/-- Regularity (pole-freeness) of a rational function `r : RatFunc ℂ` at a finite point `a : ℂ`. -/
def IsRegAt (a : ℂ) (r : RatFunc ℂ) : Prop := r.denom.eval a ≠ 0

theorem isRegAt_def (a : ℂ) (r : RatFunc ℂ) : IsRegAt a r ↔ r.denom.eval a ≠ 0 := by rfl

private theorem isRegAt_zero (a : ℂ) : IsRegAt a 0 := by simp [IsRegAt]
private theorem isRegAt_one (a : ℂ) : IsRegAt a 1 := by simp [IsRegAt]
private theorem isRegAt_C (a c : ℂ) : IsRegAt a (RatFunc.C c) := by
  rw [IsRegAt, ← RatFunc.algebraMap_C, RatFunc.denom_algebraMap]; simp
private theorem isRegAt_algebraMap (a : ℂ) (p : ℂ[X]) :
    IsRegAt a (algebraMap ℂ[X] (RatFunc ℂ) p) := by rw [IsRegAt, RatFunc.denom_algebraMap]; simp
private theorem isRegAt_div_poly {a : ℂ} {p q : ℂ[X]} (hq : q.eval a ≠ 0) :
    IsRegAt a (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) := fun h0 ↦
  hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h0)
private theorem isRegAt_add {a : ℂ} {r s : RatFunc ℂ} (hr : IsRegAt a r) (hs : IsRegAt a s) :
    IsRegAt a (r + s) := fun h0 ↦ by
  have h := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h0
  rw [Polynomial.eval_mul] at h; exact mul_ne_zero hr hs h
private theorem isRegAt_neg {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) : IsRegAt a (-r) := by
  rw [show -r = algebraMap ℂ[X] (RatFunc ℂ) (-r.num) / algebraMap ℂ[X] (RatFunc ℂ) r.denom by
    rw [map_neg, neg_div, RatFunc.num_div_denom]]; exact isRegAt_div_poly hr
private theorem isRegAt_sub {a : ℂ} {r s : RatFunc ℂ} (hr : IsRegAt a r) (hs : IsRegAt a s) :
    IsRegAt a (r - s) := by rw [sub_eq_add_neg]; exact isRegAt_add hr (isRegAt_neg hs)
private theorem isRegAt_mul {a : ℂ} {r s : RatFunc ℂ} (hr : IsRegAt a r) (hs : IsRegAt a s) :
    IsRegAt a (r * s) := fun h0 ↦ by
  have h := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r s) h0
  rw [Polynomial.eval_mul] at h; exact mul_ne_zero hr hs h
private theorem isRegAt_deriv {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) :
    IsRegAt a (ratFuncDeriv r) := by
  rw [ratFuncDeriv_def]; exact isRegAt_div_poly (by simpa using pow_ne_zero 2 hr)
private theorem isRegAt_X_sub_C (a : ℂ) : IsRegAt a (RatFunc.X - RatFunc.C a) :=
  isRegAt_sub (by rw [← RatFunc.algebraMap_X]; exact isRegAt_algebraMap a _) (isRegAt_C a a)

theorem eval_X_sub_C_mul_of_isRegAt {a : ℂ} {r : RatFunc ℂ} (hr : IsRegAt a r) :
    ((RatFunc.X - RatFunc.C a) * r).eval (RingHom.id ℂ) a = 0 := by
  rw [RatFunc.eval_mul (RingHom.id ℂ) a (isRegAt_X_sub_C a) hr]
  have hp : (RatFunc.X - RatFunc.C a : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a) / algebraMap ℂ[X] (RatFunc ℂ) 1 :=
    by simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [(ratFunc_eval_eq_div_of_ne_zero (z := a) hp (by norm_num)).2]; simp

private theorem denom_dvd_of_mul_eq_poly {r : RatFunc ℂ} {p q : ℂ[X]} (hq : q ≠ 0)
    (h : algebraMap ℂ[X] (RatFunc ℂ) q * r = algebraMap ℂ[X] (RatFunc ℂ) p) : r.denom ∣ q := by
  rw [show r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq), mul_comm]; exact h]
  exact RatFunc.denom_div_dvd p q

private theorem isRegAt_X_sub_C_mul_of_le_one {a : ℂ} {r : RatFunc ℂ}
    (hm : r.denom.rootMultiplicity a ≤ 1) : IsRegAt a ((RatFunc.X - RatFunc.C a) * r) := by
  obtain ⟨Q, hQ, hQa⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.denom (RatFunc.denom_ne_zero r) a
  have hQ0 : Q.eval a ≠ 0 := fun h0 ↦ hQa (Polynomial.dvd_iff_isRoot.mpr h0)
  have hqne : (algebraMap ℂ[X] (RatFunc ℂ) Q : RatFunc ℂ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 ↦ hQ0 (by simp [h0]))
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  rw [show (RatFunc.X - RatFunc.C a) * r = algebraMap ℂ[X] (RatFunc ℂ)
      (r.num * (Polynomial.X - Polynomial.C a) ^ (1 - r.denom.rootMultiplicity a)) /
      algebraMap ℂ[X] (RatFunc ℂ) Q by
    conv_lhs => rw [← RatFunc.num_div_denom r, hQ]
    simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h0 | h1
    · rw [h0]; simp only [Nat.sub_zero, pow_zero, pow_one, one_mul]; field_simp [hqne]
    · rw [h1]; simp only [Nat.sub_self, pow_zero, pow_one, mul_one]; field_simp [hxa, hqne]]
  exact isRegAt_div_poly hQ0

/-- Pole order of a rational `1`-form `r(x) dx` at `p ∈ ℙ¹_ℂ = OnePoint ℂ`. -/
noncomputable def ratFuncPoleOrder (r : RatFunc ℂ) : OnePoint ℂ → ℕ
  | (a : ℂ) => r.denom.rootMultiplicity a
  | ∞ => (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2).denom.rootMultiplicity 0

@[simp] theorem ratFuncPoleOrder_coe (r : RatFunc ℂ) (a : ℂ) :
    ratFuncPoleOrder r (a : OnePoint ℂ) = r.denom.rootMultiplicity a := by rfl
@[simp] theorem ratFuncPoleOrder_infty (r : RatFunc ℂ) :
    ratFuncPoleOrder r (OnePoint.infty : OnePoint ℂ) =
      (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2).denom.rootMultiplicity 0 := by rfl
theorem ratFuncPoleOrder_coe_eq_zero_iff (r : RatFunc ℂ) (a : ℂ) :
    ratFuncPoleOrder r (a : OnePoint ℂ) = 0 ↔ IsRegAt a r := by
  simp [ratFuncPoleOrder_coe, Polynomial.rootMultiplicity_eq_zero_iff, Polynomial.IsRoot.def,
    IsRegAt, RatFunc.denom_ne_zero]
theorem ratFuncPoleOrder_coe_le_of_dvd {r : RatFunc ℂ} {a : ℂ} {q : ℂ[X]}
    (hq : q ≠ 0) (hdvd : r.denom ∣ q) :
    ratFuncPoleOrder r (a : OnePoint ℂ) ≤ q.rootMultiplicity a :=
  Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hq hdvd a

/-- A matrix `g ∈ GL₂(ℂ(X))` is a holomorphic transition on `ℂˣ` if `g` and `g⁻¹` are regular
at every nonzero `z : ℂ`. -/
def IsHolomorphicOnCStar (g : GL (Fin 2) (RatFunc ℂ)) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ i j : Fin 2,
    IsRegAt z ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) ∧
    IsRegAt z (((g⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)

/-- A rank-two meromorphic connection on `ℙ¹_ℂ = U₀ ∪ U_∞`, given by `omegaZero` on `U₀ = ℂ` and
holomorphic transition matrix `transition` on `ℂˣ`. -/
structure Rank2ConnP1 where
  /-- Rational connection matrix over `U₀ = ℙ¹ \ {∞}`. -/
  omegaZero : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)
  /-- Holomorphic bundle transition matrix `g_{0,∞}` over `U₀ ∩ U_∞ = ℂˣ`. -/
  transition : GL (Fin 2) (RatFunc ℂ)
  /-- Regularity and invertibility of `transition` on `ℂˣ`. -/
  htrans : IsHolomorphicOnCStar transition

/-- Connection matrix in the `U_∞` chart: `Ω_∞ = g⁻¹ Ω₀ g + g⁻¹ dg`. -/
noncomputable def Rank2ConnP1.omegaInfty (c : Rank2ConnP1) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform c.transition c.omegaZero

/-- Pointwise pole order of a rank-two connection `c` at `p ∈ ℙ¹_ℂ`. -/
noncomputable def Rank2ConnP1.poleOrderAt (c : Rank2ConnP1) : OnePoint ℂ → ℕ
  | (a : ℂ) => Finset.univ.sup fun ij : Fin 2 × Fin 2 ↦
      ratFuncPoleOrder (c.omegaZero ij.1 ij.2) (a : OnePoint ℂ)
  | ∞ => Finset.univ.sup fun ij : Fin 2 × Fin 2 ↦
      ratFuncPoleOrder (c.omegaInfty ij.1 ij.2) (OnePoint.infty : OnePoint ℂ)

private theorem Rank2ConnP1.finite_support_poleOrderAt (c : Rank2ConnP1) :
    (Function.support c.poleOrderAt).Finite := by
  let S : Finset ℂ := Finset.univ.biUnion fun ij : Fin 2 × Fin 2 ↦
    (c.omegaZero ij.1 ij.2).denom.roots.toFinset
  refine ((Set.Finite.image (fun z : ℂ ↦ (z : OnePoint ℂ)) S.finite_toSet).insert
    (OnePoint.infty : OnePoint ℂ)).subset fun p hp ↦ ?_
  cases p with
  | infty => exact Set.mem_insert _ _
  | coe a =>
    right; refine ⟨a, ?_, rfl⟩
    by_contra ha; apply hp
    have hbot : (Finset.univ.sup fun ij : Fin 2 × Fin 2 ↦
        ratFuncPoleOrder (c.omegaZero ij.1 ij.2) (a : OnePoint ℂ)) = ⊥ := by
      rw [Finset.sup_eq_bot_iff]; intro ij _
      change ratFuncPoleOrder (c.omegaZero ij.1 ij.2) (a : OnePoint ℂ) = 0
      rw [ratFuncPoleOrder_coe_eq_zero_iff, IsRegAt]; intro h0; apply ha
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨ij, Finset.mem_univ _, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (RatFunc.denom_ne_zero _)).mpr h0)⟩
    exact hbot

/-- Effective polar divisor `D = ∑_p ord_p(c) · [p] : OnePoint ℂ →₀ ℕ` of `c : Rank2ConnP1`. -/
noncomputable def Rank2ConnP1.polarDivisor (c : Rank2ConnP1) : OnePoint ℂ →₀ ℕ :=
  Finsupp.ofSupportFinite c.poleOrderAt c.finite_support_poleOrderAt

@[simp] theorem Rank2ConnP1.polarDivisor_apply (c : Rank2ConnP1) (p : OnePoint ℂ) :
    c.polarDivisor p = c.poleOrderAt p := by rfl

/-- Total degree `deg D = ∑_p D(p)` of the polar divisor of `c : Rank2ConnP1`. -/
noncomputable def Rank2ConnP1.polarDegree (c : Rank2ConnP1) : ℕ :=
  c.polarDivisor.sum fun _ n ↦ n

/-- Meromorphic gauge equivalence of rank-two connections on `ℙ¹_ℂ`. -/
def MeromorphicGaugeEquiv (c₁ c₂ : Rank2ConnP1) : Prop :=
  ∃ G : GL (Fin 2) (RatFunc ℂ), gaugeTransform G c₁.omegaZero = c₂.omegaZero

theorem meromorphicGaugeEquiv_refl (c : Rank2ConnP1) : MeromorphicGaugeEquiv c c :=
  ⟨1, gaugeTransform_one c.omegaZero⟩
theorem meromorphicGaugeEquiv_symm {c₁ c₂ : Rank2ConnP1} (h : MeromorphicGaugeEquiv c₁ c₂) :
    MeromorphicGaugeEquiv c₂ c₁ := by
  rcases h with ⟨G, hG⟩
  exact ⟨G⁻¹, by rw [← hG, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩
theorem meromorphicGaugeEquiv_trans {c₁ c₂ c₃ : Rank2ConnP1}
    (h₁₂ : MeromorphicGaugeEquiv c₁ c₂) (h₂₃ : MeromorphicGaugeEquiv c₂ c₃) :
    MeromorphicGaugeEquiv c₁ c₃ := by
  rcases h₁₂ with ⟨G₁, hG₁⟩; rcases h₂₃ with ⟨G₂, hG₂⟩
  exact ⟨G₁ * G₂, by rw [gaugeTransform_mul, hG₁, hG₂]⟩

/-- `D` is the minimal polar divisor within the meromorphic gauge equivalence class of `c`. -/
def IsMinimalPolarDivisor (c : Rank2ConnP1) (D : OnePoint ℂ →₀ ℕ) : Prop :=
  (∃ c', MeromorphicGaugeEquiv c c' ∧ c'.polarDivisor = D) ∧
  ∀ c', MeromorphicGaugeEquiv c c' → D ≤ c'.polarDivisor

theorem isMinimalPolarDivisor_unique {c : Rank2ConnP1} {D₁ D₂ : OnePoint ℂ →₀ ℕ}
    (h₁ : IsMinimalPolarDivisor c D₁) (h₂ : IsMinimalPolarDivisor c D₂) : D₁ = D₂ := by
  rcases h₁.1 with ⟨c₁, heq₁, rfl⟩; rcases h₂.1 with ⟨c₂, heq₂, rfl⟩
  exact le_antisymm (h₁.2 c₂ heq₂) (h₂.2 c₁ heq₁)

/-- Canonical PV polar divisor `[0] + 2[1] + [∞]` on `ℙ¹_ℂ`. -/
noncomputable def pvCanonicalDivisor : OnePoint ℂ →₀ ℕ :=
  Finsupp.single ((0 : ℂ) : OnePoint ℂ) 1 + Finsupp.single ((1 : ℂ) : OnePoint ℂ) 2 +
    Finsupp.single (OnePoint.infty : OnePoint ℂ) 1

@[simp] theorem pvCanonicalDivisor_zero : pvCanonicalDivisor ((0 : ℂ) : OnePoint ℂ) = 1 := by
  simp [pvCanonicalDivisor]
@[simp] theorem pvCanonicalDivisor_one : pvCanonicalDivisor ((1 : ℂ) : OnePoint ℂ) = 2 := by
  simp [pvCanonicalDivisor]
@[simp] theorem pvCanonicalDivisor_infty :
    pvCanonicalDivisor (OnePoint.infty : OnePoint ℂ) = 1 := by simp [pvCanonicalDivisor]
theorem pvCanonicalDivisor_of_ne {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    pvCanonicalDivisor (a : OnePoint ℂ) = 0 := by simp [pvCanonicalDivisor, h0, h1]

/-- **Definition 2.1 (Painlevé type).** A rank-two meromorphic connection on `ℙ¹_ℂ` is of
*Painlevé type* if the minimal polar divisor in its meromorphic gauge equivalence class has
degree `4`. -/
def IsPainleveType (c : Rank2ConnP1) : Prop :=
  ∃ D : OnePoint ℂ →₀ ℕ, IsMinimalPolarDivisor c D ∧ (D.sum fun _ n ↦ n) = 4

/-- **Definition 2.2 (PV type).** A Painlevé-type connection is of *PV type* if its minimal polar
divisor is `PGL₂(ℂ)`-equivalent to `[0] + 2[1] + [∞]`. -/
def IsPVType (c : Rank2ConnP1) : Prop :=
  IsPainleveType c ∧ ∃ (D : OnePoint ℂ →₀ ℕ) (φ : PGL(2, ℂ)),
    IsMinimalPolarDivisor c D ∧ divisorPushforward φ D = pvCanonicalDivisor

/-- Trace transformation law: `tr(G⁻¹ Ω G + G⁻¹ dG) = tr Ω + (det G)' / det G`. -/
theorem trace_gaugeTransform (G : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    Matrix.trace (gaugeTransform G Ω) =
      Matrix.trace Ω +
        ratFuncDeriv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) /
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det := by
  let a := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0
  let b := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1
  let c := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0
  let d := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1
  have hdet : a * d - b * c ≠ 0 := by
    have hd := G.det_ne_zero; rw [Matrix.det_fin_two] at hd; exact hd
  have hGinv : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
      (a * d - b * c)⁻¹ • !![d, -b; -c, a] := by
    have hmul : ((a * d - b * c)⁻¹ • !![d, -b; -c, a]) *
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
          smul_eq_mul, inv_eq_one_div]
      · rw [Matrix.one_apply_eq]
        change (1 / (a * d - b * c)) * d * a + (1 / (a * d - b * c)) * (-b) * c = 1
        field_simp [hdet]; ring
      · rw [Matrix.one_apply_ne (by decide)]
        change (1 / (a * d - b * c)) * d * b + (1 / (a * d - b * c)) * (-b) * d = 0; ring
      · rw [Matrix.one_apply_ne (by decide)]
        change (1 / (a * d - b * c)) * (-c) * a + (1 / (a * d - b * c)) * a * c = 0; ring
      · rw [Matrix.one_apply_eq]
        change (1 / (a * d - b * c)) * (-c) * b + (1 / (a * d - b * c)) * a * d = 1
        field_simp [hdet]; ring
    have hgg : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
        (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) = 1 :=
      congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦ (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
        (mul_inv_cancel G)
    have hright := congrArg (· * (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))) hmul
    rw [Matrix.mul_assoc, hgg, Matrix.mul_one, Matrix.one_mul] at hright; exact hright.symm
  rw [gaugeTransform_def, Matrix.trace_add, hGinv, Matrix.det_fin_two,
    Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
    smul_eq_mul, ratFuncMatrixDeriv_apply, ratFuncDeriv_sub, ratFuncDeriv_mul, inv_eq_one_div]
  change _ = _ + _ / (a * d - b * c); dsimp only [a, b, c, d] at hdet ⊢; field_simp [hdet]; ring

private noncomputable def ordAt (a : ℂ) (r : RatFunc ℂ) : ℤ :=
  (r.num.rootMultiplicity a : ℤ) - (r.denom.rootMultiplicity a : ℤ)

private theorem ratFunc_factor_at (a : ℂ) {r : RatFunc ℂ} (hr : r ≠ 0) :
    ∃ u : RatFunc ℂ, IsRegAt a u ∧ IsRegAt a u⁻¹ ∧ u ≠ 0 ∧
      r = (RatFunc.X - RatFunc.C a) ^ (ordAt a r) * u := by
  obtain ⟨p₁, hp₁, hpa⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.num (RatFunc.num_ne_zero hr) a
  obtain ⟨q₁, hq₁, hqa⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.denom (RatFunc.denom_ne_zero r) a
  have hp10 : p₁.eval a ≠ 0 := fun h ↦ hpa (Polynomial.dvd_iff_isRoot.mpr h)
  have hq10 : q₁.eval a ≠ 0 := fun h ↦ hqa (Polynomial.dvd_iff_isRoot.mpr h)
  let u : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p₁ / algebraMap ℂ[X] (RatFunc ℂ) q₁
  refine ⟨u, isRegAt_div_poly hq10,
    by rw [show u⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) q₁ / algebraMap ℂ[X] (RatFunc ℂ) p₁ from
        inv_div _ _]; exact isRegAt_div_poly hp10,
    div_ne_zero (RatFunc.algebraMap_ne_zero (fun h ↦ hp10 (by simp [h])))
      (RatFunc.algebraMap_ne_zero (fun h ↦ hq10 (by simp [h]))), ?_⟩
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  have hq1' : (algebraMap ℂ[X] (RatFunc ℂ) q₁ : RatFunc ℂ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h ↦ hq10 (by simp [h]))
  conv_lhs => rw [← RatFunc.num_div_denom r, hp₁, hq₁]
  rw [ordAt, zpow_sub₀ hxa, zpow_natCast, zpow_natCast]
  simp only [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, u]
  field_simp [hxa, hq1']

private theorem ratFuncDeriv_zpow_X_sub_C (a : ℂ) (n : ℤ) :
    ratFuncDeriv ((RatFunc.X - RatFunc.C a) ^ n) =
      (n : RatFunc ℂ) * (RatFunc.X - RatFunc.C a) ^ (n - 1) := by
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, ratFuncDeriv_pow, ratFuncDeriv_sub, ratFuncDeriv_X, ratFuncDeriv_C,
      sub_zero, mul_one]; rcases k with _ | k <;> simp [zpow_natCast]
  · rw [_root_.zpow_neg, zpow_natCast, ratFuncDeriv_inv, ratFuncDeriv_pow, ratFuncDeriv_sub,
      ratFuncDeriv_X, ratFuncDeriv_C, sub_zero, mul_one]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Int.cast_neg, Int.cast_natCast, neg_mul]
      rw [show -(↑(k + 1) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
      field_simp [hxa]; ring

private theorem logDeriv_eval_at (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0) :
    IsRegAt a ((RatFunc.X - RatFunc.C a) * (ratFuncDeriv f / f)) ∧
    ((RatFunc.X - RatFunc.C a) * (ratFuncDeriv f / f)).eval (RingHom.id ℂ) a = (ordAt a f : ℂ) := by
  obtain ⟨u, hu, hu', hune, hfeq⟩ := ratFunc_factor_at a hf
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  have hsplit : (RatFunc.X - RatFunc.C a) * (ratFuncDeriv f / f) =
      RatFunc.C (ordAt a f : ℂ) + (RatFunc.X - RatFunc.C a) * (ratFuncDeriv u * u⁻¹) := by
    conv_lhs => rw [hfeq]
    rw [ratFuncDeriv_mul, ratFuncDeriv_zpow_X_sub_C,
      show (RatFunc.X - RatFunc.C a) ^ (ordAt a f - 1) =
        (RatFunc.X - RatFunc.C a) ^ ordAt a f / (RatFunc.X - RatFunc.C a) by
        rw [zpow_sub_one₀ hxa, div_eq_mul_inv]]
    have hpne : (RatFunc.X - RatFunc.C a) ^ ordAt a f ≠ 0 := zpow_ne_zero _ hxa
    rw [map_intCast]; field_simp [hpne, hxa, hune]
  have hru : IsRegAt a (ratFuncDeriv u * u⁻¹) := isRegAt_mul (isRegAt_deriv hu) hu'
  rw [hsplit]
  refine ⟨isRegAt_add (isRegAt_C a _) (isRegAt_mul (isRegAt_X_sub_C a) hru), ?_⟩
  rw [RatFunc.eval_add (RingHom.id ℂ) a (isRegAt_C a _) (isRegAt_mul (isRegAt_X_sub_C a) hru),
    RatFunc.eval_C, RingHom.id_apply, eval_X_sub_C_mul_of_isRegAt hru, add_zero]

/-- **Remark 2.6 (Integer residual eigenvalues at an apparent simple pole).**
If `Ω` has at most a simple pole at `a : ℂ` with leading matrix `A = eval_a ((X - a) • Ω)` and
some meromorphic gauge transformation `G ∈ GL₂(ℂ(X))` makes `gaugeTransform G Ω` regular at `a`,
then `A` has integer eigenvalues `-n₁, -n₂ ∈ ℤ`, so `tr A = -(n₁ + n₂)`, `det A = n₁ n₂`, and
`connDiscriminant A = ((n₂ - n₁ : ℤ) : ℂ)²`. -/
theorem simplePole_apparent_eigenvalues_int {a : ℂ}
    {Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)} {G : GL (Fin 2) (RatFunc ℂ)}
    (hsimple : ∀ i j, IsRegAt a ((RatFunc.X - RatFunc.C a) * Ω i j))
    (happ : ∀ i j, IsRegAt a (gaugeTransform G Ω i j)) :
    ∃ n₁ n₂ : ℤ,
      let A : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ ((RatFunc.X - RatFunc.C a) * Ω i j).eval (RingHom.id ℂ) a
      Matrix.trace A = (-(n₁ : ℂ)) + (-(n₂ : ℂ)) ∧
      A.det = (-(n₁ : ℂ)) * (-(n₂ : ℂ)) ∧
      connDiscriminant A = (((n₂ - n₁ : ℤ) : ℂ)) ^ 2 := by
  classical
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ ((RatFunc.X - RatFunc.C a) * Ω i j).eval (RingHom.id ℂ) a
  set m : ℤ := ordAt a ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)
  have hlog := logDeriv_eval_at a G.det_ne_zero
  have htr_A : Matrix.trace A = -(m : ℂ) := by
    have h0 := eval_X_sub_C_mul_of_isRegAt
      (show IsRegAt a (Matrix.trace (gaugeTransform G Ω)) by
        rw [Matrix.trace_fin_two]; exact isRegAt_add (happ 0 0) (happ 1 1))
    rw [trace_gaugeTransform, mul_add] at h0
    have hreg_om : IsRegAt a ((RatFunc.X - RatFunc.C a) * Matrix.trace Ω) := by
      rw [Matrix.trace_fin_two, mul_add]; exact isRegAt_add (hsimple 0 0) (hsimple 1 1)
    rw [RatFunc.eval_add (RingHom.id ℂ) a hreg_om hlog.1, hlog.2] at h0
    have htr_eval : ((RatFunc.X - RatFunc.C a) * Matrix.trace Ω).eval (RingHom.id ℂ) a =
        Matrix.trace A := by
      rw [Matrix.trace_fin_two, mul_add, RatFunc.eval_add (RingHom.id ℂ) a (hsimple 0 0)
        (hsimple 1 1), Matrix.trace_fin_two]; rfl
    rw [htr_eval] at h0; linear_combination h0
  let S : Finset (Fin 2 × Fin 2) :=
    Finset.univ.filter fun p ↦ (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) p.1 p.2 ≠ 0
  have hS : S.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ p : Fin 2 × Fin 2, (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) p.1 p.2 = 0 := by
      intro p; by_contra hp
      exact Finset.notMem_empty p (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
    have hd := G.det_ne_zero; rw [Matrix.det_fin_two, hall (0, 0), hall (0, 1)] at hd; simp at hd
  obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hmin⟩ := Finset.exists_min_image S
    (fun p ↦ ordAt a ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) p.1 p.2)) hS
  have hij₀_ne : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i₀ j₀ ≠ 0 :=
    (Finset.mem_filter.mp hij₀_mem).2
  set k : ℤ := ordAt a ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i₀ j₀)
  let M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    ((RatFunc.X - RatFunc.C a) ^ (-k)) • (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
  have hM_reg : ∀ i j, IsRegAt a (M i j) := fun i j ↦ by
    by_cases hg0 : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j = 0
    · simp [M, hg0, isRegAt_zero]
    · obtain ⟨u, hu, -, -, hfac⟩ := ratFunc_factor_at a hg0
      set n : ℤ := ordAt a ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)
      have hle : k ≤ n := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩)
      rw [show M i j = (RatFunc.X - RatFunc.C a) ^ (n - k).toNat * u by
        simp only [M, Matrix.smul_apply, smul_eq_mul]
        rw [hfac, ← mul_assoc, ← zpow_add₀ hxa, ← zpow_natCast,
          Int.toNat_of_nonneg (by omega), show -k + n = n - k by omega]]
      refine isRegAt_mul ?_ hu
      rw [show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (n - k).toNat =
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ (n - k).toNat) by
        simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]]
      exact isRegAt_algebraMap a _
  have hM_ne : (M i₀ j₀).eval (RingHom.id ℂ) a ≠ 0 := by
    obtain ⟨u, hu, hu', hune, hfac⟩ := ratFunc_factor_at a hij₀_ne
    rw [show M i₀ j₀ = u by
      simp only [M, Matrix.smul_apply, smul_eq_mul]
      rw [hfac, ← mul_assoc, ← zpow_add₀ hxa, neg_add_cancel, zpow_zero, one_mul]]
    intro h0; have h1 := RatFunc.eval_mul (RingHom.id ℂ) a hu hu'
    rw [mul_inv_cancel₀ hune, RatFunc.eval_one, h0, zero_mul] at h1; exact one_ne_zero h1
  let Ma : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ (M i j).eval (RingHom.id ℂ) a
  have hGΩ : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * gaugeTransform G Ω =
      Ω * (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) + ratFuncMatrixDeriv G := by
    have hgg : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
        (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) = 1 :=
      congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦ (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
        (mul_inv_cancel G)
    rw [gaugeTransform_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg,
      Matrix.one_mul, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
  have hAM : (A + (k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Ma = 0 := by
    ext i j
    have hij := congrArg (fun N : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦
      (RatFunc.X - RatFunc.C a) ^ (1 - k) * N i j) hGΩ
    have hG_eq : ∀ r s, (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) r s =
        (RatFunc.X - RatFunc.C a) ^ k * M r s := fun r s ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hxa, add_neg_cancel,
        zpow_zero, one_mul]
    have hEq : (RatFunc.X - RatFunc.C a) *
        (M i 0 * gaugeTransform G Ω 0 j + M i 1 * gaugeTransform G Ω 1 j) =
        (((RatFunc.X - RatFunc.C a) * Ω i 0) * M 0 j +
          ((RatFunc.X - RatFunc.C a) * Ω i 1) * M 1 j + RatFunc.C (k : ℂ) * M i j) +
        (RatFunc.X - RatFunc.C a) * ratFuncDeriv (M i j) := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply,
        hG_eq, ratFuncDeriv_mul, ratFuncDeriv_zpow_X_sub_C] at hij
      have h1 : (RatFunc.X - RatFunc.C a) ^ (1 - k) * ((RatFunc.X - RatFunc.C a) ^ k) =
          RatFunc.X - RatFunc.C a := by
        rw [← zpow_add₀ hxa, show 1 - k + k = 1 by omega, zpow_one]
      have h2 : (RatFunc.X - RatFunc.C a) ^ (1 - k) * ((RatFunc.X - RatFunc.C a) ^ (k - 1)) = 1 :=
        by rw [← zpow_add₀ hxa, show 1 - k + (k - 1) = 0 by omega, zpow_zero]
      rw [map_intCast]
      linear_combination hij - (M i 0 * gaugeTransform G Ω 0 j + M i 1 * gaugeTransform G Ω 1 j -
        Ω i 0 * M 0 j - Ω i 1 * M 1 j - ratFuncDeriv (M i j)) * h1 + ((k : RatFunc ℂ) * M i j) * h2
    have hlhs := eval_X_sub_C_mul_of_isRegAt
      (isRegAt_add (isRegAt_mul (hM_reg i 0) (happ 0 j)) (isRegAt_mul (hM_reg i 1) (happ 1 j)))
    have hreg_sum : IsRegAt a (((RatFunc.X - RatFunc.C a) * Ω i 0) * M 0 j +
        ((RatFunc.X - RatFunc.C a) * Ω i 1) * M 1 j + RatFunc.C (k : ℂ) * M i j) :=
      isRegAt_add (isRegAt_add (isRegAt_mul (hsimple i 0) (hM_reg 0 j))
        (isRegAt_mul (hsimple i 1) (hM_reg 1 j))) (isRegAt_mul (isRegAt_C a _) (hM_reg i j))
    rw [hEq, RatFunc.eval_add (RingHom.id ℂ) a hreg_sum
        (isRegAt_mul (isRegAt_X_sub_C a) (isRegAt_deriv (hM_reg i j))),
      eval_X_sub_C_mul_of_isRegAt (isRegAt_deriv (hM_reg i j)), add_zero,
      RatFunc.eval_add (RingHom.id ℂ) a (isRegAt_add (isRegAt_mul (hsimple i 0) (hM_reg 0 j))
        (isRegAt_mul (hsimple i 1) (hM_reg 1 j))) (isRegAt_mul (isRegAt_C a _) (hM_reg i j)),
      RatFunc.eval_add (RingHom.id ℂ) a (isRegAt_mul (hsimple i 0) (hM_reg 0 j))
        (isRegAt_mul (hsimple i 1) (hM_reg 1 j)),
      RatFunc.eval_mul (RingHom.id ℂ) a (hsimple i 0) (hM_reg 0 j),
      RatFunc.eval_mul (RingHom.id ℂ) a (hsimple i 1) (hM_reg 1 j),
      RatFunc.eval_mul (RingHom.id ℂ) a (isRegAt_C a _) (hM_reg i j),
      RatFunc.eval_C, RingHom.id_apply] at hlhs
    change ((A + (k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Ma) i j = 0
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, A, Ma, Matrix.of_apply]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]; linear_combination hlhs
    · rw [Matrix.one_apply_ne (by decide), Matrix.one_apply_eq]; linear_combination hlhs
  have hdet_zero : (A + (k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    by_contra hne
    have hmul := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦
      ((A + (k : ℂ) • 1).adjugate * N) i₀ j₀) hAM
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at hmul
    exact (mul_ne_zero hne hM_ne) hmul
  have hchar : (k : ℂ) ^ 2 + (k : ℂ) * Matrix.trace A + A.det = 0 := by
    rw [Matrix.det_fin_two] at hdet_zero; rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero] at hdet_zero
    linear_combination hdet_zero
  refine ⟨k, m - k, by rw [htr_A, Int.cast_sub]; ring,
    by rw [htr_A] at hchar; rw [Int.cast_sub]; linear_combination hchar, ?_⟩
  have hdetA : A.det = (-(k : ℂ)) * (-((m - k : ℤ) : ℂ)) := by
    rw [htr_A] at hchar; rw [Int.cast_sub]; linear_combination hchar
  rw [connDiscriminant_def, htr_A, hdetA]; simp only [Int.cast_sub]; ring

/-- Transition matrix `diag(1, X^k)` on `O ⊕ O(k)` over `ℂˣ`. -/
noncomputable def diagXGL (k : ℤ) : GL (Fin 2) (RatFunc ℂ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![(1 : RatFunc ℂ), RatFunc.X ^ k])
    (by
      have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      simp [Matrix.det_diagonal, Fin.prod_univ_two, zpow_ne_zero k hx0])

private theorem coe_inv_diagXGL (k : ℤ) :
    (((diagXGL k)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      Matrix.diagonal ![(1 : RatFunc ℂ), RatFunc.X ^ (-k)] := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hmul : (diagXGL (-k) : GL (Fin 2) (RatFunc ℂ)) * diagXGL k = 1 := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagXGL, Matrix.mul_apply, Fin.sum_univ_two, _root_.zpow_neg,
        inv_mul_cancel₀ (zpow_ne_zero k hx0)]
  exact congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦ (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
    (inv_eq_of_mul_eq_one_left hmul)

private theorem isHolomorphicOnCStar_diagXGL (k : ℤ) : IsHolomorphicOnCStar (diagXGL k) := by
  have hpow : ∀ (m : ℤ) {z : ℂ}, z ≠ 0 → IsRegAt z ((RatFunc.X : RatFunc ℂ) ^ m) := by
    intro m z hz; rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, show (RatFunc.X : RatFunc ℂ) ^ n =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ n) by simp [RatFunc.algebraMap_X]]
      exact isRegAt_algebraMap z _
    · rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, show (1 : RatFunc ℂ) /
        (RatFunc.X : RatFunc ℂ) ^ n = algebraMap ℂ[X] (RatFunc ℂ) 1 /
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ n) by simp [RatFunc.algebraMap_X]]
      exact isRegAt_div_poly (by simpa using pow_ne_zero n hz)
  intro z hz i j; rw [coe_inv_diagXGL]
  have hpow_inv : IsRegAt z ((RatFunc.X : RatFunc ℂ) ^ k)⁻¹ := by
    rw [← _root_.zpow_neg]; exact hpow (-k) hz
  fin_cases i <;> fin_cases j <;> simp [diagXGL, isRegAt_one, isRegAt_zero, hpow _ hz, hpow_inv]

/-- The Diarra–Loray normal form packaged as a rank-two connection on `O ⊕ O(2)`. -/
noncomputable def pvConnO0O2 (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : Rank2ConnP1 where
  omegaZero := pvOmegaZero κ t q pHat
  transition := diagXGL 2
  htrans := isHolomorphicOnCStar_diagXGL 2

/-- Apparent-singularity-free representative on `O ⊕ O(1)` via `apparentGauge q pHat`. -/
noncomputable def pvConnO0O1 (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : Rank2ConnP1 where
  omegaZero := gaugeTransform (apparentGauge q pHat) (pvOmegaZero κ t q pHat)
  transition := diagXGL 1
  htrans := isHolomorphicOnCStar_diagXGL 1

theorem pvConnO0O1_omegaZero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O1 κ t q pHat).omegaZero =
      gaugeTransform (apparentGauge q pHat) (pvOmegaZero κ t q pHat) := by rfl

theorem Rank2ConnP1.poleOrderAt_coe (c : Rank2ConnP1) (a : ℂ) :
    c.poleOrderAt (a : OnePoint ℂ) = Finset.univ.sup (fun ij : Fin 2 × Fin 2 ↦
      ratFuncPoleOrder (c.omegaZero ij.1 ij.2) (a : OnePoint ℂ)) := by rfl

theorem pvConnO0O2_omegaInfty (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O2 κ t q pHat).omegaInfty = connAtInfty (pvOmegaZero κ t q pHat) := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [Rank2ConnP1.omegaInfty, gaugeTransform_def]
  change (((diagXGL 2)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
      pvOmegaZero κ t q pHat * (diagXGL 2 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) +
      (((diagXGL 2)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
      ratFuncMatrixDeriv (diagXGL 2) = connAtInfty (pvOmegaZero κ t q pHat)
  rw [coe_inv_diagXGL]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagXGL, connAtInfty_def, Matrix.mul_apply, Fin.sum_univ_two, _root_.zpow_neg] <;>
    field_simp [hx0]

theorem pvConnO0O2_meromorphicGaugeEquiv_O0O1 (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    MeromorphicGaugeEquiv (pvConnO0O2 κ t q pHat) (pvConnO0O1 κ t q pHat) :=
  ⟨apparentGauge q pHat, rfl⟩

private theorem pvOmegaZero_no_simplePole_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) (G : GL (Fin 2) (RatFunc ℂ))
    (hle1 : ∀ i : Fin 2,
      IsRegAt 1 ((RatFunc.X - RatFunc.C 1) * gaugeTransform G (pvOmegaZero κ t q pHat) i i)) :
    False := by
  have htr0 : ((RatFunc.X - RatFunc.C 1) ^ 2 *
      Matrix.trace (gaugeTransform G (pvOmegaZero κ t q pHat))).eval (RingHom.id ℂ) 1 = 0 := by
    rw [show (RatFunc.X - RatFunc.C 1) ^ 2 *
          Matrix.trace (gaugeTransform G (pvOmegaZero κ t q pHat)) = (RatFunc.X - RatFunc.C 1) *
          ((RatFunc.X - RatFunc.C 1) * gaugeTransform G (pvOmegaZero κ t q pHat) 0 0 +
            (RatFunc.X - RatFunc.C 1) * gaugeTransform G (pvOmegaZero κ t q pHat) 1 1) by
      rw [Matrix.trace_fin_two]; ring]
    exact eval_X_sub_C_mul_of_isRegAt (isRegAt_add (hle1 0) (hle1 1))
  rw [trace_gaugeTransform, mul_add] at htr0
  have hlog := logDeriv_eval_at 1 G.det_ne_zero
  have hsq : (RatFunc.X - RatFunc.C 1) ^ 2 *
      (ratFuncDeriv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) /
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) = (RatFunc.X - RatFunc.C 1) *
      ((RatFunc.X - RatFunc.C 1) * (ratFuncDeriv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) /
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)) := by ring
  have hq1 : 1 - q.1 ≠ 0 := sub_ne_zero.mpr q.2.2.symm
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  have hEq : (RatFunc.X - RatFunc.C 1) ^ 2 * Matrix.trace (pvOmegaZero κ t q pHat) =
      algebraMap ℂ[X] (RatFunc ℂ)
        ((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X *
          (Polynomial.X - Polynomial.C q.1) -
          (Polynomial.C κ.κ₀ * (Polynomial.X - Polynomial.C q.1) + Polynomial.X) *
            (Polynomial.X - 1) ^ 2) /
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - Polynomial.C q.1)) := by
    rw [Matrix.trace_fin_two, pvOmegaZero_zero_zero, pvOmegaZero_one_one, zero_add]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]; field_simp; ring
  have hev := ratFunc_eval_eq_div_of_ne_zero (z := 1) hEq (by simp [hq1])
  have hlog_sq_reg : IsRegAt 1 ((RatFunc.X - RatFunc.C 1) ^ 2 *
      (ratFuncDeriv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) /
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)) :=
    hsq ▸ isRegAt_mul (isRegAt_X_sub_C 1) hlog.1
  have hlog_sq_0 : ((RatFunc.X - RatFunc.C 1) ^ 2 *
      (ratFuncDeriv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det) /
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det)).eval (RingHom.id ℂ) 1 = 0 :=
    hsq ▸ eval_X_sub_C_mul_of_isRegAt hlog.1
  rw [RatFunc.eval_add (RingHom.id ℂ) 1 hev.1 hlog_sq_reg, hev.2, hlog_sq_0, add_zero] at htr0
  simp [hq1, t.ne_zero] at htr0

/-- Exact polar divisor `[0] + 2[1] + [∞]` of the pole-free-at-`q` representative `pvConnO0O1`. -/
theorem pvConnO0O1_polarDivisor (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O1 κ t q pHat).polarDivisor = pvCanonicalDivisor := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hq0 : q.1 ≠ 0 := q.2.1; have hq1 : q.1 - 1 ≠ 0 := sub_ne_zero.mpr q.2.2
  have hq0' : (RatFunc.C q.1 : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero hq0
  have hq1' : (RatFunc.C (q.1 - 1) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero hq1
  have hq1sq' : (RatFunc.C ((q.1 - 1) ^ 2) : RatFunc ℂ) ≠ 0 :=
    ratFunc_C_ne_zero (pow_ne_zero 2 hq1)
  have hpoly_ne : (Polynomial.X * (Polynomial.X - 1) ^ 2 : ℂ[X]) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 (by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)))
  have hden_poly : ∀ i j : Fin 2,
      ((pvConnO0O1 κ t q pHat).omegaZero i j).denom ∣ Polynomial.X * (Polynomial.X - 1) ^ 2 := by
    intro i j
    change (gaugeTransform (apparentGauge q pHat) (pvOmegaZero κ t q pHat) i j).denom ∣ _
    rw [gaugeTransform_apparentGauge_pvOmegaZero]
    fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply]
    · exact denom_dvd_of_mul_eq_poly hpoly_ne (p := Polynomial.C pHat) (by
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp)
    · exact denom_dvd_of_mul_eq_poly hpoly_ne (p := Polynomial.X - Polynomial.C q.1) (by
        simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp)
    · refine denom_dvd_of_mul_eq_poly hpoly_ne
        (p := -Polynomial.C κ.rhoV * Polynomial.X * (Polynomial.X - 1) ^ 2 +
          Polynomial.C pHat * (-Polynomial.C ((t : ℂ) / (q.1 - 1) ^ 2) *
            (Polynomial.X + Polynomial.C q.1 - 2) * Polynomial.X +
            Polynomial.C (κ.κ₁ / (q.1 - 1)) * Polynomial.X * (Polynomial.X - 1) +
            Polynomial.C (κ.κ₀ / q.1) * (Polynomial.X - 1) ^ 2) -
          Polynomial.C (pHat ^ 2) * (-Polynomial.C (1 / (q.1 - 1) ^ 2) *
            (Polynomial.X + Polynomial.C q.1 - 2) * Polynomial.X +
            Polynomial.C (1 / (q.1 - 1)) * Polynomial.X * (Polynomial.X - 1) -
            Polynomial.C (1 / q.1) * (Polynomial.X - 1) ^ 2)) ?_
      simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_pow, map_one, map_ofNat,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
    · refine denom_dvd_of_mul_eq_poly hpoly_ne
        (p := Polynomial.C (t : ℂ) * Polynomial.X - Polynomial.C κ.κ₁ * Polynomial.X *
          (Polynomial.X - 1) - Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2 - Polynomial.C pHat) ?_
      simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
  ext p; cases p with
  | coe a =>
    rw [Rank2ConnP1.polarDivisor_apply]
    by_cases ha0 : a = 0
    · subst ha0; rw [pvCanonicalDivisor_zero]
      refine le_antisymm (Finset.sup_le fun ij _ ↦ le_trans
        (ratFuncPoleOrder_coe_le_of_dvd hpoly_ne (hden_poly ij.1 ij.2)) ?_) ?_
      · rw [Polynomial.rootMultiplicity_mul hpoly_ne,
          show (Polynomial.X : ℂ[X]) = Polynomial.X - Polynomial.C 0 by simp,
          Polynomial.rootMultiplicity_X_sub_C_self,
          Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h ↦ absurd h (by norm_num))]
      · refine le_trans ?_ (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
          ratFuncPoleOrder ((pvConnO0O1 κ t q pHat).omegaZero ij.1 ij.2) ((0 : ℂ) : OnePoint ℂ))
          (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
        by_contra hlt
        have hev := eval_X_sub_C_mul_of_isRegAt ((ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp
          (Nat.eq_zero_of_not_pos (fun hpos ↦ hlt hpos)))
        have h01 : (RatFunc.X - RatFunc.C 0) * (pvConnO0O1 κ t q pHat).omegaZero 0 1 =
            algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - 1) ^ 2) := by
          change (RatFunc.X - RatFunc.C 0) *
            (gaugeTransform (apparentGauge q pHat) (pvOmegaZero κ t q pHat) 0 1) = _
          rw [gaugeTransform_apparentGauge_pvOmegaZero]
          simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]; field_simp
        rw [(ratFunc_eval_eq_div_of_ne_zero (z := 0) h01 (by norm_num)).2] at hev; simp [hq0] at hev
    · by_cases ha1 : a = 1
      · subst ha1; rw [pvCanonicalDivisor_one]
        refine le_antisymm (Finset.sup_le fun ij _ ↦ le_trans
          (ratFuncPoleOrder_coe_le_of_dvd hpoly_ne (hden_poly ij.1 ij.2)) ?_) ?_
        · rw [Polynomial.rootMultiplicity_mul hpoly_ne,
            Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h ↦ absurd h (by norm_num)),
            show (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 by simp,
            Polynomial.rootMultiplicity_X_sub_C_pow]
        · by_contra hlt; dsimp only [Rank2ConnP1.poleOrderAt] at hlt
          exact pvOmegaZero_no_simplePole_one κ t q pHat (apparentGauge q pHat) fun i ↦
            isRegAt_X_sub_C_mul_of_le_one (le_trans (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
              ratFuncPoleOrder ((pvConnO0O1 κ t q pHat).omegaZero ij.1 ij.2)
                ((1 : ℂ) : OnePoint ℂ)) (Finset.mem_univ (i, i))) (by omega))
      · rw [pvCanonicalDivisor_of_ne ha0 ha1]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun ij _ ↦ Nat.le_of_eq <|
          (ratFuncPoleOrder_coe_eq_zero_iff _ a).mpr fun h0 ↦ by
            have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hden_poly ij.1 ij.2) h0
            simp [ha0, sub_ne_zero.mpr ha1] at hev)
  | infty =>
    rw [Rank2ConnP1.polarDivisor_apply, pvCanonicalDivisor_infty]
    have h1x : (1 : RatFunc ℂ) - RatFunc.X ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
    have hinf_eq : (pvConnO0O1 κ t q pHat).omegaInfty = Matrix.of fun i j ↦ match i, j with
          | 0, 0 => (pvConnO0O1 κ t q pHat).omegaZero 0 0
          | 0, 1 => RatFunc.X * (pvConnO0O1 κ t q pHat).omegaZero 0 1
          | 1, 0 => (pvConnO0O1 κ t q pHat).omegaZero 1 0 / RatFunc.X
          | 1, 1 => (pvConnO0O1 κ t q pHat).omegaZero 1 1 + 1 / RatFunc.X := by
      rw [Rank2ConnP1.omegaInfty, gaugeTransform_def]
      change (((diagXGL 1)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          (pvConnO0O1 κ t q pHat).omegaZero * (diagXGL 1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) +
          (((diagXGL 1)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          ratFuncMatrixDeriv (diagXGL 1) = _
      rw [coe_inv_diagXGL]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagXGL, Matrix.mul_apply, Fin.sum_univ_two, _root_.zpow_neg] <;> field_simp
    have hpoly_inf_ne : (Polynomial.X * (1 - Polynomial.X) ^ 2 : ℂ[X]) ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0; simp at this)
    have hinf_dvd : ∀ ij : Fin 2 × Fin 2,
        (-(invInfEquiv ((pvConnO0O1 κ t q pHat).omegaInfty ij.1 ij.2)) * RatFunc.X⁻¹ ^ 2).denom ∣
          Polynomial.X * (1 - Polynomial.X) ^ 2 := by
      rintro ⟨i, j⟩; rw [hinf_eq]; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply]
      · refine denom_dvd_of_mul_eq_poly hpoly_inf_ne (p := -Polynomial.C pHat * Polynomial.X ^ 2) ?_
        change algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (1 - Polynomial.X) ^ 2) *
          (-(invInfEquiv (gaugeTransform (apparentGauge q pHat)
            (pvOmegaZero κ t q pHat) 0 0)) * RatFunc.X⁻¹ ^ 2) = _
        rw [gaugeTransform_apparentGauge_pvOmegaZero]
        simp only [Matrix.of_apply, map_div₀, map_mul, map_pow, map_sub, map_one, map_neg,
          invInfEquiv_C, invInfEquiv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
      · refine denom_dvd_of_mul_eq_poly hpoly_inf_ne
          (p := -(1 - Polynomial.C q.1 * Polynomial.X)) ?_
        change algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (1 - Polynomial.X) ^ 2) *
          (-(invInfEquiv (RatFunc.X * gaugeTransform (apparentGauge q pHat)
            (pvOmegaZero κ t q pHat) 0 1)) * RatFunc.X⁻¹ ^ 2) = _
        rw [gaugeTransform_apparentGauge_pvOmegaZero]
        simp only [Matrix.of_apply, map_div₀, map_mul, map_pow, map_sub, map_one, map_neg,
          invInfEquiv_C, invInfEquiv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
      · refine denom_dvd_of_mul_eq_poly hpoly_inf_ne
          (p := Polynomial.C κ.rhoV * (1 - Polynomial.X) ^ 2 - Polynomial.C pHat *
            (-Polynomial.C ((t : ℂ) / (q.1 - 1) ^ 2) * (1 + Polynomial.C (q.1 - 2) * Polynomial.X) *
              Polynomial.X + Polynomial.C (κ.κ₁ / (q.1 - 1)) * (1 - Polynomial.X) * Polynomial.X +
              Polynomial.C (κ.κ₀ / q.1) * (1 - Polynomial.X) ^ 2 * Polynomial.X) +
            Polynomial.C (pHat ^ 2) * (-Polynomial.C (1 / (q.1 - 1) ^ 2) *
              (1 + Polynomial.C (q.1 - 2) * Polynomial.X) * Polynomial.X +
              Polynomial.C (1 / (q.1 - 1)) * (1 - Polynomial.X) * Polynomial.X -
              Polynomial.C (1 / q.1) * (1 - Polynomial.X) ^ 2 * Polynomial.X)) ?_
        change algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (1 - Polynomial.X) ^ 2) *
          (-(invInfEquiv (gaugeTransform (apparentGauge q pHat)
            (pvOmegaZero κ t q pHat) 1 0 / RatFunc.X)) * RatFunc.X⁻¹ ^ 2) = _
        rw [gaugeTransform_apparentGauge_pvOmegaZero]
        simp only [Matrix.of_apply, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
          map_one, map_ofNat, invInfEquiv_C, invInfEquiv_X, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]; field_simp; ring
      · refine denom_dvd_of_mul_eq_poly hpoly_inf_ne
          (p := -Polynomial.C (t : ℂ) * Polynomial.X + Polynomial.C κ.κ₁ * (1 - Polynomial.X) +
            (Polynomial.C κ.κ₀ - 1) * (1 - Polynomial.X) ^ 2 + Polynomial.C pHat * Polynomial.X ^ 2)
          ?_
        change algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (1 - Polynomial.X) ^ 2) *
          (-(invInfEquiv (gaugeTransform (apparentGauge q pHat)
            (pvOmegaZero κ t q pHat) 1 1 + 1 / RatFunc.X)) * RatFunc.X⁻¹ ^ 2) = _
        rw [gaugeTransform_apparentGauge_pvOmegaZero]
        simp only [Matrix.of_apply, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
          map_one, invInfEquiv_C, invInfEquiv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        field_simp; ring
    refine le_antisymm (Finset.sup_le fun ij _ ↦ le_trans
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hpoly_inf_ne (hinf_dvd ij) 0) ?_) ?_
    · rw [Polynomial.rootMultiplicity_mul hpoly_inf_ne,
        show (Polynomial.X : ℂ[X]) = Polynomial.X - Polynomial.C 0 by simp,
        Polynomial.rootMultiplicity_X_sub_C_self,
        Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h ↦ absurd h (by norm_num))]
    · refine le_trans ?_ (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
        ratFuncPoleOrder ((pvConnO0O1 κ t q pHat).omegaInfty ij.1 ij.2)
          (OnePoint.infty : OnePoint ℂ)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      by_contra hlt
      have h0 : ratFuncPoleOrder (-(invInfEquiv ((pvConnO0O1 κ t q pHat).omegaInfty 0 1)) *
          RatFunc.X⁻¹ ^ 2) ((0 : ℂ) : OnePoint ℂ) = 0 := by
        rw [ratFuncPoleOrder_coe]; rw [ratFuncPoleOrder_infty] at hlt
        exact Nat.eq_zero_of_not_pos (fun hpos ↦ hlt hpos)
      have hev := eval_X_sub_C_mul_of_isRegAt ((ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp h0)
      have hEq : (RatFunc.X - RatFunc.C 0) *
          (-(invInfEquiv ((pvConnO0O1 κ t q pHat).omegaInfty 0 1)) * RatFunc.X⁻¹ ^ 2) =
          algebraMap ℂ[X] (RatFunc ℂ) (-(1 - Polynomial.C q.1 * Polynomial.X)) /
            algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ 2) := by
        rw [hinf_eq]
        change (RatFunc.X - RatFunc.C 0) * (-(invInfEquiv (RatFunc.X * gaugeTransform
          (apparentGauge q pHat) (pvOmegaZero κ t q pHat) 0 1)) * RatFunc.X⁻¹ ^ 2) = _
        rw [gaugeTransform_apparentGauge_pvOmegaZero]
        simp only [Matrix.of_apply, map_zero, sub_zero, map_div₀, map_mul, map_pow, map_sub,
          map_one, map_neg, invInfEquiv_C, invInfEquiv_X, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]; field_simp
      rw [(ratFunc_eval_eq_div_of_ne_zero (z := 0) hEq (by norm_num)).2] at hev; norm_num at hev

private theorem gaugeTransform_invInfEquiv (G : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    let G' : GL (Fin 2) (RatFunc ℂ) := Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).map invInfEquiv) (by
        rw [Matrix.det_fin_two]
        have hd := (map_ne_zero_iff invInfEquiv invInfEquiv.injective).mpr G.det_ne_zero
        rw [Matrix.det_fin_two] at hd; simpa using hd)
    gaugeTransform G' (((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) • Ω.map invInfEquiv) =
      ((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) • (gaugeTransform G Ω).map invInfEquiv := by
  intro G'
  have hG'inv : (((G'⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
      (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))).map invInfEquiv := by
    let B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
      (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))).map invInfEquiv
    have hmul : B * (G' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
      have hgg : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) *
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 :=
        congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦ (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
          (inv_mul_cancel G)
      have hmap := congrArg (Matrix.map · invInfEquiv) hgg
      rw [Matrix.map_mul] at hmap; simpa [B, G'] using hmap
    have hdetB : B.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have hd := (map_ne_zero_iff invInfEquiv invInfEquiv.injective).mpr G⁻¹.det_ne_zero
      rw [Matrix.det_fin_two] at hd; simpa [B] using hd
    exact congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦ (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
      (inv_eq_of_mul_eq_one_left (Units.ext hmul :
        Matrix.GeneralLinearGroup.mkOfDetNeZero B hdetB * G' = 1))
  have hderX : ratFuncDeriv (invInfEquiv RatFunc.X) = -RatFunc.X⁻¹ ^ 2 := by
    rw [invInfEquiv_X, ratFuncDeriv_inv, ratFuncDeriv_X]; simp [div_eq_mul_inv]
  rw [gaugeTransform_def, gaugeTransform_def, hG'inv]; ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
    Fin.sum_univ_two, ratFuncMatrixDeriv_apply, smul_eq_mul, map_add, map_mul,
    G', Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  rw [ratFuncDeriv_algEquiv invInfEquiv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 j),
    ratFuncDeriv_algEquiv invInfEquiv ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 j), hderX]; ring

private theorem pvConnO0O2_simplePole_infty (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    ∀ i j, IsRegAt 0 ((RatFunc.X - RatFunc.C 0) * (((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) •
      (connAtInfty (pvOmegaZero κ t q pHat)).map invInfEquiv) i j) := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have h1x : (1 : RatFunc ℂ) - RatFunc.X ≠ 0 := fun h ↦
    ratFunc_X_sub_one_ne_zero (by linear_combination -h)
  have h1qx : (1 : RatFunc ℂ) - RatFunc.C q.1 * RatFunc.X ≠ 0 := by
    rw [show (1 : RatFunc ℂ) - RatFunc.C q.1 * RatFunc.X =
      algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C q.1 * Polynomial.X) by simp]
    exact RatFunc.algebraMap_ne_zero (fun h ↦ by
      have hev := congrArg (Polynomial.eval 0) h; simp at hev)
  have h1xq : (1 : RatFunc ℂ) - RatFunc.X * RatFunc.C q.1 ≠ 0 := by rwa [mul_comm]
  intro i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_zero, sub_zero]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp [connAtInfty_def, isRegAt_zero]
  · rw [show RatFunc.X * (-RatFunc.X⁻¹ ^ 2 *
          invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 0 1)) =
        algebraMap ℂ[X] (RatFunc ℂ) (-1) /
          algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ 2) by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_zero_one_eq, map_div₀, map_one,
        map_mul, map_pow, invInfEquiv_X, map_neg, map_sub, RatFunc.algebraMap_X]; field_simp]
    exact isRegAt_div_poly (by norm_num)
  · rw [show RatFunc.X * (-RatFunc.X⁻¹ ^ 2 *
          invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 1 0)) =
        algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.C κ.rhoV * (1 - Polynomial.C q.1 * Polynomial.X) -
            Polynomial.C pHat * Polynomial.X ^ 2 -
            Polynomial.C (hatK κ t q pHat) * Polynomial.X * (1 - Polynomial.C q.1 * Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C q.1 * Polynomial.X) by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_one_zero, map_div₀, map_add,
        map_sub, map_mul, map_neg, map_pow, map_one, invInfEquiv_X, invInfEquiv_C,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp; ring]
    exact isRegAt_div_poly (by norm_num)
  · rw [show RatFunc.X * (-RatFunc.X⁻¹ ^ 2 *
          invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 1 1)) =
        algebraMap ℂ[X] (RatFunc ℂ)
          ((-Polynomial.C (t : ℂ) * Polynomial.X + Polynomial.C κ.κ₁ * (1 - Polynomial.X)) *
            (1 - Polynomial.C q.1 * Polynomial.X) +
            (Polynomial.C κ.κ₀ * (1 - Polynomial.C q.1 * Polynomial.X) + 1 -
              2 * (1 - Polynomial.C q.1 * Polynomial.X)) * (1 - Polynomial.X) ^ 2) /
        algebraMap ℂ[X] (RatFunc ℂ)
          ((1 - Polynomial.X) ^ 2 * (1 - Polynomial.C q.1 * Polynomial.X)) by
      simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pvOmegaZero_one_one, map_add, map_sub, map_mul, map_div₀,
        map_neg, map_pow, map_one, map_ofNat, invInfEquiv_X, invInfEquiv_C,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp; ring]
    exact isRegAt_div_poly (by norm_num)

/-- For generic residual spectral data `κ`, `[0] + 2[1] + [∞]` is the unique minimal polar
divisor in the meromorphic gauge equivalence class of `pvConnO0O2 κ t q pHat`. -/
theorem pvConnO0O2_isMinimalPolarDivisor {κ : SpectralData} (hκ : κ.IsGeneric)
    (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    IsMinimalPolarDivisor (pvConnO0O2 κ t q pHat) pvCanonicalDivisor := by
  have hκ' := (isGenericSpectralData_def κ).mp hκ
  refine ⟨⟨pvConnO0O1 κ t q pHat, pvConnO0O2_meromorphicGaugeEquiv_O0O1 κ t q pHat,
    pvConnO0O1_polarDivisor κ t q pHat⟩, ?_⟩
  rintro c' ⟨G, hG⟩ p; cases p with
  | coe a =>
    by_cases ha0 : a = 0
    · subst ha0; rw [pvCanonicalDivisor_zero, Rank2ConnP1.polarDivisor_apply]
      by_contra hlt; dsimp only [Rank2ConnP1.poleOrderAt] at hlt
      have h0 : ∀ i j, IsRegAt 0 (c'.omegaZero i j) := fun i j ↦
        (ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp (Nat.eq_zero_of_le_zero
          (le_trans (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
            ratFuncPoleOrder (c'.omegaZero ij.1 ij.2) ((0 : ℂ) : OnePoint ℂ))
            (Finset.mem_univ (i, j))) (by omega)))
      have htr0 := eval_X_sub_C_mul_of_isRegAt
        (show IsRegAt 0 (Matrix.trace (gaugeTransform G (pvOmegaZero κ t q pHat))) by
          rw [show gaugeTransform G (pvOmegaZero κ t q pHat) = c'.omegaZero from hG,
            Matrix.trace_fin_two]; exact isRegAt_add (h0 0 0) (h0 1 1))
      rw [trace_gaugeTransform, mul_add] at htr0
      have hlog := logDeriv_eval_at 0 G.det_ne_zero
      have hq0 : q.1 ≠ 0 := q.2.1; have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
      have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
      have hEq : (RatFunc.X - RatFunc.C 0) * Matrix.trace (pvOmegaZero κ t q pHat) =
          algebraMap ℂ[X] (RatFunc ℂ)
            (((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X -
              Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2) * (Polynomial.X - Polynomial.C q.1) -
              Polynomial.X * (Polynomial.X - 1) ^ 2) /
          algebraMap ℂ[X] (RatFunc ℂ)
            ((Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1)) := by
        rw [Matrix.trace_fin_two, pvOmegaZero_zero_zero, pvOmegaZero_one_one, zero_add]
        simp only [map_zero, sub_zero, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]; field_simp
      have hev := ratFunc_eval_eq_div_of_ne_zero (z := 0) hEq (by simp [hq0])
      rw [RatFunc.eval_add (RingHom.id ℂ) 0 hev.1 hlog.1, hev.2, hlog.2] at htr0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, zero_sub, mul_zero, sub_zero, even_two,
        Even.neg_pow, one_pow, mul_one, one_mul, neg_mul, neg_div_neg_eq] at htr0
      rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hq0] at htr0
      exact hκ'.1 ⟨ordAt 0 (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det,
        by linear_combination -htr0⟩
    · by_cases ha1 : a = 1
      · subst ha1; rw [pvCanonicalDivisor_one, Rank2ConnP1.polarDivisor_apply]
        by_contra hlt; dsimp only [Rank2ConnP1.poleOrderAt] at hlt
        exact pvOmegaZero_no_simplePole_one κ t q pHat G fun i ↦ by
          rw [show gaugeTransform G (pvOmegaZero κ t q pHat) = c'.omegaZero from hG]
          exact isRegAt_X_sub_C_mul_of_le_one (le_trans (Finset.le_sup
            (f := fun ij : Fin 2 × Fin 2 ↦
              ratFuncPoleOrder (c'.omegaZero ij.1 ij.2) ((1 : ℂ) : OnePoint ℂ))
            (Finset.mem_univ (i, i))) (by omega))
      · rw [pvCanonicalDivisor_of_ne ha0 ha1]; exact Nat.zero_le _
  | infty =>
    rw [pvCanonicalDivisor_infty, Rank2ConnP1.polarDivisor_apply]
    by_contra hlt; dsimp only [Rank2ConnP1.poleOrderAt] at hlt
    have h0 : ∀ i j, IsRegAt 0 (-(invInfEquiv (c'.omegaInfty i j)) * RatFunc.X⁻¹ ^ 2) :=
      fun i j ↦ (ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp (Nat.eq_zero_of_le_zero
        (le_trans (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
          ratFuncPoleOrder (c'.omegaInfty ij.1 ij.2) (OnePoint.infty : OnePoint ℂ))
          (Finset.mem_univ (i, j))) (by omega)))
    let H : GL (Fin 2) (RatFunc ℂ) := (diagXGL 2)⁻¹ * G * c'.transition
    have hH_gt : gaugeTransform H (connAtInfty (pvOmegaZero κ t q pHat)) = c'.omegaInfty := by
      rw [← pvConnO0O2_omegaInfty, Rank2ConnP1.omegaInfty, Rank2ConnP1.omegaInfty,
        ← gaugeTransform_mul]
      change gaugeTransform (diagXGL 2 * ((diagXGL 2)⁻¹ * G * c'.transition))
        (pvConnO0O2 κ t q pHat).omegaZero = gaugeTransform c'.transition c'.omegaZero
      rw [show diagXGL 2 * ((diagXGL 2)⁻¹ * G * c'.transition) = G * c'.transition by
        simp [mul_assoc], gaugeTransform_mul, hG]
    let H' : GL (Fin 2) (RatFunc ℂ) := Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((H : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).map invInfEquiv) (by
        rw [Matrix.det_fin_two]
        have hd := (map_ne_zero_iff invInfEquiv invInfEquiv.injective).mpr H.det_ne_zero
        rw [Matrix.det_fin_two] at hd; simpa using hd)
    set Ωinf := ((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) •
      (connAtInfty (pvOmegaZero κ t q pHat)).map invInfEquiv
    have hgt_inf : gaugeTransform H' Ωinf =
        ((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) • c'.omegaInfty.map invInfEquiv := by
      have h := gaugeTransform_invInfEquiv H (connAtInfty (pvOmegaZero κ t q pHat))
      rwa [hH_gt] at h
    have h0' : ∀ i j, IsRegAt 0 (gaugeTransform H' Ωinf i j) := fun i j ↦ by
      rw [hgt_inf]
      rw [show (((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) • c'.omegaInfty.map invInfEquiv) i j =
          -(invInfEquiv (c'.omegaInfty i j)) * RatFunc.X⁻¹ ^ 2 by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring]; exact h0 i j
    have hsimple_inf := pvConnO0O2_simplePole_infty κ t q pHat
    obtain ⟨n₁, n₂, -, -, hdisc⟩ := simplePole_apparent_eigenvalues_int hsimple_inf h0'
    have hA_eq : Matrix.of (fun i j ↦ ((RatFunc.X - RatFunc.C 0) * Ωinf i j).eval
        (RingHom.id ℂ) 0) = !![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] := by
      ext i j
      have hres := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j)
        (pvOmegaZero_res_infty κ t q pHat)
      have hreg' : (RatFunc.X * (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) i j)) *
          RatFunc.X⁻¹ ^ 2)).denom.eval 0 ≠ 0 := by
        simpa [Ωinf, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, neg_mul, mul_comm,
          map_zero, sub_zero, IsRegAt] using hsimple_inf i j
      rw [connResAt_apply, ratFuncOneForm_residue_infty_eq_eval hreg'] at hres
      simpa [Ωinf, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, neg_mul, mul_comm,
        map_zero, sub_zero] using hres
    rw [hA_eq, show connDiscriminant (!![0, -1; κ.rhoV, κ.κ₀ + κ.κ₁ - 1] : Matrix (Fin 2) (Fin 2) ℂ)
      = κ.κInf ^ 2 by rw [connDiscriminant_def, Matrix.trace_fin_two, Matrix.det_fin_two, rhoV_def]
                      simp; ring] at hdisc
    rcases mul_eq_zero.mp (show (κ.κInf - ((n₂ - n₁ : ℤ) : ℂ)) *
        (κ.κInf + ((n₂ - n₁ : ℤ) : ℂ)) = 0 by linear_combination hdisc) with h1 | h2
    · exact hκ'.2.2.1 ⟨n₂ - n₁, sub_eq_zero.mp h1⟩
    · exact hκ'.2.2.1 ⟨-(n₂ - n₁), by rw [Int.cast_neg]; linear_combination h2⟩

/-- **Definition 2.1 verification**: for generic spectral data, `pvConnO0O2` is of Painlevé type. -/
theorem pvConnO0O2_isPainleveType {κ : SpectralData} (hκ : κ.IsGeneric)
    (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    IsPainleveType (pvConnO0O2 κ t q pHat) := by
  refine ⟨pvCanonicalDivisor, pvConnO0O2_isMinimalPolarDivisor hκ t q pHat, ?_⟩
  rw [pvCanonicalDivisor,
    Finsupp.sum_add_index' (h := fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_add_index' (h := fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

/-- **Definition 2.2 verification**: for generic spectral data, `pvConnO0O2` is of PV type. -/
theorem pvConnO0O2_isPVType {κ : SpectralData} (hκ : κ.IsGeneric)
    (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    IsPVType (pvConnO0O2 κ t q pHat) :=
  ⟨pvConnO0O2_isPainleveType hκ t q pHat, pvCanonicalDivisor, 1,
    pvConnO0O2_isMinimalPolarDivisor hκ t q pHat, by ext x; simp⟩

/-! ### 2. Unification of `Rank2ConnP1` with `Rank2MeromorphicConnection` -/

private theorem isRegularOnOverlap_iff_forall_isRegAt (r : RatFunc ℂ) :
    IsRegularOnOverlap r ↔ ∀ z : ℂ, z ≠ 0 → IsRegAt z r := by
  rw [isRegularOnOverlap_def]; constructor
  · rintro ⟨p, k, rfl⟩ z hz
    rw [show algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ k) by simp]
    exact isRegAt_div_poly (by simpa using pow_ne_zero k hz)
  · intro hreg
    obtain ⟨Q, hQ, hQ0⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.denom (RatFunc.denom_ne_zero r) 0
    have hQne : ∀ z : ℂ, Q.eval z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; exact hQ0 (Polynomial.dvd_iff_isRoot.mpr hz)
      · exact hreg z hz0 (by rw [hQ, Polynomial.eval_mul, hz, mul_zero])
    have hdeg0 : Q.natDegree = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q fun hd ↦
        hne (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
      exact hQne z hz
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQne 0 (by rw [hQc, Polynomial.eval_C, h0])
    refine ⟨Polynomial.C (Q.coeff 0)⁻¹ * r.num, r.denom.rootMultiplicity 0, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom r, hQ, hQc]
    have hXne : (RatFunc.X : RatFunc ℂ) ^ r.denom.rootMultiplicity 0 ≠ 0 :=
      pow_ne_zero _ RatFunc.X_ne_zero
    have hcne : (RatFunc.C (Q.coeff 0) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero hc0
    simp only [map_mul, map_pow, map_zero, sub_zero, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀]; field_simp [hXne, hcne]

/-- Regularity on `ℂˣ` of a rational `GL₂`-cocycle agrees with Laurent-polynomial regularity. -/
theorem isHolomorphicOnCStar_iff_isRegularOnOverlap (g : GL (Fin 2) (RatFunc ℂ)) :
    IsHolomorphicOnCStar g ↔
      (∀ i j, IsRegularOnOverlap ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) ∧
      (∀ i j, IsRegularOnOverlap
        (((g⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) := by
  simp only [IsHolomorphicOnCStar, isRegularOnOverlap_iff_forall_isRegAt]
  exact ⟨fun h ↦ ⟨fun i j z hz ↦ (h z hz i j).1, fun i j z hz ↦ (h z hz i j).2⟩,
    fun ⟨h1, h2⟩ z hz i j ↦ ⟨h1 i j z hz, h2 i j z hz⟩⟩

private theorem poly_analyticAt_pv (p : ℂ[X]) (a : ℂ) : AnalyticAt ℂ (fun z ↦ p.eval z) a := by
  rw [show (fun z ↦ p.eval z) = fun z ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * z ^ j
    from funext fun z ↦ p.eval_eq_sum_range z]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (analyticAt_id.pow j)

private theorem ratFuncOneForm_order_zero_pv (p : OnePoint ℂ) : (ratFuncOneForm 0).order p = ⊤ := by
  rw [TauCeti.RiemannSurface.OneForm.order_def]
  have hzero : (ratFuncOneForm 0).coeff (chartAt ℂ p) =ᶠ[𝓝[≠] (chartAt ℂ p p)] fun _ ↦ (0 : ℂ) := by
    cases p with
    | coe a =>
      rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 0 a] with z hz; rw [hz]; simp
    | infty =>
      rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul, Pi.mul_apply,
        Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hw,
        TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
          (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe 0 (by simp))]; simp
  rw [meromorphicOrderAt_congr hzero, meromorphicOrderAt_const]; simp

private theorem ratFuncOneForm_order_coe_eq_ordAt {r : RatFunc ℂ} (hr : r ≠ 0) (a : ℂ) :
    (ratFuncOneForm r).order (a : OnePoint ℂ) = (ordAt a r : WithTop ℤ) := by
  obtain ⟨u, hu, hu', hune, hfac⟩ := ratFunc_factor_at a hr
  let g : ℂ → ℂ := fun z ↦ u.num.eval z / u.denom.eval z
  have hga_ne : g a ≠ 0 := by
    have h1 := RatFunc.eval_mul (RingHom.id ℂ) a hu hu'
    rw [mul_inv_cancel₀ hune, RatFunc.eval_one,
      (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom u).symm hu).2] at h1
    intro h0; dsimp only [g] at h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1
  have hg_an : AnalyticAt ℂ g a :=
    (poly_analyticAt_pv u.num a).div (poly_analyticAt_pv u.denom a) hu
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - a) a := analyticAt_id.sub analyticAt_const
  have hev : (ratFuncOneForm r).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
      fun z : ℂ ↦ (z - a) ^ (ordAt a r) * g z := by
    filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq r a,
      nhdsWithin_le_nhds (u.denom.continuous.continuousAt.eventually_ne hu),
      self_mem_nhdsWithin] with z hz hdz hza
    have hreg_ev : IsRegAt z ((RatFunc.X - RatFunc.C a) ^ (ordAt a r)) ∧
        ((RatFunc.X - RatFunc.C a) ^ (ordAt a r)).eval (RingHom.id ℂ) z =
          (z - a) ^ (ordAt a r) := by
      rcases Int.eq_nat_or_neg (ordAt a r) with ⟨k, hk | hk⟩ <;> rw [hk]
      · rw [zpow_natCast, show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ k =
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ k) by simp]
        exact ⟨isRegAt_algebraMap z _, by rw [RatFunc.eval_algebraMap]; simp⟩
      · have hd : ((RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ k)⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) 1 /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ k) := by
          rw [inv_eq_one_div]; simp
        have hden : ((Polynomial.X - Polynomial.C a) ^ k : ℂ[X]).eval z ≠ 0 := by
          simpa using pow_ne_zero k (sub_ne_zero.mpr hza)
        rw [_root_.zpow_neg, zpow_natCast]
        exact ⟨hd ▸ isRegAt_div_poly hden, by
          rw [(ratFunc_eval_eq_div_of_ne_zero hd hden).2]; simp [one_div]⟩
    rw [hz]; conv_lhs => rw [hfac]
    rw [RatFunc.eval_mul (RingHom.id ℂ) z hreg_ev.1 hdz, hreg_ev.2,
      (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom u).symm hdz).2]
  rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    meromorphicOrderAt_congr hev,
    show (fun z : ℂ ↦ (z - a) ^ (ordAt a r) * g z) = (fun z ↦ z - a) ^ (ordAt a r) * g from rfl,
    meromorphicOrderAt_mul (hsub_an.meromorphicAt.zpow _) hg_an.meromorphicAt,
    meromorphicOrderAt_zpow hsub_an.meromorphicAt, meromorphicOrderAt_id_sub_const,
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hg_an.meromorphicAt).mp
      ⟨g a, hga_ne, hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩]; simp

private theorem ratFuncOneForm_order_infty_eq_zero_pv (r : RatFunc ℂ) :
    (ratFuncOneForm r).order ∞ =
      (ratFuncOneForm (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2)).order ((0 : ℂ) : OnePoint ℂ) := by
  have hev_inv : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), r.denom.eval w⁻¹ ≠ 0 := by
    have hfin : ({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0}).Finite :=
      (r.denom.roots.toFinset.finite_toSet.image (·⁻¹)).subset fun w hw ↦
        ⟨w⁻¹, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hw.2), inv_inv w⟩
    exact mem_nhdsWithin.mpr ⟨({w : ℂ | w ≠ 0 ∧ r.denom.eval w⁻¹ = 0})ᶜ,
      hfin.isClosed.isOpen_compl, fun h ↦ h.1 rfl, fun w hw hb ↦ hw.1 ⟨hw.2, hb⟩⟩
  have hev : (ratFuncOneForm r).coeff OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      (ratFuncOneForm (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2)).coeff OnePoint.affineChart := by
    filter_upwards [hev_inv, eventually_denom_ne_zero (invInfEquiv r) 0,
      ratFuncOneForm_coeff_affine_eventuallyEq (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2) 0,
      self_mem_nhdsWithin] with w hdw hdi haff (hw : w ≠ 0)
    have hdz : TauCeti.RiemannSurface.sphereCoordinateDifferential.coeff OnePoint.invChart w =
        -(w ^ 2)⁻¹ := by
      have hchg := TauCeti.RiemannSurface.OneForm.coeff_eq_coeff_mul_deriv
        TauCeti.RiemannSurface.sphereCoordinateDifferential
        (by simpa only [OnePoint.chartAt_coe] using
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)))
        (by simpa only [OnePoint.chartAt_infty] using
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ)))
        (y := ((w⁻¹ : ℂ) : OnePoint ℂ)) (by simp) (by simp [inv_ne_zero hw])
      rw [show OnePoint.invChart ((w⁻¹ : ℂ) : OnePoint ℂ) = w by
          rw [← OnePoint.invChart_symm_of_ne_zero hw]; exact OnePoint.invChart.right_inv (by simp),
        OnePoint.affineChart_coe,
        TauCeti.RiemannSurface.coeff_sphereCoordinateDifferential_affineChart, one_mul] at hchg
      have hcomp : (OnePoint.affineChart ∘ OnePoint.invChart.symm) =ᶠ[𝓝 w] fun z : ℂ ↦ z⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hw] with z hz
        simp [Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hz]
      rw [hchg, hcomp.deriv_eq, deriv_inv]
    have hmob : (invInfEquiv r).eval (RingHom.id ℂ) w = r.eval (RingHom.id ℂ) w⁻¹ := by
      rw [invInfEquiv_def]
      simpa [one_div] using (ratFunc_eval_mobiusAutOf (a := 0) (b := 1) (c := 1) (d := 0)
        (by norm_num : (0 : ℂ) * 0 - 1 * 1 ≠ 0) r (z := w) (by simp [hw])
        (by simpa [one_div] using hdw)).2
    have hX2 : (RatFunc.X⁻¹ ^ 2 : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) := by
      rw [inv_eq_one_div, div_pow, one_pow]; simp
    have hneg_ev : (-(invInfEquiv r)).eval (RingHom.id ℂ) w =
        -(invInfEquiv r).eval (RingHom.id ℂ) w := by
      have hneg : -(invInfEquiv r) = algebraMap ℂ[X] (RatFunc ℂ) (-(invInfEquiv r).num) /
            algebraMap ℂ[X] (RatFunc ℂ) (invInfEquiv r).denom := by
        conv_lhs => rw [← RatFunc.num_div_denom (invInfEquiv r)]
        rw [map_neg, neg_div]
      rw [(ratFunc_eval_eq_div_of_ne_zero hneg hdi).2,
        (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom _).symm hdi).2]; simp [neg_div]
    rw [ratFuncOneForm_def, TauCeti.RiemannSurface.OneForm.coeff_smul, Pi.mul_apply,
      Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hw,
      TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe r hdw), hdz, haff,
      RatFunc.eval_mul (RingHom.id ℂ) w (isRegAt_neg hdi)
        (hX2 ▸ isRegAt_div_poly (by simpa using pow_ne_zero 2 hw)), hneg_ev,
      (ratFunc_eval_eq_div_of_ne_zero hX2 (by simpa using pow_ne_zero 2 hw)).2, hmob]; simp
  rw [TauCeti.RiemannSurface.OneForm.order_def, TauCeti.RiemannSurface.OneForm.order_def,
    OnePoint.chartAt_infty, OnePoint.invChart_infty, OnePoint.chartAt_coe,
    OnePoint.affineChart_coe, meromorphicOrderAt_congr hev]

private theorem num_or_denom_rootMultiplicity_zero (s : RatFunc ℂ) (a : ℂ) :
    s.num.rootMultiplicity a = 0 ∨ s.denom.rootMultiplicity a = 0 := by
  by_contra h; push Not at h; obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom s
  have h1 : s.num.eval a = 0 := by
    by_contra hne; exact h.1 (Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ absurd hr hne)
  have h2 : s.denom.eval a = 0 := by
    by_contra hne; exact h.2 (Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ absurd hr hne)
  have he := congrArg (Polynomial.eval a) huv; simp [h1, h2] at he

/-- Exact equivalence between `-(n : ℤ) ≤ ord_p(r dx)` and `ratFuncPoleOrder r p ≤ n`. -/
theorem le_ratFuncOneForm_order_iff_poleOrder_le (r : RatFunc ℂ) (p : OnePoint ℂ) (n : ℕ) :
    (-(n : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm r).order p ↔ ratFuncPoleOrder r p ≤ n := by
  have hfin : ∀ (s : RatFunc ℂ) (a : ℂ), (-(n : ℤ) : WithTop ℤ) ≤
      (ratFuncOneForm s).order (a : OnePoint ℂ) ↔ s.denom.rootMultiplicity a ≤ n := fun s a ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [ratFuncOneForm_order_zero_pv]; simp only [le_top, RatFunc.denom_zero, true_iff]
      rw [Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ by simp at h]; exact Nat.zero_le n
    · rw [ratFuncOneForm_order_coe_eq_ordAt hs a,
        show (-(n : ℤ) : WithTop ℤ) = ((-(n : ℤ) : ℤ) : WithTop ℤ) from rfl,
        WithTop.coe_le_coe, ordAt]
      rcases num_or_denom_rootMultiplicity_zero s a with h0 | h0 <;> simp [h0]
  cases p with
  | coe a => exact hfin r a
  | infty =>
    rw [ratFuncOneForm_order_infty_eq_zero_pv, ratFuncPoleOrder_infty]
    exact hfin (-(invInfEquiv r) * RatFunc.X⁻¹ ^ 2) 0

/-- Canonical conversion `Rank2ConnP1 → Rank2MeromorphicConnection` (inverting the transition
cocycle to match `Ω₀ = g⁻¹ Ω_∞ g + g⁻¹ dg` and taking the exact polar divisor). -/
noncomputable def rank2ConnP1ToMeromorphic (c : Rank2ConnP1) : Rank2MeromorphicConnection where
  bundle :=
    { cocycle := c.transition⁻¹
      cocycle_mem := (isHolomorphicOnCStar_iff_isRegularOnOverlap c.transition).mp c.htrans |>.2
      inv_mem := by
        simpa using (isHolomorphicOnCStar_iff_isRegularOnOverlap c.transition).mp c.htrans |>.1 }
  divisor := c.polarDivisor
  omega0 := c.omegaZero
  omegaInf := c.omegaInfty
  compat := by rw [Rank2ConnP1.omegaInfty, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
  pole_bound_finite z i j := by
    rw [le_ratFuncOneForm_order_iff_poleOrder_le, Rank2ConnP1.polarDivisor_apply,
      Rank2ConnP1.poleOrderAt_coe]
    exact Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
      ratFuncPoleOrder (c.omegaZero ij.1 ij.2) (z : OnePoint ℂ)) (Finset.mem_univ (i, j))
  pole_bound_infty i j := by
    rw [le_ratFuncOneForm_order_iff_poleOrder_le, Rank2ConnP1.polarDivisor_apply]
    exact Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
      ratFuncPoleOrder (c.omegaInfty ij.1 ij.2) ∞) (Finset.mem_univ (i, j))

/-- Canonical forgetful conversion `Rank2MeromorphicConnection → Rank2ConnP1`. -/
noncomputable def meromorphicToRank2ConnP1 (C : Rank2MeromorphicConnection) : Rank2ConnP1 where
  omegaZero := C.omega0
  transition := C.bundle.cocycle⁻¹
  htrans := (isHolomorphicOnCStar_iff_isRegularOnOverlap C.bundle.cocycle⁻¹).mpr
    ⟨C.bundle.inv_mem, by simpa using C.bundle.cocycle_mem⟩

theorem meromorphicToRank2ConnP1_omegaInfty (C : Rank2MeromorphicConnection) :
    (meromorphicToRank2ConnP1 C).omegaInfty = C.omegaInf := by
  rw [Rank2ConnP1.omegaInfty, meromorphicToRank2ConnP1, C.compat, ← gaugeTransform_mul,
    mul_inv_cancel, gaugeTransform_one]
@[simp] theorem meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic (c : Rank2ConnP1) :
    meromorphicToRank2ConnP1 (rank2ConnP1ToMeromorphic c) = c := by
  cases c; simp [meromorphicToRank2ConnP1, rank2ConnP1ToMeromorphic]
/-- Exact polar divisor of a `Rank2MeromorphicConnection`. -/
noncomputable def Rank2MeromorphicConnection.exactPolarDivisor
    (C : Rank2MeromorphicConnection) : OnePoint ℂ →₀ ℕ := (meromorphicToRank2ConnP1 C).polarDivisor
theorem Rank2MeromorphicConnection.exactPolarDivisor_le_divisor
    (C : Rank2MeromorphicConnection) : C.exactPolarDivisor ≤ C.divisor := by
  intro p; rw [Rank2MeromorphicConnection.exactPolarDivisor, Rank2ConnP1.polarDivisor_apply]
  cases p with
  | coe z =>
    rw [Rank2ConnP1.poleOrderAt_coe]
    exact Finset.sup_le fun ij _ ↦
      (le_ratFuncOneForm_order_iff_poleOrder_le _ _ _).mp (C.pole_bound_finite z ij.1 ij.2)
  | infty =>
    refine Finset.sup_le fun ij _ ↦ ?_; rw [meromorphicToRank2ConnP1_omegaInfty]
    exact (le_ratFuncOneForm_order_iff_poleOrder_le _ _ _).mp (C.pole_bound_infty ij.1 ij.2)
/-- Predicate asserting that `C.divisor` is the exact (non-inflated) polar divisor of `C`. -/
def Rank2MeromorphicConnection.HasExactPolarDivisor (C : Rank2MeromorphicConnection) : Prop :=
  C.divisor = C.exactPolarDivisor
/-- Canonical bijection between `Rank2ConnP1` and `Rank2MeromorphicConnection` with exact polar
divisor. -/
noncomputable def rank2ConnP1Equiv :
    Rank2ConnP1 ≃ {C : Rank2MeromorphicConnection // C.HasExactPolarDivisor} where
  toFun c := ⟨rank2ConnP1ToMeromorphic c, by
    rw [Rank2MeromorphicConnection.HasExactPolarDivisor,
      Rank2MeromorphicConnection.exactPolarDivisor,
      meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic]; rfl⟩
  invFun C := meromorphicToRank2ConnP1 C.1
  left_inv := meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic
  right_inv C := Subtype.ext <| Rank2MeromorphicConnection.ext
    (Rank2BundleP1.ext (by simp [rank2ConnP1ToMeromorphic, meromorphicToRank2ConnP1]))
    C.2.symm rfl (meromorphicToRank2ConnP1_omegaInfty C.1)

/-- Full equivalence between `Rank2MeromorphicConnection` and pairs `(c : Rank2ConnP1, D)` with
`c.polarDivisor ≤ D`. -/
noncomputable def rank2MeromorphicConnectionEquiv :
    Rank2MeromorphicConnection ≃
      {p : Rank2ConnP1 × (OnePoint ℂ →₀ ℕ) // p.1.polarDivisor ≤ p.2} where
  toFun C := ⟨(meromorphicToRank2ConnP1 C, C.divisor), C.exactPolarDivisor_le_divisor⟩
  invFun p :=
    { bundle := (rank2ConnP1ToMeromorphic p.1.1).bundle
      divisor := p.1.2, omega0 := p.1.1.omegaZero, omegaInf := p.1.1.omegaInfty
      compat := (rank2ConnP1ToMeromorphic p.1.1).compat
      pole_bound_finite z i j := le_trans (WithTop.coe_le_coe.mpr (Int.neg_le_neg
        (Int.ofNat_le.mpr (p.2 (z : OnePoint ℂ)))))
        ((rank2ConnP1ToMeromorphic p.1.1).pole_bound_finite z i j)
      pole_bound_infty i j := le_trans (WithTop.coe_le_coe.mpr (Int.neg_le_neg
        (Int.ofNat_le.mpr (p.2 ∞)))) ((rank2ConnP1ToMeromorphic p.1.1).pole_bound_infty i j) }
  left_inv C := Rank2MeromorphicConnection.ext
    (Rank2BundleP1.ext (by simp [rank2ConnP1ToMeromorphic, meromorphicToRank2ConnP1]))
    rfl rfl (meromorphicToRank2ConnP1_omegaInfty C)
  right_inv p := Subtype.ext <| Prod.ext
    (meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic p.1.1) rfl

/-- Minimal polar divisor predicate stated directly on `Rank2MeromorphicConnection`. -/
def IsMinimalPolarDivisorConn (C : Rank2MeromorphicConnection) (D : OnePoint ℂ →₀ ℕ) : Prop :=
  (∃ (C' : Rank2MeromorphicConnection) (Ψ₀ ΨInf : GL (Fin 2) (RatFunc ℂ)),
    ΨInf * C.bundle.cocycle = C'.bundle.cocycle * Ψ₀ ∧
    C.omega0 = gaugeTransform Ψ₀ C'.omega0 ∧ C.omegaInf = gaugeTransform ΨInf C'.omegaInf ∧
    C'.divisor = D) ∧
  ∀ (C' : Rank2MeromorphicConnection) (Ψ₀ ΨInf : GL (Fin 2) (RatFunc ℂ)),
    ΨInf * C.bundle.cocycle = C'.bundle.cocycle * Ψ₀ →
    C.omega0 = gaugeTransform Ψ₀ C'.omega0 → C.omegaInf = gaugeTransform ΨInf C'.omegaInf →
    D ≤ C'.divisor

private theorem meromorphic_gauge_iff_omega0 (C C' : Rank2MeromorphicConnection) :
    (∃ Ψ₀ ΨInf : GL (Fin 2) (RatFunc ℂ), ΨInf * C.bundle.cocycle = C'.bundle.cocycle * Ψ₀ ∧
      C.omega0 = gaugeTransform Ψ₀ C'.omega0 ∧ C.omegaInf = gaugeTransform ΨInf C'.omegaInf) ↔
    MeromorphicGaugeEquiv (meromorphicToRank2ConnP1 C) (meromorphicToRank2ConnP1 C') := by
  constructor
  · rintro ⟨Ψ₀, _, _, h0, _⟩
    exact ⟨Ψ₀⁻¹, by change gaugeTransform Ψ₀⁻¹ C.omega0 = C'.omega0
                    rw [h0, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩
  · rintro ⟨G, hG⟩; change gaugeTransform G C.omega0 = C'.omega0 at hG
    have h0 : C.omega0 = gaugeTransform G⁻¹ C'.omega0 := by
      rw [← hG, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
    refine ⟨G⁻¹, C'.bundle.cocycle * G⁻¹ * C.bundle.cocycle⁻¹, by group, h0, ?_⟩
    have h1 : C.omegaInf = gaugeTransform C.bundle.cocycle⁻¹ C.omega0 := by
      rw [C.compat, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
    rw [h1, h0, C'.compat, ← gaugeTransform_mul, ← gaugeTransform_mul, mul_assoc]

theorem isMinimalPolarDivisorConn_iff (C : Rank2MeromorphicConnection) (D : OnePoint ℂ →₀ ℕ) :
    IsMinimalPolarDivisorConn C D ↔ IsMinimalPolarDivisor (meromorphicToRank2ConnP1 C) D := by
  constructor
  · rintro ⟨⟨C', Ψ₀, ΨInf, hc, h0, hInf, rfl⟩, hmin⟩
    have hmeq := (meromorphic_gauge_iff_omega0 C C').mp ⟨Ψ₀, ΨInf, hc, h0, hInf⟩
    have hle : C'.divisor ≤ C'.exactPolarDivisor := by
      obtain ⟨Φ₀, ΦInf, hfc, hf0, hfI⟩ := (meromorphic_gauge_iff_omega0 C
        (rank2ConnP1ToMeromorphic (meromorphicToRank2ConnP1 C'))).mpr (by
          rwa [meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic])
      exact hmin _ Φ₀ ΦInf hfc hf0 hfI
    refine ⟨⟨meromorphicToRank2ConnP1 C', hmeq,
      le_antisymm C'.exactPolarDivisor_le_divisor hle⟩, fun c' hc' ↦ ?_⟩
    obtain ⟨Φ₀, ΦInf, hfc, hf0, hfI⟩ := (meromorphic_gauge_iff_omega0 C
      (rank2ConnP1ToMeromorphic c')).mpr (by
        rwa [meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic])
    exact hmin _ Φ₀ ΦInf hfc hf0 hfI
  · rintro ⟨⟨c', hc', rfl⟩, hmin⟩
    obtain ⟨Ψ₀, ΨInf, hc, h0, hInf⟩ := (meromorphic_gauge_iff_omega0 C
      (rank2ConnP1ToMeromorphic c')).mpr (by
        rwa [meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic])
    refine ⟨⟨rank2ConnP1ToMeromorphic c', Ψ₀, ΨInf, hc, h0, hInf, rfl⟩,
      fun C' Φ₀ ΦInf hfc hf0 hfI ↦ le_trans (hmin (meromorphicToRank2ConnP1 C')
        ((meromorphic_gauge_iff_omega0 C C').mp ⟨Φ₀, ΦInf, hfc, hf0, hfI⟩))
        C'.exactPolarDivisor_le_divisor⟩

/-- **Definition 2.1 on `Rank2MeromorphicConnection`**: Painlevé-type connection. -/
def IsPainleveTypeConn (C : Rank2MeromorphicConnection) : Prop :=
  ∃ D : OnePoint ℂ →₀ ℕ, IsMinimalPolarDivisorConn C D ∧ (D.sum fun _ n ↦ n) = 4
/-- **Definition 2.2 on `Rank2MeromorphicConnection`**: PV-type connection. -/
def IsPVTypeConn (C : Rank2MeromorphicConnection) : Prop :=
  IsPainleveTypeConn C ∧ ∃ (D : OnePoint ℂ →₀ ℕ) (φ : PGL(2, ℂ)),
    IsMinimalPolarDivisorConn C D ∧ divisorPushforward φ D = pvCanonicalDivisor
theorem isPainleveTypeConn_iff (C : Rank2MeromorphicConnection) :
    IsPainleveTypeConn C ↔ IsPainleveType (meromorphicToRank2ConnP1 C) := by
  simp only [IsPainleveTypeConn, IsPainleveType, isMinimalPolarDivisorConn_iff]
theorem isPVTypeConn_iff (C : Rank2MeromorphicConnection) :
    IsPVTypeConn C ↔ IsPVType (meromorphicToRank2ConnP1 C) := by
  simp only [IsPVTypeConn, IsPVType, isPainleveTypeConn_iff, isMinimalPolarDivisorConn_iff]
/-- The Diarra–Loray normal form as a `Rank2MeromorphicConnection` on `splitBundle 0 2`. -/
noncomputable def pvConnO0O2Meromorphic (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : Rank2MeromorphicConnection :=
  rank2ConnP1ToMeromorphic (pvConnO0O2 κ t q pHat)
theorem pvConnO0O2Meromorphic_bundle (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O2Meromorphic κ t q pHat).bundle = splitBundle 0 2 := by
  apply Rank2BundleP1.ext; apply Units.ext
  change (((diagXGL 2)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = _
  rw [coe_inv_diagXGL, splitBundle_cocycle_val]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pvConnO0O2Meromorphic_isPVTypeConn {κ : SpectralData} (hκ : κ.IsGeneric)
    (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    IsPVTypeConn (pvConnO0O2Meromorphic κ t q pHat) := by
  rw [isPVTypeConn_iff, pvConnO0O2Meromorphic, meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic]
  exact pvConnO0O2_isPVType hκ t q pHat
private theorem rootMultiplicity_le_one_of_isRegAt {a : ℂ} {r : RatFunc ℂ}
    (h : IsRegAt a ((RatFunc.X - RatFunc.C a) * r)) : r.denom.rootMultiplicity a ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [RatFunc.denom_zero, Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ by simp at h]
    exact Nat.zero_le 1
  obtain ⟨u, hu, hu', hune, hfac⟩ := ratFunc_factor_at a hr
  have hxa : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 := ratFunc_X_sub_C_ne_zero a
  by_contra hgt
  have hcop := (num_or_denom_rootMultiplicity_zero r a).resolve_right (by omega)
  have hord : ordAt a r = -(r.denom.rootMultiplicity a : ℤ) := by rw [ordAt, hcop]; simp
  set k : ℕ := r.denom.rootMultiplicity a - 1; have hkpos : 1 ≤ k := by omega
  have heq : (RatFunc.X - RatFunc.C a) ^ k * ((RatFunc.X - RatFunc.C a) * r) = u := by
    rw [hfac, ← mul_assoc, ← mul_assoc, ← zpow_natCast, ← zpow_add_one₀ hxa, ← zpow_add₀ hxa,
      show (k : ℤ) + 1 + ordAt a r = 0 by omega, zpow_zero, one_mul]
  have h0 : u.eval (RingHom.id ℂ) a = 0 := by
    rw [← heq, show k = (k - 1) + 1 by omega, pow_succ', mul_assoc]
    exact eval_X_sub_C_mul_of_isRegAt (isRegAt_mul (by
      rw [show (RatFunc.X - RatFunc.C a : RatFunc ℂ) ^ (k - 1) =
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ (k - 1)) by simp]
      exact isRegAt_algebraMap a _) h)
  have h1 := RatFunc.eval_mul (RingHom.id ℂ) a hu hu'
  rw [mul_inv_cancel₀ hune, RatFunc.eval_one, h0, zero_mul] at h1; exact one_ne_zero h1

/-- `0` and `∞` are logarithmic poles — hence regular singularities (`Definition 1.2`) — of
`pvConnO0O2Meromorphic κ t q pHat`. -/
theorem pvConnO0O2Meromorphic_regular_zero_infty (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O2Meromorphic κ t q pHat).IsRegularSingularity ((0 : ℂ) : OnePoint ℂ) ∧
    (pvConnO0O2Meromorphic κ t q pHat).IsRegularSingularity ∞ := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  have hq0 : q.1 ≠ 0 := q.2.1
  have hlog0 : (pvConnO0O2Meromorphic κ t q pHat).IsLogarithmicPole ((0 : ℂ) : OnePoint ℂ) := by
    rw [Rank2MeromorphicConnection.isLogarithmicPole_def]
    change (pvConnO0O2 κ t q pHat).poleOrderAt ((0 : ℂ) : OnePoint ℂ) = 1
    rw [Rank2ConnP1.poleOrderAt_coe]
    refine le_antisymm (Finset.sup_le fun ⟨i, j⟩ _ ↦ rootMultiplicity_le_one_of_isRegAt ?_) ?_
    · change IsRegAt 0 ((RatFunc.X - RatFunc.C 0) * pvOmegaZero κ t q pHat i j)
      simp only [map_zero, sub_zero]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp [pvOmegaZero_zero_zero, isRegAt_zero]
      · rw [show RatFunc.X * pvOmegaZero κ t q pHat 0 1 = algebraMap ℂ[X] (RatFunc ℂ) 1 /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - 1) ^ 2) by
          rw [pvOmegaZero_zero_one_eq]; simp [RatFunc.algebraMap_X]; field_simp]
        exact isRegAt_div_poly (by norm_num)
      · rw [show RatFunc.X * pvOmegaZero κ t q pHat 1 0 = algebraMap ℂ[X] (RatFunc ℂ)
            (((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
              (Polynomial.X - Polynomial.C q.1) + Polynomial.C pHat) * Polynomial.X) /
            algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C q.1) by
          rw [pvOmegaZero_one_zero]; simp only [map_add, map_sub, map_mul, map_neg,
            RatFunc.algebraMap_X, RatFunc.algebraMap_C]; field_simp; ring]
        exact isRegAt_div_poly (by simp [hq0])
      · rw [show RatFunc.X * pvOmegaZero κ t q pHat 1 1 = algebraMap ℂ[X] (RatFunc ℂ)
            (((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X -
              Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2) * (Polynomial.X - Polynomial.C q.1) -
              Polynomial.X * (Polynomial.X - 1) ^ 2) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1))
          by rw [pvOmegaZero_one_one]; simp only [map_sub, map_mul, map_pow, map_one,
               RatFunc.algebraMap_X, RatFunc.algebraMap_C]; field_simp]
        exact isRegAt_div_poly (by simp [hq0])
    · refine le_trans ?_ (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
        ratFuncPoleOrder (pvOmegaZero κ t q pHat ij.1 ij.2) ((0 : ℂ) : OnePoint ℂ))
        (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      by_contra hlt
      have hev := eval_X_sub_C_mul_of_isRegAt ((ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp
        (Nat.eq_zero_of_not_pos (fun hp ↦ hlt hp)))
      have hEq : (RatFunc.X - RatFunc.C 0) * pvOmegaZero κ t q pHat 0 1 =
          algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - 1) ^ 2) := by
        rw [pvOmegaZero_zero_one_eq]; simp [RatFunc.algebraMap_X]; field_simp
      rw [(ratFunc_eval_eq_div_of_ne_zero (z := 0) hEq (by norm_num)).2] at hev; norm_num at hev
  have hlogInf : (pvConnO0O2Meromorphic κ t q pHat).IsLogarithmicPole ∞ := by
    rw [Rank2MeromorphicConnection.isLogarithmicPole_def]
    change (pvConnO0O2 κ t q pHat).poleOrderAt ∞ = 1
    dsimp only [Rank2ConnP1.poleOrderAt]; rw [pvConnO0O2_omegaInfty]
    refine le_antisymm (Finset.sup_le fun ij _ ↦ rootMultiplicity_le_one_of_isRegAt ?_) ?_
    · have h := pvConnO0O2_simplePole_infty κ t q pHat ij.1 ij.2
      rwa [show (RatFunc.X - RatFunc.C 0) *
          (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) ij.1 ij.2)) * RatFunc.X⁻¹ ^ 2) =
          (RatFunc.X - RatFunc.C 0) * (((-RatFunc.X⁻¹ ^ 2 : RatFunc ℂ)) •
            (connAtInfty (pvOmegaZero κ t q pHat)).map invInfEquiv) ij.1 ij.2 by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring]
    · refine le_trans ?_ (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
        ratFuncPoleOrder (connAtInfty (pvOmegaZero κ t q pHat) ij.1 ij.2) ∞)
        (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
      by_contra hlt
      have h0 : ratFuncPoleOrder (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 0 1)) *
          RatFunc.X⁻¹ ^ 2) ((0 : ℂ) : OnePoint ℂ) = 0 := by
        rw [ratFuncPoleOrder_coe]; rw [ratFuncPoleOrder_infty] at hlt
        exact Nat.eq_zero_of_not_pos (fun hp ↦ hlt hp)
      have hev := eval_X_sub_C_mul_of_isRegAt ((ratFuncPoleOrder_coe_eq_zero_iff _ 0).mp h0)
      have h1x : (1 : RatFunc ℂ) - RatFunc.X ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
      have hEq : (RatFunc.X - RatFunc.C 0) *
          (-(invInfEquiv (connAtInfty (pvOmegaZero κ t q pHat) 0 1)) * RatFunc.X⁻¹ ^ 2) =
          algebraMap ℂ[X] (RatFunc ℂ) (-1) /
            algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ 2) := by
        simp only [connAtInfty_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, pvOmegaZero_zero_one_eq, map_zero, sub_zero,
          map_div₀, map_one, map_mul, map_pow, map_sub, map_neg, invInfEquiv_X,
          RatFunc.algebraMap_X]; field_simp
      rw [(ratFunc_eval_eq_div_of_ne_zero (z := 0) hEq (by norm_num)).2] at hev; norm_num at hev
  exact ⟨hlog0.isRegularSingularity, hlogInf.isRegularSingularity⟩

/-- For every `t : ℂˣ`, `1` is an irregular singularity (`Definition 1.2`) of
`pvConnO0O2Meromorphic κ t q pHat`, proved via `tr(G⁻¹ Ω G + G⁻¹ dG) = tr Ω + (det G)' / det G`. -/
theorem pvConnO0O2Meromorphic_irregular_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (pvConnO0O2Meromorphic κ t q pHat).IsIrregularSingularity ((1 : ℂ) : OnePoint ℂ) := by
  have hno_simple : ∀ G : GL (Fin 2) (RatFunc ℂ), ¬ ∀ i j : Fin 2, (-1 : WithTop ℤ) ≤
      (ratFuncOneForm (gaugeTransform G (pvOmegaZero κ t q pHat) i j)).order
        ((1 : ℂ) : OnePoint ℂ) := fun G hG ↦
    pvOmegaZero_no_simplePole_one κ t q pHat G fun i ↦ isRegAt_X_sub_C_mul_of_le_one
      ((le_ratFuncOneForm_order_iff_poleOrder_le _ ((1 : ℂ) : OnePoint ℂ) 1).mp (hG i i))
  rw [Rank2MeromorphicConnection.isIrregularSingularity_def]
  refine ⟨?_, fun hreg ↦ ?_⟩
  · rw [Rank2MeromorphicConnection.isSingularity_def, Finsupp.mem_support_iff]; intro h0
    exact hno_simple 1 fun i j ↦ by
      have hb := (pvConnO0O2Meromorphic κ t q pHat).pole_bound_finite 1 i j; rw [h0] at hb
      change (-1 : WithTop ℤ) ≤ (ratFuncOneForm
        (gaugeTransform 1 (pvOmegaZero κ t q pHat) i j)).order ((1 : ℂ) : OnePoint ℂ)
      rw [gaugeTransform_one]
      exact le_trans (show (-1 : WithTop ℤ) ≤ 0 by decide) (by simpa [pvConnO0O2Meromorphic,
        rank2ConnP1ToMeromorphic, pvConnO0O2] using hb)
  · rw [Rank2MeromorphicConnection.isRegularSingularity_def] at hreg
    rcases hreg with ⟨_, G, hG⟩
    exact hno_simple G (by
      simpa [pvConnO0O2Meromorphic, rank2ConnP1ToMeromorphic, pvConnO0O2] using hG)

end PainlevePVType
end Papers.arxiv_2511_04561
