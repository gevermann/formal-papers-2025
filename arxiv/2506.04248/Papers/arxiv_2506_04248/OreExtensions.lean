module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, "A New
   $q$-Heisenberg Algebra", arXiv:2506.04248 (v1), https://arxiv.org/abs/2506.04248. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basis
public import Papers.arxiv_2506_04248.DeformedAlgebras
public import TauCeti.Algebra.OreExtension.Basic

/-!
# Iterated Ore Extension Models for Wess and Wess–Schwenk Algebras

This module formalizes Propositions 1.4 and 1.10 (`\label{s1}`–`\label{s3}`)
of Julio Cesar Jaramillo Quiceno, *A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`), realizing
Wess's $q$-deformed Heisenberg algebra and Wess and Schwenk's $q$-Heisenberg algebra over the
quantum plane as concrete iterated Ore extensions via `TauCeti.OreExtension` and
`TauCeti.SigmaDerivation`.

## Main declarations

* `Papers.arxiv_2506_04248.qGeomSum`, `polyScaleAlgHom`, `polyConstSigmaDeriv`: reusable
  polynomial skew-derivation and $q$-sum primitives for iterated Ore extensions.
* `Papers.arxiv_2506_04248.WessOreExtension`: iterated Ore extension
  $\mathbb{C}[\hat{\Lambda}][\hat{p}; \sigma_{\hat{p}}, 0][\hat{x}; \sigma_{\hat{x}},
  \delta_{\hat{x}}]$ (Proposition 1.4), explicit generator formulas `wessSigmaX_lam`,
  `wessDeltaX_lam`, `wessSigmaX_p`, `wessDeltaX_p`, verification of Wess's defining relations,
  and `WessOreExtension.counterexample_prop1_4_dup_hbar`.
* `Papers.arxiv_2506_04248.WessSchwenkOreExtension`: iterated Ore extension
  $\mathbb{C}[\hat{x}][\overline{\hat{x}}; \sigma_{\overline{\hat{x}}}, 0][\hat{p};
  \sigma_{\hat{p}}, \delta_{\hat{p}}]$ (Proposition 1.10), explicit generator formulas,
  canonical `ℂ`-algebra isomorphism `WessSchwenkOreExtension.equivWessSchwenkAlgebra`, and
  nontriviality `WessSchwenkOreExtension.nontrivial_wessSchwenkAlgebra`.

## Source correspondence

* Section 1: Proposition 1.4 (`\label{Rings-wess}`, lines 213–244) and Proposition 1.10
  (`\label{s1}`–`\label{s3}`, lines 345–368).

## Formalization Notes

* In the proof of Proposition 1.4 (line 242), $\delta_{\hat{x}}(\hat{p})$ is written with a
  duplicate factor $\hbar$ as $i\hbar q^{-1/2}\hbar\hat{\Lambda}$; the defining relation (4) and
  Remark 2.3 require $\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hat{\Lambda}$
  (`WessOreExtension.counterexample_prop1_4_dup_hbar`).
-/

public section

namespace Papers.arxiv_2506_04248

open Complex Polynomial TauCeti

section PolySkewHelpers

/-- Geometric $q$-sum $[k]_q = \sum_{j=0}^{k-1} q^j$. -/
def qGeomSum (q : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, q ^ j

@[simp]
theorem qGeomSum_zero (q : ℂ) : qGeomSum q 0 = 0 := by
  simp [qGeomSum]

@[simp]
theorem qGeomSum_one (q : ℂ) : qGeomSum q 1 = 1 := by
  simp [qGeomSum]

/-- Recurrence $[k + 1]_q = 1 + q [k]_q$ for the geometric $q$-sum. -/
theorem qGeomSum_succ (q : ℂ) (k : ℕ) :
    qGeomSum q (k + 1) = 1 + q * qGeomSum q k := by
  unfold qGeomSum
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']

/-- Additive identity $[n + m]_q = q^n [m]_q + [n]_q$ for the geometric $q$-sum. -/
theorem qGeomSum_add (q : ℂ) (n m : ℕ) :
    qGeomSum q (n + m) = q ^ n * qGeomSum q m + qGeomSum q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, qGeomSum_succ, ih, qGeomSum_succ, pow_succ']
    ring

/-- The `ℂ`-algebra endomorphism of `Polynomial ℂ` sending `X` to `c • X`. -/
noncomputable def polyScaleAlgHom (c : ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (c • Polynomial.X)

@[simp]
theorem polyScaleAlgHom_X (c : ℂ) :
    polyScaleAlgHom c Polynomial.X = c • Polynomial.X := by
  simp [polyScaleAlgHom]

@[simp]
theorem polyScaleAlgHom_C (c a : ℂ) :
    polyScaleAlgHom c (Polynomial.C a) = Polynomial.C a := by
  simp [polyScaleAlgHom]

@[simp]
theorem polyScaleAlgHom_monomial (c : ℂ) (n : ℕ) (a : ℂ) :
    polyScaleAlgHom c (Polynomial.monomial n a) = Polynomial.monomial n (a * c ^ n) := by
  rw [polyScaleAlgHom, aeval_monomial, smul_pow, Algebra.smul_def, ← mul_assoc, ← map_mul,
    Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

/-- Scaling endomorphisms of `Polynomial ℂ` commute with one another. -/
theorem polyScaleAlgHom_comp (c₁ c₂ : ℂ) (p : Polynomial ℂ) :
    polyScaleAlgHom c₁ (polyScaleAlgHom c₂ p) = polyScaleAlgHom c₂ (polyScaleAlgHom c₁ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [polyScaleAlgHom_monomial]
    congr 1
    ring

/-- Linear map on `Polynomial ℂ` sending $X^n \mapsto d [n]_c X^{n-1}$ (and $1 \mapsto 0$). -/
noncomputable def polyConstDerivLinear (c d : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  Polynomial.lsum fun n : ℕ =>
    (Polynomial.monomial (n - 1)).comp
      ((LinearMap.mulRight ℂ (d * qGeomSum c n)).restrictScalars ℂ)

@[simp]
theorem polyConstDerivLinear_monomial (c d : ℂ) (n : ℕ) (a : ℂ) :
    polyConstDerivLinear c d (Polynomial.monomial n a) =
      Polynomial.monomial (n - 1) (a * (d * qGeomSum c n)) := by
  simp [polyConstDerivLinear, Polynomial.sum_monomial_index]
  congr 1
  ring

@[simp]
theorem polyConstDerivLinear_one (c d : ℂ) :
    polyConstDerivLinear c d 1 = 0 := by
  rw [← Polynomial.monomial_zero_one, polyConstDerivLinear_monomial]
  simp

private theorem polyConstDerivLinear_monomial_mul (c d : ℂ) (n m : ℕ) (a b : ℂ) :
    polyConstDerivLinear c d (Polynomial.monomial n a * Polynomial.monomial m b) =
      polyScaleAlgHom c (Polynomial.monomial n a) *
        polyConstDerivLinear c d (Polynomial.monomial m b) +
      polyConstDerivLinear c d (Polynomial.monomial n a) * Polynomial.monomial m b := by
  rw [Polynomial.monomial_mul_monomial, polyConstDerivLinear_monomial, polyScaleAlgHom_monomial,
    polyConstDerivLinear_monomial, polyConstDerivLinear_monomial,
    Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
  cases n with
  | zero =>
    simp only [zero_add, qGeomSum_zero, mul_zero, zero_mul, map_zero, add_zero, pow_zero, mul_one]
    congr 1
    ring
  | succ n =>
    cases m with
    | zero =>
      simp only [add_zero, Nat.add_sub_cancel, qGeomSum_zero, mul_zero, map_zero, zero_add]
      congr 1
      ring
    | succ m =>
      have h1 : n + 1 + (m + 1) - 1 = n + 1 + m := by omega
      have h2 : n + 1 - 1 + (m + 1) = n + 1 + m := by omega
      have h3 : n + 1 + (m + 1 - 1) = n + 1 + m := by omega
      rw [h1, h2, h3, ← map_add (Polynomial.monomial (n + 1 + m)), qGeomSum_add]
      congr 1
      ring

/-- Skew derivation $\delta : \mathbb{C}[X] \to \mathbb{C}[X]$ with respect to $\sigma(X) = c X$
satisfying $\delta(X) = d$ and $\delta(1) = 0$. -/
noncomputable def polyConstSigmaDeriv (c d : ℂ) :
    TauCeti.SigmaDerivation (polyScaleAlgHom c) where
  toLinearMap := polyConstDerivLinear c d
  leibniz' p q := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [add_mul, map_add, hp₁, hp₂]
      abel
    | monomial n a =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        simp only [mul_add, map_add, hq₁, hq₂]
        abel
      | monomial m b =>
        exact polyConstDerivLinear_monomial_mul c d n m a b
  map_one' := polyConstDerivLinear_one c d

theorem polyConstSigmaDeriv_apply (c d : ℂ) (p : Polynomial ℂ) :
    polyConstSigmaDeriv c d p = polyConstDerivLinear c d p := by rfl

@[simp]
theorem polyConstSigmaDeriv_X (c d : ℂ) :
    polyConstSigmaDeriv c d Polynomial.X = Polynomial.C d := by
  rw [← Polynomial.monomial_one_one_eq_X, polyConstSigmaDeriv_apply,
    polyConstDerivLinear_monomial]
  simp [Polynomial.monomial_zero_left]

/-- Commutation of `polyScaleAlgHom q` with iterated `polyScaleAlgHom q⁻¹`. -/
theorem polyScaleAlgHom_inv_pow_comm (q : ℂ) (r : ℕ) (w : Polynomial ℂ) :
    polyScaleAlgHom q ((polyScaleAlgHom q⁻¹ ^ r) w) =
      (polyScaleAlgHom q⁻¹ ^ r) (polyScaleAlgHom q w) := by
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, polyScaleAlgHom_comp, ihr]

private theorem polyConstSigmaDeriv_inv_pow_comm (q d : ℂ) (r : ℕ) (w : Polynomial ℂ) :
    polyConstSigmaDeriv q d ((polyScaleAlgHom q⁻¹ ^ r) w) =
      Polynomial.C ((q⁻¹) ^ r) * (polyScaleAlgHom q⁻¹ ^ r) (polyConstSigmaDeriv q d w) := by
  have hcomm1 : ∀ (u : Polynomial ℂ),
      polyConstSigmaDeriv q d (polyScaleAlgHom q⁻¹ u) =
        Polynomial.C q⁻¹ * polyScaleAlgHom q⁻¹ (polyConstSigmaDeriv q d u) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, hu₁, hu₂, mul_add]
    | monomial n c =>
      simp only [polyScaleAlgHom_monomial, polyConstSigmaDeriv_apply,
        polyConstDerivLinear_monomial, Polynomial.C_mul_monomial]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ']
        congr 1
        ring
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, hcomm1, ihr, pow_succ', map_mul,
      polyScaleAlgHom_C, ← mul_assoc, ← map_mul]

/-- Monomial multiplication law in the zero-derivation intermediate Ore extension
$\mathbb{C}[X][Y; \sigma_{q^{-1}}, 0]$. -/
theorem oreMid_monomial_mul (q : ℂ) (r s : ℕ) (u v : Polynomial ℂ) :
    OreExtension.monomial (σ := polyScaleAlgHom q⁻¹) (δ := 0) r u *
      OreExtension.monomial s v =
      OreExtension.monomial (r + s) (u * (polyScaleAlgHom q⁻¹ ^ r) v) := by
  have hcomm : ∀ (n : ℕ) (w : Polynomial ℂ),
      (OreExtension.X (σ := polyScaleAlgHom q⁻¹) (δ := 0)) ^ n * OreExtension.C w =
        OreExtension.C ((polyScaleAlgHom q⁻¹ ^ n) w) * OreExtension.X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      intro w
      rw [pow_succ', mul_assoc, ihn, ← mul_assoc, OreExtension.X_mul_C]
      simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      rw [pow_succ', AlgHom.mul_apply, mul_assoc]
  rw [← OreExtension.C_mul_X_pow_eq_monomial u r, ← OreExtension.C_mul_X_pow_eq_monomial v s,
    mul_assoc, ← mul_assoc (OreExtension.X ^ r), hcomm r v,
    mul_assoc (OreExtension.C ((polyScaleAlgHom q⁻¹ ^ r) v)),
    ← mul_assoc (OreExtension.C u), ← OreExtension.C_mul, ← pow_add,
    OreExtension.C_mul_X_pow_eq_monomial]

/-- Verifying the skew-Leibniz rule on `TauCeti.OreExtension` by checking monomial products. -/
theorem leibniz_of_monomial_mul {R₀ : Type*} [Semiring R₀] [Algebra ℂ R₀]
    {σ₀ : R₀ →ₐ[ℂ] R₀} {δ₀ : TauCeti.SigmaDerivation σ₀}
    (σ : TauCeti.OreExtension σ₀ δ₀ →ₐ[ℂ] TauCeti.OreExtension σ₀ δ₀)
    (L : TauCeti.OreExtension σ₀ δ₀ →ₗ[ℂ] TauCeti.OreExtension σ₀ δ₀)
    (hm : ∀ k m a b, L (OreExtension.monomial k a * OreExtension.monomial m b) =
      σ (OreExtension.monomial k a) * L (OreExtension.monomial m b) +
      L (OreExtension.monomial k a) * OreExtension.monomial m b)
    (u v : TauCeti.OreExtension σ₀ δ₀) :
    L (u * v) = σ u * L v + L u * v := by
  have hmon : ∀ (k : ℕ) (a : R₀) (w : TauCeti.OreExtension σ₀ δ₀),
      L (OreExtension.monomial k a * w) =
        σ (OreExtension.monomial k a) * L w + L (OreExtension.monomial k a) * w := by
    intro k a w
    induction w using OreExtension.induction_on with
    | zero => simp
    | add m b w _ _ ihw =>
      rw [mul_add, map_add, hm, ihw, map_add, mul_add, mul_add]
      abel
  induction u using OreExtension.induction_on with
  | zero => simp
  | add k a u _ _ ihu =>
    rw [add_mul, map_add, hmon, ihu, map_add, map_add, add_mul, add_mul]
    abel

/-- Generator check for lifting an iterated Ore extension over
`TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0` into a `ℂ`-algebra `A`: it suffices to verify the
skew-commutation relation on the two base generators `OreExtension.C Polynomial.X` and
`OreExtension.X`. -/
theorem oreMid_skew_comm {q : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
    {σ : TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0 →ₐ[ℂ]
      TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0}
    {δ : TauCeti.SigmaDerivation σ}
    (φ : TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0 →ₐ[ℂ] A) (T : A)
    (hX : T * φ (OreExtension.C Polynomial.X) =
      φ (σ (OreExtension.C Polynomial.X)) * T + φ (δ (OreExtension.C Polynomial.X)))
    (hY : T * φ OreExtension.X =
      φ (σ OreExtension.X) * T + φ (δ OreExtension.X))
    (u : TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0) :
    T * φ u = φ (σ u) * T + φ (δ u) := by
  let P (w : TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0) : Prop :=
    T * φ w = φ (σ w) * T + φ (δ w)
  have h0 : P 0 := by simp [P]
  have h1 : P 1 := by simp [P, SigmaDerivation.map_one]
  have hadd : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂) := by
    intro w₁ w₂ h₁ h₂
    dsimp only [P] at h₁ h₂ ⊢
    rw [map_add, mul_add, h₁, h₂, map_add, map_add, map_add, map_add, add_mul]
    abel
  have hmul : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ * w₂) := by
    intro w₁ w₂ h₁ h₂
    dsimp only [P] at h₁ h₂ ⊢
    rw [map_mul, ← mul_assoc, h₁, add_mul, mul_assoc, h₂, mul_add, ← mul_assoc,
      SigmaDerivation.leibniz, map_add, map_mul, map_mul, map_mul, map_mul]
    abel
  have hsmul : ∀ (c : ℂ) w, P w → P (c • w) := by
    intro c w hw
    dsimp only [P] at hw ⊢
    rw [map_smul, mul_smul_comm, hw, map_smul, map_smul, map_smul, map_smul, smul_mul_assoc,
      smul_add]
  have hpow : ∀ w, P w → ∀ n : ℕ, P (w ^ n) := by
    intro w hw n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hw
  have hC : ∀ a : Polynomial ℂ, P (OreExtension.C a) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add]
      exact hadd _ _ ha₁ ha₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
        show OreExtension.C (Polynomial.X ^ n) = (OreExtension.C Polynomial.X) ^ n by
          induction n with
          | zero => simp [OreExtension.C_one]
          | succ n ihn => rw [pow_succ, pow_succ, OreExtension.C_mul, ihn]]
      exact hsmul c _ (hpow _ hX n)
  induction u using OreExtension.induction_on with
  | zero => exact h0
  | add k a w _ _ ihw =>
    rw [← OreExtension.C_mul_X_pow_eq_monomial]
    exact hadd _ _ (hmul _ _ (hC a) (hpow _ hY k)) ihw

/-- Base scaling commutation `Y * aeval X a = aeval X (polyScaleAlgHom c a) * Y` from `Y * X =
c • (X * Y)` in any `ℂ`-algebra `A`. -/
theorem aeval_polyScale_comm {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (X Y : A)
    (hYX : Y * X = c • (X * Y)) (a : Polynomial ℂ) :
    Y * Polynomial.aeval X a = Polynomial.aeval X (polyScaleAlgHom c a) * Y := by
  have hpow : ∀ n : ℕ, Y * X ^ n = c ^ n • (X ^ n * Y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, hYX, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
        smul_smul, ← pow_succ']
  induction a using Polynomial.induction_on' with
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, map_add, map_add, mul_add, add_mul, ha₁, ha₂]
  | monomial n b =>
    rw [polyScaleAlgHom_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      ← mul_assoc, ← Algebra.commutes, mul_assoc, hpow, Algebra.smul_def, ← mul_assoc,
      ← map_mul, mul_assoc]

end PolySkewHelpers

section WessOre

/-- Proposition 1.4: $\sigma_{\hat{p}}(\hat{\Lambda}) = q^{-1}\hat{\Lambda}$. -/
theorem wessSigmaP_lam (q : ℂ) :
    polyScaleAlgHom q⁻¹ Polynomial.X = q⁻¹ • Polynomial.X :=
  polyScaleAlgHom_X q⁻¹

/-- Proposition 1.4: $\delta_{\hat{p}}(\hat{\Lambda}) = 0$. -/
theorem wessDeltaP_lam (q : ℂ) :
    (0 : TauCeti.SigmaDerivation (polyScaleAlgHom q⁻¹)) Polynomial.X = 0 := by rfl

/-- Intermediate Ore extension $\mathbb{C}[\hat{\Lambda}][\hat{p}; \sigma_{\hat{p}}, 0]$
with $\sigma_{\hat{p}}(\hat{\Lambda}) = q^{-1}\hat{\Lambda}$ (Proposition 1.4). -/
abbrev WessMidOre (q : ℂ) : Type :=
  TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0

/-- Scaling endomorphism $\sigma_{\hat{x}}$ on $\mathbb{C}[\hat{\Lambda}][\hat{p};
\sigma_{\hat{p}}, 0]$ sending $\hat{\Lambda} \mapsto q\hat{\Lambda}$ and
$\hat{p} \mapsto q^{-1}\hat{p}$. -/
noncomputable def wessSigmaX (q : ℂ) : WessMidOre q →ₐ[ℂ] WessMidOre q :=
  OreExtension.liftAlgHom
    (OreExtension.CAlgHom.comp (polyScaleAlgHom q))
    (q⁻¹ • OreExtension.X)
    (fun a => by
      simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C]
      rw [smul_mul_assoc, OreExtension.X_mul_C]
      simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      rw [mul_smul_comm, polyScaleAlgHom_comp])

@[simp]
theorem wessSigmaX_monomial (q : ℂ) (k : ℕ) (a : Polynomial ℂ) :
    wessSigmaX q (OreExtension.monomial k a) =
      OreExtension.monomial k (polyScaleAlgHom q a * Polynomial.C ((q⁻¹) ^ k)) := by
  rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, wessSigmaX,
    OreExtension.liftAlgHom_C, OreExtension.liftAlgHom_X, AlgHom.comp_apply,
    OreExtension.CAlgHom_eq_C, smul_pow, Algebra.smul_def, OreExtension.algebraMap_apply,
    Polynomial.algebraMap_eq, ← mul_assoc, ← OreExtension.C_mul,
    OreExtension.C_mul_X_pow_eq_monomial]

/-- Proposition 1.4: $\sigma_{\hat{x}}(\hat{\Lambda}) = q\hat{\Lambda}$. -/
theorem wessSigmaX_lam (q : ℂ) :
    wessSigmaX q (OreExtension.C Polynomial.X) = q • OreExtension.C Polynomial.X := by
  rw [← OreExtension.monomial_zero_left, wessSigmaX_monomial, pow_zero, map_one, mul_one,
    polyScaleAlgHom_X, map_smul]

/-- Proposition 1.4: $\sigma_{\hat{x}}(\hat{p}) = q^{-1}\hat{p}$. -/
theorem wessSigmaX_p (q : ℂ) :
    wessSigmaX q OreExtension.X = q⁻¹ • OreExtension.X := by
  rw [OreExtension.X_eq_monomial, wessSigmaX_monomial, pow_one, map_one, one_mul,
    OreExtension.smul_monomial, Algebra.smul_def, mul_one, Polynomial.algebraMap_eq]

/-- Underlying `ℂ`-linear map of the skew derivation $\delta_{\hat{x}}$ for Wess's iterated Ore
extension. -/
noncomputable def wessDeltaXLinear (q qHalf ℏ : ℂ) :
    WessMidOre q →ₗ[ℂ] WessMidOre q :=
  (Finsupp.lsum ℂ fun k : ℕ =>
    (OreExtension.monomial (k - 1)).comp
      ((LinearMap.mulLeft ℂ
          (Polynomial.C (I * ℏ * qHalf⁻¹ * qGeomSum (q⁻¹ ^ 2) k) * Polynomial.X)).comp
        (polyScaleAlgHom q).toLinearMap)) ∘ₗ
    (OreExtension.leftCoeffLinearEquiv.toLinearMap.restrictScalars ℂ)

@[simp]
theorem wessDeltaXLinear_monomial (q qHalf ℏ : ℂ) (k : ℕ) (a : Polynomial ℂ) :
    wessDeltaXLinear q qHalf ℏ (OreExtension.monomial k a) =
      OreExtension.monomial (k - 1)
        (Polynomial.C (I * ℏ * qHalf⁻¹ * qGeomSum (q⁻¹ ^ 2) k) * Polynomial.X *
          polyScaleAlgHom q a) := by
  simp only [wessDeltaXLinear, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, Function.comp_apply, OreExtension.leftCoeffLinearEquiv_apply,
    OreExtension.toFinsupp_monomial, Finsupp.lsum_single, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, mul_assoc]

private theorem polyScaleAlgHom_inv_cancel {q : ℂ} (hq : q ≠ 0) (b : Polynomial ℂ) :
    polyScaleAlgHom q (polyScaleAlgHom q⁻¹ b) = b := by
  induction b using Polynomial.induction_on' with
  | add b₁ b₂ hb₁ hb₂ => simp [hb₁, hb₂]
  | monomial d c =>
    simp only [polyScaleAlgHom_monomial, mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow,
      mul_one]

private theorem polyScaleAlgHom_cancel_inv {q : ℂ} (hq : q ≠ 0) (b : Polynomial ℂ) :
    polyScaleAlgHom q⁻¹ (polyScaleAlgHom q b) = b := by
  rw [polyScaleAlgHom_comp, polyScaleAlgHom_inv_cancel hq]

private theorem polyScaleAlgHom_inv_pow_succ {q : ℂ} (hq : q ≠ 0) (k : ℕ) (b : Polynomial ℂ) :
    polyScaleAlgHom q ((polyScaleAlgHom q⁻¹ ^ (k + 1)) b) =
      (polyScaleAlgHom q⁻¹ ^ k) b := by
  rw [pow_succ, AlgHom.mul_apply, polyScaleAlgHom_inv_pow_comm, polyScaleAlgHom_inv_cancel hq]

private theorem polyScaleAlgHom_inv_pow_succ_scale {q : ℂ} (hq : q ≠ 0) (k : ℕ)
    (b : Polynomial ℂ) :
    (polyScaleAlgHom q⁻¹ ^ (k + 1)) (polyScaleAlgHom q b) =
      (polyScaleAlgHom q⁻¹ ^ k) b := by
  rw [pow_succ, AlgHom.mul_apply, polyScaleAlgHom_cancel_inv hq]

private theorem algHom_pow_C (f : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ) (r : ℕ) (c : ℂ) :
    (f ^ r) (Polynomial.C c) = Polynomial.C c := by
  rw [← Polynomial.algebraMap_eq, AlgHom.commutes]

private theorem wessDeltaXLinear_monomial_mul {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) (k m : ℕ)
    (a b : Polynomial ℂ) :
    wessDeltaXLinear q qHalf ℏ (OreExtension.monomial k a * OreExtension.monomial m b) =
      wessSigmaX q (OreExtension.monomial k a) *
        wessDeltaXLinear q qHalf ℏ (OreExtension.monomial m b) +
      wessDeltaXLinear q qHalf ℏ (OreExtension.monomial k a) * OreExtension.monomial m b := by
  have hX_pow : ∀ (r : ℕ),
      (polyScaleAlgHom q⁻¹ ^ r) (Polynomial.X : Polynomial ℂ) =
        Polynomial.C ((q⁻¹) ^ r) * Polynomial.X := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', AlgHom.mul_apply, ihr, map_mul, polyScaleAlgHom_C, polyScaleAlgHom_X,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, pow_succ]
  rw [oreMid_monomial_mul, wessDeltaXLinear_monomial, wessSigmaX_monomial,
    wessDeltaXLinear_monomial, wessDeltaXLinear_monomial, oreMid_monomial_mul,
    oreMid_monomial_mul]
  cases k with
  | zero =>
    simp only [zero_add, qGeomSum_zero, mul_zero, map_zero, zero_mul, add_zero,
      pow_zero, AlgHom.one_apply, map_one, mul_one]
    congr 1
    rw [map_mul (polyScaleAlgHom q)]
    ring
  | succ k =>
    cases m with
    | zero =>
      simp only [add_zero, qGeomSum_zero, mul_zero, map_zero, zero_mul, zero_add]
      congr 1
      have hk : k + 1 - 1 = k := by omega
      rw [hk, map_mul (polyScaleAlgHom q), polyScaleAlgHom_inv_pow_succ hq]
      ring
    | succ m =>
      have hk0 : k + 1 - 1 = k := by omega
      have hk1 : k + 1 + (m + 1) - 1 = k + 1 + m := by omega
      have hk2 : k + 1 - 1 + (m + 1) = k + 1 + m := by omega
      have hk3 : k + 1 + (m + 1 - 1) = k + 1 + m := by omega
      rw [hk1, hk2, hk3, ← map_add (OreExtension.monomial (k + 1 + m))]
      congr 1
      rw [hk0, map_mul (polyScaleAlgHom q), polyScaleAlgHom_inv_pow_succ hq,
        map_mul (polyScaleAlgHom q⁻¹ ^ (k + 1)), map_mul (polyScaleAlgHom q⁻¹ ^ (k + 1)),
        algHom_pow_C, hX_pow, polyScaleAlgHom_inv_pow_succ_scale hq, qGeomSum_add]
      have hpow2 : (q⁻¹ ^ 2) ^ (k + 1) = (q⁻¹) ^ (k + 1) * (q⁻¹) ^ (k + 1) := by ring
      rw [hpow2]
      simp only [Polynomial.C_add, Polynomial.C_mul]
      ring

/-- Skew derivation $\delta_{\hat{x}}$ on $\mathbb{C}[\hat{\Lambda}][\hat{p};
\sigma_{\hat{p}}, 0]$ satisfying $\delta_{\hat{x}}(\hat{\Lambda}) = 0$ and
$\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hat{\Lambda}$ for $q \neq 0$ (Proposition 1.4). -/
noncomputable def wessDeltaX {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    TauCeti.SigmaDerivation (wessSigmaX q) where
  toLinearMap := wessDeltaXLinear q qHalf ℏ
  leibniz' := leibniz_of_monomial_mul (wessSigmaX q) (wessDeltaXLinear q qHalf ℏ)
    (wessDeltaXLinear_monomial_mul hq qHalf ℏ)
  map_one' := by
    rw [← OreExtension.C_one, ← OreExtension.monomial_zero_left, wessDeltaXLinear_monomial]
    simp

@[simp]
theorem wessDeltaX_apply {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) (u : WessMidOre q) :
    wessDeltaX hq qHalf ℏ u = wessDeltaXLinear q qHalf ℏ u := by rfl

/-- Proposition 1.4: $\delta_{\hat{x}}(\hat{\Lambda}) = 0$. -/
theorem wessDeltaX_lam {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    wessDeltaX hq qHalf ℏ (OreExtension.C Polynomial.X) = 0 := by
  rw [← OreExtension.monomial_zero_left, wessDeltaX_apply, wessDeltaXLinear_monomial]
  simp

/-- Proposition 1.4 (corrected from duplicate $\hbar$ on line 242):
$\delta_{\hat{x}}(\hat{p}) = i\hbar q^{-1/2}\hat{\Lambda}$. -/
theorem wessDeltaX_p {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    wessDeltaX hq qHalf ℏ OreExtension.X =
      (I * ℏ * qHalf⁻¹) • OreExtension.C Polynomial.X := by
  simp only [OreExtension.X_eq_monomial, wessDeltaX_apply, wessDeltaXLinear_monomial,
    Nat.sub_self, qGeomSum_one, mul_one, map_one, OreExtension.monomial_zero_left,
    ← Polynomial.smul_eq_C_mul, map_smul]

/-- Iterated Ore extension $\mathbb{C}[\hat{\Lambda}][\hat{p}; \sigma_{\hat{p}}, 0][\hat{x};
\sigma_{\hat{x}}, \delta_{\hat{x}}]$ representing Wess's $q$-deformed Heisenberg algebra
for $q \neq 0$ (Proposition 1.4). -/
abbrev WessOreExtension {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) : Type :=
  TauCeti.OreExtension (wessSigmaX q) (wessDeltaX hq qHalf ℏ)

namespace WessOreExtension

variable {q : ℂ} {hq : q ≠ 0} {qHalf ℏ : ℂ}

/-- Generator $\hat{x}$ in `WessOreExtension hq qHalf ℏ`. -/
noncomputable def x (hq : q ≠ 0) (qHalf ℏ : ℂ) : WessOreExtension hq qHalf ℏ :=
  OreExtension.X

/-- Unfolding lemma for `WessOreExtension.x`. -/
theorem x_def (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    x hq qHalf ℏ = OreExtension.X := by rfl

/-- Generator $\hat{p}$ in `WessOreExtension hq qHalf ℏ`. -/
noncomputable def p (hq : q ≠ 0) (qHalf ℏ : ℂ) : WessOreExtension hq qHalf ℏ :=
  OreExtension.C OreExtension.X

/-- Unfolding lemma for `WessOreExtension.p`. -/
theorem p_def (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    p hq qHalf ℏ = OreExtension.C OreExtension.X := by rfl

/-- Generator $\hat{\Lambda}$ in `WessOreExtension hq qHalf ℏ`. -/
noncomputable def lam (hq : q ≠ 0) (qHalf ℏ : ℂ) : WessOreExtension hq qHalf ℏ :=
  OreExtension.C (OreExtension.C Polynomial.X)

/-- Unfolding lemma for `WessOreExtension.lam`. -/
theorem lam_def (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    lam hq qHalf ℏ = OreExtension.C (OreExtension.C Polynomial.X) := by rfl

/-- `WessOreExtension hq qHalf ℏ` is a nontrivial `ℂ`-algebra for all `q ≠ 0` and
`qHalf, ℏ : ℂ`. -/
theorem nontrivial (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    Nontrivial (WessOreExtension hq qHalf ℏ) :=
  inferInstance

/-- Verification of Wess's scaling relation $\hat{\Lambda}\hat{x} = q^{-1}\hat{x}\hat{\Lambda}$
in `WessOreExtension hq qHalf ℏ` (Proposition 1.4). -/
theorem lam_mul_x (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    lam hq qHalf ℏ * x hq qHalf ℏ = q⁻¹ • (x hq qHalf ℏ * lam hq qHalf ℏ) := by
  have h := OreExtension.X_mul_C (σ := wessSigmaX q) (δ := wessDeltaX hq qHalf ℏ)
    (OreExtension.C Polynomial.X)
  rw [wessSigmaX_lam, wessDeltaX_lam, map_zero, add_zero, map_smul, smul_mul_assoc] at h
  have hsc := congrArg (fun z => q⁻¹ • z) h
  simpa [x, lam, smul_smul, inv_mul_cancel₀ hq] using hsc.symm

/-- Verification of Wess's scaling relation $\hat{\Lambda}\hat{p} = q\hat{p}\hat{\Lambda}$
in `WessOreExtension hq qHalf ℏ` (Proposition 1.4). -/
theorem lam_mul_p (hq : q ≠ 0) (qHalf ℏ : ℂ) :
    lam hq qHalf ℏ * p hq qHalf ℏ = q • (p hq qHalf ℏ * lam hq qHalf ℏ) := by
  have h := OreExtension.X_mul_C (σ := polyScaleAlgHom q⁻¹) (δ := 0) Polynomial.X
  simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at h
  rw [polyScaleAlgHom_X, map_smul, smul_mul_assoc] at h
  have hc := congrArg (OreExtension.C (σ := wessSigmaX q) (δ := wessDeltaX hq qHalf ℏ)) h
  rw [OreExtension.C_mul, map_smul, OreExtension.C_mul] at hc
  have hsc := congrArg (fun z => q • z) hc
  simpa [p, lam, smul_smul, mul_inv_cancel₀ hq] using hsc.symm

/-- Verification of Wess's deformed commutation relation
$q^{1/2}\hat{x}\hat{p} - q^{-1/2}\hat{p}\hat{x} = i\hat{\Lambda}\hbar$ in
`WessOreExtension hq qHalf ℏ` when $q^{1/2} \neq 0$ and $(q^{1/2})^2 = q$ (Proposition 1.4). -/
theorem qHalf_xp_sub (hq : q ≠ 0) {qHalf ℏ : ℂ} (hsq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    qHalf • (x hq qHalf ℏ * p hq qHalf ℏ) - qHalf⁻¹ • (p hq qHalf ℏ * x hq qHalf ℏ) =
      (I * ℏ) • lam hq qHalf ℏ := by
  have h := OreExtension.X_mul_C (σ := wessSigmaX q) (δ := wessDeltaX hq qHalf ℏ) OreExtension.X
  rw [wessSigmaX_p, wessDeltaX_p, map_smul, map_smul, smul_mul_assoc] at h
  have hsub : x hq qHalf ℏ * p hq qHalf ℏ - q⁻¹ • (p hq qHalf ℏ * x hq qHalf ℏ) =
      (I * ℏ * qHalf⁻¹) • lam hq qHalf ℏ := by
    rw [x, p, lam, h]
    abel
  have hsc := congrArg (fun z => qHalf • z) hsub
  have hq_eq : qHalf * q⁻¹ = qHalf⁻¹ := by
    rw [← hsq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  rw [smul_sub, smul_smul, hq_eq, smul_smul] at hsc
  refine hsc.trans ?_
  congr 1
  calc
    qHalf * (I * ℏ * qHalf⁻¹) = I * ℏ * (qHalf * qHalf⁻¹) := by ring
    _ = I * ℏ := by rw [mul_inv_cancel₀ hq0, mul_one]

/-- Counterexample for the proof of Proposition 1.4 (line 242): using the duplicated factor
$\delta_{\hat{x}}(\hat{p}) = i\hbar^2 q^{-1/2}\hat{\Lambda}$ (modeled by `WessOreExtension`
at $q = 4, q^{1/2} = 2, \hbar = 2$ with $\hbar^2 = 4$) yields
$q^{1/2}\hat{x}\hat{p} - q^{-1/2}\hat{p}\hat{x} = (4i)\hat{\Lambda} \neq (2i)\hat{\Lambda} =
i\hbar\hat{\Lambda}$. -/
theorem counterexample_prop1_4_dup_hbar :
    have hq4 : (4 : ℂ) ≠ 0 := by norm_num
    (2 : ℂ) • (x hq4 2 4 * p hq4 2 4) - (2 : ℂ)⁻¹ • (p hq4 2 4 * x hq4 2 4) ≠
      (I * 2) • lam hq4 2 4 := by
  intro hq4
  have hsq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  rw [qHalf_xp_sub hq4 hsq hq0]
  intro heq
  have hc := congrArg
    (fun z => (OreExtension.coeff (OreExtension.coeff z 0) 0).coeff 1) heq
  simp only [lam, OreExtension.coeff_smul, OreExtension.coeff_C, ↓reduceIte,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, smul_eq_mul, mul_one] at hc
  have hdiff : (2 : ℂ) * I = 0 := by
    calc
      (2 : ℂ) * I = I * 4 - I * 2 := by ring
      _ = I * 2 - I * 2 := by rw [hc]
      _ = 0 := sub_self _
  have h2 : (2 : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_right I_ne_zero
  norm_num at h2

end WessOreExtension

end WessOre

section WessSchwenkOre

/-- Proposition 1.10: $\sigma_{\overline{\hat{x}}}(\hat{x}) = q^{-1}\hat{x}$. -/
theorem wessSchwenkSigmaXBar_x (q : ℂ) :
    polyScaleAlgHom q⁻¹ Polynomial.X = q⁻¹ • Polynomial.X :=
  polyScaleAlgHom_X q⁻¹

/-- Proposition 1.10: $\delta_{\overline{\hat{x}}}(\hat{x}) = 0$. -/
theorem wessSchwenkDeltaXBar_x (q : ℂ) :
    (0 : TauCeti.SigmaDerivation (polyScaleAlgHom q⁻¹)) Polynomial.X = 0 := by rfl

/-- Intermediate Ore extension $\mathbb{C}[\hat{x}][\overline{\hat{x}}; \sigma_{\overline{\hat{x}}},
0]$ with $\sigma_{\overline{\hat{x}}}(\hat{x}) = q^{-1}\hat{x}$ (Proposition 1.10). -/
abbrev WessSchwenkMidOre (q : ℂ) : Type :=
  TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0

/-- Scaling endomorphism $\sigma_{\hat{p}}$ on $\mathbb{C}[\hat{x}][\overline{\hat{x}};
\sigma_{\overline{\hat{x}}}, 0]$ sending $\hat{x} \mapsto q\hat{x}$ and
$\overline{\hat{x}} \mapsto q^{-1}\overline{\hat{x}}$ (Proposition 1.10). -/
noncomputable def wessSchwenkSigmaP (q : ℂ) :
    WessSchwenkMidOre q →ₐ[ℂ] WessSchwenkMidOre q :=
  wessSigmaX q

/-- Proposition 1.10: $\sigma_{\hat{p}}(\hat{x}) = q\hat{x}$. -/
theorem wessSchwenkSigmaP_x (q : ℂ) :
    wessSchwenkSigmaP q (OreExtension.C Polynomial.X) = q • OreExtension.C Polynomial.X := by
  exact wessSigmaX_lam q

/-- Proposition 1.10: $\sigma_{\hat{p}}(\overline{\hat{x}}) =
q^{-1}\overline{\hat{x}}$. -/
theorem wessSchwenkSigmaP_xBar (q : ℂ) :
    wessSchwenkSigmaP q OreExtension.X = q⁻¹ • OreExtension.X := by
  exact wessSigmaX_p q

/-- Underlying `ℂ`-linear map of the skew derivation $\delta_{\hat{p}}$ for Wess and Schwenk's
iterated Ore extension. -/
noncomputable def wessSchwenkDeltaPLinear (q ℏ : ℂ) :
    WessSchwenkMidOre q →ₗ[ℂ] WessSchwenkMidOre q :=
  (Finsupp.lsum ℂ fun k : ℕ =>
    (OreExtension.monomial k).comp (polyConstSigmaDeriv q (-I * ℏ)).toLinearMap +
    (OreExtension.monomial (k - 1)).comp
      ((LinearMap.mulRight ℂ
          (Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ k))).comp
        (polyScaleAlgHom q).toLinearMap)) ∘ₗ
    (OreExtension.leftCoeffLinearEquiv.toLinearMap.restrictScalars ℂ)

@[simp]
theorem wessSchwenkDeltaPLinear_monomial (q ℏ : ℂ) (k : ℕ) (a : Polynomial ℂ) :
    wessSchwenkDeltaPLinear q ℏ (OreExtension.monomial k a) =
      OreExtension.monomial k (polyConstSigmaDeriv q (-I * ℏ) a) +
      OreExtension.monomial (k - 1)
        (polyScaleAlgHom q a * Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ k)) := by
  simp only [wessSchwenkDeltaPLinear, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, Function.comp_apply, OreExtension.leftCoeffLinearEquiv_apply,
    OreExtension.toFinsupp_monomial, Finsupp.lsum_single, LinearMap.add_apply,
    SigmaDerivation.coe_toLinearMap, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]

private theorem wessSchwenkDeltaPLinear_monomial_mul {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) (k m : ℕ)
    (a b : Polynomial ℂ) :
    wessSchwenkDeltaPLinear q ℏ (OreExtension.monomial k a * OreExtension.monomial m b) =
      wessSchwenkSigmaP q (OreExtension.monomial k a) *
        wessSchwenkDeltaPLinear q ℏ (OreExtension.monomial m b) +
      wessSchwenkDeltaPLinear q ℏ (OreExtension.monomial k a) * OreExtension.monomial m b := by
  rw [oreMid_monomial_mul, wessSchwenkDeltaPLinear_monomial, wessSchwenkSigmaP,
    wessSigmaX_monomial, wessSchwenkDeltaPLinear_monomial, wessSchwenkDeltaPLinear_monomial,
    mul_add, add_mul, oreMid_monomial_mul, oreMid_monomial_mul, oreMid_monomial_mul,
    oreMid_monomial_mul, SigmaDerivation.leibniz, polyConstSigmaDeriv_inv_pow_comm,
    map_mul (polyScaleAlgHom q)]
  have h1 : OreExtension.monomial (σ := polyScaleAlgHom q⁻¹) (δ := 0) (k + m)
      (polyScaleAlgHom q a *
        (Polynomial.C ((q⁻¹) ^ k) * (polyScaleAlgHom q⁻¹ ^ k) (polyConstSigmaDeriv q (-I * ℏ) b)) +
        polyConstSigmaDeriv q (-I * ℏ) a * (polyScaleAlgHom q⁻¹ ^ k) b) =
    OreExtension.monomial (k + m)
      (polyScaleAlgHom q a * Polynomial.C ((q⁻¹) ^ k) *
        (polyScaleAlgHom q⁻¹ ^ k) (polyConstSigmaDeriv q (-I * ℏ) b)) +
    OreExtension.monomial (k + m)
      (polyConstSigmaDeriv q (-I * ℏ) a * (polyScaleAlgHom q⁻¹ ^ k) b) := by
    rw [← map_add (OreExtension.monomial (k + m)), mul_assoc]
  rw [h1]
  cases k with
  | zero =>
    simp only [zero_add, qGeomSum_zero, mul_zero, zero_mul, map_zero, pow_zero, AlgHom.one_apply,
      map_one, mul_one, mul_assoc]
    abel
  | succ k =>
    have hk0 : k + 1 - 1 = k := by omega
    cases m with
    | zero =>
      simp only [add_zero, qGeomSum_zero, mul_zero, map_zero]
      rw [hk0, polyScaleAlgHom_inv_pow_succ hq]
      have hcomm : polyScaleAlgHom q a * (polyScaleAlgHom q⁻¹ ^ k) b *
          Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ (k + 1)) =
        polyScaleAlgHom q a * Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ (k + 1)) *
          (polyScaleAlgHom q⁻¹ ^ k) b := by ring
      rw [hcomm]
      abel
    | succ m =>
      have hk1 : k + 1 + (m + 1) - 1 = k + 1 + m := by omega
      have hk2 : k + (m + 1) = k + 1 + m := by omega
      have hk3 : k + 1 + (m + 1 - 1) = k + 1 + m := by omega
      rw [hk0, hk1, hk2, hk3, polyScaleAlgHom_inv_pow_succ hq, qGeomSum_add]
      have h2 : OreExtension.monomial (σ := polyScaleAlgHom q⁻¹) (δ := 0) (k + 1 + m)
          (polyScaleAlgHom q a * (polyScaleAlgHom q⁻¹ ^ k) b *
            Polynomial.C (-I * q⁻¹ * ℏ * ((q⁻¹) ^ (k + 1) * qGeomSum q⁻¹ (m + 1) +
              qGeomSum q⁻¹ (k + 1)))) =
        OreExtension.monomial (k + 1 + m)
          (polyScaleAlgHom q a * Polynomial.C ((q⁻¹) ^ (k + 1)) *
            (polyScaleAlgHom q⁻¹ ^ (k + 1))
              (polyScaleAlgHom q b * Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ (m + 1)))) +
        OreExtension.monomial (k + 1 + m)
          (polyScaleAlgHom q a * Polynomial.C (-I * q⁻¹ * ℏ * qGeomSum q⁻¹ (k + 1)) *
            (polyScaleAlgHom q⁻¹ ^ k) b) := by
        rw [← map_add (OreExtension.monomial (k + 1 + m))]
        congr 1
        rw [map_mul (polyScaleAlgHom q⁻¹ ^ (k + 1)), polyScaleAlgHom_inv_pow_succ_scale hq,
          algHom_pow_C]
        simp only [Polynomial.C_add, Polynomial.C_mul]
        ring
      rw [h2]
      abel

/-- Skew derivation $\delta_{\hat{p}}$ on $\mathbb{C}[\hat{x}][\overline{\hat{x}};
\sigma_{\overline{\hat{x}}}, 0]$ for $q \neq 0$ (Proposition 1.10). -/
noncomputable def wessSchwenkDeltaP {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) :
    TauCeti.SigmaDerivation (wessSchwenkSigmaP q) where
  toLinearMap := wessSchwenkDeltaPLinear q ℏ
  leibniz' := leibniz_of_monomial_mul (wessSchwenkSigmaP q) (wessSchwenkDeltaPLinear q ℏ)
    (wessSchwenkDeltaPLinear_monomial_mul hq ℏ)
  map_one' := by
    rw [← OreExtension.C_one, ← OreExtension.monomial_zero_left, wessSchwenkDeltaPLinear_monomial]
    simp

@[simp]
theorem wessSchwenkDeltaP_apply {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) (u : WessSchwenkMidOre q) :
    wessSchwenkDeltaP hq ℏ u = wessSchwenkDeltaPLinear q ℏ u := by rfl

/-- Proposition 1.10: $\delta_{\hat{p}}(\hat{x}) = -i\hbar$. -/
theorem wessSchwenkDeltaP_x {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) :
    wessSchwenkDeltaP hq ℏ (OreExtension.C Polynomial.X) =
      algebraMap ℂ (WessSchwenkMidOre q) (-I * ℏ) := by
  rw [← OreExtension.monomial_zero_left, wessSchwenkDeltaP_apply,
    wessSchwenkDeltaPLinear_monomial, polyConstSigmaDeriv_X, OreExtension.algebraMap_apply,
    Polynomial.algebraMap_eq]
  simp [OreExtension.monomial_zero_left]

/-- Proposition 1.10: $\delta_{\hat{p}}(\overline{\hat{x}}) = -i\hbar q^{-1}$. -/
theorem wessSchwenkDeltaP_xBar {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) :
    wessSchwenkDeltaP hq ℏ OreExtension.X =
      algebraMap ℂ (WessSchwenkMidOre q) (-I * q⁻¹ * ℏ) := by
  rw [OreExtension.X_eq_monomial, wessSchwenkDeltaP_apply, wessSchwenkDeltaPLinear_monomial,
    OreExtension.algebraMap_apply, Polynomial.algebraMap_eq]
  simp [OreExtension.monomial_zero_left]

/-- Iterated Ore extension $\mathbb{C}[\hat{x}][\overline{\hat{x}}; \sigma_{\overline{\hat{x}}},
0][\hat{p}; \sigma_{\hat{p}}, \delta_{\hat{p}}]$ representing Wess and Schwenk's $q$-Heisenberg
algebra for $q \neq 0$ (Proposition 1.10). -/
abbrev WessSchwenkOreExtension {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) : Type :=
  TauCeti.OreExtension (wessSchwenkSigmaP q) (wessSchwenkDeltaP hq ℏ)

namespace WessSchwenkOreExtension

variable {q ℏ : ℂ}

/-- Generator $\hat{x}$ in `WessSchwenkOreExtension hq ℏ`. -/
noncomputable def x (hq : q ≠ 0) (ℏ : ℂ) : WessSchwenkOreExtension hq ℏ :=
  OreExtension.C (OreExtension.C Polynomial.X)

/-- Generator $\overline{\hat{x}}$ in `WessSchwenkOreExtension hq ℏ`. -/
noncomputable def xBar (hq : q ≠ 0) (ℏ : ℂ) : WessSchwenkOreExtension hq ℏ :=
  OreExtension.C OreExtension.X

/-- Generator $\hat{p}$ in `WessSchwenkOreExtension hq ℏ`. -/
noncomputable def p (hq : q ≠ 0) (ℏ : ℂ) : WessSchwenkOreExtension hq ℏ :=
  OreExtension.X

/-- Canonical `ℂ`-algebra homomorphism from `WessSchwenkAlgebra q ℏ` into the iterated Ore
extension `WessSchwenkOreExtension hq ℏ` for $q \neq 0$ (Proposition 1.10). -/
noncomputable def ofWessSchwenkAlgebra (hq : q ≠ 0) :
    WessSchwenkAlgebra q ℏ →ₐ[ℂ] WessSchwenkOreExtension hq ℏ :=
  WessSchwenkAlgebra.lift (x hq ℏ) (p hq ℏ) (xBar hq ℏ)
    (by
      have h := OreExtension.X_mul_C (σ := wessSchwenkSigmaP q) (δ := wessSchwenkDeltaP hq ℏ)
        (OreExtension.C Polynomial.X)
      rw [wessSchwenkSigmaP_x, wessSchwenkDeltaP_x, map_smul, smul_mul_assoc,
        ← OreExtension.algebraMap_apply] at h
      rw [p, x, h]
      abel)
    (by
      have h := OreExtension.X_mul_C (σ := wessSchwenkSigmaP q) (δ := wessSchwenkDeltaP hq ℏ)
        OreExtension.X
      rw [wessSchwenkSigmaP_xBar, wessSchwenkDeltaP_xBar, map_smul, smul_mul_assoc,
        ← OreExtension.algebraMap_apply] at h
      rw [p, xBar, h]
      abel)
    (by
      have h := OreExtension.X_mul_C (σ := polyScaleAlgHom q⁻¹) (δ := 0) Polynomial.X
      simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at h
      rw [polyScaleAlgHom_X, map_smul, smul_mul_assoc] at h
      have hc := congrArg (OreExtension.C (σ := wessSchwenkSigmaP q)
        (δ := wessSchwenkDeltaP hq ℏ)) h
      rw [OreExtension.C_mul, map_smul, OreExtension.C_mul] at hc
      have hsc := congrArg (fun z => q • z) hc
      simpa [x, xBar, smul_smul, mul_inv_cancel₀ hq] using hsc.symm)

/-- Inverse `ℂ`-algebra homomorphism from `WessSchwenkOreExtension hq ℏ` to
`WessSchwenkAlgebra q ℏ` for $q \neq 0$ (Proposition 1.10). -/
noncomputable def toWessSchwenkAlgebra (hq : q ≠ 0) :
    WessSchwenkOreExtension hq ℏ →ₐ[ℂ] WessSchwenkAlgebra q ℏ :=
  let mid : WessSchwenkMidOre q →ₐ[ℂ] WessSchwenkAlgebra q ℏ :=
    OreExtension.liftAlgHom (Polynomial.aeval (WessSchwenkAlgebra.x (q := q) (ℏ := ℏ)))
      WessSchwenkAlgebra.xBar
      (fun a => by
        simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
        apply aeval_polyScale_comm
        have h := congrArg (fun z => q⁻¹ • z) (WessSchwenkAlgebra.x_mul_xBar (q := q) (ℏ := ℏ))
        simpa [smul_smul, inv_mul_cancel₀ hq] using h.symm)
  OreExtension.liftAlgHom mid WessSchwenkAlgebra.p
    (oreMid_skew_comm mid WessSchwenkAlgebra.p
      (by
        rw [wessSchwenkSigmaP_x, wessSchwenkDeltaP_x, map_smul, AlgHom.commutes]
        have hmidX : mid (OreExtension.C Polynomial.X) = WessSchwenkAlgebra.x := by
          simp [mid]
        rw [hmidX, smul_mul_assoc]
        exact (sub_eq_iff_eq_add.mp (WessSchwenkAlgebra.p_mul_x_sub (q := q) (ℏ := ℏ))).trans
          (add_comm _ _))
      (by
        rw [wessSchwenkSigmaP_xBar, wessSchwenkDeltaP_xBar, map_smul, AlgHom.commutes]
        have hmidY : mid OreExtension.X = WessSchwenkAlgebra.xBar := by
          simp [mid]
        rw [hmidY, smul_mul_assoc]
        exact (sub_eq_iff_eq_add.mp (WessSchwenkAlgebra.p_mul_xBar_sub (q := q) (ℏ := ℏ))).trans
          (add_comm _ _)))

/-- Proposition 1.10: canonical `ℂ`-algebra isomorphism
`WessSchwenkAlgebra q ℏ ≃ₐ[ℂ] WessSchwenkOreExtension hq ℏ` for $q \neq 0$. -/
noncomputable def equivWessSchwenkAlgebra (hq : q ≠ 0) :
    WessSchwenkAlgebra q ℏ ≃ₐ[ℂ] WessSchwenkOreExtension hq ℏ :=
  AlgEquiv.ofAlgHom (ofWessSchwenkAlgebra hq) (toWessSchwenkAlgebra hq)
    (by
      apply OreExtension.algHom_ext
      · intro a
        rw [← OreExtension.CAlgHom_eq_C, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
        congr 1
        apply OreExtension.algHom_ext
        · intro b
          rw [← OreExtension.CAlgHom_eq_C, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
          congr 1
          apply Polynomial.algHom_ext
          simp [ofWessSchwenkAlgebra, toWessSchwenkAlgebra, x]
        · simp [ofWessSchwenkAlgebra, toWessSchwenkAlgebra, xBar]
      · simp [ofWessSchwenkAlgebra, toWessSchwenkAlgebra, p])
    (by
      apply WessSchwenkAlgebra.algHom_ext <;>
        simp [ofWessSchwenkAlgebra, toWessSchwenkAlgebra, x, xBar, p])

/-- Nontriviality ($1 \neq 0$) of Wess and Schwenk's $q$-Heisenberg algebra
`WessSchwenkAlgebra q ℏ` for every $q \neq 0$ and $\hbar \in \mathbb{C}$, proved via the
iterated Ore extension representation. -/
theorem nontrivial_wessSchwenkAlgebra {q ℏ : ℂ} (hq : q ≠ 0) :
    Nontrivial (WessSchwenkAlgebra q ℏ) :=
  RingHom.domain_nontrivial (ofWessSchwenkAlgebra (q := q) (ℏ := ℏ) hq).toRingHom

end WessSchwenkOreExtension

end WessSchwenkOre

end Papers.arxiv_2506_04248
