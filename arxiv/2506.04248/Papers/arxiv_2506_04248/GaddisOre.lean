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
public import Papers.arxiv_2506_04248.EnvelopingAndGeneralized
public import Papers.arxiv_2506_04248.OreExtensions
public import TauCeti.Algebra.OreExtension.Basic

/-!
# Iterated Ore Extension Model for Gaddis's Quantum Heisenberg Enveloping Algebra

This module formalizes Proposition 1.18 (lines 459–483) of Julio Cesar Jaramillo Quiceno,
*A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`), realizing Gaddis's one-parameter algebra
$\mathcal{H}_{q,q}$ as an iterated Ore extension
$\mathbb{C}[\hat{x}][\hat{z}; \sigma_{\hat{z}}, 0][\hat{y}; \sigma_{\hat{y}}, \delta_{\hat{y}}]$
via `TauCeti.OreExtension`, establishing the canonical isomorphism
`GaddisPQAlgebra q q ℏ ≃ₐ[ℂ] GaddisOreExtension q ℏ` and nontriviality, and proving that no
corresponding skew derivation $\delta_{\hat{y}}$ exists on $\mathbb{C}[\hat{x}][\hat{z};
\sigma_{\hat{z}}, 0]$ when $p \neq q$ and $\hbar \neq 0$.

## Main declarations

* `Papers.arxiv_2506_04248.GaddisOreExtension`: iterated Ore extension
  $\mathbb{C}[\hat{x}][\hat{z}; \sigma_{\hat{z}}, 0][\hat{y}; \sigma_{\hat{y}}, \delta_{\hat{y}}]$
  with explicit generator evaluations `gaddisSigmaY_x`, `gaddisSigmaY_z`, `gaddisDeltaY_x`,
  `gaddisDeltaY_z`.
* `Papers.arxiv_2506_04248.GaddisOreExtension.equivGaddisPQAlgebra`: canonical `ℂ`-algebra
  isomorphism `GaddisPQAlgebra q q ℏ ≃ₐ[ℂ] GaddisOreExtension q ℏ` for $q \neq 0$.
* `Papers.arxiv_2506_04248.GaddisOreExtension.nontrivial_gaddisPQAlgebra`: nontriviality of
  `GaddisPQAlgebra q q ℏ` for $q \neq 0$.
* `Papers.arxiv_2506_04248.GaddisOreExtension.counterexample_prop1_18_no_sigmaDeriv`: proof that
  for $p \neq q$ ($p, q, \hbar \neq 0$), no `TauCeti.SigmaDerivation` $\delta_{\hat{y}}$ exists
  on `GaddisMidOre q` satisfying Proposition 1.18's generator formulas.

## Source correspondence

* Section 1, Subsection 1.4: Proposition 1.18 (lines 459–483).

## Formalization Notes

* Proposition 1.18 (lines 459–466) writes $\sigma_{\hat{z}}(\hat{y}) = p\hat{y}$ with the order
  of adjunction inverted for $R = \Bbbk[\hat{x}][\hat{z}][\hat{y}]$ (the outer automorphism acts
  on $\hat{z}$ as $\sigma_{\hat{y}}(\hat{z}) = p^{-1}\hat{z}$), and assumes general
  $p, q \in \mathbb{R}^+$ whereas under eq. (`\ref{29a}`) $\hat{z}\hat{x} = q^{-1}\hat{x}\hat{z}$
  the skew-Leibniz rule forces $(p^{-1} - q^{-1})\hbar \hat{z}^2 = 0$, so the iterated Ore
  extension exists only when $p = q$ (or $\hbar = 0$), as proved in
  `GaddisOreExtension.counterexample_prop1_18_no_sigmaDeriv`.
-/

public section

namespace Papers.arxiv_2506_04248

open Complex Polynomial TauCeti

/-- Linear map on `Polynomial ℂ` sending $X^n \mapsto \hbar [n]_{q,q} X^{n-1}$, accounting for the
$q^{-1}$-commutation of $\hat{z}$ with $\hat{x}$ in Gaddis's iterated Ore extension. -/
noncomputable def gaddisBaseDerivLinear (q ℏ : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  Polynomial.lsum fun n : ℕ =>
    (Polynomial.monomial (n - 1)).comp
      ((LinearMap.mulRight ℂ (ℏ * pqInt q q n)).restrictScalars ℂ)

@[simp]
theorem gaddisBaseDerivLinear_monomial (q ℏ : ℂ) (n : ℕ) (a : ℂ) :
    gaddisBaseDerivLinear q ℏ (Polynomial.monomial n a) =
      Polynomial.monomial (n - 1) (a * (ℏ * pqInt q q n)) := by
  simp [gaddisBaseDerivLinear, Polynomial.sum_monomial_index]
  congr 1
  ring

private theorem gaddisBaseDerivLinear_monomial_mul_invPow (q ℏ : ℂ) (k n m : ℕ) (a b : ℂ) :
    gaddisBaseDerivLinear q ℏ
        (Polynomial.monomial n a * (polyScaleAlgHom q⁻¹ ^ k) (Polynomial.monomial m b)) =
      polyScaleAlgHom q (Polynomial.monomial n a) *
        (Polynomial.C ((q⁻¹) ^ k) *
          (polyScaleAlgHom q⁻¹ ^ k) (gaddisBaseDerivLinear q ℏ (Polynomial.monomial m b))) +
      gaddisBaseDerivLinear q ℏ (Polynomial.monomial n a) *
        (polyScaleAlgHom q⁻¹ ^ (k + 1)) (Polynomial.monomial m b) := by
  have hpow : ∀ (r : ℕ) (d : ℕ) (c : ℂ),
      (polyScaleAlgHom q⁻¹ ^ r) (Polynomial.monomial d c) =
        Polynomial.monomial d (c * ((q⁻¹) ^ d) ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      intro d c
      rw [pow_succ', AlgHom.mul_apply, ihr, polyScaleAlgHom_monomial, pow_succ']
      congr 1
      ring
  rw [hpow k m b, Polynomial.monomial_mul_monomial, gaddisBaseDerivLinear_monomial,
    polyScaleAlgHom_monomial, gaddisBaseDerivLinear_monomial, hpow k (m - 1),
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial,
    gaddisBaseDerivLinear_monomial, hpow (k + 1) m b, Polynomial.monomial_mul_monomial]
  cases n with
  | zero =>
    simp only [zero_add, pqInt_zero, mul_zero, Polynomial.monomial_zero_right, zero_mul, add_zero]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_zero, pow_succ', mul_pow]
      congr 1
      ring
  | succ n =>
    cases m with
    | zero =>
      simp only [add_zero, pqInt_zero, mul_zero, zero_mul, map_zero, zero_add, pow_zero, one_pow,
        mul_one]
      congr 1
      ring
    | succ m =>
      have hm0 : m + 1 - 1 = m := by omega
      have h1 : n + 1 + (m + 1) - 1 = n + 1 + m := by omega
      have h2 : n + 1 - 1 + (m + 1) = n + 1 + m := by omega
      have h3 : n + 1 + (m + 1 - 1) = n + 1 + m := by omega
      rw [h1, h2, h3, hm0, ← map_add (Polynomial.monomial (n + 1 + m)), pqInt_diag_add]
      congr 1
      simp only [pow_succ', mul_pow]
      ring

private theorem gaddisBaseDerivLinear_mul_invPow (q ℏ : ℂ) (k : ℕ) (a b : Polynomial ℂ) :
    gaddisBaseDerivLinear q ℏ (a * (polyScaleAlgHom q⁻¹ ^ k) b) =
      polyScaleAlgHom q a *
        (Polynomial.C ((q⁻¹) ^ k) *
          (polyScaleAlgHom q⁻¹ ^ k) (gaddisBaseDerivLinear q ℏ b)) +
      gaddisBaseDerivLinear q ℏ a * (polyScaleAlgHom q⁻¹ ^ (k + 1)) b := by
  induction a using Polynomial.induction_on' with
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [add_mul, map_add, ha₁, ha₂]
    abel
  | monomial n c =>
    induction b using Polynomial.induction_on' with
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, mul_add, hb₁, hb₂]
      abel
    | monomial m d =>
      exact gaddisBaseDerivLinear_monomial_mul_invPow q ℏ k n m c d

/-- Proposition 1.18: $\sigma_{\hat{z}}(\hat{x}) = q^{-1}\hat{x}$. -/
theorem gaddisSigmaZ_x (q : ℂ) :
    polyScaleAlgHom q⁻¹ Polynomial.X = q⁻¹ • Polynomial.X :=
  polyScaleAlgHom_X q⁻¹

/-- Proposition 1.18: $\delta_{\hat{z}}(\hat{x}) = 0$. -/
theorem gaddisDeltaZ_x (q : ℂ) :
    (0 : TauCeti.SigmaDerivation (polyScaleAlgHom q⁻¹)) Polynomial.X = 0 := by rfl

/-- Intermediate Ore extension $\mathbb{C}[\hat{x}][\hat{z}; \sigma_{\hat{z}}, 0]$
with $\sigma_{\hat{z}}(\hat{x}) = q^{-1}\hat{x}$ (Proposition 1.18). -/
abbrev GaddisMidOre (q : ℂ) : Type :=
  TauCeti.OreExtension (polyScaleAlgHom q⁻¹) 0

/-- Scaling endomorphism $\sigma_{\hat{y}}$ on $\mathbb{C}[\hat{x}][\hat{z};
\sigma_{\hat{z}}, 0]$ at $p = q$ sending $\hat{x} \mapsto q\hat{x}$ and
$\hat{z} \mapsto q^{-1}\hat{z}$ (Proposition 1.18). -/
noncomputable def gaddisSigmaY (q : ℂ) : GaddisMidOre q →ₐ[ℂ] GaddisMidOre q :=
  wessSigmaX q

/-- Proposition 1.18: $\sigma_{\hat{y}}(\hat{x}) = q\hat{x}$. -/
theorem gaddisSigmaY_x (q : ℂ) :
    gaddisSigmaY q (OreExtension.C Polynomial.X) = q • OreExtension.C Polynomial.X := by
  exact wessSigmaX_lam q

/-- Proposition 1.18 (at $p = q$): $\sigma_{\hat{y}}(\hat{z}) = q^{-1}\hat{z}$. -/
theorem gaddisSigmaY_z (q : ℂ) :
    gaddisSigmaY q OreExtension.X = q⁻¹ • OreExtension.X := by
  exact wessSigmaX_p q

/-- Underlying `ℂ`-linear map of the skew derivation $\delta_{\hat{y}}$ for Gaddis's iterated Ore
extension. -/
noncomputable def gaddisDeltaYLinear (q ℏ : ℂ) :
    GaddisMidOre q →ₗ[ℂ] GaddisMidOre q :=
  (Finsupp.lsum ℂ fun k : ℕ =>
    (OreExtension.monomial (k + 1)).comp (gaddisBaseDerivLinear q ℏ)) ∘ₗ
    (OreExtension.leftCoeffLinearEquiv.toLinearMap.restrictScalars ℂ)

@[simp]
theorem gaddisDeltaYLinear_monomial (q ℏ : ℂ) (k : ℕ) (a : Polynomial ℂ) :
    gaddisDeltaYLinear q ℏ (OreExtension.monomial k a) =
      OreExtension.monomial (k + 1) (gaddisBaseDerivLinear q ℏ a) := by
  simp [gaddisDeltaYLinear]

private theorem gaddisDeltaYLinear_monomial_mul (q ℏ : ℂ) (k m : ℕ) (a b : Polynomial ℂ) :
    gaddisDeltaYLinear q ℏ (OreExtension.monomial k a * OreExtension.monomial m b) =
      gaddisSigmaY q (OreExtension.monomial k a) *
        gaddisDeltaYLinear q ℏ (OreExtension.monomial m b) +
      gaddisDeltaYLinear q ℏ (OreExtension.monomial k a) * OreExtension.monomial m b := by
  rw [oreMid_monomial_mul, gaddisDeltaYLinear_monomial, gaddisSigmaY, wessSigmaX_monomial,
    gaddisDeltaYLinear_monomial, gaddisDeltaYLinear_monomial, oreMid_monomial_mul,
    oreMid_monomial_mul, gaddisBaseDerivLinear_mul_invPow]
  have hdeg : k + 1 + m = k + (m + 1) := by omega
  rw [hdeg, ← map_add (OreExtension.monomial (k + (m + 1)))]
  congr 1
  ring

/-- Skew derivation $\delta_{\hat{y}}$ on $\mathbb{C}[\hat{x}][\hat{z};
\sigma_{\hat{z}}, 0]$ satisfying $\delta_{\hat{y}}(\hat{x}) = \hbar\hat{z}$ and
$\delta_{\hat{y}}(\hat{z}) = 0$ (Proposition 1.18 at $p = q$). -/
noncomputable def gaddisDeltaY (q ℏ : ℂ) :
    TauCeti.SigmaDerivation (gaddisSigmaY q) where
  toLinearMap := gaddisDeltaYLinear q ℏ
  leibniz' := leibniz_of_monomial_mul (gaddisSigmaY q) (gaddisDeltaYLinear q ℏ)
    (gaddisDeltaYLinear_monomial_mul q ℏ)
  map_one' := by
    rw [← OreExtension.C_one, ← OreExtension.monomial_zero_left, gaddisDeltaYLinear_monomial,
      ← Polynomial.monomial_zero_one, gaddisBaseDerivLinear_monomial]
    simp

@[simp]
theorem gaddisDeltaY_apply (q ℏ : ℂ) (u : GaddisMidOre q) :
    gaddisDeltaY q ℏ u = gaddisDeltaYLinear q ℏ u := by rfl

/-- Proposition 1.18: $\delta_{\hat{y}}(\hat{x}) = \hbar\hat{z}$. -/
theorem gaddisDeltaY_x (q ℏ : ℂ) :
    gaddisDeltaY q ℏ (OreExtension.C Polynomial.X) = ℏ • OreExtension.X := by
  rw [← OreExtension.monomial_zero_left, gaddisDeltaY_apply, gaddisDeltaYLinear_monomial,
    ← Polynomial.monomial_one_one_eq_X, gaddisBaseDerivLinear_monomial]
  simp [Polynomial.monomial_zero_left, OreExtension.X_eq_monomial, Algebra.smul_def,
    Polynomial.algebraMap_eq]

/-- Proposition 1.18: $\delta_{\hat{y}}(\hat{z}) = 0$. -/
theorem gaddisDeltaY_z (q ℏ : ℂ) :
    gaddisDeltaY q ℏ OreExtension.X = 0 := by
  rw [OreExtension.X_eq_monomial, gaddisDeltaY_apply, gaddisDeltaYLinear_monomial,
    ← Polynomial.monomial_zero_one, gaddisBaseDerivLinear_monomial]
  simp

/-- Iterated Ore extension $\mathbb{C}[\hat{x}][\hat{z}; \sigma_{\hat{z}}, 0][\hat{y};
\sigma_{\hat{y}}, \delta_{\hat{y}}]$ representing Gaddis's $(q,q)$-quantum Heisenberg
enveloping algebra $\mathcal{H}_{q,q}$ (Proposition 1.18). -/
abbrev GaddisOreExtension (q ℏ : ℂ) : Type :=
  TauCeti.OreExtension (gaddisSigmaY q) (gaddisDeltaY q ℏ)

namespace GaddisOreExtension

variable {q ℏ : ℂ}

/-- Generator $\hat{x}$ in `GaddisOreExtension q ℏ`. -/
noncomputable def x : GaddisOreExtension q ℏ := OreExtension.C (OreExtension.C Polynomial.X)

/-- Generator $\hat{y}$ in `GaddisOreExtension q ℏ`. -/
noncomputable def y : GaddisOreExtension q ℏ := OreExtension.X

/-- Generator $\hat{z}$ in `GaddisOreExtension q ℏ`. -/
noncomputable def z : GaddisOreExtension q ℏ := OreExtension.C OreExtension.X

/-- Canonical `ℂ`-algebra homomorphism from `GaddisPQAlgebra q q ℏ` into the iterated Ore
extension `GaddisOreExtension q ℏ` for $q \neq 0$ (Proposition 1.18). -/
noncomputable def ofGaddisPQAlgebra (hq : q ≠ 0) :
    GaddisPQAlgebra q q ℏ →ₐ[ℂ] GaddisOreExtension q ℏ :=
  GaddisPQAlgebra.lift (x (q := q) (ℏ := ℏ)) (y (q := q) (ℏ := ℏ)) (z (q := q) (ℏ := ℏ))
    (by
      have h := OreExtension.X_mul_C (σ := polyScaleAlgHom q⁻¹) (δ := 0) Polynomial.X
      simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at h
      rw [polyScaleAlgHom_X, map_smul, smul_mul_assoc] at h
      have hc := congrArg (OreExtension.C (σ := gaddisSigmaY q) (δ := gaddisDeltaY q ℏ)) h
      simpa [x, z, OreExtension.C_mul] using hc)
    (by
      have h := OreExtension.X_mul_C (σ := gaddisSigmaY q) (δ := gaddisDeltaY q ℏ) OreExtension.X
      rw [gaddisSigmaY_z, gaddisDeltaY_z, map_zero, add_zero, map_smul, smul_mul_assoc] at h
      have hsc := congrArg (fun w => q • w) h
      simpa [y, z, smul_smul, mul_inv_cancel₀ hq] using hsc.symm)
    (by
      have h := OreExtension.X_mul_C (σ := gaddisSigmaY q) (δ := gaddisDeltaY q ℏ)
        (OreExtension.C Polynomial.X)
      rw [gaddisSigmaY_x, gaddisDeltaY_x, map_smul, map_smul, smul_mul_assoc] at h
      rw [y, x, z, h]
      abel)

/-- Inverse `ℂ`-algebra homomorphism from `GaddisOreExtension q ℏ` to `GaddisPQAlgebra q q ℏ`
for $q \neq 0$ (Proposition 1.18). -/
noncomputable def toGaddisPQAlgebra (hq : q ≠ 0) :
    GaddisOreExtension q ℏ →ₐ[ℂ] GaddisPQAlgebra q q ℏ :=
  let mid : GaddisMidOre q →ₐ[ℂ] GaddisPQAlgebra q q ℏ :=
    OreExtension.liftAlgHom (Polynomial.aeval (GaddisPQAlgebra.x (p := q) (q := q) (ℏ := ℏ)))
      GaddisPQAlgebra.z
      (fun a => by
        simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
        exact aeval_polyScale_comm q⁻¹ _ _ (GaddisPQAlgebra.z_mul_x (p := q) (q := q) (ℏ := ℏ)) a)
  OreExtension.liftAlgHom mid GaddisPQAlgebra.y
    (oreMid_skew_comm mid GaddisPQAlgebra.y
      (by
        rw [gaddisSigmaY_x, gaddisDeltaY_x, map_smul, map_smul]
        have hmidX : mid (OreExtension.C Polynomial.X) = GaddisPQAlgebra.x := by simp [mid]
        have hmidZ : mid OreExtension.X = GaddisPQAlgebra.z := by simp [mid]
        rw [hmidX, hmidZ, smul_mul_assoc]
        exact GaddisPQAlgebra.y_mul_x (p := q) (q := q) (ℏ := ℏ))
      (by
        rw [gaddisSigmaY_z, gaddisDeltaY_z, map_smul, map_zero, add_zero]
        have hmidZ : mid OreExtension.X = GaddisPQAlgebra.z := by simp [mid]
        rw [hmidZ, smul_mul_assoc]
        exact GaddisPQAlgebra.y_mul_z (p := q) (q := q) (ℏ := ℏ) hq))

/-- Proposition 1.18 (at $p = q$): canonical `ℂ`-algebra isomorphism
`GaddisPQAlgebra q q ℏ ≃ₐ[ℂ] GaddisOreExtension q ℏ` for $q \neq 0$. -/
noncomputable def equivGaddisPQAlgebra (hq : q ≠ 0) :
    GaddisPQAlgebra q q ℏ ≃ₐ[ℂ] GaddisOreExtension q ℏ :=
  AlgEquiv.ofAlgHom (ofGaddisPQAlgebra hq) (toGaddisPQAlgebra hq)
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
          simp [ofGaddisPQAlgebra, toGaddisPQAlgebra, x]
        · simp [ofGaddisPQAlgebra, toGaddisPQAlgebra, z]
      · simp [ofGaddisPQAlgebra, toGaddisPQAlgebra, y])
    (by
      apply GaddisPQAlgebra.algHom_ext <;>
        simp [ofGaddisPQAlgebra, toGaddisPQAlgebra, x, y, z])

/-- Nontriviality ($1 \neq 0$) of Gaddis's quantum Heisenberg enveloping algebra
`GaddisPQAlgebra q q ℏ` for every $q \neq 0$ and $\hbar \in \mathbb{C}$, proved via the
iterated Ore extension representation. -/
theorem nontrivial_gaddisPQAlgebra {q ℏ : ℂ} (hq : q ≠ 0) :
    Nontrivial (GaddisPQAlgebra q q ℏ) :=
  RingHom.domain_nontrivial (ofGaddisPQAlgebra (q := q) (ℏ := ℏ) hq).toRingHom

/-- Counterexample / obstruction for Proposition 1.18 (lines 459–466) when $p \neq q$ and
$\hbar \neq 0$: for any endomorphism $\sigma_{\hat{y}}$ on `GaddisMidOre q` satisfying
$\sigma_{\hat{y}}(\hat{x}) = q\hat{x}$ and $\sigma_{\hat{y}}(\hat{z}) = p^{-1}\hat{z}$, no
skew derivation $\delta_{\hat{y}} : \mathrm{SigmaDerivation}\ \sigma_{\hat{y}}$ can satisfy
$\delta_{\hat{y}}(\hat{x}) = \hbar\hat{z}$ and $\delta_{\hat{y}}(\hat{z}) = 0$. -/
theorem counterexample_prop1_18_no_sigmaDeriv {p q ℏ : ℂ}
    (hpq : p ≠ q) (hℏ : ℏ ≠ 0)
    (σ : GaddisMidOre q →ₐ[ℂ] GaddisMidOre q)
    (hσz : σ OreExtension.X = p⁻¹ • OreExtension.X)
    (δ : TauCeti.SigmaDerivation σ)
    (hδx : δ (OreExtension.C Polynomial.X) = ℏ • OreExtension.X)
    (hδz : δ OreExtension.X = 0) : False := by
  have hrel : (OreExtension.X : GaddisMidOre q) * OreExtension.C Polynomial.X =
      q⁻¹ • (OreExtension.C Polynomial.X * OreExtension.X) := by
    rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
      polyScaleAlgHom_X, map_smul, smul_mul_assoc]
  have hδ := congrArg δ hrel
  rw [SigmaDerivation.leibniz, map_smul, SigmaDerivation.leibniz, hσz, hδx, hδz,
    zero_mul, add_zero, mul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_smul] at hδ
  have hc := congrArg (fun u => (OreExtension.coeff u 2).coeff 0) hδ
  rw [← sq, OreExtension.X_pow_eq_monomial] at hc
  simp only [OreExtension.coeff_smul, OreExtension.coeff_monomial, ↓reduceIte,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul, mul_one] at hc
  have hinv : p⁻¹ = q⁻¹ := mul_right_cancel₀ hℏ hc
  exact hpq (inv_injective hinv)

end GaddisOreExtension

end Papers.arxiv_2506_04248
