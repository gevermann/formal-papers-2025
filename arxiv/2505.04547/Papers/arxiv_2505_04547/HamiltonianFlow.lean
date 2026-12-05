module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Darboux.Basis
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hamiltonian Equations, Taylor Expansions Along Flows, and Formal Fourier Poisson Algebra

Formalizes Section 2 of Jacob Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via
decorated trees* (`arXiv:2505.04547v1`), together with the graded formal multivariate power-series
Poisson algebra underlying the PDE Birkhoff normal form reduction, under standard Lean axioms.

## Main declarations

* `symplecticForm_exists_darboux_and_even_finrank`: existence of canonical Darboux coordinates and
  even phase-space dimension for a finite-dimensional symplectic vector space.
* `iteratedBracket`, `banachHamiltonianVectorField`, `banachPoissonBracket`,
  `banach_hamiltonian_taylor_expansion`, `hamiltonian_taylor_expansion`,
  `hamiltonian_taylor_literal_remainder_counterexample`: iterated Poisson brackets, Banach and
  symplectic Hamiltonian Taylor expansions with integral remainder, and a counterexample to the
  shifted `(1 - s)^(N + 1) / (N + 1)!` remainder kernel.
* `Freq`, `FourierVar`, `FourierSeries`, `monomialDeg`, `netMomentum`, `monomialPhase`,
  `homogPart`, `truncDeg`: formal Fourier power series with degree, momentum, and phase gradings.
* `fourierPoissonBracket`, `canonicalPoissonBracket`: formal Poisson brackets with finiteness of
  frequency sums on momentum-conserving series, skew-symmetry, bilinearity, and grading laws.

## Source correspondence

* Section 2, Remark (`Birkhoff_paper.tex:819-821`) —
  `symplecticForm_exists_darboux_and_even_finrank`.
* Section 2, Definition (`\label{def:poisson-brackets}`, `Birkhoff_paper.tex:827-830`) —
  `banachPoissonBracket`, `fourierPoissonBracket`, `canonicalPoissonBracket`.
* Section 2, Definition (`Birkhoff_paper.tex:844-853`) and Notation (`Birkhoff_paper.tex:854-860`) —
  `iteratedBracket`, `banach_hamiltonian_taylor_expansion`, `hamiltonian_taylor_expansion`.

## Formalization Notes

* Section 2, Definition (`\label{def:poisson-brackets}`, `Birkhoff_paper.tex:829`) defines `{f, g}`
  with a leading factor `i` (`canonicalPoissonBracket`), whereas the explicit calculation in
  `Birkhoff_paper.tex:978` and Sections 3–4 omit that factor (`fourierPoissonBracket`); see
  `canonicalPoissonBracket_nlsH0_counterexample` in `ErrataWitnesses.lean` and
  `README.md#formalization-notes`.
* In Section 2 (`Birkhoff_paper.tex:847-852`), the integral remainder after truncating at order `N`
  is written with `(1 - s)^(n + 1) / (n + 1)!` rather than `(1 - s)^N / N!`; see
  `hamiltonian_taylor_literal_remainder_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators Interval

/-! ### Part 1: Darboux Evenness, Iterated Brackets, and Symplectic Taylor Expansion -/

/-- Any finite-dimensional symplectic vector space admits a canonical Darboux basis and therefore
has even real dimension. -/
theorem symplecticForm_exists_darboux_and_even_finrank {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) :
    (∃ (n : ℕ) (b : Module.Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b) ∧
      Even (Module.finrank ℝ V) := by
  obtain ⟨n, b, hb⟩ := ω.exists_isDarbouxBasis
  refine ⟨⟨n, b, hb⟩, ⟨n, ?_⟩⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Right-nested iterated binary bracket `{{…{X, Y}, …}, Y}` of depth `n`. -/
def iteratedBracket {α : Type*} (B : α → α → α) (X Y : α) : ℕ → α
  | 0 => X
  | n + 1 => B (iteratedBracket B X Y n) Y

@[simp] theorem iteratedBracket_zero {α : Type*} (B : α → α → α) (X Y : α) :
    iteratedBracket B X Y 0 = X := by rfl

@[simp] theorem iteratedBracket_succ {α : Type*} (B : α → α → α) (X Y : α) (n : ℕ) :
    iteratedBracket B X Y (n + 1) = B (iteratedBracket B X Y n) Y := by rfl

/-- Depth-one specialization `iteratedBracket B X Y 1 = B X Y`. -/
theorem iteratedBracket_one {α : Type*} (B : α → α → α) (X Y : α) :
    iteratedBracket B X Y 1 = B X Y := by rfl

/-- Hamiltonian vector field on a normed space associated to `ω` via `ι_{X_H} ω = dH`. -/
noncomputable def banachHamiltonianVectorField {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ω : V →L[ℝ] V →L[ℝ] ℝ) (H : V → ℝ) (x : V) : V :=
  ω.inverse (fderiv ℝ H x)

/-- Definitional equation for `banachHamiltonianVectorField`. -/
theorem banachHamiltonianVectorField_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (H : V → ℝ) (x : V) :
    banachHamiltonianVectorField ω H x = ω.inverse (fderiv ℝ H x) := by rfl

/-- Defining symplectic duality relation `ω(X_H(x), v) = dH(x)(v)` when `ω` is invertible. -/
theorem banachHamiltonianVectorField_spec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : V →L[ℝ] V →L[ℝ] ℝ} (hω : ω.IsInvertible) (H : V → ℝ) (x v : V) :
    ω (banachHamiltonianVectorField ω H x) v = fderiv ℝ H x v :=
  congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (hω.self_apply_inverse (fderiv ℝ H x))

/-- Poisson bracket `{F, G} = ω(X_F, X_G)` on a normed space with continuous bilinear form `ω`. -/
noncomputable def banachPoissonBracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (F G : V → ℝ) (x : V) : ℝ :=
  ω (banachHamiltonianVectorField ω F x) (banachHamiltonianVectorField ω G x)

/-- Definitional equation for `banachPoissonBracket`. -/
theorem banachPoissonBracket_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (F G : V → ℝ) (x : V) :
    banachPoissonBracket ω F G x =
      ω (banachHamiltonianVectorField ω F x) (banachHamiltonianVectorField ω G x) := by rfl

/-- Directional-derivative representation `{g, F}(x) = dg(x)(X_F(x))` on a Banach phase space. -/
theorem banachPoissonBracket_eq_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : V →L[ℝ] V →L[ℝ] ℝ} (hω : ω.IsInvertible) (g F : V → ℝ) (x : V) :
    banachPoissonBracket ω g F x = fderiv ℝ g x (banachHamiltonianVectorField ω F x) :=
  banachHamiltonianVectorField_spec hω g x (banachHamiltonianVectorField ω F x)

/-- Time derivative of an observable `h` along a Banach Hamiltonian trajectory generated by `F`. -/
theorem hasDerivAt_comp_banach_hamiltonian_flow {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ω : V →L[ℝ] V →L[ℝ] ℝ} (hω : ω.IsInvertible) {F h : V → ℝ}
    {γ : ℝ → V} {s : ℝ} (hγ : HasDerivAt γ (banachHamiltonianVectorField ω F (γ s)) s)
    (hh : DifferentiableAt ℝ h (γ s)) :
    HasDerivAt (fun t ↦ h (γ t)) (banachPoissonBracket ω h F (γ s)) s := by
  rw [banachPoissonBracket_eq_fderiv hω]; exact hh.hasFDerivAt.comp_hasDerivAt s hγ

/-- Conservation of energy `d/dt H(γ(t)) = 0` along a trajectory of `X_H` for alternating `ω`. -/
theorem hasDerivAt_banach_energy_conservation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ω : V →L[ℝ] V →L[ℝ] ℝ} (hω : ω.IsInvertible) (halt : ∀ v, ω v v = 0)
    {H : V → ℝ} {γ : ℝ → V} {s : ℝ}
    (hγ : HasDerivAt γ (banachHamiltonianVectorField ω H (γ s)) s)
    (hH : DifferentiableAt ℝ H (γ s)) : HasDerivAt (fun t ↦ H (γ t)) 0 s := by
  have hd := hasDerivAt_comp_banach_hamiltonian_flow hω hγ hH
  rwa [banachPoissonBracket_def, halt] at hd

/-- Iterated Poisson bracket `{g, F}^n` on a normed space with form `ω`. -/
noncomputable def banachIteratedBracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (g F : V → ℝ) (n : ℕ) : V → ℝ :=
  iteratedBracket (banachPoissonBracket ω) g F n

@[simp] theorem banachIteratedBracket_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (g F : V → ℝ) : banachIteratedBracket ω g F 0 = g := by rfl

@[simp] theorem banachIteratedBracket_succ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (g F : V → ℝ) (n : ℕ) : banachIteratedBracket ω g F (n + 1) =
      banachPoissonBracket ω (banachIteratedBracket ω g F n) F := by rfl

/-- Integral remainder `∫₀¹ ((1 - s)^N / N!) {g, F}^{N+1}(γ(s)) ds` on a normed space. -/
noncomputable def banachTaylorRemainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    ((1 - s) ^ N / (N.factorial : ℝ)) * banachIteratedBracket ω g F (N + 1) (γ s)

/-- Definitional equation for `banachTaylorRemainder`. -/
theorem banachTaylorRemainder_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ) :
    banachTaylorRemainder ω g F γ N = ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ N / (N.factorial : ℝ)) * banachIteratedBracket ω g F (N + 1) (γ s) := by rfl

private lemma taylor_integral_zero_one (N : ℕ) (φ : ℕ → ℝ → ℝ)
    (hd : ∀ k ≤ N, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (φ k) (φ (k + 1) s) s)
    (hc : ContinuousOn (φ (N + 1)) (Set.Icc 0 1)) :
    φ 0 1 = φ 0 0 + (∑ k ∈ Finset.Icc 1 N, φ k 0 / (k.factorial : ℝ)) +
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * φ (N + 1) s := by
  have hsum : ∀ M, (∑ k ∈ Finset.range (M + 1), φ k 0 / (k.factorial : ℝ)) =
      φ 0 0 + ∑ k ∈ Finset.Icc 1 M, φ k 0 / (k.factorial : ℝ) := fun M ↦ by
    have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← hsum N]
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  induction N with
  | zero =>
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hd 0 (le_refl 0) s (hu ▸ hs)) (hu.symm ▸ hc).intervalIntegrable
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, one_mul] at hftc ⊢; linarith
  | succ n ih =>
    have hcn1 : ContinuousOn (φ (n + 1)) (Set.Icc 0 1) :=
      fun s hs ↦ (hd (n + 1) (le_refl _) s hs).continuousAt.continuousWithinAt
    rw [ih (fun k hk s hs ↦ hd k (Nat.le_succ_of_le hk) s hs) hcn1,
      Finset.sum_range_succ (n := n + 1), add_assoc]; congr 1
    let u : ℝ → ℝ := fun s ↦ -((1 - s) ^ (n + 1) / ((n + 1).factorial : ℝ))
    let u' : ℝ → ℝ := fun s ↦ (1 - s) ^ n / (n.factorial : ℝ)
    have hu_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' s) s := by
      intro s _
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      convert ((h1.pow (n + 1)).div_const (((n + 1).factorial : ℝ))).neg using 1
      · rfl
      · dsimp only [u', Function.comp_def, Pi.sub_apply, id_eq]
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [show -(((n + 1 : ℕ) : ℝ) * (1 - s) ^ n * (0 - 1) /
            (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))) =
          (((n + 1 : ℕ) : ℝ) * (1 - s) ^ n) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) by ring,
          mul_div_mul_left _ _ hne]
    have hu'_i : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (((continuous_const.sub continuous_id).pow n).div_const _).continuousOn.intervalIntegrable
    have hv'_i : IntervalIntegrable (φ (n + 1 + 1)) MeasureTheory.volume 0 1 :=
      (hu.symm ▸ hc).intervalIntegrable
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu_d
      (fun s hs ↦ hd (n + 1) (le_refl _) s (hu ▸ hs)) hu'_i hv'_i
    rw [intervalIntegral.integral_add (hu'_i.mul_continuousOn (hu.symm ▸ hcn1))
      (hv'_i.continuousOn_mul (fun s hs ↦ (hu_d s hs).continuousAt.continuousWithinAt))] at hibp
    have hneg : ∫ s in (0 : ℝ)..1, u s * φ (n + 1 + 1) s = -∫ s in (0 : ℝ)..1,
        ((1 - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) * φ (n + 1 + 1) s := by
      simp only [u, neg_mul, intervalIntegral.integral_neg]
    have hu1 : u 1 = 0 := by simp [u]
    have hu0 : u 0 = -(1 / ((n + 1).factorial : ℝ)) := by simp [u]
    rw [hu1, zero_mul, zero_sub, hu0, hneg] at hibp; dsimp only [u'] at hibp
    rw [show -(-(1 / ((n + 1).factorial : ℝ)) * φ (n + 1) 0) =
      φ (n + 1) 0 / ((n + 1).factorial : ℝ) by ring] at hibp; linarith

/-- Exact Taylor expansion of `g` at time `1` along a Banach Hamiltonian trajectory of `F` in terms
of iterated Poisson brackets and integral remainder `banachTaylorRemainder`. -/
theorem banach_hamiltonian_taylor_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : V →L[ℝ] V →L[ℝ] ℝ} (hω : ω.IsInvertible) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ)
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (banachHamiltonianVectorField ω F (γ s)) s)
    (hg : ∀ k ≤ N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (banachIteratedBracket ω g F k) (γ s))
    (hcont : ContinuousOn (fun s ↦ banachIteratedBracket ω g F (N + 1) (γ s)) (Set.Icc 0 1)) :
    g (γ 1) = g (γ 0) +
      (∑ n ∈ Finset.Icc 1 N, banachIteratedBracket ω g F n (γ 0) / (n.factorial : ℝ)) +
      banachTaylorRemainder ω g F γ N :=
  taylor_integral_zero_one N (fun k s ↦ banachIteratedBracket ω g F k (γ s))
    (fun k hk s hs ↦ hasDerivAt_comp_banach_hamiltonian_flow hω (hγ s hs) (hg k hk s hs)) hcont

/-- Iterated Poisson bracket `{g, F}^n` for a `TauCeti.SymplecticForm`. -/
noncomputable def symplecticIteratedBracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (n : ℕ) : V → ℝ :=
  iteratedBracket ω.poissonBracket g F n

/-- Definitional equation for `symplecticIteratedBracket`. -/
theorem symplecticIteratedBracket_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (n : ℕ) :
    symplecticIteratedBracket ω g F n = iteratedBracket ω.poissonBracket g F n := by rfl

/-- Truncated Hamiltonian Taylor polynomial `g(x) + ∑_{n=1}^N {g, F}^n(x) / n!`. -/
noncomputable def hamiltonianTaylorPoly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (N : ℕ) (x : V) : ℝ :=
  g x + ∑ n ∈ Finset.Icc 1 N, symplecticIteratedBracket ω g F n x / (n.factorial : ℝ)

/-- Definitional equation for `hamiltonianTaylorPoly`. -/
theorem hamiltonianTaylorPoly_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (N : ℕ) (x : V) :
    hamiltonianTaylorPoly ω g F N x =
      g x + ∑ n ∈ Finset.Icc 1 N, symplecticIteratedBracket ω g F n x / (n.factorial : ℝ) := by
  rfl

/-- Integral remainder for `TauCeti.SymplecticForm` along a trajectory `γ`. -/
noncomputable def hamiltonianTaylorRemainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ) :
    ℝ := ∫ s in (0 : ℝ)..1,
  ((1 - s) ^ N / (N.factorial : ℝ)) * symplecticIteratedBracket ω g F (N + 1) (γ s)

/-- Definitional equation for `hamiltonianTaylorRemainder`. -/
theorem hamiltonianTaylorRemainder_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ) :
    hamiltonianTaylorRemainder ω g F γ N = ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ N / (N.factorial : ℝ)) * symplecticIteratedBracket ω g F (N + 1) (γ s) := by rfl

/-- Time derivative of `h` along a Hamiltonian flow of `ω : TauCeti.SymplecticForm V`. -/
theorem hasDerivAt_comp_hamiltonian_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F h : V → ℝ} {γ : ℝ → V} {s : ℝ}
    (hγ : HasDerivAt γ (ω.hamiltonianVectorField F (γ s)) s)
    (hh : DifferentiableAt ℝ h (γ s)) :
    HasDerivAt (fun t ↦ h (γ t)) (ω.poissonBracket h F (γ s)) s := by
  rw [ω.poissonBracket_eq_fderiv]; exact hh.hasFDerivAt.comp_hasDerivAt s hγ

/-- Exact Taylor expansion along the flow of `F` for a `TauCeti.SymplecticForm`. -/
theorem hamiltonian_taylor_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) (g F : V → ℝ) (γ : ℝ → V) (N : ℕ)
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (ω.hamiltonianVectorField F (γ s)) s)
    (hg : ∀ k ≤ N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (symplecticIteratedBracket ω g F k) (γ s))
    (hcont : ContinuousOn (fun s ↦ symplecticIteratedBracket ω g F (N + 1) (γ s))
      (Set.Icc 0 1)) :
    g (γ 1) = g (γ 0) +
      (∑ n ∈ Finset.Icc 1 N, symplecticIteratedBracket ω g F n (γ 0) / (n.factorial : ℝ)) +
      hamiltonianTaylorRemainder ω g F γ N :=
  taylor_integral_zero_one N (fun k s ↦ symplecticIteratedBracket ω g F k (γ s))
    (fun k hk s hs ↦ hasDerivAt_comp_hamiltonian_flow ω (hγ s hs) (hg k hk s hs)) hcont

/-- Counterexample on `(ℝ × ℝ, dq ∧ dp)` with `g(q, p) = p²`, `F(q, p) = q`, `γ(s) = (0, -s)`,
and `N = 1` showing the shifted `(1 - s)^(N + 1) / (N + 1)!` kernel gives `1 / 3 ≠ 1`. -/
theorem hamiltonian_taylor_literal_remainder_counterexample :
    let ω : TauCeti.SymplecticForm (ℝ × ℝ) := TauCeti.stdSymplecticForm
    let g : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ 2
    let F : ℝ × ℝ → ℝ := Prod.fst
    let γ : ℝ → ℝ × ℝ := fun s ↦ (0, -s)
    (∀ s : ℝ, HasDerivAt γ (ω.hamiltonianVectorField F (γ s)) s) ∧
      g (γ 1) - hamiltonianTaylorPoly ω g F 1 (γ 0) = 1 ∧
      (∫ s in (0 : ℝ)..1, ((1 - s) ^ (1 + 1) / ((1 + 1).factorial : ℝ)) *
        symplecticIteratedBracket ω g F (1 + 1) (γ s)) = 1 / 3 ∧
      g (γ 1) ≠ hamiltonianTaylorPoly ω g F 1 (γ 0) +
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ (1 + 1) / ((1 + 1).factorial : ℝ)) *
          symplecticIteratedBracket ω g F (1 + 1) (γ s) := by
  intro ω g F γ
  have hXF : ∀ x : ℝ × ℝ, ω.hamiltonianVectorField F x = (0, -1) := fun x ↦ by
    symm; rw [ω.eq_hamiltonianVectorField_iff]; intro v
    change ω (0, -1) v = fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) x v
    rw [((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).fderiv,
      TauCeti.stdSymplecticForm_apply]; simp
  have hpb1 : ω.poissonBracket g F = fun z ↦ -2 * z.2 := by
    ext z; rw [ω.poissonBracket_eq_fderiv, hXF]
    have hg' := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z))
    rw [show g = ((ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ) *
      (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ)) by ext w; exact sq w.2, hg'.fderiv]; simp; ring
  have hpb2 : symplecticIteratedBracket ω g F 2 = fun _ ↦ 2 := by
    ext z; simp only [symplecticIteratedBracket_def, iteratedBracket_succ, iteratedBracket_zero,
      hpb1, ω.poissonBracket_eq_fderiv, hXF]
    change fderiv ℝ (fun y : ℝ × ℝ ↦ (-2 : ℝ) * ContinuousLinearMap.snd ℝ ℝ ℝ y) z (0, -1) = 2
    rw [((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (-2)).fderiv]; simp
  have hint : (∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 / 2) * (2 : ℝ)) = 1 / 3 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 3 / 3)) (((1 - s) ^ 2 / 2) * 2) s := by
      intro s _
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      convert ((h1.pow 3).div_const (3 : ℝ)).neg using 1
      · rfl
      · dsimp only [Function.comp_def, Pi.sub_apply, id_eq]; ring
    have hi : IntervalIntegrable (fun s : ℝ ↦ ((1 - s) ^ 2 / 2) * 2) MeasureTheory.volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2 |>.div_const 2).mul
        continuous_const).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; norm_num
  have hpoly : hamiltonianTaylorPoly ω g F 1 (γ 0) = 0 := by
    rw [hamiltonianTaylorPoly_def]; simp [symplecticIteratedBracket_def, hpb1, g, γ]
  refine ⟨fun s ↦ hXF (γ s) ▸ (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s).neg,
    by rw [hpoly]; simp [g, γ],
    by simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, hpb2, hint], ?_⟩
  rw [hpoly]; simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, hpb2, hint]; simp [g, γ]

/-! ### Part 2: Frequency Lattice and Formal Fourier Series Gradings -/

/-- Integer spatial frequency lattice `ℤ^d`. -/
abbrev Freq (d : ℕ) : Type := Fin d → ℤ

/-- Squared Euclidean norm `|k|² = ∑ᵢ kᵢ²` of a spatial frequency `k ∈ ℤ^d`. -/
def freqNormSq {d : ℕ} (k : Freq d) : ℤ := ∑ i : Fin d, (k i) ^ 2

/-- Definitional equation for `freqNormSq`. -/
theorem freqNormSq_def {d : ℕ} (k : Freq d) : freqNormSq k = ∑ i : Fin d, (k i) ^ 2 := by rfl

@[simp] theorem freqNormSq_zero {d : ℕ} : freqNormSq (0 : Freq d) = 0 := by simp [freqNormSq]

@[simp] theorem freqNormSq_neg {d : ℕ} (k : Freq d) : freqNormSq (-k) = freqNormSq k := by
  simp [freqNormSq]

/-- Nonnegativity of `freqNormSq k`. -/
theorem freqNormSq_nonneg {d : ℕ} (k : Freq d) : 0 ≤ freqNormSq k :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (k i)

/-- Formal Fourier variables: `.inl k` represents `u_k` and `.inr k` represents `ū_k`. -/
abbrev FourierVar (d : ℕ) : Type := Freq d ⊕ Freq d

/-- Formal multivariate power series in the Fourier variables `(u_k, ū_k)` over `ℂ`. -/
abbrev FourierSeries (d : ℕ) : Type := MvPowerSeries (FourierVar d) ℂ

/-- Total monomial degree on `FourierVar d →₀ ℕ`. -/
noncomputable def monomialDeg {d : ℕ} : (FourierVar d →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℕ

@[simp] theorem monomialDeg_single {d : ℕ} (v : FourierVar d) (c : ℕ) :
    monomialDeg (Finsupp.single v c) = c := by simp [monomialDeg]

/-- Explicit `Finsupp.sum` formula for `monomialDeg`. -/
theorem monomialDeg_eq_sum {d : ℕ} (m : FourierVar d →₀ ℕ) :
    monomialDeg m = m.sum (fun _ c ↦ c) := by rfl

/-- Each individual variable exponent `m v` is bounded by `monomialDeg m`. -/
theorem apply_le_monomialDeg {d : ℕ} (m : FourierVar d →₀ ℕ) (v : FourierVar d) :
    m v ≤ monomialDeg m := by
  classical
  by_cases hv : v ∈ m.support
  · rw [monomialDeg_eq_sum, Finsupp.sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
  · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _

/-- Net spatial momentum `∑ c_k k - ∑ c̄_k k` of a Fourier monomial. -/
noncomputable def netMomentum {d : ℕ} : (FourierVar d →₀ ℕ) →+ Freq d :=
  Finsupp.liftAddHom fun
    | .inl k => { toFun := fun c ↦ (c : ℤ) • k, map_zero' := by simp,
                  map_add' := fun a b ↦ by push_cast; exact add_smul (a : ℤ) (b : ℤ) k }
    | .inr k => { toFun := fun c ↦ -((c : ℤ) • k), map_zero' := by simp,
                  map_add' := fun a b ↦ by push_cast; rw [add_smul, neg_add] }

@[simp] theorem netMomentum_single_inl {d : ℕ} (k : Freq d) (c : ℕ) :
    netMomentum (Finsupp.single (.inl k) c) = (c : ℤ) • k := by simp [netMomentum]
@[simp] theorem netMomentum_single_inr {d : ℕ} (k : Freq d) (c : ℕ) :
    netMomentum (Finsupp.single (.inr k) c) = -((c : ℤ) • k) := by simp [netMomentum]

/-- Quadratic dispersion phase `∑ c_k |k|² - ∑ c̄_k |k|²` of a Fourier monomial. -/
noncomputable def monomialPhase {d : ℕ} : (FourierVar d →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun
    | .inl k => { toFun := fun c ↦ (c : ℤ) * freqNormSq k, map_zero' := by simp,
                  map_add' := fun _ _ ↦ by push_cast; ring }
    | .inr k => { toFun := fun c ↦ -((c : ℤ) * freqNormSq k), map_zero' := by simp,
                  map_add' := fun _ _ ↦ by push_cast; ring }

@[simp] theorem monomialPhase_single_inl {d : ℕ} (k : Freq d) (c : ℕ) :
    monomialPhase (Finsupp.single (.inl k) c) = (c : ℤ) * freqNormSq k := by simp [monomialPhase]
@[simp] theorem monomialPhase_single_inr {d : ℕ} (k : Freq d) (c : ℕ) :
    monomialPhase (Finsupp.single (.inr k) c) = -((c : ℤ) * freqNormSq k) := by
  simp [monomialPhase]

/-- Explicit `Finsupp.sum` expansion of `monomialPhase`. -/
theorem monomialPhase_eq_sum {d : ℕ} (m : FourierVar d →₀ ℕ) :
    monomialPhase m = m.sum (fun v c ↦ match v with
      | .inl k => (c : ℤ) * freqNormSq k
      | .inr k => -((c : ℤ) * freqNormSq k)) := by
  rw [monomialPhase, Finsupp.liftAddHom_apply]
  exact Finsupp.sum_congr fun v _ ↦ by cases v <;> rfl

/-- Momentum-conservation predicate on `FourierSeries d`. -/
def IsMomentumConserving {d : ℕ} (f : FourierSeries d) : Prop :=
  ∀ m, MvPowerSeries.coeff m f ≠ 0 → netMomentum m = 0

/-- Homogeneity of total polynomial degree `r` on `FourierSeries d`. -/
def IsHomogeneousOfDeg {d : ℕ} (r : ℕ) (f : FourierSeries d) : Prop :=
  ∀ m, MvPowerSeries.coeff m f ≠ 0 → monomialDeg m = r

/-- Support in total polynomial degrees at least `r`. -/
def IsSupportedFromDeg {d : ℕ} (r : ℕ) (f : FourierSeries d) : Prop :=
  ∀ m, MvPowerSeries.coeff m f ≠ 0 → r ≤ monomialDeg m

/-- Bounded polynomial degree predicate on `FourierSeries d`. -/
def IsBoundedDeg {d : ℕ} (D : ℕ) (f : FourierSeries d) : Prop :=
  ∀ m, MvPowerSeries.coeff m f ≠ 0 → monomialDeg m ≤ D

@[simp] theorem isMomentumConserving_iff {d : ℕ} (f : FourierSeries d) :
    IsMomentumConserving f ↔ ∀ m, MvPowerSeries.coeff m f ≠ 0 → netMomentum m = 0 := by rfl
@[simp] theorem isHomogeneousOfDeg_iff {d : ℕ} (r : ℕ) (f : FourierSeries d) :
    IsHomogeneousOfDeg r f ↔ ∀ m, MvPowerSeries.coeff m f ≠ 0 → monomialDeg m = r := by rfl
@[simp] theorem isSupportedFromDeg_iff {d : ℕ} (r : ℕ) (f : FourierSeries d) :
    IsSupportedFromDeg r f ↔ ∀ m, MvPowerSeries.coeff m f ≠ 0 → r ≤ monomialDeg m := by rfl
@[simp] theorem isBoundedDeg_iff {d : ℕ} (D : ℕ) (f : FourierSeries d) :
    IsBoundedDeg D f ↔ ∀ m, MvPowerSeries.coeff m f ≠ 0 → monomialDeg m ≤ D := by rfl

private lemma cpred_zero {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} :
    ∀ m, MvPowerSeries.coeff m (0 : FourierSeries d) ≠ 0 → P m :=
  fun _ h ↦ absurd (MvPowerSeries.coeff_zero _) h

private lemma cpred_add {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} {f g : FourierSeries d}
    (hf : ∀ m, MvPowerSeries.coeff m f ≠ 0 → P m) (hg : ∀ m, MvPowerSeries.coeff m g ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (f + g) ≠ 0 → P m := fun m hm ↦ by
  by_cases h1 : MvPowerSeries.coeff m f = 0
  · exact hg m fun h2 ↦ hm (by simp [h1, h2])
  · exact hf m h1

private lemma cpred_neg {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} {f : FourierSeries d}
    (hf : ∀ m, MvPowerSeries.coeff m f ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (-f) ≠ 0 → P m := fun m hm ↦ hf m (by simpa using hm)

private lemma cpred_sub {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} {f g : FourierSeries d}
    (hf : ∀ m, MvPowerSeries.coeff m f ≠ 0 → P m) (hg : ∀ m, MvPowerSeries.coeff m g ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (f - g) ≠ 0 → P m :=
  sub_eq_add_neg f g ▸ cpred_add hf (cpred_neg hg)

private lemma cpred_smul {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} (c : ℂ) {f : FourierSeries d}
    (hf : ∀ m, MvPowerSeries.coeff m f ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (c • f) ≠ 0 → P m :=
  fun m hm ↦ hf m (right_ne_zero_of_mul (by simpa using hm))

private lemma cpred_sum {d : ℕ} {P : (FourierVar d →₀ ℕ) → Prop} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) (hF : ∀ i ∈ s, ∀ m, MvPowerSeries.coeff m (F i) ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (∑ i ∈ s, F i) ≠ 0 → P m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cpred_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cpred_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Zero series is momentum-conserving. -/
theorem isMomentumConserving_zero {d : ℕ} : IsMomentumConserving (0 : FourierSeries d) :=
  cpred_zero
/-- Sum of momentum-conserving series is momentum-conserving. -/
theorem isMomentumConserving_add {d : ℕ} {f g : FourierSeries d} (hf : IsMomentumConserving f)
    (hg : IsMomentumConserving g) : IsMomentumConserving (f + g) := cpred_add hf hg
/-- Negation preserves momentum conservation. -/
theorem isMomentumConserving_neg {d : ℕ} {f : FourierSeries d} (hf : IsMomentumConserving f) :
    IsMomentumConserving (-f) := cpred_neg hf
/-- Subtraction preserves momentum conservation. -/
theorem isMomentumConserving_sub {d : ℕ} {f g : FourierSeries d} (hf : IsMomentumConserving f)
    (hg : IsMomentumConserving g) : IsMomentumConserving (f - g) := cpred_sub hf hg
/-- Complex scalar multiplication preserves momentum conservation. -/
theorem isMomentumConserving_smul {d : ℕ} (c : ℂ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (c • f) := cpred_smul c hf
/-- Finite sums preserve momentum conservation. -/
theorem isMomentumConserving_sum {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d)
    (hF : ∀ i ∈ s, IsMomentumConserving (F i)) : IsMomentumConserving (∑ i ∈ s, F i) :=
  cpred_sum s F hF

/-- Zero series is homogeneous of any degree `r`. -/
theorem isHomogeneousOfDeg_zero {d : ℕ} (r : ℕ) : IsHomogeneousOfDeg r (0 : FourierSeries d) :=
  cpred_zero
/-- Addition preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_add {d : ℕ} {r : ℕ} {f g : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) (hg : IsHomogeneousOfDeg r g) : IsHomogeneousOfDeg r (f + g) :=
  cpred_add hf hg
/-- Negation preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_neg {d : ℕ} {r : ℕ} {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsHomogeneousOfDeg r (-f) := cpred_neg hf
/-- Subtraction preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_sub {d : ℕ} {r : ℕ} {f g : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) (hg : IsHomogeneousOfDeg r g) : IsHomogeneousOfDeg r (f - g) :=
  cpred_sub hf hg
/-- Scalar multiplication preserves homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_smul {d : ℕ} {r : ℕ} (c : ℂ) {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsHomogeneousOfDeg r (c • f) := cpred_smul c hf
/-- Finite sums preserve homogeneity of degree `r`. -/
theorem isHomogeneousOfDeg_sum {d : ℕ} {r : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) (hF : ∀ i ∈ s, IsHomogeneousOfDeg r (F i)) :
    IsHomogeneousOfDeg r (∑ i ∈ s, F i) := cpred_sum s F hF

/-- Zero series is supported from any degree `r`. -/
theorem isSupportedFromDeg_zero {d : ℕ} (r : ℕ) : IsSupportedFromDeg r (0 : FourierSeries d) :=
  cpred_zero
/-- Monotonicity of `IsSupportedFromDeg` in the lower degree bound. -/
theorem isSupportedFromDeg_mono {d : ℕ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {f : FourierSeries d}
    (hf : IsSupportedFromDeg r₂ f) : IsSupportedFromDeg r₁ f := fun m hm ↦ le_trans h (hf m hm)
/-- A homogeneous series of degree `r ≥ r₀` is supported from degree `r₀`. -/
theorem isSupportedFromDeg_of_isHomogeneousOfDeg {d : ℕ} {r₀ r : ℕ} (hr : r₀ ≤ r)
    {f : FourierSeries d} (hf : IsHomogeneousOfDeg r f) : IsSupportedFromDeg r₀ f :=
  fun m hm ↦ hr.trans_eq (hf m hm).symm
/-- Addition preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_add {d : ℕ} {r : ℕ} {f g : FourierSeries d}
    (hf : IsSupportedFromDeg r f) (hg : IsSupportedFromDeg r g) : IsSupportedFromDeg r (f + g) :=
  cpred_add hf hg
/-- Negation preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_neg {d : ℕ} {r : ℕ} {f : FourierSeries d}
    (hf : IsSupportedFromDeg r f) : IsSupportedFromDeg r (-f) := cpred_neg hf
/-- Subtraction preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_sub {d : ℕ} {r : ℕ} {f g : FourierSeries d}
    (hf : IsSupportedFromDeg r f) (hg : IsSupportedFromDeg r g) : IsSupportedFromDeg r (f - g) :=
  cpred_sub hf hg
/-- Scalar multiplication preserves `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_smul {d : ℕ} {r : ℕ} (c : ℂ) {f : FourierSeries d}
    (hf : IsSupportedFromDeg r f) : IsSupportedFromDeg r (c • f) := cpred_smul c hf
/-- Finite sums preserve `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_sum {d : ℕ} {r : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) (hF : ∀ i ∈ s, IsSupportedFromDeg r (F i)) :
    IsSupportedFromDeg r (∑ i ∈ s, F i) := cpred_sum s F hF

/-- Zero series has bounded degree `D`. -/
theorem isBoundedDeg_zero {d : ℕ} (D : ℕ) : IsBoundedDeg D (0 : FourierSeries d) := cpred_zero
/-- A homogeneous series of degree `r ≤ D` has bounded degree `D`. -/
theorem isBoundedDeg_of_isHomogeneousOfDeg {d : ℕ} {r D : ℕ} (hr : r ≤ D) {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r f) : IsBoundedDeg D f := fun m hm ↦ (hf m hm).trans_le hr
/-- Addition preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_add {d : ℕ} {D : ℕ} {f g : FourierSeries d} (hf : IsBoundedDeg D f)
    (hg : IsBoundedDeg D g) : IsBoundedDeg D (f + g) := cpred_add hf hg
/-- Negation preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_neg {d : ℕ} {D : ℕ} {f : FourierSeries d} (hf : IsBoundedDeg D f) :
    IsBoundedDeg D (-f) := cpred_neg hf
/-- Subtraction preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_sub {d : ℕ} {D : ℕ} {f g : FourierSeries d} (hf : IsBoundedDeg D f)
    (hg : IsBoundedDeg D g) : IsBoundedDeg D (f - g) := cpred_sub hf hg
/-- Scalar multiplication preserves `IsBoundedDeg D`. -/
theorem isBoundedDeg_smul {d : ℕ} {D : ℕ} (c : ℂ) {f : FourierSeries d}
    (hf : IsBoundedDeg D f) : IsBoundedDeg D (c • f) := cpred_smul c hf
/-- Finite sums preserve `IsBoundedDeg D`. -/
theorem isBoundedDeg_sum {d : ℕ} {D : ℕ} {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d)
    (hF : ∀ i ∈ s, IsBoundedDeg D (F i)) : IsBoundedDeg D (∑ i ∈ s, F i) := cpred_sum s F hF

/-- Monomial-diagonal linear multiplier predicate on `FourierSeries d`. -/
def IsDiagMultiplier {d : ℕ} (T : FourierSeries d → FourierSeries d) : Prop :=
  ∃ w : (FourierVar d →₀ ℕ) → ℂ, ∀ f m, MvPowerSeries.coeff m (T f) = MvPowerSeries.coeff m f * w m

@[simp] theorem isDiagMultiplier_iff {d : ℕ} (T : FourierSeries d → FourierSeries d) :
    IsDiagMultiplier T ↔ ∃ w : (FourierVar d →₀ ℕ) → ℂ,
      ∀ f m, MvPowerSeries.coeff m (T f) = MvPowerSeries.coeff m f * w m := by rfl

/-- A monomial-diagonal multiplier maps `0` to `0`. -/
theorem isDiagMultiplier_zero {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) : T 0 = 0 := by obtain ⟨w, hw⟩ := h; ext m; simp [hw]

/-- A monomial-diagonal multiplier preserves addition. -/
theorem isDiagMultiplier_add {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) (f g : FourierSeries d) : T (f + g) = T f + T g := by
  obtain ⟨w, hw⟩ := h; ext m; simp [hw, add_mul]

/-- A monomial-diagonal multiplier commutes with negation. -/
theorem isDiagMultiplier_neg {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) (f : FourierSeries d) : T (-f) = -T f := by
  obtain ⟨w, hw⟩ := h; ext m; simp [hw]

/-- A monomial-diagonal multiplier preserves subtraction. -/
theorem isDiagMultiplier_sub {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) (f g : FourierSeries d) : T (f - g) = T f - T g := by
  obtain ⟨w, hw⟩ := h; ext m; simp [hw, sub_mul]

/-- A monomial-diagonal multiplier commutes with scalar multiplication. -/
theorem isDiagMultiplier_smul {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) (c : ℂ) (f : FourierSeries d) : T (c • f) = c • T f := by
  obtain ⟨w, hw⟩ := h; ext m; simp [hw, mul_assoc]

/-- A monomial-diagonal multiplier commutes with finite sums. -/
theorem isDiagMultiplier_sum {d : ℕ} {T : FourierSeries d → FourierSeries d}
    (h : IsDiagMultiplier T) {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d) :
    T (∑ i ∈ s, F i) = ∑ i ∈ s, T (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isDiagMultiplier_zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, isDiagMultiplier_add h, ih, Finset.sum_insert ha]

/-- A monomial-diagonal multiplier shrinks monomial support, preserving any support predicate. -/
theorem isDiagMultiplier_pred {d : ℕ} {T : FourierSeries d → FourierSeries d}
    {P : (FourierVar d →₀ ℕ) → Prop} (h : IsDiagMultiplier T) {f : FourierSeries d}
    (hf : ∀ m, MvPowerSeries.coeff m f ≠ 0 → P m) :
    ∀ m, MvPowerSeries.coeff m (T f) ≠ 0 → P m := by
  obtain ⟨w, hw⟩ := h; intro m hm; rw [hw] at hm; exact hf m (left_ne_zero_of_mul hm)

/-- Homogeneous component of degree `r` of a formal Fourier series. -/
noncomputable def homogPart {d : ℕ} (r : ℕ) (f : FourierSeries d) : FourierSeries d :=
  fun m ↦ if monomialDeg m = r then MvPowerSeries.coeff m f else 0

@[simp] theorem coeff_homogPart {d : ℕ} (r : ℕ) (f : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (homogPart r f) =
      if monomialDeg m = r then MvPowerSeries.coeff m f else 0 := by rfl

private lemma isDiag_homogPart {d : ℕ} (r : ℕ) : IsDiagMultiplier (d := d) (homogPart r) :=
  ⟨fun m ↦ if monomialDeg m = r then 1 else 0,
    fun f m ↦ by by_cases h : monomialDeg m = r <;> simp [coeff_homogPart, h]⟩

@[simp] theorem homogPart_zero {d : ℕ} (r : ℕ) : homogPart r (0 : FourierSeries d) = 0 :=
  isDiagMultiplier_zero (isDiag_homogPart r)
/-- Linearity of `homogPart r` over addition. -/
theorem homogPart_add {d : ℕ} (r : ℕ) (f g : FourierSeries d) :
    homogPart r (f + g) = homogPart r f + homogPart r g :=
  isDiagMultiplier_add (isDiag_homogPart r) f g
/-- Linearity of `homogPart r` over negation. -/
theorem homogPart_neg {d : ℕ} (r : ℕ) (f : FourierSeries d) :
    homogPart r (-f) = -homogPart r f := isDiagMultiplier_neg (isDiag_homogPart r) f
/-- Linearity of `homogPart r` over subtraction. -/
theorem homogPart_sub {d : ℕ} (r : ℕ) (f g : FourierSeries d) :
    homogPart r (f - g) = homogPart r f - homogPart r g :=
  isDiagMultiplier_sub (isDiag_homogPart r) f g
/-- Linearity of `homogPart r` over scalar multiplication. -/
theorem homogPart_smul {d : ℕ} (r : ℕ) (c : ℂ) (f : FourierSeries d) :
    homogPart r (c • f) = c • homogPart r f := isDiagMultiplier_smul (isDiag_homogPart r) c f
/-- Linearity of `homogPart r` over finite sums. -/
theorem homogPart_sum {d : ℕ} (r : ℕ) {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d) :
    homogPart r (∑ i ∈ s, F i) = ∑ i ∈ s, homogPart r (F i) :=
  isDiagMultiplier_sum (isDiag_homogPart r) s F

/-- `homogPart r f` is homogeneous of degree `r`. -/
theorem isHomogeneousOfDeg_homogPart {d : ℕ} (r : ℕ) (f : FourierSeries d) :
    IsHomogeneousOfDeg r (homogPart r f) := fun m hm ↦ by
  by_contra h; simp [coeff_homogPart, h] at hm

/-- `homogPart r` fixes any series already homogeneous of degree `r`. -/
theorem homogPart_eq_self {d : ℕ} {r : ℕ} {f : FourierSeries d} (hf : IsHomogeneousOfDeg r f) :
    homogPart r f = f := by
  ext m; rw [coeff_homogPart]; split_ifs with h
  · rfl
  · symm; by_contra hne; exact h (hf m hne)

/-- `homogPart r` annihilates any series homogeneous of degree `r' ≠ r`. -/
theorem homogPart_eq_zero_of_ne {d : ℕ} {r r' : ℕ} (hne : r' ≠ r) {f : FourierSeries d}
    (hf : IsHomogeneousOfDeg r' f) : homogPart r f = 0 := by
  ext m; rw [coeff_homogPart, MvPowerSeries.coeff_zero]; split_ifs with h
  · by_contra hnz; exact hne ((hf m hnz).symm.trans h)
  · rfl

/-- `homogPart r` preserves momentum conservation. -/
theorem isMomentumConserving_homogPart {d : ℕ} (r : ℕ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (homogPart r f) :=
  isDiagMultiplier_pred (isDiag_homogPart r) hf

/-- Degree truncation keeping monomials of total degree `≤ 2 * ℓ`. -/
noncomputable def truncDeg {d : ℕ} (ℓ : ℕ) (f : FourierSeries d) : FourierSeries d :=
  fun m ↦ if monomialDeg m ≤ 2 * ℓ then MvPowerSeries.coeff m f else 0

@[simp] theorem coeff_truncDeg {d : ℕ} (ℓ : ℕ) (f : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (truncDeg ℓ f) =
      if monomialDeg m ≤ 2 * ℓ then MvPowerSeries.coeff m f else 0 := by rfl

private lemma isDiag_truncDeg {d : ℕ} (ℓ : ℕ) : IsDiagMultiplier (d := d) (truncDeg ℓ) :=
  ⟨fun m ↦ if monomialDeg m ≤ 2 * ℓ then 1 else 0,
    fun f m ↦ by by_cases h : monomialDeg m ≤ 2 * ℓ <;> simp [coeff_truncDeg, h]⟩

@[simp] theorem truncDeg_zero {d : ℕ} (ℓ : ℕ) : truncDeg ℓ (0 : FourierSeries d) = 0 :=
  isDiagMultiplier_zero (isDiag_truncDeg ℓ)
/-- Linearity of `truncDeg ℓ` over addition. -/
theorem truncDeg_add {d : ℕ} (ℓ : ℕ) (f g : FourierSeries d) :
    truncDeg ℓ (f + g) = truncDeg ℓ f + truncDeg ℓ g :=
  isDiagMultiplier_add (isDiag_truncDeg ℓ) f g
/-- Linearity of `truncDeg ℓ` over negation. -/
theorem truncDeg_neg {d : ℕ} (ℓ : ℕ) (f : FourierSeries d) :
    truncDeg ℓ (-f) = -truncDeg ℓ f := isDiagMultiplier_neg (isDiag_truncDeg ℓ) f
/-- Linearity of `truncDeg ℓ` over subtraction. -/
theorem truncDeg_sub {d : ℕ} (ℓ : ℕ) (f g : FourierSeries d) :
    truncDeg ℓ (f - g) = truncDeg ℓ f - truncDeg ℓ g :=
  isDiagMultiplier_sub (isDiag_truncDeg ℓ) f g
/-- Linearity of `truncDeg ℓ` over scalar multiplication. -/
theorem truncDeg_smul {d : ℕ} (ℓ : ℕ) (c : ℂ) (f : FourierSeries d) :
    truncDeg ℓ (c • f) = c • truncDeg ℓ f := isDiagMultiplier_smul (isDiag_truncDeg ℓ) c f
/-- Linearity of `truncDeg ℓ` over finite sums. -/
theorem truncDeg_sum {d : ℕ} (ℓ : ℕ) {ι : Type*} (s : Finset ι) (F : ι → FourierSeries d) :
    truncDeg ℓ (∑ i ∈ s, F i) = ∑ i ∈ s, truncDeg ℓ (F i) :=
  isDiagMultiplier_sum (isDiag_truncDeg ℓ) s F

@[simp] theorem truncDeg_truncDeg {d : ℕ} (ℓ ℓ' : ℕ) (f : FourierSeries d) :
    truncDeg ℓ (truncDeg ℓ' f) = truncDeg (min ℓ ℓ') f := by
  ext m; simp only [coeff_truncDeg]; split_ifs <;> first | rfl | omega

/-- `truncDeg ℓ` fixes any homogeneous series of degree `r ≤ 2 * ℓ`. -/
theorem truncDeg_eq_self_of_isHomogeneousOfDeg {d : ℕ} {r ℓ : ℕ} (hr : r ≤ 2 * ℓ)
    {f : FourierSeries d} (hf : IsHomogeneousOfDeg r f) : truncDeg ℓ f = f := by
  ext m; rw [coeff_truncDeg]; split_ifs with h
  · rfl
  · symm; by_contra hnz; exact h ((hf m hnz).trans_le hr)

/-- `truncDeg ℓ` annihilates any homogeneous series of degree `r > 2 * ℓ`. -/
theorem truncDeg_eq_zero_of_isHomogeneousOfDeg {d : ℕ} {r ℓ : ℕ} (hr : 2 * ℓ < r)
    {f : FourierSeries d} (hf : IsHomogeneousOfDeg r f) : truncDeg ℓ f = 0 := by
  ext m; rw [coeff_truncDeg, MvPowerSeries.coeff_zero]; split_ifs with h
  · by_contra hnz; have := hf m hnz; omega
  · rfl

/-- `truncDeg ℓ` annihilates any series supported strictly above degree `2 * ℓ`. -/
theorem truncDeg_eq_zero_of_isSupportedFromDeg {d : ℕ} {r ℓ : ℕ} (hr : 2 * ℓ < r)
    {f : FourierSeries d} (hf : IsSupportedFromDeg r f) : truncDeg ℓ f = 0 := by
  ext m; rw [coeff_truncDeg, MvPowerSeries.coeff_zero]; split_ifs with h
  · by_contra hnz; have := hf m hnz; omega
  · rfl

/-- `truncDeg ℓ` preserves momentum conservation. -/
theorem isMomentumConserving_truncDeg {d : ℕ} (ℓ : ℕ) {f : FourierSeries d}
    (hf : IsMomentumConserving f) : IsMomentumConserving (truncDeg ℓ f) :=
  isDiagMultiplier_pred (isDiag_truncDeg ℓ) hf

/-- `truncDeg ℓ f` has bounded polynomial degree `2 * ℓ`. -/
theorem isBoundedDeg_truncDeg {d : ℕ} (ℓ : ℕ) (f : FourierSeries d) :
    IsBoundedDeg (2 * ℓ) (truncDeg ℓ f) := fun m hm ↦ by
  by_contra h; simp [coeff_truncDeg, h] at hm

/-- The tail `f - truncDeg ℓ f` is supported in degrees at least `2 * ℓ + 1`. -/
theorem isSupportedFromDeg_sub_truncDeg {d : ℕ} (ℓ : ℕ) (f : FourierSeries d) :
    IsSupportedFromDeg (2 * ℓ + 1) (f - truncDeg ℓ f) := fun m hm ↦ by
  by_contra h; simp [coeff_truncDeg, show monomialDeg m ≤ 2 * ℓ by omega] at hm

/-! ### Part 3: Canonical and Fourier Formal Poisson Brackets -/

/-- Complex Fourier Poisson bracket `∑_{k ∈ ℤ^d} (∂_{u_k} f ∂_{ū_k} g - ∂_{ū_k} f ∂_{u_k} g)`. -/
noncomputable def fourierPoissonBracket {d : ℕ} (f g : FourierSeries d) : FourierSeries d :=
  fun m ↦ ∑' k : Freq d, MvPowerSeries.coeff m
    (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
      MvPowerSeries.pderiv (R := ℂ) (.inr k) f * MvPowerSeries.pderiv (R := ℂ) (.inl k) g)

@[simp] theorem coeff_fourierPoissonBracket {d : ℕ} (f g : FourierSeries d)
    (m : FourierVar d →₀ ℕ) : MvPowerSeries.coeff m (fourierPoissonBracket f g) =
      ∑' k : Freq d, MvPowerSeries.coeff m
        (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
          MvPowerSeries.pderiv (R := ℂ) (.inr k) f * MvPowerSeries.pderiv (R := ℂ) (.inl k) g) := by
  rfl

/-- Canonical-coordinate formal Poisson bracket `i {f, g}`. -/
noncomputable def canonicalPoissonBracket {d : ℕ} (f g : FourierSeries d) : FourierSeries d :=
  fun m ↦ Complex.I * MvPowerSeries.coeff m (fourierPoissonBracket f g)

@[simp] theorem canonicalPoissonBracket_eq {d : ℕ} (f g : FourierSeries d) :
    canonicalPoissonBracket f g = Complex.I • fourierPoissonBracket f g := by rfl

/-- Monomial coefficient formula for `canonicalPoissonBracket`. -/
theorem coeff_canonicalPoissonBracket {d : ℕ} (f g : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff m (canonicalPoissonBracket f g) =
      Complex.I * MvPowerSeries.coeff m (fourierPoissonBracket f g) := by rfl

/-- Any complex-valued family with finite support is unconditionally summable. -/
theorem summable_of_finite_support_complex {α : Type*} {f : α → ℂ}
    (hf : Set.Finite (Function.support f)) : Summable f :=
  ⟨∑ x ∈ hf.toFinset, f x, hasSum_sum_of_ne_finset_zero fun _ hx ↦
    Function.notMem_support.mp fun h ↦ hx (hf.mem_toFinset.mpr h)⟩

/-- If `f` is momentum-conserving, only finitely many frequencies `k` contribute to the `m`-th
monomial coefficient of `{f, g}`. -/
theorem finite_support_bracket_integrand_left {d : ℕ} {f : FourierSeries d}
    (hf : IsMomentumConserving f) (g : FourierSeries d) (m : FourierVar d →₀ ℕ) :
    Set.Finite (Function.support fun k : Freq d ↦ MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) f * MvPowerSeries.pderiv (R := ℂ) (.inl k) g)) := by
  classical
  let S : Finset (Freq d) := (Finset.antidiagonal m).image (fun p ↦ -netMomentum p.1) ∪
    (Finset.antidiagonal m).image (fun p ↦ netMomentum p.1)
  refine S.finite_toSet.subset fun k hk ↦ ?_
  rw [Function.mem_support, map_sub, sub_ne_zero] at hk
  by_cases h1 : MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g) ≠ 0
  · rw [MvPowerSeries.coeff_mul] at h1
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hfp := left_ne_zero_of_mul hpne; rw [MvPowerSeries.coeff_pderiv] at hfp
    have hm0 := hf _ (left_ne_zero_of_mul hfp)
    simp only [map_add, netMomentum_single_inl, Nat.cast_one, one_smul,
      add_eq_zero_iff_eq_neg'] at hm0
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, hm0.symm⟩))
  · push Not at h1
    have h2 : MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inr k) f *
        MvPowerSeries.pderiv (R := ℂ) (.inl k) g) ≠ 0 := fun h0 ↦ hk (h1.trans h0.symm)
    rw [MvPowerSeries.coeff_mul] at h2
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hfp := left_ne_zero_of_mul hpne; rw [MvPowerSeries.coeff_pderiv] at hfp
    have hm0 := hf _ (left_ne_zero_of_mul hfp)
    simp only [map_add, netMomentum_single_inr, Nat.cast_one, one_smul, add_neg_eq_zero] at hm0
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hm0⟩))

/-- If `g` is momentum-conserving, only finitely many frequencies `k` contribute to the `m`-th
monomial coefficient of `{f, g}`. -/
theorem finite_support_bracket_integrand_right {d : ℕ} (f : FourierSeries d)
    {g : FourierSeries d} (hg : IsMomentumConserving g) (m : FourierVar d →₀ ℕ) :
    Set.Finite (Function.support fun k : Freq d ↦ MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) f * MvPowerSeries.pderiv (R := ℂ) (.inl k) g)) := by
  refine (finite_support_bracket_integrand_left hg f m).subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk ⊢; intro h0; apply hk
  rw [show MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) f * MvPowerSeries.pderiv (R := ℂ) (.inl k) g) =
    -MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) g * MvPowerSeries.pderiv (R := ℂ) (.inr k) f -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) g * MvPowerSeries.pderiv (R := ℂ) (.inl k) f) by
    rw [← map_neg]; congr 1; ring, h0, neg_zero]

/-- Skew-symmetry `{f, g} = -{g, f}` of `fourierPoissonBracket`. -/
theorem fourierPoissonBracket_swap {d : ℕ} (f g : FourierSeries d) :
    fourierPoissonBracket f g = -fourierPoissonBracket g f := by
  ext m; simp only [coeff_fourierPoissonBracket, map_neg, ← tsum_neg]
  congr 1; ext k; rw [← map_neg]; congr 1; ring

@[simp] theorem fourierPoissonBracket_self {d : ℕ} (f : FourierSeries d) :
    fourierPoissonBracket f f = 0 := by
  ext m; simp only [coeff_fourierPoissonBracket,
    mul_comm (MvPowerSeries.pderiv (R := ℂ) (.inr _) f), sub_self, map_zero, tsum_zero]

@[simp] theorem fourierPoissonBracket_zero_left {d : ℕ} (g : FourierSeries d) :
    fourierPoissonBracket 0 g = 0 := by ext m; simp [coeff_fourierPoissonBracket]
@[simp] theorem fourierPoissonBracket_zero_right {d : ℕ} (f : FourierSeries d) :
    fourierPoissonBracket f 0 = 0 := by ext m; simp [coeff_fourierPoissonBracket]

/-- Left complex-linearity of `fourierPoissonBracket` in scalars. -/
theorem fourierPoissonBracket_smul_left {d : ℕ} (c : ℂ) (f g : FourierSeries d) :
    fourierPoissonBracket (c • f) g = c • fourierPoissonBracket f g := by
  ext m; simp only [coeff_fourierPoissonBracket, map_smul, smul_eq_mul, ← tsum_mul_left]
  congr 1; ext k; rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc,
    ← smul_sub, map_smul, smul_eq_mul]

/-- Right complex-linearity of `fourierPoissonBracket` in scalars. -/
theorem fourierPoissonBracket_smul_right {d : ℕ} (c : ℂ) (f g : FourierSeries d) :
    fourierPoissonBracket f (c • g) = c • fourierPoissonBracket f g := by
  rw [fourierPoissonBracket_swap, fourierPoissonBracket_smul_left, ← smul_neg,
    ← fourierPoissonBracket_swap]

@[simp] theorem fourierPoissonBracket_neg_left {d : ℕ} (f g : FourierSeries d) :
    fourierPoissonBracket (-f) g = -fourierPoissonBracket f g := by
  simpa using fourierPoissonBracket_smul_left (-1 : ℂ) f g
@[simp] theorem fourierPoissonBracket_neg_right {d : ℕ} (f g : FourierSeries d) :
    fourierPoissonBracket f (-g) = -fourierPoissonBracket f g := by
  simpa using fourierPoissonBracket_smul_right (-1 : ℂ) f g

/-- Additivity of `fourierPoissonBracket` in the first argument for momentum-conserving inputs. -/
theorem fourierPoissonBracket_add_left {d : ℕ} {f₁ f₂ : FourierSeries d}
    (hf₁ : IsMomentumConserving f₁) (hf₂ : IsMomentumConserving f₂) (g : FourierSeries d) :
    fourierPoissonBracket (f₁ + f₂) g =
      fourierPoissonBracket f₁ g + fourierPoissonBracket f₂ g := by
  ext m; simp only [coeff_fourierPoissonBracket, map_add]
  rw [← (summable_of_finite_support_complex
    (finite_support_bracket_integrand_left hf₁ g m)).tsum_add
    (summable_of_finite_support_complex (finite_support_bracket_integrand_left hf₂ g m))]
  congr 1; ext k; rw [add_mul, add_mul]; simp only [map_sub, map_add]; ring

/-- Additivity of `fourierPoissonBracket` in the first argument when `g` is momentum-conserving. -/
theorem fourierPoissonBracket_add_left_of_right {d : ℕ} (f₁ f₂ : FourierSeries d)
    {g : FourierSeries d} (hg : IsMomentumConserving g) :
    fourierPoissonBracket (f₁ + f₂) g =
      fourierPoissonBracket f₁ g + fourierPoissonBracket f₂ g := by
  ext m; simp only [coeff_fourierPoissonBracket, map_add]
  rw [← (summable_of_finite_support_complex
    (finite_support_bracket_integrand_right f₁ hg m)).tsum_add
    (summable_of_finite_support_complex (finite_support_bracket_integrand_right f₂ hg m))]
  congr 1; ext k; rw [add_mul, add_mul]; simp only [map_sub, map_add]; ring

/-- Additivity of `fourierPoissonBracket` in the second argument when `f` is momentum-conserving. -/
theorem fourierPoissonBracket_add_right {d : ℕ} {f : FourierSeries d}
    (hf : IsMomentumConserving f) (g₁ g₂ : FourierSeries d) :
    fourierPoissonBracket f (g₁ + g₂) =
      fourierPoissonBracket f g₁ + fourierPoissonBracket f g₂ := by
  ext m; simp only [coeff_fourierPoissonBracket, map_add]
  rw [← (summable_of_finite_support_complex
    (finite_support_bracket_integrand_left hf g₁ m)).tsum_add
    (summable_of_finite_support_complex (finite_support_bracket_integrand_left hf g₂ m))]
  congr 1; ext k; rw [mul_add, mul_add]; simp only [map_sub, map_add]; ring

/-- Additivity of `fourierPoissonBracket` in the second argument for momentum-conserving
`g₁, g₂`. -/
theorem fourierPoissonBracket_add_right_of_right {d : ℕ} (f : FourierSeries d)
    {g₁ g₂ : FourierSeries d} (hg₁ : IsMomentumConserving g₁) (hg₂ : IsMomentumConserving g₂) :
    fourierPoissonBracket f (g₁ + g₂) =
      fourierPoissonBracket f g₁ + fourierPoissonBracket f g₂ := by
  rw [fourierPoissonBracket_swap, fourierPoissonBracket_add_left hg₁ hg₂, neg_add,
    ← fourierPoissonBracket_swap, ← fourierPoissonBracket_swap]

/-- Finite-sum linearity of `fourierPoissonBracket` in the first argument. -/
theorem fourierPoissonBracket_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) (hF : ∀ i ∈ s, IsMomentumConserving (F i)) (g : FourierSeries d) :
    fourierPoissonBracket (∑ i ∈ s, F i) g = ∑ i ∈ s, fourierPoissonBracket (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fourierPoissonBracket_add_left (hF a (Finset.mem_insert_self a s))
      (isMomentumConserving_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Finite-sum linearity in the first argument when `g` is momentum-conserving. -/
theorem fourierPoissonBracket_sum_left_of_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FourierSeries d) {g : FourierSeries d} (hg : IsMomentumConserving g) :
    fourierPoissonBracket (∑ i ∈ s, F i) g = ∑ i ∈ s, fourierPoissonBracket (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fourierPoissonBracket_add_left_of_right _ _ hg, ih,
      Finset.sum_insert ha]

/-- Finite-sum linearity of `fourierPoissonBracket` in the second argument when `f` conserves
momentum. -/
theorem fourierPoissonBracket_sum_right {d : ℕ} {f : FourierSeries d}
    (hf : IsMomentumConserving f) {ι : Type*} (s : Finset ι) (G : ι → FourierSeries d) :
    fourierPoissonBracket f (∑ j ∈ s, G j) = ∑ j ∈ s, fourierPoissonBracket f (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fourierPoissonBracket_add_right hf, ih, Finset.sum_insert ha]

/-- Finite-sum linearity in the second argument when each `G j` conserves momentum. -/
theorem fourierPoissonBracket_sum_right_of_right {d : ℕ} (f : FourierSeries d) {ι : Type*}
    (s : Finset ι) (G : ι → FourierSeries d) (hG : ∀ j ∈ s, IsMomentumConserving (G j)) :
    fourierPoissonBracket f (∑ j ∈ s, G j) = ∑ j ∈ s, fourierPoissonBracket f (G j) := by
  rw [fourierPoissonBracket_swap, fourierPoissonBracket_sum_left s G hG, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (fourierPoissonBracket_swap f (G j)).symm

private lemma exists_active_bracket_pair {d : ℕ} {f g : FourierSeries d}
    {m : FourierVar d →₀ ℕ} (hm : MvPowerSeries.coeff m (fourierPoissonBracket f g) ≠ 0) :
    ∃ (k : Freq d) (p : (FourierVar d →₀ ℕ) × (FourierVar d →₀ ℕ)), p.1 + p.2 = m ∧
      ((MvPowerSeries.coeff (p.1 + Finsupp.single (.inl k) 1) f ≠ 0 ∧
          MvPowerSeries.coeff (p.2 + Finsupp.single (.inr k) 1) g ≠ 0) ∨
        (MvPowerSeries.coeff (p.1 + Finsupp.single (.inr k) 1) f ≠ 0 ∧
          MvPowerSeries.coeff (p.2 + Finsupp.single (.inl k) 1) g ≠ 0)) := by
  rw [coeff_fourierPoissonBracket] at hm
  obtain ⟨k, hk⟩ : ∃ k, MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g -
        MvPowerSeries.pderiv (R := ℂ) (.inr k) f *
          MvPowerSeries.pderiv (R := ℂ) (.inl k) g) ≠ 0 := by
    by_contra! hall; exact hm (by simp [hall])
  rw [map_sub, sub_ne_zero] at hk
  by_cases h1 : MvPowerSeries.coeff m
      (MvPowerSeries.pderiv (R := ℂ) (.inl k) f * MvPowerSeries.pderiv (R := ℂ) (.inr k) g) ≠ 0
  · rw [MvPowerSeries.coeff_mul] at h1
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv] at hpne
    exact ⟨k, p, Finset.mem_antidiagonal.mp hp, Or.inl ⟨left_ne_zero_of_mul
      (left_ne_zero_of_mul hpne), left_ne_zero_of_mul (right_ne_zero_of_mul hpne)⟩⟩
  · push Not at h1
    have h2 : MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) (.inr k) f *
        MvPowerSeries.pderiv (R := ℂ) (.inl k) g) ≠ 0 := fun h0 ↦ hk (h1.trans h0.symm)
    rw [MvPowerSeries.coeff_mul] at h2
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv] at hpne
    exact ⟨k, p, Finset.mem_antidiagonal.mp hp, Or.inr ⟨left_ne_zero_of_mul
      (left_ne_zero_of_mul hpne), left_ne_zero_of_mul (right_ne_zero_of_mul hpne)⟩⟩

/-- Momentum conservation is closed under `fourierPoissonBracket`. -/
theorem isMomentumConserving_fourierPoissonBracket {d : ℕ} {f g : FourierSeries d}
    (hf : IsMomentumConserving f) (hg : IsMomentumConserving g) :
    IsMomentumConserving (fourierPoissonBracket f g) := fun m hm ↦ by
  obtain ⟨k, p, hpm, ⟨hf0, hg0⟩ | ⟨hf0, hg0⟩⟩ := exists_active_bracket_pair hm <;>
  · have h1 := hf _ hf0; have h2 := hg _ hg0
    simp only [map_add, netMomentum_single_inl, netMomentum_single_inr, Nat.cast_one,
      one_smul] at h1 h2
    rw [← hpm, map_add]; ext i; have h1i := congrFun h1 i; have h2i := congrFun h2 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h1i h2i ⊢; omega

/-- Poisson bracket of homogeneous series of degrees `r₁` and `r₂` has degree `r₁ + r₂ - 2`. -/
theorem isHomogeneousOfDeg_fourierPoissonBracket {d : ℕ} {r₁ r₂ : ℕ} {f g : FourierSeries d}
    (hf : IsHomogeneousOfDeg r₁ f) (hg : IsHomogeneousOfDeg r₂ g) :
    IsHomogeneousOfDeg (r₁ + r₂ - 2) (fourierPoissonBracket f g) := fun m hm ↦ by
  obtain ⟨k, p, hpm, ⟨hf0, hg0⟩ | ⟨hf0, hg0⟩⟩ := exists_active_bracket_pair hm <;>
  · have h1 := hf _ hf0; have h2 := hg _ hg0
    rw [map_add, monomialDeg_single] at h1 h2; rw [← hpm, map_add]; omega

/-- Poisson bracket of series supported from degrees `r₁` and `r₂` is supported from
`r₁ + r₂ - 2`. -/
theorem isSupportedFromDeg_fourierPoissonBracket {d : ℕ} {r₁ r₂ : ℕ} {f g : FourierSeries d}
    (hf : IsSupportedFromDeg r₁ f) (hg : IsSupportedFromDeg r₂ g) :
    IsSupportedFromDeg (r₁ + r₂ - 2) (fourierPoissonBracket f g) := fun m hm ↦ by
  obtain ⟨k, p, hpm, ⟨hf0, hg0⟩ | ⟨hf0, hg0⟩⟩ := exists_active_bracket_pair hm <;>
  · have h1 := hf _ hf0; have h2 := hg _ hg0
    rw [map_add, monomialDeg_single] at h1 h2; rw [← hpm, map_add]; omega

end Papers.arxiv_2505_04547

end
