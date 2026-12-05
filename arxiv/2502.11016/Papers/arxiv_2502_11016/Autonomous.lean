module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.GlobalAttractivity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Autonomous Discrete-Time Hopfield Networks, Specializations, and Equilibrium Attractivity

Autonomous discrete-time Hopfield neural network models, global attractivity criteria for the
zero equilibrium and for arbitrary equilibria under strict Lipschitz activations `(H6†)`, and
specializations to finite-delay and unbounded-delay literature models corresponding to Section 3
(equations `(19)`–`(24)`, Corollary 3.5, Remarks 3.6–3.7, Corollary 3.8) of `arXiv:2502.11016v1`:

1. `AutonomousHopfieldSystem` (Model `(19)`), canonical embedding `toSystem`, and comparison matrix
   `comparisonMatrix` (Equation `(20)`).
2. Global attractivity of the zero solution for autonomous models with `extInput = 0` under `(H6)`
   or `(H6*)` with a singular permutation-irreducible M-matrix (Corollary 3.5).
3. Specialization to finite-delay Model `(21)` (`finiteDelaySystem`, `finiteDelayMatrix`) and the
   differentiable sigmoidal criterion of Remark 3.6 (`isH6Activation_of_deriv_lt_one`).
4. Specialization to autonomous infinite-delay Model `(23)` (`jj2022System`, `jj2022Matrix`) and
   Remark 3.7.
5. Equilibrium states `IsEquilibrium`, equilibrium-centered shift `shiftEquilibrium`, and global
   attractivity of equilibria under `(H6†)` and singular permutation-irreducible M-matrices
   (Corollary 3.8).

## Main declarations

* `AutonomousHopfieldSystem`, `AutonomousHopfieldSystem.toSystem`,
  `AutonomousHopfieldSystem.comparisonMatrix`
* `AutonomousHopfieldSystem.tendsto_solution_zero_of_h6`,
  `AutonomousHopfieldSystem.tendsto_norm_solution_zero_of_h6`,
  `AutonomousHopfieldSystem.tendsto_solution_zero_of_h6Star_singular_irreducible`,
  `AutonomousHopfieldSystem.tendsto_norm_solution_zero_of_h6Star_singular_irreducible`
* `isH6Activation_of_deriv_lt_one`, `finiteDelaySystem`, `finiteDelayMatrix`,
  `tendsto_solution_zero_of_finiteDelay_h6`
* `jj2022System`, `jj2022Matrix`, `tendsto_solution_zero_of_jj2022_singular_irreducible`
* `AutonomousHopfieldSystem.IsEquilibrium`, `AutonomousHopfieldSystem.shiftEquilibrium`,
  `AutonomousHopfieldSystem.tendsto_solution_equilibrium_of_h6Dagger`,
  `AutonomousHopfieldSystem.tendsto_norm_solution_sub_equilibrium_zero_of_h6Dagger`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 3:
* Model `(19)` (`\label{model-autonomo}`, lines 601–606): `AutonomousHopfieldSystem`, `toSystem`.
* Corollary 3.5 (`\label{criterio-melho-hong+ma}`, lines 612–630): `comparisonMatrix`,
  `tendsto_solution_zero_of_h6`, `tendsto_solution_zero_of_h6Star_singular_irreducible`.
* Model `(21)` & Remark 3.6 (lines 633–655): `finiteDelaySystem`,
  `finiteDelayMatrix`, `isH6Activation_of_deriv_lt_one`,
  `tendsto_solution_zero_of_finiteDelay_h6`.
* Model `(23)` & Remark 3.7 (lines 657–671): `jj2022System`,
  `jj2022Matrix`, `tendsto_solution_zero_of_jj2022_singular_irreducible`.
* Corollary 3.8 (lines 675–716): `IsEquilibrium`, `shiftEquilibrium`,
  `tendsto_solution_equilibrium_of_h6Dagger`,
  `tendsto_norm_solution_sub_equilibrium_zero_of_h6Dagger`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

/-- Autonomous discrete-time Hopfield neural network system of dimension `n` with `P` discrete
delay channels, constant leakage delays, and unbounded distributed delays. -/
@[ext]
structure AutonomousHopfieldSystem (n P : ℕ) where
  /-- Constant leakage coefficients `a_i ∈ (-1, 1)`. -/
  a : Fin n → ℝ
  /-- Standing domain condition `|a_i| < 1`. -/
  abs_a_lt_one : ∀ i, |a i| < 1
  /-- Constant leakage delays `ν_i ∈ ℕ`. -/
  ν : Fin n → ℕ
  /-- Constant discrete-delay synaptic weights `b_{ijp} ∈ ℝ`. -/
  b : Fin n → Fin n → Fin P → ℝ
  /-- Constant discrete transmission delays `τ_{ijp} ∈ ℕ`. -/
  τ : Fin n → Fin n → Fin P → ℕ
  /-- Constant distributed-delay synaptic weights `c_{ij} ∈ ℝ`. -/
  c : Fin n → Fin n → ℝ
  /-- Distributed-delay kernel factors `ζ_{ijl} ∈ ℝ`. -/
  ζ : Fin n → Fin n → ℕ → ℝ
  /-- Discrete-delay activation functions `f_{ijp} : ℝ → ℝ`. -/
  f : Fin n → Fin n → Fin P → ℝ → ℝ
  /-- Distributed-delay activation functions `g_{ij} : ℝ → ℝ`. -/
  g : Fin n → Fin n → ℝ → ℝ
  /-- Constant external input vector `I ∈ ℝⁿ`. -/
  extInput : Fin n → ℝ

namespace AutonomousHopfieldSystem

section AutonomousAttractivity

variable {n P : ℕ}

/-- Embed an autonomous Hopfield network `asys` as a non-autonomous `DiscreteHopfieldSystem n P`
with time-independent coefficients. -/
@[expose] def toSystem (asys : AutonomousHopfieldSystem n P) : DiscreteHopfieldSystem n P where
  a i _ := asys.a i
  abs_a_lt_one i _ := asys.abs_a_lt_one i
  ν i _ := asys.ν i
  b i j p _ := asys.b i j p
  τ i j p _ := asys.τ i j p
  c i j _ := asys.c i j
  ζ := asys.ζ
  f := asys.f
  g := asys.g
  extInput i _ := asys.extInput i

@[simp]
theorem toSystem_a (asys : AutonomousHopfieldSystem n P) (i : Fin n) (m : ℕ) :
    asys.toSystem.a i m = asys.a i := rfl

@[simp]
theorem toSystem_ν (asys : AutonomousHopfieldSystem n P) (i : Fin n) (m : ℕ) :
    asys.toSystem.ν i m = asys.ν i := rfl

@[simp]
theorem toSystem_b (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (p : Fin P) (m : ℕ) :
    asys.toSystem.b i j p m = asys.b i j p := rfl

@[simp]
theorem toSystem_τ (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (p : Fin P) (m : ℕ) :
    asys.toSystem.τ i j p m = asys.τ i j p := rfl

@[simp]
theorem toSystem_c (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (m : ℕ) :
    asys.toSystem.c i j m = asys.c i j := rfl

@[simp]
theorem toSystem_ζ (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (l : ℕ) :
    asys.toSystem.ζ i j l = asys.ζ i j l := rfl

@[simp]
theorem toSystem_f (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (p : Fin P) (u : ℝ) :
    asys.toSystem.f i j p u = asys.f i j p u := rfl

@[simp]
theorem toSystem_g (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (u : ℝ) :
    asys.toSystem.g i j u = asys.g i j u := rfl

@[simp]
theorem toSystem_extInput (asys : AutonomousHopfieldSystem n P) (i : Fin n) (m : ℕ) :
    asys.toSystem.extInput i m = asys.extInput i := rfl

/-- Autonomous comparison matrix
`𝓜 = diag(1 - |a_i|) - [|c_{ij}| G_{ij} + ∑_p |b_{ijp}| F_{ijp}]`. -/
def comparisonMatrix (asys : AutonomousHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ 1 - |asys.a i|) -
    Matrix.of fun i j ↦ |asys.c i j| * G i j + ∑ p : Fin P, |asys.b i j p| * F i j p

/-- Definitional expansion of `comparisonMatrix`. -/
theorem comparisonMatrix_def (asys : AutonomousHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) :
    asys.comparisonMatrix F G = Matrix.diagonal (fun i ↦ 1 - |asys.a i|) -
      Matrix.of fun i j ↦ |asys.c i j| * G i j + ∑ p : Fin P, |asys.b i j p| * F i j p := by rfl

@[simp]
theorem toSystem_aSup (asys : AutonomousHopfieldSystem n P) (i : Fin n) :
    asys.toSystem.aSup i = |asys.a i| := by
  rw [DiscreteHopfieldSystem.aSup_def]; exact ciSup_const (ι := ℕ) (a := |asys.a i|)

@[simp]
theorem toSystem_aLimsup (asys : AutonomousHopfieldSystem n P) (i : Fin n) :
    asys.toSystem.aLimsup i = |asys.a i| := by
  rw [DiscreteHopfieldSystem.aLimsup_def]; exact (tendsto_const_nhds (x := |asys.a i|)).limsup_eq

@[simp]
theorem toSystem_bSup (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (p : Fin P) :
    asys.toSystem.bSup i j p = |asys.b i j p| := by
  rw [DiscreteHopfieldSystem.bSup_def]; exact ciSup_const (ι := ℕ) (a := |asys.b i j p|)

@[simp]
theorem toSystem_bLimsup (asys : AutonomousHopfieldSystem n P) (i j : Fin n) (p : Fin P) :
    asys.toSystem.bLimsup i j p = |asys.b i j p| := by
  rw [DiscreteHopfieldSystem.bLimsup_def]
  exact (tendsto_const_nhds (x := |asys.b i j p|)).limsup_eq

@[simp]
theorem toSystem_cSup (asys : AutonomousHopfieldSystem n P) (i j : Fin n) :
    asys.toSystem.cSup i j = |asys.c i j| := by
  rw [DiscreteHopfieldSystem.cSup_def]; exact ciSup_const (ι := ℕ) (a := |asys.c i j|)

@[simp]
theorem toSystem_cLimsup (asys : AutonomousHopfieldSystem n P) (i j : Fin n) :
    asys.toSystem.cLimsup i j = |asys.c i j| := by
  rw [DiscreteHopfieldSystem.cLimsup_def]; exact (tendsto_const_nhds (x := |asys.c i j|)).limsup_eq

/-- Every autonomous system satisfies `(H1)`. -/
theorem toSystem_satisfiesH1 (asys : AutonomousHopfieldSystem n P) :
    asys.toSystem.SatisfiesH1 := by
  rw [DiscreteHopfieldSystem.satisfiesH1_iff]
  intro i; rw [toSystem_aSup]; exact asys.abs_a_lt_one i

private lemma tendsto_sub_nat_atTop (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (d : ℤ)) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
    ⟨(B + (d : ℤ)).toNat, fun m hm ↦ by
      have h1 : B + (d : ℤ) ≤ ((B + (d : ℤ)).toNat : ℤ) := Int.self_le_toNat _
      have h2 : ((B + (d : ℤ)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      omega⟩

/-- Every autonomous system satisfies `(H2)` since delays are constant. -/
theorem toSystem_satisfiesH2 (asys : AutonomousHopfieldSystem n P) :
    asys.toSystem.SatisfiesH2 := by
  rw [DiscreteHopfieldSystem.satisfiesH2_iff]
  exact ⟨fun i ↦ tendsto_sub_nat_atTop (asys.ν i), fun i j p ↦ tendsto_sub_nat_atTop (asys.τ i j p)⟩

/-- Every autonomous system satisfies `(H3)` since weights are constant. -/
theorem toSystem_satisfiesH3 (asys : AutonomousHopfieldSystem n P) :
    asys.toSystem.SatisfiesH3 := by
  rw [DiscreteHopfieldSystem.satisfiesH3_iff]
  exact ⟨fun i j p ↦ ⟨|asys.b i j p|, fun _ ↦ le_rfl⟩, fun i j ↦ ⟨|asys.c i j|, fun _ ↦ le_rfl⟩⟩

/-- When `asys.extInput = 0`, `asys.toSystem` satisfies `(H5)`. -/
theorem toSystem_satisfiesH5_of_extInput_eq_zero (asys : AutonomousHopfieldSystem n P)
    (hI : asys.extInput = 0) : asys.toSystem.SatisfiesH5 := by
  rw [DiscreteHopfieldSystem.satisfiesH5_iff]
  intro i
  have hzero : (fun m : ℕ ↦ |asys.toSystem.extInput i m|) = fun _ ↦ 0 := by
    ext m; simp [toSystem, hI]
  rw [hzero]; exact summable_zero

@[simp]
theorem toSystem_mPlus (asys : AutonomousHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) :
    asys.toSystem.mPlus F G = asys.comparisonMatrix F G := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [comparisonMatrix_def]
  · simp [comparisonMatrix_def, asys.toSystem.dPlus_apply_of_ne hij, hij]

@[simp]
theorem toSystem_mHat (asys : AutonomousHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) :
    asys.toSystem.mHat F G = asys.comparisonMatrix F G := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [comparisonMatrix_def]
  · simp [comparisonMatrix_def, asys.toSystem.dHat_apply_of_ne hij, hij]

/-- Global attractivity of the zero equilibrium for an autonomous Hopfield network with
`extInput = 0` under `(H4)`, `(H6)`, and `(asys.comparisonMatrix F G).IsMMatrix`
(Corollary 3.5, item `(1)`). -/
theorem tendsto_solution_zero_of_h6 (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hI : asys.extInput = 0) (h4 : asys.toSystem.SatisfiesH4)
    (h6 : asys.toSystem.SatisfiesH6 F G) (hM : (asys.comparisonMatrix F G).IsMMatrix)
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ asys.toSystem.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  asys.toSystem.tendsto_solution_zero_of_h6 asys.toSystem_satisfiesH1 asys.toSystem_satisfiesH2
    asys.toSystem_satisfiesH3 h4 (asys.toSystem_satisfiesH5_of_extInput_eq_zero hI) h6
    (by simpa using hM) σ ψ

/-- Norm-form global attractivity of the zero equilibrium under `(H4)`, `(H6)`, and
`(asys.comparisonMatrix F G).IsMMatrix`. -/
theorem tendsto_norm_solution_zero_of_h6 (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hI : asys.extInput = 0) (h4 : asys.toSystem.SatisfiesH4)
    (h6 : asys.toSystem.SatisfiesH6 F G) (hM : (asys.comparisonMatrix F G).IsMMatrix)
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖asys.toSystem.solution σ ψ (m : ℤ)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (asys.tendsto_solution_zero_of_h6 hI h4 h6 hM σ ψ)

/-- Global attractivity of the zero equilibrium for an autonomous Hopfield network with
`extInput = 0` under `(H4)`, `(H6*)`, and singular permutation-irreducible M-matrix structure of
`asys.comparisonMatrix F G` (Corollary 3.5, item `(2)`). -/
theorem tendsto_solution_zero_of_h6Star_singular_irreducible
    (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hI : asys.extInput = 0) (h4 : asys.toSystem.SatisfiesH4)
    (h6s : asys.toSystem.SatisfiesH6Star F G)
    (hsing : (asys.comparisonMatrix F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (asys.comparisonMatrix F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ asys.toSystem.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  asys.toSystem.tendsto_solution_zero_of_h6Star_singular_irreducible
    asys.toSystem_satisfiesH1 asys.toSystem_satisfiesH2 asys.toSystem_satisfiesH3 h4
    (asys.toSystem_satisfiesH5_of_extInput_eq_zero hI) h6s (by simpa using hsing)
    (by simpa using hirr) σ ψ

/-- Norm-form global attractivity of the zero equilibrium under `(H4)`, `(H6*)`, and singular
permutation-irreducible M-matrix structure of `asys.comparisonMatrix F G`. -/
theorem tendsto_norm_solution_zero_of_h6Star_singular_irreducible
    (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hI : asys.extInput = 0) (h4 : asys.toSystem.SatisfiesH4)
    (h6s : asys.toSystem.SatisfiesH6Star F G)
    (hsing : (asys.comparisonMatrix F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (asys.comparisonMatrix F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖asys.toSystem.solution σ ψ (m : ℤ)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (asys.tendsto_solution_zero_of_h6Star_singular_irreducible hI h4 h6s hsing hirr σ ψ)

/-- Predicate stating that `xStar : Fin n → ℝ` is an equilibrium point of `asys`
(Equation `(24)`). -/
def IsEquilibrium (asys : AutonomousHopfieldSystem n P) (xStar : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, xStar i = asys.a i * xStar i +
    (∑ j : Fin n, ∑ p : Fin P, asys.b i j p * asys.f i j p (xStar j)) +
    (∑ j : Fin n, asys.c i j * ∑' l : ℕ, asys.ζ i j l * asys.g i j (xStar j)) + asys.extInput i

/-- Definitional expansion of `IsEquilibrium`. -/
theorem isEquilibrium_def (asys : AutonomousHopfieldSystem n P) (xStar : Fin n → ℝ) :
    asys.IsEquilibrium xStar ↔ ∀ i : Fin n, xStar i = asys.a i * xStar i +
      (∑ j : Fin n, ∑ p : Fin P, asys.b i j p * asys.f i j p (xStar j)) +
      (∑ j : Fin n, asys.c i j * ∑' l : ℕ, asys.ζ i j l * asys.g i j (xStar j)) +
      asys.extInput i := by rfl

/-- Equilibrium-centered autonomous system with zero external input and shifted activations
`f̃_{ijp}(u) = f_{ijp}(u + x^*_j) - f_{ijp}(x^*_j)` and
`g̃_{ij}(u) = g_{ij}(u + x^*_j) - g_{ij}(x^*_j)`. -/
def shiftEquilibrium (asys : AutonomousHopfieldSystem n P) (xStar : Fin n → ℝ) :
    AutonomousHopfieldSystem n P where
  a := asys.a
  abs_a_lt_one := asys.abs_a_lt_one
  ν := asys.ν
  b := asys.b
  τ := asys.τ
  c := asys.c
  ζ := asys.ζ
  f i j p u := asys.f i j p (u + xStar j) - asys.f i j p (xStar j)
  g i j u := asys.g i j (u + xStar j) - asys.g i j (xStar j)
  extInput := 0

/-- Subtracting an equilibrium `xStar` from `asys.toSystem.solution σ ψ` yields the trajectory of
`asys.shiftEquilibrium xStar` with shifted initial history `s ↦ ψ s - xStar`. -/
theorem solution_sub_equilibrium (asys : AutonomousHopfieldSystem n P) {xStar : Fin n → ℝ}
    (heq : asys.IsEquilibrium xStar) (h4 : asys.toSystem.SatisfiesH4)
    (hg_cont : ∀ i j : Fin n, Continuous (asys.g i j))
    (σ : ℕ) (ψ : PastHistory n) (t : ℤ) :
    asys.toSystem.solution σ ψ t - xStar =
      (asys.shiftEquilibrium xStar).toSystem.solution σ
        (PastHistory.ofBounded (fun s : PastIndex ↦ ψ s - xStar)
          ⟨‖ψ‖ + ‖xStar‖, fun s ↦ (norm_sub_le (ψ s) xStar).trans
            (add_le_add_left (ψ.norm_apply_le_norm s) _)⟩) t := by
  let ψz : PastHistory n := PastHistory.ofBounded (fun s : PastIndex ↦ ψ s - xStar)
    ⟨‖ψ‖ + ‖xStar‖, fun s ↦ (norm_sub_le (ψ s) xStar).trans
      (add_le_add_left (ψ.norm_apply_le_norm s) _)⟩
  have hstage : ∀ k : ℕ, ∀ s : ℤ, s ≤ ((σ + k : ℕ) : ℤ) →
      asys.toSystem.solution σ ψ s - xStar =
        (asys.shiftEquilibrium xStar).toSystem.solution σ ψz s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs' : s ≤ (σ : ℤ) := by simpa using hs
      rw [asys.toSystem.solution_of_le σ ψ hs',
        (asys.shiftEquilibrium xStar).toSystem.solution_of_le σ ψz hs']
      simp [ψz]
    | succ k ih =>
      intro s hs
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact ih s (by push_cast at hlt ⊢; omega)
      · set m : ℕ := σ + k
        have hm : σ ≤ m := Nat.le_add_right σ k
        have hs_eq : ((σ + (k + 1) : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast [m]; omega
        rw [hs_eq]; ext i
        rw [Pi.sub_apply, asys.toSystem.solution_step σ ψ hm i,
          (asys.shiftEquilibrium xStar).toSystem.solution_step σ ψz hm i, heq i]
        simp only [toSystem_a, toSystem_ν, toSystem_b, toSystem_τ, toSystem_c, toSystem_ζ,
          toSystem_f, toSystem_g, toSystem_extInput, shiftEquilibrium, Pi.zero_apply]
        have hle_m : ∀ d : ℕ, (m : ℤ) - (d : ℤ) ≤ ((σ + k : ℕ) : ℤ) := fun d ↦ by
          push_cast [m]; omega
        have hdiff (d : ℕ) (j : Fin n) :
            asys.toSystem.solution σ ψ ((m : ℤ) - (d : ℤ)) j =
              (asys.shiftEquilibrium xStar).toSystem.solution σ ψz ((m : ℤ) - (d : ℤ)) j +
                xStar j := by
          have hd := congrFun (ih _ (hle_m d)) j
          rw [Pi.sub_apply] at hd
          linarith
        have hsum_f : (∑ j : Fin n, ∑ p : Fin P, asys.b i j p *
            asys.f i j p (asys.toSystem.solution σ ψ ((m : ℤ) - (asys.τ i j p : ℤ)) j)) -
            (∑ j : Fin n, ∑ p : Fin P, asys.b i j p * asys.f i j p (xStar j)) =
            ∑ j : Fin n, ∑ p : Fin P, asys.b i j p *
              (asys.f i j p ((asys.shiftEquilibrium xStar).toSystem.solution σ ψz
                ((m : ℤ) - (asys.τ i j p : ℤ)) j + xStar j) - asys.f i j p (xStar j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hdiff (asys.τ i j p) j]; ring
        have hsum_g : (∑ j : Fin n, asys.c i j *
            ∑' l : ℕ, asys.ζ i j l *
              asys.g i j (asys.toSystem.solution σ ψ ((m : ℤ) - (l : ℤ)) j)) -
            (∑ j : Fin n, asys.c i j * ∑' l : ℕ, asys.ζ i j l * asys.g i j (xStar j)) =
            ∑ j : Fin n, asys.c i j *
              ∑' l : ℕ, asys.ζ i j l *
                (asys.g i j ((asys.shiftEquilibrium xStar).toSystem.solution σ ψz
                  ((m : ℤ) - (l : ℤ)) j + xStar j) - asys.g i j (xStar j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hs1 : Summable fun l : ℕ ↦
              asys.ζ i j l * asys.g i j (asys.toSystem.solution σ ψ ((m : ℤ) - (l : ℤ)) j) :=
            asys.toSystem.summable_distributedTerm_solution σ ψ (fun a b ↦ h4.summable a b)
              hg_cont m i j
          have hs2 : Summable fun l : ℕ ↦ asys.ζ i j l * asys.g i j (xStar j) :=
            (h4.summable i j).of_abs.mul_right _
          rw [← mul_sub]
          congr 1
          rw [← hs1.tsum_sub hs2]
          refine tsum_congr fun l ↦ ?_
          rw [hdiff l j]; ring
        have hself : asys.a i * asys.toSystem.solution σ ψ ((m : ℤ) - (asys.ν i : ℤ)) i -
            asys.a i * xStar i =
            asys.a i *
              (asys.shiftEquilibrium xStar).toSystem.solution σ ψz
                ((m : ℤ) - (asys.ν i : ℤ)) i := by
          rw [hdiff (asys.ν i) i]; ring
        dsimp only [shiftEquilibrium] at hsum_f hsum_g hself
        linarith
  exact hstage (t - (σ : ℤ)).toNat t (by push_cast; omega)

/-- Global attractivity of an equilibrium `xStar` under `(H4)`, `(H6†)`, and singular
permutation-irreducible M-matrix structure of `asys.comparisonMatrix F G` (Corollary 3.8). -/
theorem tendsto_solution_equilibrium_of_h6Dagger (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    {xStar : Fin n → ℝ} (heq : asys.IsEquilibrium xStar)
    (h4 : asys.toSystem.SatisfiesH4) (h6d : asys.toSystem.SatisfiesH6Dagger F G)
    (hsing : (asys.comparisonMatrix F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (asys.comparisonMatrix F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ asys.toSystem.solution σ ψ (m : ℤ)) atTop (𝓝 xStar) := by
  rw [DiscreteHopfieldSystem.satisfiesH6Dagger_iff] at h6d
  have h6s : (asys.shiftEquilibrium xStar).toSystem.SatisfiesH6Star F G := by
    rw [DiscreteHopfieldSystem.satisfiesH6Star_iff]
    exact ⟨fun i j p ↦ (h6d.1 i j p).shift_sub_isH6StarActivation (xStar j),
      fun i j ↦ (h6d.2 i j).shift_sub_isH6StarActivation (xStar j)⟩
  have h4' : (asys.shiftEquilibrium xStar).toSystem.SatisfiesH4 := by
    rw [DiscreteHopfieldSystem.satisfiesH4_iff] at h4 ⊢
    exact h4
  have hconv := (asys.shiftEquilibrium xStar).tendsto_solution_zero_of_h6Star_singular_irreducible
    rfl h4' h6s hsing hirr σ (PastHistory.ofBounded (fun s : PastIndex ↦ ψ s - xStar)
      ⟨‖ψ‖ + ‖xStar‖, fun s ↦ (norm_sub_le (ψ s) xStar).trans
        (add_le_add_left (ψ.norm_apply_le_norm s) _)⟩)
  have hsub : Tendsto (fun m : ℕ ↦ asys.toSystem.solution σ ψ (m : ℤ) - xStar) atTop (𝓝 0) := by
    refine hconv.congr fun m ↦ ?_
    exact (asys.solution_sub_equilibrium heq h4
      (fun i j ↦ (h6d.2 i j).continuous) σ ψ (m : ℤ)).symm
  simpa using hsub.add_const xStar

/-- Norm-form global attractivity `‖asys.toSystem.solution σ ψ (m : ℤ) - xStar‖ → 0` under `(H4)`,
`(H6†)`, and singular permutation-irreducible M-matrix structure of `asys.comparisonMatrix F G`. -/
theorem tendsto_norm_solution_sub_equilibrium_zero_of_h6Dagger
    (asys : AutonomousHopfieldSystem n P)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    {xStar : Fin n → ℝ} (heq : asys.IsEquilibrium xStar)
    (h4 : asys.toSystem.SatisfiesH4) (h6d : asys.toSystem.SatisfiesH6Dagger F G)
    (hsing : (asys.comparisonMatrix F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (asys.comparisonMatrix F G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ ‖asys.toSystem.solution σ ψ (m : ℤ) - xStar‖) atTop (𝓝 0) := by
  have h :=
    (asys.tendsto_solution_equilibrium_of_h6Dagger heq h4 h6d hsing hirr σ ψ).sub_const xStar
  rw [sub_self] at h
  exact tendsto_zero_iff_norm_tendsto_zero.mp h

end AutonomousAttractivity

end AutonomousHopfieldSystem

section SpecialModels

variable {n : ℕ}

/-- Smooth sigmoidal criterion from Remark 3.6: if `f : ℝ → ℝ` is differentiable with `f 0 = 0`,
`lim_{x→∞} f(x) = 1`, `lim_{x→-∞} f(x) = -1`, `deriv f 0 = 1`, and `0 < deriv f x < 1` for all
`x ≠ 0`, then `IsH6Activation f 1`. -/
theorem isH6Activation_of_deriv_lt_one {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf0 : f 0 = 0) (htop : Tendsto f atTop (𝓝 1)) (hbot : Tendsto f atBot (𝓝 (-1)))
    (hd0 : deriv f 0 = 1) (hd : ∀ x : ℝ, x ≠ 0 → 0 < deriv f x ∧ deriv f x < 1) :
    IsH6Activation f 1 := by
  have hd_pos : ∀ x : ℝ, 0 < deriv f x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hd0]; exact zero_lt_one
    · exact (hd x hx).1
  have hmono : StrictMono f := fun x y hxy ↦ by
    obtain ⟨c, _, hderiv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
      hf_diff.continuous.continuousOn (fun z _ ↦ (hf_diff z).hasDerivAt)
    have hpos_div : 0 < (f y - f x) / (y - x) := hderiv ▸ hd_pos c
    have hsub_pos : 0 < f y - f x := (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hpos_div
    linarith
  have habs_le_one : ∀ x : ℝ, |f x| ≤ 1 := fun x ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · exact le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun y hy ↦ hmono.monotone hy⟩)
    · exact ge_of_tendsto htop (eventually_atTop.mpr ⟨x, fun y hy ↦ hmono.monotone hy⟩)
  rw [isH6Activation_iff]
  refine ⟨hf_diff.continuous, zero_lt_one, fun u _ ↦ habs_le_one u, fun u _ hu0 ↦ ?_⟩
  rw [one_mul]
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hneg
      hf_diff.continuous.continuousOn (fun z _ ↦ (hf_diff z).hasDerivAt)
    have hc_ne : c ≠ 0 := hc.2.ne
    have hlt1 : deriv f c < 1 := (hd c hc_ne).2
    have hneg_u : 0 < -u := neg_pos.mpr hneg
    have hslope : -f u = deriv f c * (-u) := by
      rw [hderiv, hf0, zero_sub, zero_sub, div_mul_cancel₀ _ (neg_ne_zero.mpr hu0)]
    have hfu_neg : f u < 0 := by
      have : 0 < -f u := by rw [hslope]; exact mul_pos (hd_pos c) hneg_u
      linarith
    rw [abs_of_neg hfu_neg, abs_of_neg hneg, hslope]
    exact mul_lt_of_lt_one_left hneg_u hlt1
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope f (deriv f) hpos
      hf_diff.continuous.continuousOn (fun z _ ↦ (hf_diff z).hasDerivAt)
    have hc_ne : c ≠ 0 := hc.1.ne'
    have hlt1 : deriv f c < 1 := (hd c hc_ne).2
    have hslope : f u = deriv f c * u := by
      rw [hderiv, hf0, sub_zero, sub_zero, div_mul_cancel₀ _ hu0]
    have hfu_pos : 0 < f u := by rw [hslope]; exact mul_pos (hd_pos c) hpos
    rw [abs_of_pos hfu_pos, abs_of_pos hpos, hslope]
    exact mul_lt_of_lt_one_left hpos hlt1

/-- Finite-delay autonomous Hopfield system (Model `(21)`). -/
noncomputable def finiteDelaySystem (a : Fin n → ℝ) (ha : ∀ i, |a i| < 1)
    (b : Fin n → Fin n → ℝ) (τ : Fin n → Fin n → ℕ) (f : Fin n → ℝ → ℝ) :
    AutonomousHopfieldSystem n 1 where
  a := a
  abs_a_lt_one := ha
  ν _ := 0
  b i j _ := b i j
  τ i j _ := τ i j
  c _ _ := 0
  ζ _ _ l := (1 / 2 : ℝ) ^ (l + 1)
  f _ j _ := f j
  g _ _ _ := 0
  extInput _ := 0

/-- Comparison matrix `ℒ = diag(1 - |a_i|) - [|b_{ij}| F_j]` for Model `(21)` (Equation `(22)`). -/
def finiteDelayMatrix (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) (F : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ 1 - |a i|) - Matrix.of fun i j ↦ |b i j| * F j

/-- Global attractivity for the finite-delay autonomous model `(21)` under `(H6)` and
`(finiteDelayMatrix a b F).IsMMatrix` (Remark 3.6). -/
theorem tendsto_solution_zero_of_finiteDelay_h6 {a : Fin n → ℝ} (ha : ∀ i, |a i| < 1)
    {b : Fin n → Fin n → ℝ} {τ : Fin n → Fin n → ℕ} {f : Fin n → ℝ → ℝ} {F : Fin n → ℝ}
    (hf : ∀ j, IsH6Activation (f j) (F j)) (hL : (finiteDelayMatrix a b F).IsMMatrix)
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ (finiteDelaySystem a ha b τ f).toSystem.solution σ ψ (m : ℤ))
      atTop (𝓝 0) := by
  have h4 : (finiteDelaySystem a ha b τ f).toSystem.SatisfiesH4 := by
    rw [DiscreteHopfieldSystem.satisfiesH4_iff]
    intro _ _
    have hgeom : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l)
        ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hgeom
    refine hgeom.congr_fun fun l ↦ ?_
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (l + 1) := by positivity
    simp only [finiteDelaySystem, AutonomousHopfieldSystem.toSystem, abs_of_nonneg hpos]; ring
  have h6 : (finiteDelaySystem a ha b τ f).toSystem.SatisfiesH6
      (fun _ j _ ↦ F j) (fun _ _ ↦ 1) := by
    rw [DiscreteHopfieldSystem.satisfiesH6_iff]
    refine ⟨fun _ j _ ↦ hf j, fun _ _ ↦ ?_⟩
    rw [isH6Activation_iff]
    exact ⟨continuous_const, zero_lt_one,
      fun _ _ ↦ by simp [finiteDelaySystem, AutonomousHopfieldSystem.toSystem],
      fun _ _ hu ↦ by
        simpa [finiteDelaySystem, AutonomousHopfieldSystem.toSystem] using abs_pos.mpr hu⟩
  have hM : ((finiteDelaySystem a ha b τ f).comparisonMatrix
      (fun _ j _ ↦ F j) (fun _ _ ↦ 1)).IsMMatrix := by
    have heq : (finiteDelaySystem a ha b τ f).comparisonMatrix
        (fun _ j _ ↦ F j) (fun _ _ ↦ 1) = finiteDelayMatrix a b F := by
      ext i j; by_cases hij : i = j <;> simp [finiteDelaySystem,
        AutonomousHopfieldSystem.comparisonMatrix_def, finiteDelayMatrix, hij]
    rwa [heq]
  exact (finiteDelaySystem a ha b τ f).tendsto_solution_zero_of_h6 rfl h4 h6 hM σ ψ

/-- Autonomous Hopfield system with instantaneous, discrete-delay, and infinite distributed-delay
terms (Model `(23)`). -/
def jj2022System (a : Fin n → ℝ) (ha : ∀ i, |a i| < 1) (ν : Fin n → ℕ)
    (b₁ b₂ c : Fin n → Fin n → ℝ) (τ₂ : Fin n → Fin n → ℕ)
    (ζ : Fin n → Fin n → ℕ → ℝ) (g : Fin n → ℝ → ℝ) :
    AutonomousHopfieldSystem n 2 where
  a := a
  abs_a_lt_one := ha
  ν := ν
  b i j p := if p = 0 then b₁ i j else b₂ i j
  τ i j p := if p = 0 then 0 else τ₂ i j
  c := c
  ζ := ζ
  f _ j _ := g j
  g _ j := g j
  extInput _ := 0

/-- Comparison matrix `ℰ = diag(1 - |a_i|) - [(|b_{ij1}| + |b_{ij2}| + |c_{ij}|) G_j]` for
Model `(23)` (Equation `(24)`). -/
def jj2022Matrix (a : Fin n → ℝ) (b₁ b₂ c : Fin n → Fin n → ℝ) (G : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ 1 - |a i|) -
    Matrix.of fun i j ↦ (|b₁ i j| + |b₂ i j| + |c i j|) * G j

/-- Global attractivity of the zero solution for Model `(23)` under `(H4)`, `(H6*)`, and singular
permutation-irreducible M-matrix structure of `jj2022Matrix a b₁ b₂ c G` (Remark 3.7). -/
theorem tendsto_solution_zero_of_jj2022_singular_irreducible {a : Fin n → ℝ}
    (ha : ∀ i, |a i| < 1) {ν : Fin n → ℕ} {b₁ b₂ c : Fin n → Fin n → ℝ}
    {τ₂ : Fin n → Fin n → ℕ} {ζ : Fin n → Fin n → ℕ → ℝ} {g : Fin n → ℝ → ℝ}
    {G : Fin n → ℝ} (hζ : ∀ i j : Fin n, HasSum (fun l : ℕ ↦ |ζ i j l|) 1)
    (hg : ∀ j : Fin n, IsH6StarActivation (g j) (G j))
    (hsing : (jj2022Matrix a b₁ b₂ c G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (jj2022Matrix a b₁ b₂ c G))
    (σ : ℕ) (ψ : PastHistory n) :
    Tendsto (fun m : ℕ ↦ (jj2022System a ha ν b₁ b₂ c τ₂ ζ g).toSystem.solution σ ψ (m : ℤ))
      atTop (𝓝 0) := by
  have h6s : (jj2022System a ha ν b₁ b₂ c τ₂ ζ g).toSystem.SatisfiesH6Star
      (fun _ j _ ↦ G j) (fun _ j ↦ G j) := by
    rw [DiscreteHopfieldSystem.satisfiesH6Star_iff]
    exact ⟨fun _ j _ ↦ hg j, fun _ j ↦ hg j⟩
  have h4 : (jj2022System a ha ν b₁ b₂ c τ₂ ζ g).toSystem.SatisfiesH4 := by
    rw [DiscreteHopfieldSystem.satisfiesH4_iff]
    exact hζ
  have heq : (jj2022System a ha ν b₁ b₂ c τ₂ ζ g).comparisonMatrix
      (fun _ j _ ↦ G j) (fun _ j ↦ G j) = jj2022Matrix a b₁ b₂ c G := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [jj2022System, AutonomousHopfieldSystem.comparisonMatrix_def, jj2022Matrix,
        Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    · simp only [jj2022System, AutonomousHopfieldSystem.comparisonMatrix_def, jj2022Matrix,
        Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, one_ne_zero]
      ring
  exact (jj2022System a ha ν b₁ b₂ c τ₂ ζ g).tendsto_solution_zero_of_h6Star_singular_irreducible
    rfl h4 h6s (heq ▸ hsing) (heq ▸ hirr) σ ψ

end SpecialModels

end Papers.arxiv_2502_11016
