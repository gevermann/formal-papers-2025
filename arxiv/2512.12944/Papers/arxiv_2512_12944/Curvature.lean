module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.QLayer
public import Mathlib.Combinatorics.Quiver.Path

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Questioning, Parallel Transport, and NQS-Curvature (`arXiv:2512.12944v1`, §6)

Formalizes Section 6 of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A
Riemannian-Style Framework for Quantum Channels* (`arXiv:2512.12944v1`):

- **Sensitivity triples** (`IsSensitivityTriple`, `sensitivitySpace`,
  `mem_sensitivitySpace_iff_isPoissonPair`): triples `(dN, dL, dρ)` satisfying `dL = Ξ(dN)` and the
  linearized stationarity (Poisson) equation `L(dρ) = -dL(ρ₀)` with `Tr(dρ) = 0` and `dρᴴ = dρ`,
  forming a real linear subspace `T_C`.
- **NQS-connection and parallel transport** (`NQSConnection`, `parallelTransport`,
  `parallelTransport_comp`): linear transport maps `Γ_{C → C'} : T_C →ₗ[ℝ] T_{C'}` along directed
  edges of a context quiver, composed inductively along paths `C₀ → C₁ → ⋯ → C_k`.
- **NQS-curvature** (`nqsCurvature`, `nqsCurvature_nil`, `nqsCurvature_eq_zero_iff`): holonomy
  deviation `R(γ) = Γ_{C_{k-1} → C_k} ∘ ⋯ ∘ Γ_{C_0 → C_1} - id_{T_{C_0}}` around a closed loop `γ`.
- **Qutrit `SU(3)` holonomy example** (`qutritGellMann3`, `qutritGellMann8`, `qutritCartanFamily`,
  `qutritSwap23`, `qutritSwap23_det`, `qutritPartialSwap`, `isQuantumChannel_qutritPartialSwap`,
  `qutrit_loop_holonomy_curvature`, `qutrit_sensitivity_loop_holonomy`): explicit computation on
  `M₃(ℂ)` with Gell-Mann Cartan generators `λ₃, λ₈` and a genuine `SU(3)` partial-swap channel
  `Ψ_θ`, proving `q̃^{(1)} - q^{(1)} = θ² K q^{(1)}` with nonzero curvature kernel `K` on both
  charge space and the full sensitivity space `T_C`.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`, Section 6):
- Definition 6.1 (`\label{eq:sensitivity-triple}`): `IsSensitivityTriple`, `sensitivitySpace`.
- Definition 6.3 (NQS-connection): `NQSConnection`, `parallelTransport`.
- Definition 6.4 (`\label{eq:NQS-curvature}`): `nqsCurvature`.
- Section 6.4 & Proposition 6.6 (`\label{eq:partial-swap}`–`\label{eq:qutrit-holonomy}`):
  `qutritSwap23`, `qutritPartialSwap`, `cartanCharge_qutritPartialSwap`,
  `qutrit_loop_holonomy_curvature`, `qutrit_sensitivity_loop_holonomy`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_12944

/-! ### Sections 6.1–6.3: Sensitivity Triples, NQS-Connections, and NQS-Curvature -/

section SensitivityAndCurvature

variable {n : Type*} [Fintype n]

/-- A triple `(dN, dL, dρ)` is a *sensitivity triple* at context `(Ξ, L, ρ₀)` if `dL = Ξ dN`,
`L dρ = -(dL ρ₀)` (the linearized stationarity equation), `Tr(dρ) = 0`, and `dρ` is Hermitian. -/
def IsSensitivityTriple {T_N : Type*} [AddCommGroup T_N] [Module ℝ T_N]
    (Ξ : T_N →ₗ[ℝ] (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (t : T_N × (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) × Matrix n n ℂ) : Prop :=
  t.2.1 = Ξ t.1 ∧ L t.2.2 = -(t.2.1 ρ₀) ∧ t.2.2.trace = 0 ∧ t.2.2.IsHermitian

theorem isSensitivityTriple_def {T_N : Type*} [AddCommGroup T_N] [Module ℝ T_N]
    (Ξ : T_N →ₗ[ℝ] (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (t : T_N × (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) × Matrix n n ℂ) :
    IsSensitivityTriple Ξ L ρ₀ t =
      (t.2.1 = Ξ t.1 ∧ L t.2.2 = -(t.2.1 ρ₀) ∧ t.2.2.trace = 0 ∧ t.2.2.IsHermitian) := by rfl

@[simp]
theorem isSensitivityTriple_iff {T_N : Type*} [AddCommGroup T_N] [Module ℝ T_N]
    {Ξ : T_N →ₗ[ℝ] (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ₀ : Matrix n n ℂ}
    {t : T_N × (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) × Matrix n n ℂ} :
    IsSensitivityTriple Ξ L ρ₀ t ↔
      t.2.1 = Ξ t.1 ∧ L t.2.2 = -(t.2.1 ρ₀) ∧ t.2.2.trace = 0 ∧ t.2.2.IsHermitian := by
  exact Iff.rfl

/-- The real vector subspace `T_C` of sensitivity triples at a context `(Ξ, L, ρ₀)`. -/
def sensitivitySpace {T_N : Type*} [AddCommGroup T_N] [Module ℝ T_N]
    (Ξ : T_N →ₗ[ℝ] (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) :
    Submodule ℝ (T_N × (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) × Matrix n n ℂ) where
  carrier := { t | IsSensitivityTriple Ξ L ρ₀ t }
  zero_mem' := ⟨by simp, by simp, Matrix.trace_zero n ℂ, Matrix.isHermitian_zero⟩
  add_mem' {t₁ t₂} h₁ h₂ := by
    rcases h₁ with ⟨h1a, h1b, h1c, h1d⟩
    rcases h₂ with ⟨h2a, h2b, h2c, h2d⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [h1a, h2a]
    · simp [map_add, h1b, h2b, add_comm]
    · simp [Matrix.trace_add, h1c, h2c]
    · exact h1d.add h2d
  smul_mem' c {t} ht := by
    rcases ht with ⟨ha, hb, hc, hd⟩
    have hLsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), L (r • M) = r • L M := by
      intro r M
      have hrc : r • M = (r : ℂ) • M := by
        ext i j
        simp [Complex.real_smul]
      have hrc2 : r • L M = (r : ℂ) • L M := by
        ext i j
        simp [Complex.real_smul]
      rw [hrc, hrc2, L.map_smul]
    have htrsmul : (c • t.2.2).trace = 0 := by
      have hrc : c • t.2.2 = (c : ℂ) • t.2.2 := by
        ext i j
        simp [Complex.real_smul]
      rw [hrc, Matrix.trace_smul, hc, smul_zero]
    have hherm : (c • t.2.2).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hd.eq]
    refine ⟨?_, ?_, htrsmul, hherm⟩
    · simp [ha, map_smul]
    · simp only [Prod.smul_snd, hLsmul, hb, smul_neg]
      rfl

/-- Membership in `sensitivitySpace` connects directly to the Q-layer Poisson equation
`IsPoissonPair` (Definition 3.6). -/
theorem mem_sensitivitySpace_iff_isPoissonPair {T_N : Type*} [AddCommGroup T_N] [Module ℝ T_N]
    {Ξ : T_N →ₗ[ℝ] (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)}
    {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ₀ : Matrix n n ℂ}
    {t : T_N × (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) × Matrix n n ℂ} :
    t ∈ sensitivitySpace Ξ L ρ₀ ↔ t.2.1 = Ξ t.1 ∧ IsPoissonPair L ρ₀ t.2.1 t.2.2 := by
  simp [sensitivitySpace, isPoissonPair_iff]

/-- An *NQS-connection* on a quiver `V` with tangent spaces `T : V → Type*` assigns to each
oriented edge `e : u ⟶ v` a real-linear parallel transport map `Γ u v e : T u →ₗ[ℝ] T v`. -/
structure NQSConnection (V : Type*) [Quiver V] (T : V → Type*)
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)] where
  /-- Transport linear map along each oriented edge `u ⟶ v`. -/
  transport : ∀ {u v : V}, (u ⟶ v) → (T u →ₗ[ℝ] T v)

/-- Parallel transport of sensitivity data along an oriented path `p : Quiver.Path u v`
by sequential composition `Γ_{C_{k-1} → C_k} ∘ ⋯ ∘ Γ_{C_0 → C_1}`. -/
def parallelTransport {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) : ∀ {u v : V}, Quiver.Path u v → (T u →ₗ[ℝ] T v)
  | _, _, Quiver.Path.nil => LinearMap.id
  | _, _, Quiver.Path.cons p e => Γ.transport e ∘ₗ parallelTransport Γ p

@[simp]
theorem parallelTransport_nil {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) (u : V) :
    parallelTransport Γ (Quiver.Path.nil : Quiver.Path u u) = LinearMap.id := by
  simp [parallelTransport]

@[simp]
theorem parallelTransport_cons {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) {u v w : V} (p : Quiver.Path u v) (e : v ⟶ w) :
    parallelTransport Γ (Quiver.Path.cons p e) = Γ.transport e ∘ₗ parallelTransport Γ p := by
  simp [parallelTransport]

/-- Functoriality of parallel transport under path concatenation. -/
theorem parallelTransport_comp {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    parallelTransport Γ (p.comp q) = parallelTransport Γ q ∘ₗ parallelTransport Γ p := by
  induction q with
  | nil => simp
  | cons q' e ih =>
    simp [Quiver.Path.comp_cons, parallelTransport_cons, ih, LinearMap.comp_assoc]

/-- **NQS-curvature operator** `R(γ) = Γ_{C_{k-1} → C_k} ∘ ⋯ ∘ Γ_{C_0 → C_1} - id_{T_{C_0}}`
measuring the non-commutativity of questioning transport along a closed loop `γ`. -/
def nqsCurvature {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) {c₀ : V} (γ : Quiver.Path c₀ c₀) : T c₀ →ₗ[ℝ] T c₀ :=
  parallelTransport Γ γ - LinearMap.id

theorem nqsCurvature_def {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) {c₀ : V} (γ : Quiver.Path c₀ c₀) :
    nqsCurvature Γ γ = parallelTransport Γ γ - LinearMap.id := by rfl

@[simp]
theorem nqsCurvature_nil {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) (c₀ : V) :
    nqsCurvature Γ (Quiver.Path.nil : Quiver.Path c₀ c₀) = 0 := by
  simp [nqsCurvature_def]

theorem nqsCurvature_eq_zero_iff {V : Type*} [Quiver V] {T : V → Type*}
    [∀ c : V, AddCommGroup (T c)] [∀ c : V, Module ℝ (T c)]
    (Γ : NQSConnection V T) {c₀ : V} (γ : Quiver.Path c₀ c₀) :
    nqsCurvature Γ γ = 0 ↔ parallelTransport Γ γ = LinearMap.id :=
  sub_eq_zero

end SensitivityAndCurvature

/-! ### Section 6.4: Qutrit `SU(3)` Partial-Swap Holonomy Example (Proposition 6.6) -/

section QutritHolonomy

/-- Diagonal Gell-Mann Cartan generator `λ₃ = diag(1, -1, 0)` on `M₃(ℂ)`. -/
noncomputable def qutritGellMann3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then -1 else 0

theorem qutritGellMann3_def :
    qutritGellMann3 =
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then -1 else 0 := by rfl

/-- Diagonal Gell-Mann Cartan generator `λ₈ = (1 / √3) diag(1, 1, -2)` on `M₃(ℂ)`. -/
noncomputable def qutritGellMann8 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then 1 else -2

theorem qutritGellMann8_def :
    qutritGellMann8 =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else if i = 1 then 1 else -2 := by
  rfl

/-- Two-element Cartan family `(λ₃, λ₈)` for the qutrit pointer algebra `M₃(ℂ)`. -/
noncomputable def qutritCartanFamily : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun a ↦ if a = 0 then qutritGellMann3 else qutritGellMann8

theorem qutritCartanFamily_def :
    qutritCartanFamily = fun a ↦ if a = 0 then qutritGellMann3 else qutritGellMann8 := by rfl

theorem isHermitian_qutritGellMann3 : qutritGellMann3.IsHermitian := by
  rw [qutritGellMann3_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

theorem isHermitian_qutritGellMann8 : qutritGellMann8.IsHermitian := by
  rw [qutritGellMann8_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  rw [← Matrix.IsHermitian, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

/-- `qutritCartanFamily` consists of mutually commuting Hermitian generators. -/
theorem isCartanFamily_qutritCartanFamily : IsCartanFamily qutritCartanFamily := by
  rw [isCartanFamily_iff]
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a
    · exact isHermitian_qutritGellMann3
    · exact isHermitian_qutritGellMann8
  · fin_cases a <;> fin_cases b
    · exact Commute.refl _
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qutritCartanFamily_def, qutritGellMann3_def, qutritGellMann8_def, Matrix.mul_apply,
          Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qutritCartanFamily_def, qutritGellMann3_def, qutritGellMann8_def, Matrix.mul_apply,
          Fin.sum_univ_three]
    · exact Commute.refl _

/-- Special unitary (`SU(3)`) swap matrix `U_swap = diag(-1, 1, 1) · swap_{23}` exchanging the
second and third qutrit basis states (`|2⟩ ↔ |3⟩` in 1-indexed notation) with `det U_swap = 1`. -/
def qutritSwap23 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem qutritSwap23_def :
    qutritSwap23 = !![(-1 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0] := by rfl

theorem qutritSwap23_conjTranspose : qutritSwap23ᴴ = qutritSwap23 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qutritSwap23_def]

theorem qutritSwap23_mul_self : qutritSwap23 * qutritSwap23 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qutritSwap23_def, Matrix.mul_apply, Fin.sum_univ_three]

theorem qutritSwap23_mem_unitaryGroup : qutritSwap23 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change qutritSwap23 * qutritSwap23ᴴ = 1
  rw [qutritSwap23_conjTranspose]
  exact qutritSwap23_mul_self

/-- `qutritSwap23` has unit determinant, so it belongs to `SU(3)`. -/
theorem qutritSwap23_det : qutritSwap23.det = 1 := by
  rw [qutritSwap23_def, Matrix.det_fin_three]
  norm_num

/-- Partial-swap coupling map `Ψ_θ(ρ) = (1 - θ) ρ + θ U_swap ρ U_swapᴴ` between contexts `C₁`
and `C₂` (`\label{eq:partial-swap}`). -/
noncomputable def qutritPartialSwap (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 - θ : ℝ) : ℂ) • LinearMap.id + (θ : ℂ) • Matrix.unitaryChannel qutritSwap23

theorem qutritPartialSwap_apply (θ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritPartialSwap θ ρ =
      ((1 - θ : ℝ) : ℂ) • ρ + (θ : ℂ) • (qutritSwap23 * ρ * qutritSwap23ᴴ) := by rfl

/-- For `0 ≤ θ ≤ 1`, the partial-swap map `Ψ_θ` is a CPTP quantum channel. -/
theorem isQuantumChannel_qutritPartialSwap {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Matrix.IsQuantumChannel (qutritPartialSwap θ) :=
  isQuantumChannel_convex_combo Matrix.IsQuantumChannel.id
    (Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup qutritSwap23_mem_unitaryGroup)
    (sub_nonneg.mpr h1) h0 (by ring)

/-- `2 × 2` reflection matrix `R` giving the action of `U_swap` on `(q₃, q₈)` Cartan charges. -/
noncomputable def qutritReflectionMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = 0 then (if b = 0 then 1 / 2 else Real.sqrt 3 / 2)
    else (if b = 0 then Real.sqrt 3 / 2 else -1 / 2)

theorem qutritReflectionMat_mul_self : qutritReflectionMat * qutritReflectionMat = 1 := by
  ext a b
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [qutritReflectionMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- `2 × 2` parallel-transport matrix `U(θ) = (1 - θ) I₂ + θ R` induced on `(q₃, q₈)` by
`qutritPartialSwap θ`. -/
noncomputable def qutritChargeTransportMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + θ • qutritReflectionMat

/-- Curvature kernel matrix `K = 2 (R - I₂)` governing the `O(θ²)` qutrit loop holonomy. -/
noncomputable def qutritHolonomyKernelMat : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (qutritReflectionMat - (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem qutritHolonomyKernelMat_ne_zero : qutritHolonomyKernelMat ≠ 0 := by
  intro h
  have h00 : qutritHolonomyKernelMat 0 0 = 0 := by rw [h]; rfl
  simp [qutritHolonomyKernelMat, qutritReflectionMat] at h00
  norm_num at h00

/-- Exact action of the partial swap `Ψ_θ` on the Cartan charge vector `(q₃, q₈)` of any
Hermitian matrix `ρ`: `q(Ψ_θ(ρ)) = U(θ) q(ρ)`. -/
theorem cartanCharge_qutritPartialSwap (θ : ℝ) {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsHermitian) :
    cartanCharge qutritCartanFamily (qutritPartialSwap θ ρ) =
      qutritChargeTransportMat θ *ᵥ cartanCharge qutritCartanFamily ρ := by
  have hdiag : ∀ i : Fin 3, (ρ i i).im = 0 := fun i ↦ by
    have h := congr_fun (congr_fun hρ.eq i) i
    simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using h
  have hswap0 : (qutritSwap23 * ρ * qutritSwap23ᴴ) 0 0 = ρ 0 0 := by
    rw [qutritSwap23_conjTranspose]
    simp [qutritSwap23_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hswap1 : (qutritSwap23 * ρ * qutritSwap23ᴴ) 1 1 = ρ 2 2 := by
    rw [qutritSwap23_conjTranspose]
    simp [qutritSwap23_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hswap2 : (qutritSwap23 * ρ * qutritSwap23ᴴ) 2 2 = ρ 1 1 := by
    rw [qutritSwap23_conjTranspose]
    simp [qutritSwap23_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hpsi0 : qutritPartialSwap θ ρ 0 0 = ((1 - θ : ℝ) : ℂ) * ρ 0 0 + (θ : ℂ) * ρ 0 0 := by
    simp [qutritPartialSwap_apply, hswap0]
  have hpsi1 : qutritPartialSwap θ ρ 1 1 = ((1 - θ : ℝ) : ℂ) * ρ 1 1 + (θ : ℂ) * ρ 2 2 := by
    simp [qutritPartialSwap_apply, hswap1]
  have hpsi2 : qutritPartialSwap θ ρ 2 2 = ((1 - θ : ℝ) : ℂ) * ρ 2 2 + (θ : ℂ) * ρ 1 1 := by
    simp [qutritPartialSwap_apply, hswap2]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  ext a
  fin_cases a
  · simp [qutritCartanFamily_def, qutritChargeTransportMat, qutritReflectionMat,
      qutritGellMann3_def, qutritGellMann8_def, cartanCharge_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      hpsi0, hpsi1, hpsi2, hdiag 0, hdiag 1, hdiag 2]
    field_simp [hne]
    ring_nf
    rw [hsq]
    ring
  · simp [qutritCartanFamily_def, qutritChargeTransportMat, qutritReflectionMat,
      qutritGellMann3_def, qutritGellMann8_def, cartanCharge_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      hpsi0, hpsi1, hpsi2, hdiag 0, hdiag 1, hdiag 2]
    field_simp [hne]
    ring_nf

/-- **Qutrit loop holonomy as NQS-curvature** (Proposition 6.6, `\label{eq:qutrit-holonomy}`):
transporting a charge vector `q` around the two-context loop `C₁ → C₂ → C₁` with forward
connection `U(θ)` and return connection `U(-θ)` yields
`R(γ)(q) = U(-θ) U(θ) q - q = θ² K q` with nonzero curvature kernel `K = 2(R - I₂)`. -/
theorem qutrit_loop_holonomy_curvature (θ : ℝ) (q : Fin 2 → ℝ) :
    let : Quiver (Fin 2) := ⟨fun i j ↦ PLift (i ≠ j)⟩
    let Γ : NQSConnection (Fin 2) (fun _ ↦ Fin 2 → ℝ) :=
      { transport := fun {u _} _ ↦ Matrix.toLin'
          (if u = 0 then qutritChargeTransportMat θ else qutritChargeTransportMat (-θ)) }
    let e₁₂ : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
    let e₂₁ : (1 : Fin 2) ⟶ 0 := ⟨by decide⟩
    let γ : Quiver.Path (0 : Fin 2) 0 :=
      Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e₁₂) e₂₁
    nqsCurvature Γ γ q = (θ ^ 2) • (qutritHolonomyKernelMat *ᵥ q) := by
  let : Quiver (Fin 2) := ⟨fun i j ↦ PLift (i ≠ j)⟩
  let Γ : NQSConnection (Fin 2) (fun _ ↦ Fin 2 → ℝ) :=
    { transport := fun {u _} _ ↦ Matrix.toLin'
        (if u = 0 then qutritChargeTransportMat θ else qutritChargeTransportMat (-θ)) }
  let e₁₂ : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
  let e₂₁ : (1 : Fin 2) ⟶ 0 := ⟨by decide⟩
  let γ : Quiver.Path (0 : Fin 2) 0 :=
    Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e₁₂) e₂₁
  simp only [nqsCurvature_def, parallelTransport_cons, parallelTransport_nil, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply, ↓reduceIte, one_ne_zero]
  rw [Matrix.mulVec_mulVec]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmat :
      qutritChargeTransportMat (-θ) * qutritChargeTransportMat θ - 1 =
        (θ ^ 2) • qutritHolonomyKernelMat := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qutritChargeTransportMat, qutritHolonomyKernelMat, qutritReflectionMat,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      rw [hsq] <;>
      ring
  calc
    (qutritChargeTransportMat (-θ) * qutritChargeTransportMat θ) *ᵥ q - q
      = (qutritChargeTransportMat (-θ) * qutritChargeTransportMat θ - 1) *ᵥ q := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = ((θ ^ 2) • qutritHolonomyKernelMat) *ᵥ q := by rw [hmat]
    _ = (θ ^ 2) • (qutritHolonomyKernelMat *ᵥ q) := Matrix.smul_mulVec _ _ _

/-- Maximally mixed qutrit stationary state `ρ₀ = (1 / 3) I₃` on `M₃(ℂ)`. -/
noncomputable def qutritMaxMixed : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem qutritMaxMixed_def :
    qutritMaxMixed = ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

private lemma qutritMaxMixed_trace : qutritMaxMixed.trace = 1 := by
  rw [qutritMaxMixed_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  norm_num

/-- For every real `θ`, `qutritPartialSwap θ` is trace-preserving on `M₃(ℂ)`. -/
theorem qutritPartialSwap_trace (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (qutritPartialSwap θ X).trace = X.trace := by
  rw [qutritPartialSwap_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  have hswap : (qutritSwap23 * X * qutritSwap23ᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, qutritSwap23_conjTranspose,
      qutritSwap23_mul_self, Matrix.one_mul]
  rw [hswap]
  push_cast
  ring

/-- For every real `θ`, `qutritPartialSwap θ` preserves Hermiticity on `M₃(ℂ)`. -/
theorem qutritPartialSwap_isHermitian (θ : ℝ) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X.IsHermitian) : (qutritPartialSwap θ X).IsHermitian := by
  simp only [qutritPartialSwap_apply, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  congr 2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

/-- For every real `θ`, `qutritPartialSwap θ` fixes the maximally mixed state `qutritMaxMixed`. -/
theorem qutritPartialSwap_qutritMaxMixed (θ : ℝ) :
    qutritPartialSwap θ qutritMaxMixed = qutritMaxMixed := by
  rw [qutritPartialSwap_apply, qutritMaxMixed_def]
  have hswap :
      qutritSwap23 * (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * qutritSwap23ᴴ =
        ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, qutritSwap23_conjTranspose,
      qutritSwap23_mul_self]
  rw [hswap, ← add_smul]
  have hcoeff : ((1 - θ : ℝ) : ℂ) + (θ : ℂ) = 1 := by
    push_cast
    ring
  rw [hcoeff, one_smul]

/-- Depolarizing GKLS generator `L(X) = Tr(X) ρ₀ - X` on `M₃(ℂ)` with stationary state
`qutritMaxMixed`. -/
noncomputable def qutritDepolarizingL :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  replaceChannel qutritMaxMixed - LinearMap.id

@[simp]
theorem qutritDepolarizingL_apply (X : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritDepolarizingL X = X.trace • qutritMaxMixed - X := by
  rw [qutritDepolarizingL, LinearMap.sub_apply, replaceChannel_apply, LinearMap.id_apply]

/-- Openness-to-generator response map `Ξ(dN)(A) = Tr(A) (dN - Tr(dN) ρ₀)` mapping an openness
perturbation `dN ∈ M₃(ℂ)` to a trace-annihilating generator perturbation on `M₃(ℂ)`. -/
noncomputable def qutritOpennessMap :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ) where
  toFun dN := replaceChannel (dN - dN.trace • qutritMaxMixed)
  map_add' dN₁ dN₂ := by
    ext A i j
    simp only [replaceChannel_apply, LinearMap.add_apply, Matrix.trace_add, add_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' r dN := by
    ext A i j
    have hrc : r • dN = (r : ℂ) • dN := by
      ext a b
      simp [Complex.real_smul]
    simp only [replaceChannel_apply, hrc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    ring

@[simp]
theorem qutritOpennessMap_apply (dN A : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritOpennessMap dN A = A.trace • (dN - dN.trace • qutritMaxMixed) :=
  replaceChannel_apply _ A

private lemma qutritDepolarizingL_qutritPartialSwap (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritDepolarizingL (qutritPartialSwap θ X) =
      qutritPartialSwap θ (qutritDepolarizingL X) := by
  rw [qutritDepolarizingL_apply, qutritDepolarizingL_apply, map_sub, map_smul,
    qutritPartialSwap_trace, qutritPartialSwap_qutritMaxMixed]

private lemma qutritOpennessMap_qutritPartialSwap (θ : ℝ) (dN : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritOpennessMap (qutritPartialSwap θ dN) =
      qutritPartialSwap θ ∘ₗ qutritOpennessMap dN := by
  refine LinearMap.ext fun A ↦ ?_
  rw [LinearMap.comp_apply, qutritOpennessMap_apply, qutritOpennessMap_apply, map_smul, map_sub,
    map_smul, qutritPartialSwap_trace, qutritPartialSwap_qutritMaxMixed]

/-- Real-linear transport map on the qutrit sensitivity space `T_C` induced by
`qutritPartialSwap θ`, mapping `(dN, dL, dρ)` to `(Ψ_θ(dN), Ψ_θ ∘ dL, Ψ_θ(dρ))`. -/
noncomputable def qutritSensitivityTransport (θ : ℝ) :
    sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed →ₗ[ℝ]
      sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed where
  toFun t :=
    ⟨(qutritPartialSwap θ t.1.1, qutritPartialSwap θ ∘ₗ t.1.2.1, qutritPartialSwap θ t.1.2.2), by
      rcases t.2 with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1, qutritOpennessMap_qutritPartialSwap]
      · simp only [LinearMap.comp_apply, qutritDepolarizingL_qutritPartialSwap, h2, map_neg]
      · rw [qutritPartialSwap_trace, h3]
      · exact qutritPartialSwap_isHermitian θ h4⟩
  map_add' t₁ t₂ := by
    apply Subtype.ext
    refine Prod.ext (map_add (qutritPartialSwap θ) _ _)
      (Prod.ext (LinearMap.comp_add _ _ _) (map_add (qutritPartialSwap θ) _ _))
  map_smul' r t := by
    apply Subtype.ext
    have hsmul : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
        qutritPartialSwap θ (r • M) = r • qutritPartialSwap θ M := fun M ↦
      (qutritPartialSwap θ).map_smul_of_tower r M
    refine Prod.ext (hsmul t.1.1) (Prod.ext ?_ (hsmul t.1.2.2))
    exact LinearMap.ext fun A ↦ hsmul (t.1.2.1 A)

@[simp]
theorem qutritSensitivityTransport_apply_snd_snd (θ : ℝ)
    (t : sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed) :
    (qutritSensitivityTransport θ t).1.2.2 = qutritPartialSwap θ t.1.2.2 := by rfl

/-- **Qutrit loop holonomy on sensitivity space** (Proposition 6.6, `\label{eq:qutrit-holonomy}`):
transporting any sensitivity triple `t = (dN, dL, dρ) ∈ T_C` around the two-context loop
`C₁ → C₂ → C₁` via `Ψ_θ` and `Ψ_{-θ}` induces the exact curvature
`q(R(γ)(t).dρ) = θ² K q(t.dρ)` on Cartan charges. -/
theorem qutrit_sensitivity_loop_holonomy (θ : ℝ)
    (t : sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed) :
    let : Quiver (Fin 2) := ⟨fun i j ↦ PLift (i ≠ j)⟩
    let Γ : NQSConnection (Fin 2)
        (fun _ ↦ sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed) :=
      { transport := fun {u _} _ ↦
          if u = 0 then qutritSensitivityTransport θ else qutritSensitivityTransport (-θ) }
    let e₁₂ : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
    let e₂₁ : (1 : Fin 2) ⟶ 0 := ⟨by decide⟩
    let γ : Quiver.Path (0 : Fin 2) 0 :=
      Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e₁₂) e₂₁
    cartanCharge qutritCartanFamily (nqsCurvature Γ γ t).1.2.2 =
      (θ ^ 2) • (qutritHolonomyKernelMat *ᵥ cartanCharge qutritCartanFamily t.1.2.2) := by
  let : Quiver (Fin 2) := ⟨fun i j ↦ PLift (i ≠ j)⟩
  let Γ : NQSConnection (Fin 2)
      (fun _ ↦ sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed) :=
    { transport := fun {u _} _ ↦
        if u = 0 then qutritSensitivityTransport θ else qutritSensitivityTransport (-θ) }
  let e₁₂ : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
  let e₂₁ : (1 : Fin 2) ⟶ 0 := ⟨by decide⟩
  let γ : Quiver.Path (0 : Fin 2) 0 :=
    Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e₁₂) e₂₁
  simp only [nqsCurvature_def, parallelTransport_cons, parallelTransport_nil, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, ↓reduceIte, one_ne_zero]
  change cartanCharge qutritCartanFamily
      (qutritPartialSwap (-θ) (qutritPartialSwap θ t.1.2.2) - t.1.2.2) =
    (θ ^ 2) • (qutritHolonomyKernelMat *ᵥ cartanCharge qutritCartanFamily t.1.2.2)
  have hρ : t.1.2.2.IsHermitian := t.2.2.2.2
  have hψρ : (qutritPartialSwap θ t.1.2.2).IsHermitian := qutritPartialSwap_isHermitian θ hρ
  have hsub :
      cartanCharge qutritCartanFamily
          (qutritPartialSwap (-θ) (qutritPartialSwap θ t.1.2.2) - t.1.2.2) =
        cartanCharge qutritCartanFamily (qutritPartialSwap (-θ) (qutritPartialSwap θ t.1.2.2)) -
          cartanCharge qutritCartanFamily t.1.2.2 := by
    ext a
    exact cartanCharge_sub qutritCartanFamily _ _ a
  rw [hsub, cartanCharge_qutritPartialSwap (-θ) hψρ, cartanCharge_qutritPartialSwap θ hρ]
  simpa only [nqsCurvature_def, parallelTransport_cons, parallelTransport_nil, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply, ↓reduceIte, one_ne_zero] using
    qutrit_loop_holonomy_curvature θ (cartanCharge qutritCartanFamily t.1.2.2)

/-- Non-vacuity witness: `(λ₃, Ξ(λ₃), λ₃)` is a nontrivial sensitivity triple in the qutrit
sensitivity space `T_C` with nonzero first Cartan charge `q₃(λ₃) = 2`. -/
theorem qutritGellMann3_mem_sensitivitySpace :
    (qutritGellMann3, qutritOpennessMap qutritGellMann3, qutritGellMann3) ∈
        sensitivitySpace qutritOpennessMap qutritDepolarizingL qutritMaxMixed ∧
      cartanCharge qutritCartanFamily qutritGellMann3 0 = 2 := by
  have htr : qutritGellMann3.trace = 0 := by
    simp [qutritGellMann3_def, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  refine ⟨⟨rfl, ?_, htr, isHermitian_qutritGellMann3⟩, ?_⟩
  · simp [qutritDepolarizingL_apply, qutritOpennessMap_apply, htr, qutritMaxMixed_trace]
  · simp [cartanCharge_def, qutritCartanFamily_def, qutritGellMann3_def, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_three]
    norm_num

end QutritHolonomy

end Papers.arxiv_2512_12944
