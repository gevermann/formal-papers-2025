module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Abstract Cryptography Framework and Quantum Channel Instantiation

This module formalizes Section 2 (`sec:AC`, `main.tex:210-275`) of Wiesner, Eisert, and Pappa,
*Unifying communication paradigms in measurement-based delegated quantum computing*
(`arXiv:2506.21988`).

## Main definitions

* `Papers.arxiv_2506_21988.ACSystem`: an Abstract Cryptography system of resources,
  interface-indexed converters, and a composition-non-increasing distinguishability pseudo-metric.
* `Papers.arxiv_2506_21988.FilteredResource`: a resource paired with honest-interface filters
  `R_♯ = (R, ♯)`.
* `Papers.arxiv_2506_21988.Protocol`: a protocol assigning an honest-side converter `π_H` to
  every subset of honest interfaces `H ⊆ I`.
* `Papers.arxiv_2506_21988.SecureConstruction`: Definition 1 (`def:sec_con`, `eq:defSecCon`),
  `(π_H ∘ ♯_H) R ≈_ε ♭_H S σ_{I \ H}`.
* `Papers.arxiv_2506_21988.CPTPMap`: finite-dimensional completely positive trace-preserving
  quantum channels (Kraus representation) on density matrices (`Cslib.Quantum.IsDensityMatrix`).
* `Papers.arxiv_2506_21988.channelDist`: worst-case trace-distance distinguishability
  (`Cslib.Quantum.traceDistance`) of two CPTP channels.
* `Papers.arxiv_2506_21988.quantumChannelACSystem`: concrete instantiation of `ACSystem` by
  finite-dimensional CPTP quantum channels and trace-distance distinguishability.

## Main results

* `Papers.arxiv_2506_21988.SecureConstruction.comp`: Equation (2) (`eq:composable`), sequential
  composability of secure constructions with additive distinguishing error `ε₁ + ε₂`.
* `Papers.arxiv_2506_21988.SecureConstruction.refl`: every filtered resource securely constructs
  itself with zero error.
* `Papers.arxiv_2506_21988.CPTPMap.traceDistance_le`: data-processing inequality for CPTP maps.
* `Papers.arxiv_2506_21988.quantumChannelACSystem_nonvacuity`: concrete non-degenerate
  instantiation of `ACSystem` and composability on single-qubit quantum channels.
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Section 2: Abstract Cryptography -/

/-- An Abstract Cryptography (AC) system (`sec:AC`, `main.tex:210-274`) with interface set `I`,
resources `Res`, interface-indexed converters `Conv`, left (honest) and right (dishonest)
attachment operations that commute across complementary interface sets, and a distinguishability
pseudo-metric `dist` that is non-increasing under converter composition. -/
structure ACSystem where
  /-- The set of party interfaces `ℐ`. -/
  I : Type*
  /-- The type of resources (`𝐑`, `𝐒`, `𝐐`, ...). -/
  Res : Type*
  /-- Converters (protocols, filters, simulators) acting on an interface subset `S ⊆ ℐ`. -/
  Conv : Set I → Type*
  /-- Identity converter on an interface subset. -/
  idConv : ∀ S : Set I, Conv S
  /-- Sequential composition `τ ∘ π` of converters on the same interface subset. -/
  compConv : ∀ {S : Set I}, Conv S → Conv S → Conv S
  /-- Attaching a converter on the honest interfaces `ℋ`. -/
  attachHonest : ∀ {H : Set I}, Conv H → Res → Res
  /-- Attaching a global simulator on the dishonest interfaces `ℐ \ ℋ`. -/
  attachDishonest : ∀ {H : Set I}, Conv Hᶜ → Res → Res
  /-- Distinguishability pseudo-metric between resources. -/
  dist : Res → Res → ℝ
  /-- Distinguishability is nonnegative. -/
  dist_nonneg : ∀ R S, 0 ≤ dist R S
  /-- A resource is indistinguishable from itself. -/
  dist_self : ∀ R, dist R R = 0
  /-- Distinguishability is symmetric. -/
  dist_comm : ∀ R S, dist R S = dist S R
  /-- Distinguishability satisfies the triangle inequality. -/
  dist_triangle : ∀ R S Q, dist R Q ≤ dist R S + dist S Q
  /-- Attaching the identity converter on honest interfaces does nothing. -/
  attachHonest_id : ∀ {H : Set I} (R : Res), attachHonest (idConv H) R = R
  /-- Attaching the identity converter on dishonest interfaces does nothing. -/
  attachDishonest_id : ∀ {H : Set I} (R : Res), attachDishonest (idConv Hᶜ) R = R
  /-- Honest attachment respects converter composition: `(τ ∘ π) R = τ (π R)`. -/
  attachHonest_comp : ∀ {H : Set I} (τ π : Conv H) (R : Res),
    attachHonest (compConv τ π) R = attachHonest τ (attachHonest π R)
  /-- Dishonest attachment respects converter composition: `R (σ₂ ∘ σ₁) = (R σ₂) σ₁`. -/
  attachDishonest_comp : ∀ {H : Set I} (σ₂ σ₁ : Conv Hᶜ) (R : Res),
    attachDishonest (compConv σ₂ σ₁) R = attachDishonest σ₁ (attachDishonest σ₂ R)
  /-- Operations on complementary interface subsets `ℋ` and `ℐ \ ℋ` commute. -/
  attach_comm : ∀ {H : Set I} (τ : Conv H) (σ : Conv Hᶜ) (R : Res),
    attachHonest τ (attachDishonest σ R) = attachDishonest σ (attachHonest τ R)
  /-- Distinguishability is non-increasing under attaching honest converters. -/
  dist_attachHonest_le : ∀ {H : Set I} (τ : Conv H) (R S : Res),
    dist (attachHonest τ R) (attachHonest τ S) ≤ dist R S
  /-- Distinguishability is non-increasing under attaching dishonest simulators. -/
  dist_attachDishonest_le : ∀ {H : Set I} (σ : Conv Hᶜ) (R S : Res),
    dist (attachDishonest σ R) (attachDishonest σ S) ≤ dist R S

/-- A filtered resource `𝐑_♯ = (𝐑, ♯)` (`def:sec_con`, `main.tex:219`): a resource together with
its honest-interface filter `♯_ℋ` for every subset `ℋ ⊆ ℐ`. -/
@[ext] structure FilteredResource (A : ACSystem) where
  /-- The underlying resource `𝐑`. -/
  res : A.Res
  /-- The honest-interface filter `♯_ℋ` for each honest subset `ℋ ⊆ ℐ`. -/
  filter : ∀ H : Set A.I, A.Conv H

/-- A protocol `π = {π_i}_{i ∈ ℐ}` (`def:sec_con`, `main.tex:219`), specifying the combined
honest-party converter `π_ℋ` for each honest subset `ℋ ⊆ ℐ`. -/
@[ext] structure Protocol (A : ACSystem) where
  /-- The converter executed by honest parties `ℋ`. -/
  onHonest : ∀ H : Set A.I, A.Conv H

/-- The identity protocol doing nothing on every honest subset. -/
def Protocol.id (A : ACSystem) : Protocol A where
  onHonest H := A.idConv H

@[simp] theorem Protocol.id_onHonest (A : ACSystem) (H : Set A.I) :
    (Protocol.id A).onHonest H = A.idConv H := by
  rfl

/-- Sequential composition `τ ∘ π` of two protocols (`eq:composable`, `main.tex:273`). -/
def Protocol.comp {A : ACSystem} (τ π : Protocol A) : Protocol A where
  onHonest H := A.compConv (τ.onHonest H) (π.onHonest H)

/-- **Definition 1 (Secure construction)** (`def:sec_con`, `eq:defSecCon`, `main.tex:217-224`):
Protocol `π` securely constructs filtered resource `𝐒_♭` out of `𝐑_♯` for honest parties `ℋ`
within distinguishing error `ε` (written `𝐑_♯ →^{π, ε}_ℋ 𝐒_♭`) if there exists a simulator
`σ_{ℐ \ ℋ}` such that `(π_ℋ ∘ ♯_ℋ) 𝐑 ≈_ε ♭_ℋ 𝐒 σ_{ℐ \ ℋ}`. -/
def SecureConstruction (A : ACSystem) (R S : FilteredResource A)
    (H : Set A.I) (π : Protocol A) (ε : ℝ) : Prop :=
  ∃ σ : A.Conv Hᶜ,
    A.dist
      (A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res)
      (A.attachDishonest σ (A.attachHonest (S.filter H) S.res)) ≤ ε

/-- Characterization of `SecureConstruction`. -/
theorem secureConstruction_iff (A : ACSystem) (R S : FilteredResource A)
    (H : Set A.I) (π : Protocol A) (ε : ℝ) :
    SecureConstruction A R S H π ε ↔
      ∃ σ : A.Conv Hᶜ,
        A.dist
          (A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res)
          (A.attachDishonest σ (A.attachHonest (S.filter H) S.res)) ≤ ε :=
  Iff.rfl

/-- Monotonicity of secure construction in the distinguishing error `ε`. -/
theorem SecureConstruction.mono {A : ACSystem} {R S : FilteredResource A}
    {H : Set A.I} {π : Protocol A} {ε ε' : ℝ}
    (h : SecureConstruction A R S H π ε) (hε : ε ≤ ε') :
    SecureConstruction A R S H π ε' := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, hσ.trans hε⟩

/-- Reflexivity: the identity protocol constructs any filtered resource from itself with `ε = 0`. -/
theorem SecureConstruction.refl (A : ACSystem) (R : FilteredResource A) (H : Set A.I) :
    SecureConstruction A R R H (Protocol.id A) 0 := by
  refine ⟨A.idConv Hᶜ, ?_⟩
  rw [Protocol.id, A.attachHonest_comp, A.attachHonest_id, A.attachDishonest_id, A.dist_self]

/-- **Composability of secure construction** (`eq:composable`, `main.tex:270-274`):
if `𝐑_♯ →^{π, ε₁}_ℋ 𝐒_♭` and `𝐒_♭ →^{τ, ε₂}_ℋ 𝐐_♮`, then
`𝐑_♯ →^{τ ∘ π, ε₁ + ε₂}_ℋ 𝐐_♮`. -/
theorem SecureConstruction.comp {A : ACSystem} {R S Q : FilteredResource A}
    {H : Set A.I} {π τ : Protocol A} {ε₁ ε₂ : ℝ}
    (h₁ : SecureConstruction A R S H π ε₁)
    (h₂ : SecureConstruction A S Q H τ ε₂) :
    SecureConstruction A R Q H (τ.comp π) (ε₁ + ε₂) := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  refine ⟨A.compConv σ₂ σ₁, ?_⟩
  have hL :
      A.attachHonest (A.compConv ((τ.comp π).onHonest H) (R.filter H)) R.res =
        A.attachHonest (τ.onHonest H)
          (A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res) := by
    simp only [Protocol.comp, A.attachHonest_comp]
  have hM :
      A.attachHonest (τ.onHonest H)
          (A.attachDishonest σ₁ (A.attachHonest (S.filter H) S.res)) =
        A.attachDishonest σ₁
          (A.attachHonest (A.compConv (τ.onHonest H) (S.filter H)) S.res) := by
    rw [A.attach_comm, A.attachHonest_comp]
  have hR :
      A.attachDishonest (A.compConv σ₂ σ₁) (A.attachHonest (Q.filter H) Q.res) =
        A.attachDishonest σ₁
          (A.attachDishonest σ₂ (A.attachHonest (Q.filter H) Q.res)) := by
    rw [A.attachDishonest_comp]
  rw [hL, hR]
  calc A.dist
        (A.attachHonest (τ.onHonest H)
          (A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res))
        (A.attachDishonest σ₁
          (A.attachDishonest σ₂ (A.attachHonest (Q.filter H) Q.res)))
      ≤ A.dist
          (A.attachHonest (τ.onHonest H)
            (A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res))
          (A.attachHonest (τ.onHonest H)
            (A.attachDishonest σ₁ (A.attachHonest (S.filter H) S.res))) +
        A.dist
          (A.attachHonest (τ.onHonest H)
            (A.attachDishonest σ₁ (A.attachHonest (S.filter H) S.res)))
          (A.attachDishonest σ₁
            (A.attachDishonest σ₂ (A.attachHonest (Q.filter H) Q.res))) :=
        A.dist_triangle _ _ _
    _ ≤ ε₁ + ε₂ := by
        refine add_le_add ?_ ?_
        · exact (A.dist_attachHonest_le _ _ _).trans hσ₁
        · rw [hM]
          exact (A.dist_attachDishonest_le _ _ _).trans hσ₂

/-- Exact resource equality yields a `0`-error secure construction. -/
theorem secureConstruction_zero_of_eq {A : ACSystem} {R S : FilteredResource A}
    {H : Set A.I} {π : Protocol A} (σ : A.Conv Hᶜ)
    (heq : A.attachHonest (A.compConv (π.onHonest H) (R.filter H)) R.res =
      A.attachDishonest σ (A.attachHonest (S.filter H) S.res)) :
    SecureConstruction A R S H π 0 :=
  ⟨σ, by rw [heq, A.dist_self]⟩

/-! ### Finite-dimensional CPTP quantum channels and concrete AC instantiation -/

/-- A finite-dimensional completely positive trace-preserving (CPTP) quantum channel from `ℂ^ι` to
`ℂ^κ`, represented as a linear map on matrices admitting a finite Kraus decomposition
`Φ(ρ) = ∑ j, K_j ρ K_jᴴ` with `∑ j, K_jᴴ K_j = 1`. -/
@[ext] structure CPTPMap (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] where
  /-- The underlying linear map on matrices. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Existence of a trace-preserving Kraus decomposition. -/
  hasKraus : ∃ (m : ℕ) (K : Fin m → Matrix κ ι ℂ),
    (∑ j : Fin m, (K j)ᴴ * K j = 1) ∧
    ∀ ρ : Matrix ι ι ℂ, toLinearMap ρ = ∑ j : Fin m, K j * ρ * (K j)ᴴ

namespace CPTPMap

section Basic

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Applying a CPTP map to a matrix. -/
def apply (Φ : CPTPMap ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Φ.toLinearMap ρ

/-- Extensionality for CPTP maps on input matrices. -/
theorem ext_apply {Φ Ψ : CPTPMap ι κ} (h : ∀ ρ, Φ.apply ρ = Ψ.apply ρ) : Φ = Ψ := by
  ext1
  exact LinearMap.ext h

/-- Construct a CPTP map from an explicit finite family of Kraus operators. -/
noncomputable def ofKraus {m : ℕ} (K : Fin m → Matrix κ ι ℂ)
    (hK : ∑ j : Fin m, (K j)ᴴ * K j = 1) : CPTPMap ι κ where
  toLinearMap :=
    { toFun := fun ρ => ∑ j : Fin m, K j * ρ * (K j)ᴴ
      map_add' := fun ρ σ => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c ρ => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  hasKraus := ⟨m, K, hK, fun _ => rfl⟩

@[simp] theorem ofKraus_apply {m : ℕ} (K : Fin m → Matrix κ ι ℂ)
    (hK : ∑ j : Fin m, (K j)ᴴ * K j = 1) (ρ : Matrix ι ι ℂ) :
    (ofKraus K hK).apply ρ = ∑ j : Fin m, K j * ρ * (K j)ᴴ := by
  rfl

/-- Construct a CPTP map from a single unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
noncomputable def ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) : CPTPMap ι ι :=
  ofKraus (fun _ : Fin 1 => U) (by
    simp only [Fin.sum_univ_one]
    exact (mem_unitaryGroup_iff').1 hU)

@[simp] theorem ofUnitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    (ofUnitary U hU).apply ρ = U * ρ * Uᴴ := by
  simp [ofUnitary]

end Basic

/-- The identity quantum channel. -/
noncomputable def id (ι : Type*) [Fintype ι] [DecidableEq ι] : CPTPMap ι ι :=
  ofKraus (fun _ : Fin 1 => (1 : Matrix ι ι ℂ)) (by simp)

section Basic2

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

@[simp] theorem id_apply (ρ : Matrix ι ι ℂ) : (CPTPMap.id ι).apply ρ = ρ := by
  simp [CPTPMap.id]

/-- Sequential composition of CPTP maps. -/
noncomputable def comp (Ψ : CPTPMap κ μ) (Φ : CPTPMap ι κ) : CPTPMap ι μ where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  hasKraus := by
    obtain ⟨m₁, K₁, hK₁, hΦ⟩ := Φ.hasKraus
    obtain ⟨m₂, K₂, hK₂, hΨ⟩ := Ψ.hasKraus
    refine ⟨m₂ * m₁, fun idx => K₂ (finProdFinEquiv.symm idx).1 * K₁ (finProdFinEquiv.symm idx).2,
      ?_, ?_⟩
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      calc ∑ a : Fin m₂, ∑ b : Fin m₁, (K₂ a * K₁ b)ᴴ * (K₂ a * K₁ b)
          = ∑ b : Fin m₁, (K₁ b)ᴴ * (∑ a : Fin m₂, (K₂ a)ᴴ * K₂ a) * K₁ b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by
            simp only [hK₂, Matrix.mul_one]
            exact hK₁
    · intro ρ
      change Ψ.toLinearMap (Φ.toLinearMap ρ) = _
      rw [hΨ, hΦ, ← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [conjTranspose_mul, Matrix.mul_assoc]

@[simp] theorem comp_apply (Ψ : CPTPMap κ μ) (Φ : CPTPMap ι κ) (ρ : Matrix ι ι ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  rfl

@[simp] theorem id_comp (Φ : CPTPMap ι κ) : (CPTPMap.id κ).comp Φ = Φ :=
  ext_apply fun _ => by simp

@[simp] theorem comp_id (Φ : CPTPMap ι κ) : Φ.comp (CPTPMap.id ι) = Φ :=
  ext_apply fun _ => by simp

theorem comp_assoc {ν : Type*} [Fintype ν] [DecidableEq ν]
    (Ξ : CPTPMap μ ν) (Ψ : CPTPMap κ μ) (Φ : CPTPMap ι κ) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) :=
  ext_apply fun _ => rfl

/-- CPTP maps preserve positive semidefiniteness. -/
theorem posSemidef (Φ : CPTPMap ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  obtain ⟨m, K, _, hΦ⟩ := Φ.hasKraus
  rw [apply, hΦ]
  exact posSemidef_sum _ fun j _ => hρ.mul_mul_conjTranspose_same (K j)

/-- CPTP maps preserve trace. -/
theorem trace_apply (Φ : CPTPMap ι κ) (ρ : Matrix ι ι ℂ) : (Φ.apply ρ).trace = ρ.trace := by
  obtain ⟨m, K, hK, hΦ⟩ := Φ.hasKraus
  rw [apply, hΦ, trace_sum]
  calc ∑ j : Fin m, (K j * ρ * (K j)ᴴ).trace
      = ∑ j : Fin m, ((K j)ᴴ * K j * ρ).trace :=
        Finset.sum_congr rfl fun j _ => by rw [trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ j : Fin m, (K j)ᴴ * K j) * ρ).trace := by
        rw [Finset.sum_mul, trace_sum]
    _ = ρ.trace := by rw [hK, Matrix.one_mul]

/-- CPTP maps preserve density matrices. -/
theorem isDensityMatrix (Φ : CPTPMap ι κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef hρ.posSemidef, by rw [Φ.trace_apply, hρ.trace_eq_one]⟩

/-- **Data-processing inequality**: CPTP maps do not increase trace distance. -/
theorem traceDistance_le (Φ : CPTPMap ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ := by
  obtain ⟨m, K, hK, hΦ⟩ := Φ.hasKraus
  rw [apply, apply, hΦ, hΦ]
  exact traceDistance_kraus_le Finset.univ K hK ρ σ

/-- Tensoring a CPTP map with the identity channel on a reference register `E`. -/
noncomputable def tensorId (Φ : CPTPMap ι κ) (E : Type*) [Fintype E] [DecidableEq E] :
    CPTPMap (ι × E) (κ × E) := by
  classical
  let m := Φ.hasKraus.choose
  let K := Φ.hasKraus.choose_spec.choose
  have hK := Φ.hasKraus.choose_spec.choose_spec.1
  refine ofKraus (fun j : Fin m => K j ⊗ₖ (1 : Matrix E E ℂ)) ?_
  calc ∑ j : Fin m, (K j ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (K j ⊗ₖ (1 : Matrix E E ℂ))
      = ∑ j : Fin m, ((K j)ᴴ * K j) ⊗ₖ (1 : Matrix E E ℂ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    _ = (∑ j : Fin m, (K j)ᴴ * K j) ⊗ₖ (1 : Matrix E E ℂ) := by
        ext p q
        simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    _ = 1 := by rw [hK, one_kronecker_one]

theorem tensorId_apply_kronecker (Φ : CPTPMap ι κ) (E : Type*) [Fintype E] [DecidableEq E]
    (ρ : Matrix ι ι ℂ) (τ : Matrix E E ℂ) :
    (Φ.tensorId E).apply (ρ ⊗ₖ τ) = Φ.apply ρ ⊗ₖ τ := by
  classical
  let m := Φ.hasKraus.choose
  let K := Φ.hasKraus.choose_spec.choose
  have hΦ := Φ.hasKraus.choose_spec.choose_spec.2
  change ∑ j : Fin m, (K j ⊗ₖ (1 : Matrix E E ℂ)) * (ρ ⊗ₖ τ) *
      (K j ⊗ₖ (1 : Matrix E E ℂ))ᴴ = Φ.apply ρ ⊗ₖ τ
  rw [apply, hΦ]
  calc ∑ j : Fin m, (K j ⊗ₖ (1 : Matrix E E ℂ)) * (ρ ⊗ₖ τ) *
          (K j ⊗ₖ (1 : Matrix E E ℂ))ᴴ
      = ∑ j : Fin m, (K j * ρ * (K j)ᴴ) ⊗ₖ τ :=
        Finset.sum_congr rfl fun j _ => by
          rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (∑ j : Fin m, K j * ρ * (K j)ᴴ) ⊗ₖ τ := by
        ext p q
        simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

end Basic2

/-- The partial trace over the left subsystem as a CPTP map. -/
noncomputable def partialTraceLeftMap (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] : CPTPMap (ι × κ) κ where
  toLinearMap :=
    { toFun := partialTraceLeft
      map_add' := partialTraceLeft_add
      map_smul' := partialTraceLeft_smul }
  hasKraus := by
    let e := Fintype.equivFin ι
    let K : Fin (Fintype.card ι) → Matrix κ (ι × κ) ℂ :=
      fun j k p => if p.1 = e.symm j ∧ p.2 = k then 1 else 0
    refine ⟨Fintype.card ι, K, ?_, ?_⟩
    · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      rw [Matrix.sum_apply, ← Equiv.sum_comp e]
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
      have hK_entry (i : ι) (k : κ) (p : ι × κ) :
          K (e i) k p = if p.1 = i ∧ p.2 = k then 1 else 0 := by
        simp [K]
      simp only [hK_entry]
      rw [Finset.sum_eq_single i₁
        (fun i _ hi => Finset.sum_eq_zero fun k _ => by
          have hne : i₁ ≠ i := Ne.symm hi
          simp [hne])
        (by simp)]
      rw [Finset.sum_eq_single k₁
        (fun k _ hk => by
          have hne : k₁ ≠ k := Ne.symm hk
          simp [hne])
        (by simp)]
      by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk, Ne.symm]
    · intro ρ
      ext k₁ k₂
      change partialTraceLeft ρ k₁ k₂ = (∑ j : Fin (Fintype.card ι), K j * ρ * (K j)ᴴ) k₁ k₂
      rw [partialTraceLeft_apply, Matrix.sum_apply, ← Equiv.sum_comp e]
      have hK_entry (i : ι) (k : κ) (p : ι × κ) :
          K (e i) k p = if p.1 = i ∧ p.2 = k then 1 else 0 := by
        simp [K]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, hK_entry]
      rw [Finset.sum_eq_single (i, k₂)
        (fun p _ hp => by
          have hcond : ¬ (p.1 = i ∧ p.2 = k₂) := fun h => hp (Prod.ext h.1 h.2)
          simp [hcond])
        (by simp)]
      rw [Finset.sum_eq_single (i, k₁)
        (fun p _ hp => by
          have hcond : ¬ (p.1 = i ∧ p.2 = k₁) := fun h => hp (Prod.ext h.1 h.2)
          simp [hcond])
        (by simp)]
      simp

@[simp] theorem partialTraceLeftMap_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeftMap ι κ).apply ρ = partialTraceLeft ρ := by
  rfl

end CPTPMap

/-! ### Channel distinguishability and concrete quantum AC system -/

section ChannelDist

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Worst-case trace-distance distinguishability of two CPTP channels over all input density
matrices. -/
noncomputable def channelDist (Φ Ψ : CPTPMap ι κ) : ℝ :=
  sSup { d : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ d = traceDistance (Φ.apply ρ) (Ψ.apply ρ) }

private theorem channelDist_set_bddAbove (Φ Ψ : CPTPMap ι κ) :
    BddAbove { d : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
      d = traceDistance (Φ.apply ρ) (Ψ.apply ρ) } := by
  refine ⟨1, ?_⟩
  rintro d ⟨ρ, hρ, rfl⟩
  exact traceDistance_le_one (Φ.isDensityMatrix hρ) (Ψ.isDensityMatrix hρ)

private theorem channelDist_set_nonempty [Nonempty ι] (Φ Ψ : CPTPMap ι κ) :
    { d : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
      d = traceDistance (Φ.apply ρ) (Ψ.apply ρ) }.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨traceDistance (Φ.apply (pureState (ket i₀))) (Ψ.apply (pureState (ket i₀))),
    pureState (ket i₀), isDensityMatrix_pureState (norm_ket i₀), rfl⟩

theorem traceDistance_apply_le_channelDist (Φ Ψ : CPTPMap ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    traceDistance (Φ.apply ρ) (Ψ.apply ρ) ≤ channelDist Φ Ψ :=
  le_csSup (channelDist_set_bddAbove Φ Ψ) ⟨ρ, hρ, rfl⟩

theorem channelDist_nonneg [Nonempty ι] (Φ Ψ : CPTPMap ι κ) : 0 ≤ channelDist Φ Ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (traceDistance_nonneg _ _).trans
    (traceDistance_apply_le_channelDist Φ Ψ (isDensityMatrix_pureState (norm_ket i₀)))

@[simp] theorem channelDist_self [Nonempty ι] (Φ : CPTPMap ι κ) : channelDist Φ Φ = 0 := by
  apply le_antisymm
  · refine csSup_le (channelDist_set_nonempty Φ Φ) ?_
    rintro d ⟨ρ, _, rfl⟩
    simp
  · exact channelDist_nonneg Φ Φ

theorem channelDist_comm (Φ Ψ : CPTPMap ι κ) : channelDist Φ Ψ = channelDist Ψ Φ := by
  unfold channelDist
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, traceDistance_comm]

theorem channelDist_triangle [Nonempty ι] (Φ Ψ Χ : CPTPMap ι κ) :
    channelDist Φ Χ ≤ channelDist Φ Ψ + channelDist Ψ Χ := by
  refine csSup_le (channelDist_set_nonempty Φ Χ) ?_
  rintro d ⟨ρ, hρ, rfl⟩
  exact (traceDistance_triangle _ (Ψ.apply ρ) _).trans
    (add_le_add (traceDistance_apply_le_channelDist Φ Ψ hρ)
      (traceDistance_apply_le_channelDist Ψ Χ hρ))

theorem channelDist_comp_left_le [Nonempty ι] (Γ : CPTPMap κ μ) (Φ Ψ : CPTPMap ι κ) :
    channelDist (Γ.comp Φ) (Γ.comp Ψ) ≤ channelDist Φ Ψ := by
  refine csSup_le (channelDist_set_nonempty _ _) ?_
  rintro d ⟨ρ, hρ, rfl⟩
  exact (Γ.traceDistance_le (Φ.apply ρ) (Ψ.apply ρ)).trans
    (traceDistance_apply_le_channelDist Φ Ψ hρ)

theorem channelDist_comp_right_le [Nonempty μ] (Φ Ψ : CPTPMap ι κ) (Δ : CPTPMap μ ι) :
    channelDist (Φ.comp Δ) (Ψ.comp Δ) ≤ channelDist Φ Ψ := by
  refine csSup_le (channelDist_set_nonempty _ _) ?_
  rintro d ⟨ρ, hρ, rfl⟩
  exact traceDistance_apply_le_channelDist Φ Ψ (Δ.isDensityMatrix hρ)

end ChannelDist

/-- Concrete quantum-channel instantiation of `ACSystem` over an arbitrary party interface set
`I`, with resources given by CPTP maps `ℂ^ι → ℂ^κ`, honest-side converters acting by left
composition (`CPTPMap κ κ`), dishonest-side simulators acting by right composition
(`CPTPMap ι ι`), and trace-distance distinguishability `channelDist`. -/
@[expose] noncomputable def quantumChannelACSystem (I ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [DecidableEq κ] : ACSystem where
  I := I
  Res := CPTPMap ι κ
  Conv _ := CPTPMap κ κ × CPTPMap ι ι
  idConv _ := (CPTPMap.id κ, CPTPMap.id ι)
  compConv c₁ c₂ := (c₁.1.comp c₂.1, c₁.2.comp c₂.2)
  attachHonest c R := c.1.comp R
  attachDishonest c R := R.comp c.2
  dist := channelDist
  dist_nonneg := channelDist_nonneg
  dist_self := channelDist_self
  dist_comm := channelDist_comm
  dist_triangle := channelDist_triangle
  attachHonest_id R := CPTPMap.id_comp R
  attachDishonest_id R := CPTPMap.comp_id R
  attachHonest_comp τ π R := CPTPMap.comp_assoc τ.1 π.1 R
  attachDishonest_comp σ₂ σ₁ R := (CPTPMap.comp_assoc R σ₂.2 σ₁.2).symm
  attach_comm τ σ R := (CPTPMap.comp_assoc τ.1 R σ.2).symm
  dist_attachHonest_le τ R S := channelDist_comp_left_le τ.1 R S
  dist_attachDishonest_le σ R S := channelDist_comp_right_le R S σ.2

/-- Zero-error `SecureConstruction` in `quantumChannelACSystem` whenever two CPTP channels agree
pointwise on all input matrices. -/
theorem quantumChannelACSystem_secureConstruction_zero_of_apply_eq
    {I ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (H : Set I) (chReal chIdeal : CPTPMap ι κ)
    (heq : ∀ ρ, chReal.apply ρ = chIdeal.apply ρ) :
    let A := quantumChannelACSystem I ι κ
    let R_real : FilteredResource A := ⟨chReal, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨chIdeal, fun S => A.idConv S⟩
    SecureConstruction A R_real S_ideal H (Protocol.id A) 0 := by
  intro A R_real S_ideal
  refine secureConstruction_zero_of_eq (A.idConv Hᶜ) ?_
  simp only [A, R_real, S_ideal, Protocol.id_onHonest, quantumChannelACSystem, CPTPMap.id_comp,
    CPTPMap.comp_id]
  exact CPTPMap.ext_apply heq

/-- Non-vacuity witness: `quantumChannelACSystem` on a single qubit (`Bool`) satisfies
non-trivial `0`-error secure construction via Pauli `X` conjugation and composability. -/
theorem quantumChannelACSystem_nonvacuity :
    let A := quantumChannelACSystem Bool Bool Bool
    let chX := CPTPMap.ofUnitary pauliX pauliX_mem_unitaryGroup
    let R : FilteredResource A := ⟨CPTPMap.id Bool, fun S => A.idConv S⟩
    let S : FilteredResource A := ⟨chX, fun S => A.idConv S⟩
    let π : Protocol A := ⟨fun _ => (chX, CPTPMap.id Bool)⟩
    SecureConstruction A R S {true} π 0 ∧
      SecureConstruction A R R {true} (π.comp π) (0 + 0) := by
  intro A chX R S π
  have h1 : SecureConstruction A R S {true} π 0 := by
    refine secureConstruction_zero_of_eq (A.idConv ({true} : Set Bool)ᶜ) ?_
    simp [A, quantumChannelACSystem, R, S, π]
  have h2 : SecureConstruction A S R {true} π 0 := by
    refine secureConstruction_zero_of_eq (A.idConv ({true} : Set Bool)ᶜ) ?_
    simp only [A, quantumChannelACSystem, R, S, π, CPTPMap.comp_id]
    apply CPTPMap.ext_apply
    intro ρ
    simp only [CPTPMap.comp_apply, CPTPMap.id_apply, CPTPMap.ofUnitary_apply, chX,
      pauliX_isHermitian.eq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, pauliX_mul_self, Matrix.mul_one]
  exact ⟨h1, h1.comp h2⟩

end Papers.arxiv_2506_21988
