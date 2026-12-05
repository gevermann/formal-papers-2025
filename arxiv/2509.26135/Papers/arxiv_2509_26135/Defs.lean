module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Preliminaries: Multipartite Product Bases and Orthogonal Graph Representations

Core definitions and foundational lemmas for `arXiv:2509.26135v3` (Section II):

1. **Multipartite Hilbert spaces and entanglement classes**:
   `QuditSpace`, `MultipartiteSpace`, `ThreeQuditTensor`, `PiQuditTensor`, product vectors
   (`productVec`, `IsProductVec`), entangled vectors (`IsEntangledVec`), biproduct vectors across
   nontrivial subsystem bipartitions (`Bipartition`, `biproductVec`, `IsBiproductAcross`,
   `IsBiproductVec`), genuinely multipartite entangled vectors (`IsGMEVec`), completely entangled
   subspaces (`IsCES`), and genuinely entangled subspaces (`IsGES`).
2. **Unextendible and genuinely unextendible product bases**:
   Set-based, tuple-indexed, and binary tensor-product formulations (`IsUPB`, `IsIndexedUPB`,
   `IsUPB₃`, `IsGUPB`, `IsIndexedGUPB`, `IsGUPB₃`), equivalence between `IsGUPB` and bipartite
   unextendibility across every nontrivial bipartition, equivalence between set-based and
   tuple-indexed GUPBs, and the `IsCES`/`IsGES` orthocomplement implications.
3. **Orthogonal representations and orthogonality graphs**:
   Projective vector equality (`ProjEq`), orthogonal representations (`IsOrthogonalRep`, `HasOR`),
   faithful orthogonal representations (`IsFaithfulOrthogonalRep`, `HasFOR`), orthogonality graphs
   (`orthogonalityGraph`, `localOrthogonalityGraph`), Lovász complement duality, clique lower bound
   on representation dimension, and the forbidden induced subgraph principle
   (`not_hasFOR_of_embedding`).

## Main declarations

* `Papers.arxiv_2509_26135.IsUPB`, `Papers.arxiv_2509_26135.IsIndexedUPB`,
  `Papers.arxiv_2509_26135.IsUPB₃`: unextendible product bases.
* `Papers.arxiv_2509_26135.IsGUPB`, `Papers.arxiv_2509_26135.IsIndexedGUPB`,
  `Papers.arxiv_2509_26135.IsGUPB₃`: genuinely unextendible product bases.
* `Papers.arxiv_2509_26135.ProjEq`: projective equality (nonzero complex scalar proportionality).
* `Papers.arxiv_2509_26135.IsOrthogonalRep`, `Papers.arxiv_2509_26135.IsFaithfulOrthogonalRep`,
  `Papers.arxiv_2509_26135.HasOR`, `Papers.arxiv_2509_26135.HasFOR`: orthogonal and faithful
  orthogonal graph representations in `ℂ^d`.
* `Papers.arxiv_2509_26135.not_hasFOR_of_embedding`: forbidden induced subgraph obstruction
  principle.

## Source correspondence

* Section II, Definition 1, Definition 2 (GUPB), Section II.B, and Observation 1 in
  `GUPB-forbidden-induced-arXiv-v3-FINAL.tex` (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace TensorProduct
open Finset Module

/-! ### 1. Local and Multipartite Hilbert Spaces -/

/-- The `d`-dimensional single-qudit Hilbert space `ℂ^d` with the standard `ℓ²` inner product. -/
abbrev QuditSpace (d : ℕ) : Type :=
  EuclideanSpace ℂ (Fin d)

/-- The `N`-partite `d`-dimensional qudit Hilbert space `(ℂ^d)^{⊗ N}`, realized canonically in the
computational product basis `Fin N → Fin d` with the `ℓ²` inner product. -/
abbrev MultipartiteSpace (N d : ℕ) : Type :=
  EuclideanSpace ℂ (Fin N → Fin d)

/-- The tripartite qudit Hilbert space `ℂ^d ⊗ ℂ^d ⊗ ℂ^d` constructed directly from binary Hilbert
tensor products. -/
abbrev ThreeQuditTensor (d : ℕ) : Type :=
  QuditSpace d ⊗[ℂ] QuditSpace d ⊗[ℂ] QuditSpace d

/-- The `N`-partite algebraic tensor product `⨂_{m : Fin N} ℂ^d`. -/
abbrev PiQuditTensor (N d : ℕ) : Type :=
  ⨂[ℂ] _ : Fin N, QuditSpace d

/-- Computational basis state `|i⟩` in `ℂ^d`. -/
noncomputable def stdKet {d : ℕ} (i : Fin d) : QuditSpace d :=
  WithLp.toLp 2 fun j ↦ if j = i then (1 : ℂ) else 0

@[simp]
theorem stdKet_apply {d : ℕ} (i j : Fin d) :
    (stdKet i).ofLp j = if j = i then (1 : ℂ) else 0 := rfl

@[simp]
theorem stdKet_ne_zero {d : ℕ} (i : Fin d) : stdKet i ≠ 0 := by
  intro h
  have hi : (stdKet i).ofLp i = 0 := congrArg (fun v : QuditSpace d ↦ v.ofLp i) h
  simp at hi

@[simp]
theorem inner_stdKet {d : ℕ} (i j : Fin d) :
    ⟪stdKet i, stdKet j⟫_ℂ = if i = j then (1 : ℂ) else 0 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin d,
      ⟪(stdKet i).ofLp k, (stdKet j).ofLp k⟫_ℂ = if k = i ∧ k = j then (1 : ℂ) else 0 := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro k _
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Concrete three-component qutrit vector `a|0⟩ + b|1⟩ + c|2⟩` in `ℂ^3`. -/
noncomputable def ket3 (a b c : ℂ) : QuditSpace 3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp]
theorem inner_ket3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    ⟪ket3 a₁ b₁ c₁, ket3 a₂ b₂ c₂⟫_ℂ =
      star a₁ * a₂ + star b₁ * b₂ + star c₁ * c₂ := by
  rw [ket3, ket3, PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm, add_assoc]

@[simp]
theorem ket3_eq_zero_iff (a b c : ℂ) :
    ket3 a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ⟨congrArg (fun v : QuditSpace 3 ↦ v.ofLp 0) h,
      congrArg (fun v : QuditSpace 3 ↦ v.ofLp 1) h,
      congrArg (fun v : QuditSpace 3 ↦ v.ofLp 2) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  ext i; fin_cases i <;> rfl

/-- Concrete four-component ququart vector `a|0⟩ + b|1⟩ + c|2⟩ + w|3⟩` in `ℂ^4`. -/
noncomputable def ket4 (a b c w : ℂ) : QuditSpace 4 :=
  WithLp.toLp 2 ![a, b, c, w]

@[simp]
theorem inner_ket4 (a₁ b₁ c₁ w₁ a₂ b₂ c₂ w₂ : ℂ) :
    ⟪ket4 a₁ b₁ c₁ w₁, ket4 a₂ b₂ c₂ w₂⟫_ℂ =
      star a₁ * a₂ + star b₁ * b₂ + star c₁ * c₂ + star w₁ * w₂ := by
  rw [ket4, ket4, PiLp.inner_apply, Fin.sum_univ_four]
  simp [RCLike.inner_apply, mul_comm, add_assoc]

@[simp]
theorem ket4_eq_zero_iff (a b c w : ℂ) :
    ket4 a b c w = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ w = 0 := by
  refine ⟨fun h ↦ ⟨congrArg (fun v : QuditSpace 4 ↦ v.ofLp 0) h,
      congrArg (fun v : QuditSpace 4 ↦ v.ofLp 1) h,
      congrArg (fun v : QuditSpace 4 ↦ v.ofLp 2) h,
      congrArg (fun v : QuditSpace 4 ↦ v.ofLp 3) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  ext i; fin_cases i <;> rfl

/-! ### 2. Product States, Biproduct States, and Entangled Subspaces -/

/-- The `N`-fold tensor product vector `|φ₁⟩ ⊗ ⋯ ⊗ |φ_N⟩` in `MultipartiteSpace N d`. -/
noncomputable def productVec {N d : ℕ} (φ : Fin N → QuditSpace d) : MultipartiteSpace N d :=
  WithLp.toLp 2 fun σ ↦ ∏ m : Fin N, (φ m).ofLp (σ m)

@[simp]
theorem productVec_apply {N d : ℕ} (φ : Fin N → QuditSpace d) (σ : Fin N → Fin d) :
    (productVec φ).ofLp σ = ∏ m : Fin N, (φ m).ofLp (σ m) := rfl

@[simp]
theorem inner_productVec {N d : ℕ} (φ ψ : Fin N → QuditSpace d) :
    ⟪productVec φ, productVec ψ⟫_ℂ = ∏ m : Fin N, ⟪φ m, ψ m⟫_ℂ := by
  rw [PiLp.inner_apply]
  have h1 : ∀ σ : Fin N → Fin d,
      ⟪(productVec φ).ofLp σ, (productVec ψ).ofLp σ⟫_ℂ =
        ∏ m : Fin N, ⟪(φ m).ofLp (σ m), (ψ m).ofLp (σ m)⟫_ℂ := by
    intro σ
    simp [productVec_apply, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun m s ↦ ⟪(φ m).ofLp s, (ψ m).ofLp s⟫_ℂ)]
  exact Finset.prod_congr rfl fun m _ ↦ (PiLp.inner_apply _ _).symm

@[simp]
theorem productVec_eq_zero_iff {N d : ℕ} (φ : Fin N → QuditSpace d) :
    productVec φ = 0 ↔ ∃ m : Fin N, φ m = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_productVec, Finset.prod_eq_zero_iff]
  simp

/-- A vector in `MultipartiteSpace N d` is a product vector if it factors across all `N`
subsystems. -/
def IsProductVec {N d : ℕ} (ψ : MultipartiteSpace N d) : Prop :=
  ∃ φ : Fin N → QuditSpace d, ψ = productVec φ

@[simp]
theorem isProductVec_iff {N d : ℕ} {ψ : MultipartiteSpace N d} :
    IsProductVec ψ ↔ ∃ φ : Fin N → QuditSpace d, ψ = productVec φ := Iff.rfl

theorem isProductVec_productVec {N d : ℕ} (φ : Fin N → QuditSpace d) :
    IsProductVec (productVec φ) := ⟨φ, rfl⟩

/-- A vector in `MultipartiteSpace N d` is entangled if it is not a product vector. -/
def IsEntangledVec {N d : ℕ} (ψ : MultipartiteSpace N d) : Prop :=
  ¬ IsProductVec ψ

@[simp]
theorem isEntangledVec_iff {N d : ℕ} {ψ : MultipartiteSpace N d} :
    IsEntangledVec ψ ↔ ¬ IsProductVec ψ := Iff.rfl

/-- A nontrivial bipartition `S | Sᶜ` of the `N` subsystems into two nonempty disjoint parts. -/
@[ext]
structure Bipartition (N : ℕ) where
  /-- The left subsystem set `S ⊆ {0, …, N - 1}`. -/
  left : Finset (Fin N)
  /-- The left subsystem set is nonempty. -/
  left_nonempty : left.Nonempty
  /-- The complementary subsystem set is nonempty. -/
  compl_nonempty : leftᶜ.Nonempty

/-- Subsystem Hilbert space `⨂_{m ∈ S} ℂ^d` for a subset `S` of parties. -/
abbrev SubpartySpace {N : ℕ} (S : Finset (Fin N)) (d : ℕ) : Type :=
  EuclideanSpace ℂ (↥S → Fin d)

/-- The biproduct vector `|u⟩_S ⊗ |w⟩_{Sᶜ}` across a subsystem subset `S`. -/
noncomputable def biproductVec {N d : ℕ} (S : Finset (Fin N))
    (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d) :
    MultipartiteSpace N d :=
  WithLp.toLp 2 fun σ ↦ u.ofLp (fun m ↦ σ m.1) * w.ofLp (fun m ↦ σ m.1)

@[simp]
theorem biproductVec_apply {N d : ℕ} (S : Finset (Fin N))
    (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d)
    (σ : Fin N → Fin d) :
    (biproductVec S u w).ofLp σ = u.ofLp (fun m ↦ σ m.1) * w.ofLp (fun m ↦ σ m.1) := rfl

/-- Restriction of a local tuple `φ : Fin N → ℂ^d` to the product state on subsystem subset `S`. -/
noncomputable def subpartyProductVec {N d : ℕ} (S : Finset (Fin N))
    (φ : Fin N → QuditSpace d) : SubpartySpace S d :=
  WithLp.toLp 2 fun τ ↦ ∏ m : S, (φ m.1).ofLp (τ m)

@[simp]
theorem subpartyProductVec_apply {N d : ℕ} (S : Finset (Fin N))
    (φ : Fin N → QuditSpace d) (τ : ↥S → Fin d) :
    (subpartyProductVec S φ).ofLp τ = ∏ m : S, (φ m.1).ofLp (τ m) :=
  rfl

/-- Canonical coordinate splitting `(Fin N → Fin d) ≃ (↥S → Fin d) × (↥(Sᶜ) → Fin d)`. -/
private def splitSubpartyEquiv {N d : ℕ} (S : Finset (Fin N)) :
    (Fin N → Fin d) ≃ (↥S → Fin d) × (↥(Sᶜ : Finset (Fin N)) → Fin d) where
  toFun σ := (fun m ↦ σ m.1, fun m ↦ σ m.1)
  invFun p m := if hm : m ∈ S then p.1 ⟨m, hm⟩ else p.2 ⟨m, Finset.mem_compl.mpr hm⟩
  left_inv σ := by
    ext m
    by_cases hm : m ∈ S <;> simp [hm]
  right_inv := by
    rintro ⟨τ₁, τ₂⟩
    refine Prod.ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
    · simp [m.2]
    · have hm : m.1 ∉ S := Finset.mem_compl.mp m.2
      simp [hm]

@[simp]
theorem inner_biproductVec {N d : ℕ} (S : Finset (Fin N))
    (u₁ u₂ : SubpartySpace S d) (w₁ w₂ : SubpartySpace (Sᶜ : Finset (Fin N)) d) :
    ⟪biproductVec S u₁ w₁, biproductVec S u₂ w₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪w₁, w₂⟫_ℂ := by
  rw [PiLp.inner_apply, ← (splitSubpartyEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (x : ↥S → Fin d) (y : ↥(Sᶜ : Finset (Fin N)) → Fin d),
      ⟪(biproductVec S u₁ w₁).ofLp ((splitSubpartyEquiv S).symm (x, y)),
        (biproductVec S u₂ w₂).ofLp ((splitSubpartyEquiv S).symm (x, y))⟫_ℂ =
        ⟪u₁.ofLp x, u₂.ofLp x⟫_ℂ * ⟪w₁.ofLp y, w₂.ofLp y⟫_ℂ := by
    intro x y
    have hx : (fun m : S ↦ (splitSubpartyEquiv S).symm (x, y) m.1) = x := by
      ext m; simp [splitSubpartyEquiv, m.2]
    have hy : (fun m : (Sᶜ : Finset (Fin N)) ↦
        (splitSubpartyEquiv S).symm (x, y) m.1) = y := by
      ext m
      have hm : m.1 ∉ S := Finset.mem_compl.mp m.2
      simp [splitSubpartyEquiv, hm]
    simp only [biproductVec_apply, hx, hy, RCLike.inner_apply, map_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

@[simp]
theorem biproductVec_eq_zero_iff {N d : ℕ} (S : Finset (Fin N))
    (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d) :
    biproductVec S u w = 0 ↔ u = 0 ∨ w = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_biproductVec, mul_eq_zero]
  simp

@[simp]
theorem biproductVec_subpartyProductVec {N d : ℕ} (S : Finset (Fin N))
    (φ : Fin N → QuditSpace d) :
    biproductVec S (subpartyProductVec S φ)
      (subpartyProductVec (Sᶜ : Finset (Fin N)) φ) = productVec φ := by
  ext σ
  simp only [biproductVec_apply, subpartyProductVec_apply, productVec_apply]
  rw [Finset.prod_coe_sort S (fun m ↦ (φ m).ofLp (σ m)),
    Finset.prod_coe_sort (Sᶜ : Finset (Fin N)) (fun m ↦ (φ m).ofLp (σ m)),
    Finset.prod_mul_prod_compl]

@[simp]
theorem inner_biproductVec_productVec {N d : ℕ} (S : Finset (Fin N))
    (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d)
    (φ : Fin N → QuditSpace d) :
    ⟪biproductVec S u w, productVec φ⟫_ℂ =
      ⟪u, subpartyProductVec S φ⟫_ℂ *
        ⟪w, subpartyProductVec (Sᶜ : Finset (Fin N)) φ⟫_ℂ := by
  rw [← biproductVec_subpartyProductVec S φ, inner_biproductVec]

@[simp]
theorem inner_productVec_biproductVec {N d : ℕ} (S : Finset (Fin N))
    (φ : Fin N → QuditSpace d) (u : SubpartySpace S d)
    (w : SubpartySpace (Sᶜ : Finset (Fin N)) d) :
    ⟪productVec φ, biproductVec S u w⟫_ℂ =
      ⟪subpartyProductVec S φ, u⟫_ℂ *
        ⟪subpartyProductVec (Sᶜ : Finset (Fin N)) φ, w⟫_ℂ := by
  rw [← biproductVec_subpartyProductVec S φ, inner_biproductVec]

/-- A vector is biproduct across `S | Sᶜ` if it factors as `biproductVec S u w`. -/
def IsBiproductAcross {N d : ℕ} (S : Finset (Fin N)) (ψ : MultipartiteSpace N d) : Prop :=
  ∃ (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d),
    ψ = biproductVec S u w

@[simp]
theorem isBiproductAcross_iff {N d : ℕ} {S : Finset (Fin N)} {ψ : MultipartiteSpace N d} :
    IsBiproductAcross S ψ ↔
      ∃ (u : SubpartySpace S d) (w : SubpartySpace (Sᶜ : Finset (Fin N)) d),
        ψ = biproductVec S u w :=
  Iff.rfl

/-- A vector is biproduct if it factors across some nontrivial bipartition `S | Sᶜ`. -/
def IsBiproductVec {N d : ℕ} (ψ : MultipartiteSpace N d) : Prop :=
  ∃ B : Bipartition N, IsBiproductAcross B.left ψ

@[simp]
theorem isBiproductVec_iff {N d : ℕ} {ψ : MultipartiteSpace N d} :
    IsBiproductVec ψ ↔ ∃ B : Bipartition N, IsBiproductAcross B.left ψ :=
  Iff.rfl

/-- Every product vector is a biproduct vector across every subsystem subset `S`. -/
theorem IsProductVec.isBiproductAcross {N d : ℕ} {ψ : MultipartiteSpace N d}
    (hψ : IsProductVec ψ) (S : Finset (Fin N)) : IsBiproductAcross S ψ := by
  rcases hψ with ⟨φ, rfl⟩
  exact ⟨subpartyProductVec S φ, subpartyProductVec (Sᶜ : Finset (Fin N)) φ,
    (biproductVec_subpartyProductVec S φ).symm⟩

/-- For `N ≥ 2`, every product vector is a biproduct vector. -/
theorem IsProductVec.isBiproductVec {N d : ℕ} (hN : 2 ≤ N) {ψ : MultipartiteSpace N d}
    (hψ : IsProductVec ψ) : IsBiproductVec ψ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  exact ⟨⟨{i₀}, Finset.singleton_nonempty i₀, ⟨i₁, by simp [hne]⟩⟩,
    hψ.isBiproductAcross {i₀}⟩

/-- A vector is genuinely multipartite entangled (GME) if it is not a biproduct vector. -/
def IsGMEVec {N d : ℕ} (ψ : MultipartiteSpace N d) : Prop :=
  ¬ IsBiproductVec ψ

@[simp]
theorem isGMEVec_iff {N d : ℕ} {ψ : MultipartiteSpace N d} :
    IsGMEVec ψ ↔ ¬ IsBiproductVec ψ :=
  Iff.rfl

/-- A subspace is completely entangled (CES) if every nonzero vector in it is entangled. -/
def IsCES {N d : ℕ} (W : Submodule ℂ (MultipartiteSpace N d)) : Prop :=
  ∀ ψ ∈ W, ψ ≠ 0 → IsEntangledVec ψ

/-- A subspace is genuinely entangled (GES) if every nonzero vector in it is genuinely
multipartite entangled. -/
def IsGES {N d : ℕ} (W : Submodule ℂ (MultipartiteSpace N d)) : Prop :=
  ∀ ψ ∈ W, ψ ≠ 0 → IsGMEVec ψ

theorem IsGES.isCES {N d : ℕ} (hN : 2 ≤ N) {W : Submodule ℂ (MultipartiteSpace N d)}
    (hW : IsGES W) : IsCES W :=
  fun ψ hψ hne hprod ↦ hW ψ hψ hne (hprod.isBiproductVec hN)

/-! ### 3. Unextendible and Genuinely Unextendible Product Bases -/

/-- An unextendible product basis (UPB) in `MultipartiteSpace N d`: a set of nonzero, mutually
orthogonal product vectors spanning a proper subspace such that no nonzero product vector is
orthogonal to all elements of the set. -/
def IsUPB {N d : ℕ} (B : Set (MultipartiteSpace N d)) : Prop :=
  (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec ψ) ∧
    B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
    Submodule.span ℂ B ≠ ⊤ ∧
    ¬ ∃ ψ : MultipartiteSpace N d, ψ ≠ 0 ∧ IsProductVec ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0

/-- A genuinely unextendible product basis (GUPB) in `MultipartiteSpace N d`: a set of nonzero,
mutually orthogonal product vectors spanning a proper subspace such that no nonzero biproduct
vector is orthogonal to all elements of the set. -/
def IsGUPB {N d : ℕ} (B : Set (MultipartiteSpace N d)) : Prop :=
  (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec ψ) ∧
    B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
    Submodule.span ℂ B ≠ ⊤ ∧
    ¬ ∃ ψ : MultipartiteSpace N d, ψ ≠ 0 ∧ IsBiproductVec ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0

/-- A `k`-element tuple-indexed UPB `{|φ₁^(j)⟩ ⊗ ⋯ ⊗ |φ_N^(j)⟩}_{j=1}^k`. -/
def IsIndexedUPB {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d) : Prop :=
  (∀ j m, φ j m ≠ 0) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → ⟪productVec (φ j₁), productVec (φ j₂)⟫_ℂ = 0) ∧
    Submodule.span ℂ (Set.range fun j ↦ productVec (φ j)) ≠ ⊤ ∧
    ¬ ∃ ψ : Fin N → QuditSpace d, (∀ m, ψ m ≠ 0) ∧
      ∀ j, ⟪productVec (φ j), productVec ψ⟫_ℂ = 0

/-- A `k`-element tuple-indexed GUPB `{|φ₁^(j)⟩ ⊗ ⋯ ⊗ |φ_N^(j)⟩}_{j=1}^k`. -/
def IsIndexedGUPB {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d) : Prop :=
  (∀ j m, φ j m ≠ 0) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → ⟪productVec (φ j₁), productVec (φ j₂)⟫_ℂ = 0) ∧
    Submodule.span ℂ (Set.range fun j ↦ productVec (φ j)) ≠ ⊤ ∧
    ¬ ∃ (P : Bipartition N) (u : SubpartySpace P.left d)
        (w : SubpartySpace (P.leftᶜ : Finset (Fin N)) d),
      u ≠ 0 ∧ w ≠ 0 ∧ ∀ j, ⟪productVec (φ j), biproductVec P.left u w⟫_ℂ = 0

/-- A product vector in `ℂ^d ⊗ ℂ^d ⊗ ℂ^d`. -/
def IsProductVec₃ {d : ℕ} (ψ : ThreeQuditTensor d) : Prop :=
  ∃ u v w : QuditSpace d, ψ = u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] w

/-- Unitary swap of the first two subsystems in `ℂ^d ⊗ ℂ^d ⊗ ℂ^d`. -/
noncomputable def swap12ThreeQudit (d : ℕ) :
    ThreeQuditTensor d ≃ₗᵢ[ℂ] ThreeQuditTensor d :=
  TensorProduct.congrIsometry (TensorProduct.commIsometry ℂ (QuditSpace d) (QuditSpace d))
    (LinearIsometryEquiv.refl ℂ (QuditSpace d))

@[simp]
theorem swap12ThreeQudit_tmul (d : ℕ) (u v w : QuditSpace d) :
    swap12ThreeQudit d (u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] u ⊗ₜ[ℂ] w :=
  rfl

/-- A biproduct vector in `ℂ^d ⊗ ℂ^d ⊗ ℂ^d` across one of the three nontrivial bipartitions
`A₁A₂|A₃`, `A₁|A₂A₃`, or `A₂|A₁A₃`. -/
def IsBiproductVec₃ {d : ℕ} (ψ : ThreeQuditTensor d) : Prop :=
  (∃ (φ₁₂ : QuditSpace d ⊗[ℂ] QuditSpace d) (w : QuditSpace d), ψ = φ₁₂ ⊗ₜ[ℂ] w) ∨
    (∃ (u : QuditSpace d) (φ₂₃ : QuditSpace d ⊗[ℂ] QuditSpace d),
      ψ = (TensorProduct.assocIsometry ℂ (QuditSpace d) (QuditSpace d) (QuditSpace d)).symm
        (u ⊗ₜ[ℂ] φ₂₃)) ∨
    (∃ (v : QuditSpace d) (φ₁₃ : QuditSpace d ⊗[ℂ] QuditSpace d),
      ψ = swap12ThreeQudit d
        ((TensorProduct.assocIsometry ℂ (QuditSpace d) (QuditSpace d) (QuditSpace d)).symm
          (v ⊗ₜ[ℂ] φ₁₃)))

/-- An unextendible product basis (UPB) directly in `ℂ^d ⊗ ℂ^d ⊗ ℂ^d`. -/
def IsUPB₃ {d : ℕ} (B : Set (ThreeQuditTensor d)) : Prop :=
  (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec₃ ψ) ∧
    B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
    Submodule.span ℂ B ≠ ⊤ ∧
    ¬ ∃ ψ : ThreeQuditTensor d, ψ ≠ 0 ∧ IsProductVec₃ ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0

/-- A genuinely unextendible product basis (GUPB) directly in `ℂ^d ⊗ ℂ^d ⊗ ℂ^d`. -/
def IsGUPB₃ {d : ℕ} (B : Set (ThreeQuditTensor d)) : Prop :=
  (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec₃ ψ) ∧
    B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
    Submodule.span ℂ B ≠ ⊤ ∧
    ¬ ∃ ψ : ThreeQuditTensor d, ψ ≠ 0 ∧ IsBiproductVec₃ ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0

/-- For `N ≥ 2`, every GUPB is a UPB. -/
theorem IsGUPB.isUPB {N d : ℕ} (hN : 2 ≤ N) {B : Set (MultipartiteSpace N d)}
    (hB : IsGUPB B) : IsUPB B := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rintro ⟨ψ, hne, hprod, horth⟩
  exact hB.2.2.2 ⟨ψ, hne, hprod.isBiproductVec hN, horth⟩

/-- A GUPB is equivalently a set of nonzero mutually orthogonal product vectors spanning a proper
subspace that is unextendible across every nontrivial bipartition `S | Sᶜ`. -/
theorem isGUPB_iff_forall_bipartition {N d : ℕ} {B : Set (MultipartiteSpace N d)} :
    IsGUPB B ↔
      (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec ψ) ∧
      B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
      Submodule.span ℂ B ≠ ⊤ ∧
      ∀ P : Bipartition N,
        ¬ ∃ ψ : MultipartiteSpace N d, ψ ≠ 0 ∧ IsBiproductAcross P.left ψ ∧
          ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0 := by
  simp only [IsGUPB, IsBiproductVec]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun P ⟨ψ, hne, hP, horth⟩ ↦ h4 ⟨ψ, hne, ⟨P, hP⟩, horth⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    rintro ⟨ψ, hne, ⟨P, hP⟩, horth⟩
    exact h4 P ⟨ψ, hne, hP, horth⟩

/-- The orthogonal complement of the subspace spanned by a UPB is a completely entangled subspace
(CES). -/
theorem isCES_orthogonal_of_isUPB {N d : ℕ} {B : Set (MultipartiteSpace N d)}
    (hB : IsUPB B) : IsCES (Submodule.span ℂ B)ᗮ := by
  intro ψ hψ hne hprod
  refine hB.2.2.2 ⟨ψ, hne, hprod, fun b hb ↦ ?_⟩
  exact (Submodule.mem_orthogonal (Submodule.span ℂ B) ψ).mp hψ b (Submodule.subset_span hb)

/-- The orthogonal complement of the subspace spanned by a GUPB is a genuinely entangled subspace
(GES). -/
theorem isGES_orthogonal_of_isGUPB {N d : ℕ} {B : Set (MultipartiteSpace N d)}
    (hB : IsGUPB B) : IsGES (Submodule.span ℂ B)ᗮ := by
  intro ψ hψ hne hbi
  refine hB.2.2.2 ⟨ψ, hne, hbi, fun b hb ↦ ?_⟩
  exact (Submodule.mem_orthogonal (Submodule.span ℂ B) ψ).mp hψ b (Submodule.subset_span hb)

/-- Equivalence between a `k`-element set-based GUPB (`B.ncard = k`) and `IsIndexedGUPB` on
`Fin k`. -/
theorem exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB {k N d : ℕ} :
    (∃ B : Set (MultipartiteSpace N d), B.ncard = k ∧ IsGUPB B) ↔
      ∃ φ : Fin k → Fin N → QuditSpace d, IsIndexedGUPB φ := by
  constructor
  · rintro ⟨B, hcard, hprod, hpair, hproper, hunext⟩
    have hfin : B.Finite := by
      by_contra hinf
      obtain ⟨T, hTB, hTcard⟩ :=
        Set.Infinite.exists_subset_card_eq hinf
          (Module.finrank ℂ (MultipartiteSpace N d) + 1)
      have horthT : Pairwise fun x y : T ↦ ⟪(x : MultipartiteSpace N d), y⟫_ℂ = 0 := by
        intro x y hxy
        exact hpair (hTB x.2) (hTB y.2) (Subtype.coe_ne_coe.mpr hxy)
      have hliT : LinearIndependent ℂ (fun x : T ↦ (x : MultipartiteSpace N d)) :=
        linearIndependent_of_ne_zero_of_inner_eq_zero (fun x ↦ (hprod x.1 (hTB x.2)).1) horthT
      have hle := hliT.fintype_card_le_finrank
      rw [Fintype.card_coe, hTcard] at hle
      omega
    obtain ⟨e⟩ : Nonempty (Fin k ≃ B) := by
      let _ : Fintype B := hfin.fintype
      rw [Set.ncard_eq_toFinset_card B hfin] at hcard
      have hcardB : Fintype.card B = k := by
        simpa [Set.toFinset_card] using hcard
      exact ⟨(finCongr hcardB.symm).trans (Fintype.equivFin B).symm⟩
    have hchoose : ∀ j : Fin k, ∃ φj : Fin N → QuditSpace d,
        (e j : MultipartiteSpace N d) = productVec φj :=
      fun j ↦ (hprod (e j).1 (e j).2).2
    choose φ hφ using hchoose
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro j m hzero
      have h0 : productVec (φ j) = 0 := (productVec_eq_zero_iff (φ j)).mpr ⟨m, hzero⟩
      exact (hprod (e j).1 (e j).2).1 (hφ j ▸ h0)
    · intro j₁ j₂ hj
      rw [← hφ j₁, ← hφ j₂]
      exact hpair (e j₁).2 (e j₂).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hj))
    · have hrange : (Set.range fun j ↦ productVec (φ j)) = B := by
        ext x
        simp only [Set.mem_range, ← hφ]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      rwa [hrange]
    · rintro ⟨P, u, w, hu, hw, horth⟩
      refine hunext ⟨biproductVec P.left u w, ?_, ⟨P, u, w, rfl⟩, ?_⟩
      · rw [ne_eq, biproductVec_eq_zero_iff, not_or]
        exact ⟨hu, hw⟩
      · intro b hb
        have hb' : productVec (φ (e.symm ⟨b, hb⟩)) = b := by rw [← hφ]; simp
        rw [← hb']
        exact horth (e.symm ⟨b, hb⟩)
  · rintro ⟨φ, hne, horth, hproper, hunext⟩
    let B : Set (MultipartiteSpace N d) := Set.range fun j ↦ productVec (φ j)
    have hinj : Function.Injective (fun j ↦ productVec (φ j)) := by
      intro j₁ j₂ hEq
      dsimp at hEq
      by_contra hj
      have h0 := horth j₁ j₂ hj
      rw [hEq, inner_self_eq_zero] at h0
      rcases (productVec_eq_zero_iff (φ j₂)).mp h0 with ⟨m, hm⟩
      exact hne j₂ m hm
    refine ⟨B, ?_, ?_, ?_, hproper, ?_⟩
    · rw [show B = (fun j ↦ productVec (φ j)) '' Set.univ by simp [B],
        Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    · rintro _ ⟨j, rfl⟩
      refine ⟨?_, ⟨φ j, rfl⟩⟩
      rw [ne_eq, productVec_eq_zero_iff, not_exists]
      exact hne j
    · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hneVec
      exact horth j₁ j₂ (fun h ↦ hneVec (congrArg (fun idx ↦ productVec (φ idx)) h))
    · rintro ⟨ψ, hψne, ⟨P, u, w, rfl⟩, hψorth⟩
      rw [ne_eq, biproductVec_eq_zero_iff, not_or] at hψne
      exact hunext ⟨P, u, w, hψne.1, hψne.2, fun j ↦ hψorth _ ⟨j, rfl⟩⟩

/-! ### 4. Projective Vector Equality (`ProjEq`) -/

/-- Two vectors in a complex module are projectively equal ("repeating vectors" when normalization
factors are omitted) if one is a nonzero complex scalar multiple of the other. -/
def ProjEq {E : Type*} [SMul ℂ E] (u v : E) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ u = c • v

@[refl]
theorem ProjEq.refl {E : Type*} [MulAction ℂ E] (u : E) : ProjEq u u :=
  ⟨1, one_ne_zero, (one_smul ℂ u).symm⟩

theorem ProjEq.symm {E : Type*} [MulAction ℂ E] {u v : E} (h : ProjEq u v) : ProjEq v u := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [inv_smul_smul₀ hc]⟩

theorem ProjEq.trans {E : Type*} [MulAction ℂ E] {u v w : E}
    (huv : ProjEq u v) (hvw : ProjEq v w) : ProjEq u w := by
  rcases huv with ⟨c₁, hc₁, rfl⟩
  rcases hvw with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, smul_smul c₁ c₂ w⟩

theorem ProjEq.inner_left_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v w : E} (h : ProjEq u v) : ⟪u, w⟫_ℂ = 0 ↔ ⟪v, w⟫_ℂ = 0 := by
  rcases h with ⟨c, hc, rfl⟩
  rw [inner_smul_left, mul_eq_zero, starRingEnd_apply, star_eq_zero]; simp [hc]

theorem ProjEq.inner_right_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v w : E} (h : ProjEq u v) : ⟪w, u⟫_ℂ = 0 ↔ ⟪w, v⟫_ℂ = 0 := by
  rcases h with ⟨c, hc, rfl⟩
  rw [inner_smul_right, mul_eq_zero]; simp [hc]

theorem ProjEq.not_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : E} (hu : u ≠ 0) (h : ProjEq u v) : ⟪u, v⟫_ℂ ≠ 0 :=
  fun horth ↦ hu (inner_self_eq_zero.mp (h.symm.inner_right_eq_zero_iff.mp horth))

theorem ProjEq.span_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {u v : E}
    (h : ProjEq u v) : Submodule.span ℂ {u} = Submodule.span ℂ {v} := by
  rcases h with ⟨c, hc, rfl⟩
  exact Submodule.span_singleton_smul_eq hc.isUnit v

/-- Any two nonzero vectors in a submodule of `ℂ`-dimension at most `1` of a finite-dimensional
space are projectively equal. -/
theorem projEq_of_finrank_le_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {W : Submodule ℂ E} (hW : Module.finrank ℂ W ≤ 1)
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hu0 : u ≠ 0) (hv0 : v ≠ 0) : ProjEq u v := by
  have hvW0 : (⟨v, hv⟩ : W) ≠ 0 := Subtype.coe_ne_coe.mp hv0
  have htop : Submodule.span ℂ ({⟨v, hv⟩} : Set W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_span_singleton (K := ℂ) hvW0
    have h2 := Submodule.finrank_le (Submodule.span ℂ ({⟨v, hv⟩} : Set W))
    omega
  have hu_mem : (⟨u, hu⟩ : W) ∈ Submodule.span ℂ ({⟨v, hv⟩} : Set W) := htop.symm ▸ trivial
  rcases Submodule.mem_span_singleton.mp hu_mem with ⟨c, hc⟩
  have hcu : u = c • v := (congrArg Subtype.val hc).symm
  refine ⟨c, ?_, hcu⟩
  rintro rfl; rw [zero_smul] at hcu; exact hu0 hcu

/-! ### 5. Orthogonal Representations, Orthogonality Graphs, and Observation 1 -/

/-- An orthogonal representation (OR) of a simple graph `G` in dimension `d` assigns a nonzero
vector `f v ∈ ℂ^d` to every vertex `v` such that adjacent vertices receive orthogonal vectors. -/
def IsOrthogonalRep {V : Type*} (G : SimpleGraph V) (d : ℕ) (f : V → QuditSpace d) : Prop :=
  (∀ v, f v ≠ 0) ∧ ∀ ⦃u v⦄, G.Adj u v → ⟪f u, f v⟫_ℂ = 0

/-- Existence of an orthogonal representation of `G` in dimension `d`. -/
def HasOR {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → QuditSpace d, IsOrthogonalRep G d f

/-- A faithful orthogonal representation (`FOR(d)`) of a simple graph `G` in dimension `d` assigns
vectors `f v ∈ ℂ^d` such that `f u` and `f v` are orthogonal if and only if `u` and `v` are
adjacent in `G`. Because `G` is loopless, this automatically forces `f v ≠ 0` for every vertex. -/
def IsFaithfulOrthogonalRep {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (f : V → QuditSpace d) : Prop :=
  ∀ u v, G.Adj u v ↔ ⟪f u, f v⟫_ℂ = 0

/-- Existence of a faithful orthogonal representation (`FOR(d)`) of `G` in dimension `d`. -/
def HasFOR {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → QuditSpace d, IsFaithfulOrthogonalRep G d f

theorem IsFaithfulOrthogonalRep.ne_zero {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) (v : V) : f v ≠ 0 :=
  fun h0 ↦ G.loopless.irrefl v ((hf v v).mpr (by simp [h0]))

theorem IsFaithfulOrthogonalRep.isOrthogonalRep {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) :
    IsOrthogonalRep G d f :=
  ⟨hf.ne_zero, fun u v huv ↦ (hf u v).mp huv⟩

theorem HasFOR.toHasOR {V : Type*} {G : SimpleGraph V} {d : ℕ} (h : HasFOR G d) : HasOR G d := by
  rcases h with ⟨f, hf⟩; exact ⟨f, hf.isOrthogonalRep⟩

/-- In any faithful orthogonal representation, projectively equal vertex vectors force identical
graph neighborhoods (`G.neighborSet u = G.neighborSet v`) and non-adjacency (`¬ G.Adj u v`). -/
theorem IsFaithfulOrthogonalRep.neighborSet_eq_of_projEq {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) {u v : V}
    (huv : ProjEq (f u) (f v)) : G.neighborSet u = G.neighborSet v := by
  ext w
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hf u w, hf v w,
    huv.inner_left_eq_zero_iff]

theorem IsFaithfulOrthogonalRep.not_adj_of_projEq {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsFaithfulOrthogonalRep G d f) {u v : V}
    (huv : ProjEq (f u) (f v)) : ¬ G.Adj u v := by
  rw [hf u v]; exact huv.not_orthogonal (hf.ne_zero u)

/-- Pulling back a faithful orthogonal representation along an induced subgraph embedding
`emb : G ↪g H` yields a faithful orthogonal representation of `G`. -/
theorem IsFaithfulOrthogonalRep.comp_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} {f : W → QuditSpace d}
    (hf : IsFaithfulOrthogonalRep H d f) (emb : G ↪g H) :
    IsFaithfulOrthogonalRep G d (f ∘ emb) :=
  fun u v ↦ emb.map_rel_iff.symm.trans (hf (emb u) (emb v))

/-- Transfer of `HasFOR` along graph isomorphism `G ≃g H`. -/
theorem HasFOR.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) : HasFOR G d ↔ HasFOR H d :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, hf.comp_embedding e.symm.toEmbedding⟩,
   fun ⟨f, hf⟩ ↦ ⟨f ∘ e, hf.comp_embedding e.toEmbedding⟩⟩

/-- Forbidden induced subgraph principle (Observation 1): if `G` does not admit a `FOR(d)` and `G`
embeds as an induced subgraph into `H`, then `H` does not admit a `FOR(d)` either. -/
theorem not_hasFOR_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : ¬ HasFOR G d) (emb : G ↪g H) : ¬ HasFOR H d :=
  fun ⟨f, hf⟩ ↦ hG ⟨f ∘ emb, hf.comp_embedding emb⟩

/-- Clique lower bound on orthogonal representation dimension (`d_min ≥ ω(G)`): if `G` contains an
`m`-clique and admits an orthogonal representation in dimension `d`, then `m ≤ d`. -/
theorem card_clique_le_of_isOrthogonalRep {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : V → QuditSpace d} (hf : IsOrthogonalRep G d f) {s : Finset V}
    (hs : G.IsClique (s : Set V)) : s.card ≤ d := by
  have horth : Pairwise fun x y : s ↦ ⟪f x.1, f y.1⟫_ℂ = 0 :=
    fun x y hxy ↦ hf.2 (hs x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))
  have hli : LinearIndependent ℂ (fun x : s ↦ f x.1) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun x ↦ hf.1 x.1) horth
  simpa [finrank_euclideanSpace, Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Orthogonality graph of an indexed family of vectors `f : V → ℂ^d`, with an edge between
distinct vertices `u ≠ v` precisely when `⟪f u, f v⟫_ℂ = 0`. -/
def orthogonalityGraph {V : Type*} {d : ℕ} (f : V → QuditSpace d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ⟪f u, f v⟫_ℂ = 0
  symm := ⟨fun _ _ ⟨hne, h0⟩ ↦ ⟨hne.symm, by rw [← inner_conj_symm, h0, map_zero]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem orthogonalityGraph_adj {V : Type*} {d : ℕ} (f : V → QuditSpace d) (u v : V) :
    (orthogonalityGraph f).Adj u v ↔ u ≠ v ∧ ⟪f u, f v⟫_ℂ = 0 := Iff.rfl

/-- If every `f v` is nonzero, `f` is automatically a faithful orthogonal representation of its own
orthogonality graph. -/
theorem isFaithfulOrthogonalRep_orthogonalityGraph {V : Type*} {d : ℕ} {f : V → QuditSpace d}
    (hf : ∀ v, f v ≠ 0) : IsFaithfulOrthogonalRep (orthogonalityGraph f) d f := by
  intro u v; simp only [orthogonalityGraph_adj]
  refine ⟨And.right, fun h0 ↦ ⟨?_, h0⟩⟩
  rintro rfl; exact hf u (inner_self_eq_zero.mp h0)

/-- Relation with Lovász-type faithful orthogonal representations on the complement graph `Gᶜ`:
`f` is a QI-convention `FOR(d)` of `G` iff `f` imposes orthogonality precisely on distinct
non-adjacent vertices of `Gᶜ`. -/
theorem isFaithfulOrthogonalRep_iff_compl {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (f : V → QuditSpace d) :
    IsFaithfulOrthogonalRep G d f ↔
      (∀ v, f v ≠ 0) ∧ ∀ u v, u ≠ v → (¬ Gᶜ.Adj u v ↔ ⟪f u, f v⟫_ℂ = 0) := by
  constructor
  · intro hf
    refine ⟨hf.ne_zero, fun u v hne ↦ ?_⟩
    rw [SimpleGraph.compl_adj, not_and, not_not]
    exact ⟨fun h ↦ (hf u v).mp (h hne), fun h _ ↦ (hf u v).mpr h⟩
  · rintro ⟨hne0, hcompl⟩ u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl, hne0 u]
    · have hc := hcompl u v huv
      rw [SimpleGraph.compl_adj, not_and, not_not] at hc
      exact ⟨fun hadj ↦ hc.mp (fun _ ↦ hadj), fun h0 ↦ hc.mpr h0 huv⟩

/-- Local orthogonality graph `G_m` of a `k`-element `N`-qudit product tuple on subsystem `m`. -/
def localOrthogonalityGraph {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d) (m : Fin N) :
    SimpleGraph (Fin k) :=
  orthogonalityGraph fun j ↦ φ j m

@[simp]
theorem localOrthogonalityGraph_adj {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d)
    (m : Fin N) (i j : Fin k) :
    (localOrthogonalityGraph φ m).Adj i j ↔ i ≠ j ∧ ⟪φ i m, φ j m⟫_ℂ = 0 := Iff.rfl

/-- Every `r`-element subset of vertices spans the full `d`-dimensional space `ℂ^d`. -/
def HasLocalSpanning (r : ℕ) {V : Type*} {d : ℕ} (f : V → QuditSpace d) : Prop :=
  ∀ S : Finset V, S.card = r → Submodule.span ℂ (f '' (S : Set V)) = ⊤

/-- Helper constructing a `SimpleGraph (Fin n)` with decidable adjacency from a symmetric,
loopless `Bool` predicate. -/
def mkFinGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (hloop : ∀ i, adj i i = false) :
    SimpleGraph (Fin n) where
  Adj i j := adj i j = true
  symm := ⟨fun i j h ↦ by rwa [hsymm j i]⟩
  loopless := ⟨fun i h ↦ by rw [hloop i] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelMkFinGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (hloop : ∀ i, adj i i = false) :
    DecidableRel (mkFinGraph adj hsymm hloop).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (adj i j = true))

@[simp]
theorem mkFinGraph_adj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (hloop : ∀ i, adj i i = false) (i j : Fin n) :
    (mkFinGraph adj hsymm hloop).Adj i j ↔ adj i j = true := Iff.rfl

end Papers.arxiv_2509_26135
