module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.LineSpread
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Groupoid Background and Line Projection Formulas in $\mathbb{P}^3_K$ and $\mathbb{P}^n_K$

Section 2 of Kettinger (arXiv:2511.05454) over arbitrary fields $K$ under standard Lean axioms:
groupoid regularity and connectedness, canonical projective lines `Projectivization.Line K V`
and skewness, the configuration groupoids $(\mathcal{L}, \Pi)$ and $(\mathcal{L}, \Pi^*)$,
parametrized lines `ParamLine K V`, and the $2 \times 2$ signature matrix formula in
$\mathrm{PGL}_2(K)$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Groupoids, Regularity, and Connectedness -/

section GroupoidNotions

universe u v

/-- A groupoid `G` is regular if all vertex groups `(A ⟶ A)` are pairwise isomorphic. -/
def IsRegularGroupoid (G : Type u) [Groupoid.{v} G] : Prop :=
  ∀ A B : G, Nonempty ((A ⟶ A) ≃* (B ⟶ B))
/-- Definitional unfolding of `IsRegularGroupoid`. -/
theorem isRegularGroupoid_def (G : Type u) [Groupoid.{v} G] :
    IsRegularGroupoid G = ∀ A B : G, Nonempty ((A ⟶ A) ≃* (B ⟶ B)) := by rfl
/-- Characterization of `IsRegularGroupoid`. -/
theorem isRegularGroupoid_iff {G : Type u} [Groupoid.{v} G] :
    IsRegularGroupoid G ↔ ∀ A B : G, Nonempty ((A ⟶ A) ≃* (B ⟶ B)) := Iff.rfl
/-- Any morphism `A ⟶ B` in a groupoid induces an isomorphism `(A ⟶ A) ≃* (B ⟶ B)`. -/
theorem isRegularGroupoid_of_hom {G : Type u} [Groupoid.{v} G] {A B : G}
    (h : Nonempty (A ⟶ B)) : Nonempty ((A ⟶ A) ≃* (B ⟶ B)) :=
  h.map Groupoid.vertexGroupIsomOfMap

/-- A groupoid `G` is connected if every hom-set `A ⟶ B` is nonempty. -/
def IsConnectedGroupoid (G : Type u) [Groupoid.{v} G] : Prop := ∀ A B : G, Nonempty (A ⟶ B)
/-- Definitional unfolding of `IsConnectedGroupoid`. -/
theorem isConnectedGroupoid_def (G : Type u) [Groupoid.{v} G] :
    IsConnectedGroupoid G = ∀ A B : G, Nonempty (A ⟶ B) := by rfl
/-- Characterization of `IsConnectedGroupoid`. -/
theorem isConnectedGroupoid_iff {G : Type u} [Groupoid.{v} G] :
    IsConnectedGroupoid G ↔ ∀ A B : G, Nonempty (A ⟶ B) := Iff.rfl
/-- Every connected groupoid is regular. -/
theorem IsConnectedGroupoid.isRegularGroupoid {G : Type u} [Groupoid.{v} G]
    (h : IsConnectedGroupoid G) : IsRegularGroupoid G := fun A B ↦ isRegularGroupoid_of_hom (h A B)
/-- For a groupoid, `IsConnectedGroupoid G` coincides with `CategoryTheory.IsPreconnected G`. -/
theorem isConnectedGroupoid_iff_isPreconnected {G : Type u} [Groupoid.{v} G] :
    IsConnectedGroupoid G ↔ IsPreconnected G :=
  ⟨fun h ↦ zigzag_isPreconnected fun a b ↦ (h a b).elim Zigzag.of_hom,
    fun _ ↦ nonempty_hom_of_preconnected_groupoid⟩
/-- For a nonempty groupoid, `IsConnectedGroupoid G` coincides with `IsConnected G`. -/
theorem isConnectedGroupoid_iff_isConnected {G : Type u} [Groupoid.{v} G] [Nonempty G] :
    IsConnectedGroupoid G ↔ IsConnected G :=
  isConnectedGroupoid_iff_isPreconnected.trans ⟨fun h ↦ { toIsPreconnected := h }, fun h ↦ h.1⟩

/-- `H` represents the vertex group of a groupoid `G` if `(A ⟶ A) ≃* H` for all `A : G`. -/
def HasGroupOfGroupoid (G : Type u) [Groupoid.{v} G] (H : Type*) [Group H] : Prop :=
  ∀ A : G, Nonempty ((A ⟶ A) ≃* H)
/-- Definitional unfolding of `HasGroupOfGroupoid`. -/
theorem hasGroupOfGroupoid_def (G : Type u) [Groupoid.{v} G] (H : Type*) [Group H] :
    HasGroupOfGroupoid G H = ∀ A : G, Nonempty ((A ⟶ A) ≃* H) := by rfl
/-- Characterization of `HasGroupOfGroupoid`. -/
theorem hasGroupOfGroupoid_iff {G : Type u} [Groupoid.{v} G] {H : Type*} [Group H] :
    HasGroupOfGroupoid G H ↔ ∀ A : G, Nonempty ((A ⟶ A) ≃* H) := Iff.rfl
/-- If `HasGroupOfGroupoid G H` holds, then `G` is regular. -/
theorem HasGroupOfGroupoid.isRegularGroupoid {G : Type u} [Groupoid.{v} G] {H : Type*} [Group H]
    (h : HasGroupOfGroupoid G H) : IsRegularGroupoid G := fun A B ↦ by
  obtain ⟨eA⟩ := h A; obtain ⟨eB⟩ := h B; exact ⟨eA.trans eB.symm⟩
/-- For a connected groupoid, `(A₀ ⟶ A₀) ≃* H` at one vertex gives `HasGroupOfGroupoid G H`. -/
theorem hasGroupOfGroupoid_of_isConnectedGroupoid {G : Type u} [Groupoid.{v} G] {H : Type*}
    [Group H] (hconn : IsConnectedGroupoid G) (A₀ : G) (hA₀ : (A₀ ⟶ A₀) ≃* H) :
    HasGroupOfGroupoid G H := fun A ↦ by
  obtain ⟨f⟩ := hconn A A₀; exact ⟨(Groupoid.vertexGroupIsomOfMap f).trans hA₀⟩

end GroupoidNotions

/-! ### Projective Lines, Skewness, and Projection $\pi(L_1, L_2, L_3)$ -/

section ProjectiveLines

section GeneralLines

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Ambient inclusion `ℙ K L.coe.submodule → ℙ K V` of a canonical projective line
`L : Projectivization.Line K V`. -/
def lineEmbed (L : Projectivization.Line K V) : ℙ K L.coe.submodule → ℙ K V :=
  Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _)

/-- Evaluating `lineEmbed L` on a representative vector in `L.coe.submodule`. -/
@[simp] theorem lineEmbed_mk (L : Projectivization.Line K V) (v : L.coe.submodule) (hv : v ≠ 0) :
    lineEmbed L (Projectivization.mk K v hv) =
      Projectivization.mk K (v : V) (Subtype.coe_injective.ne hv) := by rfl

/-- `lineEmbed L` is injective. -/
theorem lineEmbed_injective (L : Projectivization.Line K V) :
    Function.Injective (lineEmbed L) :=
  Projectivization.map_injective L.coe.submodule.subtype (Submodule.subtype_injective _)

/-- Every point `lineEmbed L p` belongs to `(L : Set (ℙ K V))`. -/
theorem lineEmbed_mem (L : Projectivization.Line K V) (p : ℙ K L.coe.submodule) :
    lineEmbed L p ∈ (L : Set (ℙ K V)) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [lineEmbed_mk, SetLike.mem_coe, ← Projectivization.mem_coe_line]
  exact (Projectivization.Subspace.mem_submodule_iff L.coe
    (Subtype.coe_injective.ne hv)).mp v.2

/-- Every point of `(L : Set (ℙ K V))` lies in the range of `lineEmbed L`. -/
theorem exists_lineEmbed_eq_of_mem {L : Projectivization.Line K V} {q : ℙ K V} (hq : q ∈ L) :
    ∃ p : ℙ K L.coe.submodule, lineEmbed L p = q := by
  induction q using Projectivization.ind with | h w hw =>
  have hwL : w ∈ L.coe.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L.coe hw).mpr
      ((Projectivization.mem_coe_line L _).mpr hq)
  exact ⟨Projectivization.mk K ⟨w, hwL⟩ (fun h ↦ hw (congrArg Subtype.val h)), rfl⟩

/-- Two projective lines in `ℙ K V` are skew when their submodules are disjoint. -/
def AreSkew (L₁ L₂ : Projectivization.Line K V) : Prop := Disjoint L₁.coe.submodule L₂.coe.submodule
/-- Definitional unfolding of `AreSkew`. -/
theorem areSkew_def (L₁ L₂ : Projectivization.Line K V) :
    AreSkew L₁ L₂ = Disjoint L₁.coe.submodule L₂.coe.submodule := by rfl
/-- Two projective lines are skew iff the lattice meet of their subspaces is `⊥`. -/
theorem areSkew_iff_inf_eq_bot {L₁ L₂ : Projectivization.Line K V} :
    AreSkew L₁ L₂ ↔ L₁.coe ⊓ L₂.coe = ⊥ :=
  Projectivization.Subspace.inf_eq_bot_iff_disjoint_submodule.symm
/-- Two projective lines are skew iff their point sets are disjoint. -/
theorem areSkew_iff_inter_eq_empty {L₁ L₂ : Projectivization.Line K V} :
    AreSkew L₁ L₂ ↔ (L₁.coe : Set (ℙ K V)) ∩ L₂.coe = ∅ := by
  rw [areSkew_iff_inf_eq_bot, Projectivization.Subspace.coe_inter_eq_empty_iff]
/-- Skewness of projective lines is symmetric. -/
theorem AreSkew.symm {L₁ L₂ : Projectivization.Line K V} (h : AreSkew L₁ L₂) : AreSkew L₂ L₁ :=
  Disjoint.symm h
/-- Skew projective lines are distinct. -/
theorem AreSkew.ne {L₁ L₂ : Projectivization.Line K V} (h : AreSkew L₁ L₂) : L₁ ≠ L₂ := by
  rintro rfl; have h2 : Module.finrank K L₁.coe.submodule = 2 := L₁.isLine'
  rw [disjoint_self.mp h, finrank_bot] at h2; omega
/-- Two skew lines span a $4$-dimensional vector subspace ($3$-dimensional projective plane). -/
theorem AreSkew.finrank_sup_eq_four {L₁ L₂ : Projectivization.Line K V} (h : AreSkew L₁ L₂) :
    Module.finrank K ↥(L₁.coe.submodule ⊔ L₂.coe.submodule) = 4 := by
  have : FiniteDimensional K L₁.coe.submodule := Module.finite_of_finrank_eq_succ L₁.isLine'
  have : FiniteDimensional K L₂.coe.submodule := Module.finite_of_finrank_eq_succ L₂.isLine'
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.coe.submodule L₂.coe.submodule
  rw [disjoint_iff.mp h, finrank_bot, add_zero, L₁.isLine', L₂.isLine'] at hsum
  exact hsum
/-- Any two skew lines contained in a $3$-dimensional projective subspace `T` span all of `T`. -/
theorem AreSkew.sup_eq_of_le_hyperplane {L₁ L₂ : Projectivization.Line K V}
    {T : Projectivization.Subspace K V} (hT : Module.finrank K T.submodule = 4)
    (h₁ : L₁.coe ≤ T) (h₂ : L₂.coe ≤ T) (hskew : AreSkew L₁ L₂) :
    L₁.coe.submodule ⊔ L₂.coe.submodule = T.submodule :=
  have : FiniteDimensional K T.submodule := Module.finite_of_finrank_eq_succ hT
  Submodule.eq_of_le_of_finrank_eq (sup_le (Projectivization.Subspace.submodule.monotone h₁)
    (Projectivization.Subspace.submodule.monotone h₂)) (hskew.finrank_sup_eq_four.trans hT.symm)

/-- The projective subspace spanned by a point `P` and a line `L₂`. -/
def spanPlaneOfPointLine (P : ℙ K V) (L₂ : Projectivization.Line K V) :
    Projectivization.Subspace K V :=
  Projectivization.Subspace.span {P} ⊔ L₂.coe
/-- Definitional unfolding of `spanPlaneOfPointLine`. -/
theorem spanPlaneOfPointLine_def (P : ℙ K V) (L₂ : Projectivization.Line K V) :
    spanPlaneOfPointLine P L₂ = Projectivization.Subspace.span {P} ⊔ L₂.coe := by rfl

private lemma subspace_submodule_sup (A B : Projectivization.Subspace K V) :
    (A ⊔ B).submodule = A.submodule ⊔ B.submodule :=
  OrderIso.map_sup Projectivization.Subspace.submodule A B

/-- If `P ∉ L₂`, then `spanPlaneOfPointLine P L₂` has vector-space dimension `3`. -/
theorem finrank_spanPlaneOfPointLine {P : ℙ K V} {L₂ : Projectivization.Line K V}
    (hP : P ∉ L₂.coe) : Module.finrank K (spanPlaneOfPointLine P L₂).submodule = 3 := by
  have : FiniteDimensional K P.submodule := Module.finite_of_finrank_eq_succ P.finrank_submodule
  have : FiniteDimensional K L₂.coe.submodule := Module.finite_of_finrank_eq_succ L₂.isLine'
  have hdisj : P.submodule ⊓ L₂.coe.submodule = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨hvP, hvL⟩; by_contra hv0
    have hmk : Projectivization.mk K v hv0 = P := by
      rw [← Projectivization.submodule_injective.eq_iff, Projectivization.submodule_mk]
      exact Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v P.submodule).mpr hvP)
        (by rw [finrank_span_singleton hv0, P.finrank_submodule])
    exact hP (hmk ▸ (Projectivization.Subspace.mem_submodule_iff L₂.coe hv0).mp hvL)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P.submodule L₂.coe.submodule
  rw [spanPlaneOfPointLine_def, subspace_submodule_sup,
    Projectivization.Subspace.submodule_span_singleton]
  rwa [hdisj, finrank_bot, add_zero, P.finrank_submodule, L₂.isLine'] at hsum

/-- Given `P ∉ L₂`, there is a unique plane (`finrank = 3`) containing `P` and `L₂`. -/
theorem existsUnique_plane_containing_point_skew_line {P : ℙ K V}
    {L₂ : Projectivization.Line K V} (hP : P ∉ L₂.coe) :
    ∃! H : Projectivization.Subspace K V,
      Module.finrank K H.submodule = 3 ∧ P ∈ H ∧ L₂.coe ≤ H := by
  refine ⟨spanPlaneOfPointLine P L₂, ⟨finrank_spanPlaneOfPointLine hP,
    (le_sup_left : Projectivization.Subspace.span {P} ≤ spanPlaneOfPointLine P L₂)
      (Projectivization.Subspace.subset_span _ rfl), le_sup_right⟩, ?_⟩
  rintro H ⟨hH3, hPH, hLH⟩
  have : FiniteDimensional K H.submodule := Module.finite_of_finrank_eq_succ hH3
  exact Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (sup_le
      (Projectivization.Subspace.span_le_subspace_iff.mpr
        (Set.singleton_subset_iff.mpr hPH)) hLH))
    ((finrank_spanPlaneOfPointLine hP).trans hH3.symm)).symm

end GeneralLines

section P3Lines

/-- Canonical projective line in $\mathbb{P}^3_K$. -/
abbrev ProjLine (K : Type*) [Field K] := Projectivization.Line K (Fin 4 → K)

variable {K : Type*} [Field K]

/-- Skew projective lines in $\mathbb{P}^3_K$ have complementary $2$-dimensional submodules. -/
theorem AreSkew.isCompl {L₁ L₂ : Projectivization.Line K (Fin 4 → K)} (h : AreSkew L₁ L₂) :
    IsCompl L₁.coe.submodule L₂.coe.submodule := by
  refine ⟨h, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁.coe.submodule L₂.coe.submodule
  rw [disjoint_iff.mp h, finrank_bot, add_zero, L₁.isLine', L₂.isLine'] at hsum
  simpa using hsum

/-- Determinant of the $4 \times 4$ matrix with rows `a, b, c, d : Fin 4 → R`. -/
def det4 {R : Type*} [CommRing R] (a b c d : Fin 4 → R) : R := Matrix.det ![a, b, c, d]
/-- Definitional unfolding of `det4`. -/
theorem det4_def {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    det4 a b c d = Matrix.det ![a, b, c, d] := by rfl
/-- Explicit polynomial expansion of `det4`. -/
theorem det4_eq {R : Type*} [CommRing R] (a b c d : Fin 4 → R) : det4 a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
      b 3 * (c 1 * d 2 - c 2 * d 1)) - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) -
      b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
    a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
      b 3 * (c 0 * d 1 - c 1 * d 0)) - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) -
      b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simpa [det4] using Matrix.det_fin_four ![a, b, c, d]
/-- Compatibility of `det4` with a ring homomorphism `φ : R →+* S`. -/
theorem det4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c d : Fin 4 → R) :
    φ (det4 a b c d) = det4 (φ ∘ a) (φ ∘ b) (φ ∘ c) (φ ∘ d) := by
  change φ (Matrix.det (Matrix.of ![a, b, c, d])) = _
  rw [RingHom.map_det]; congr 1; ext i j; fin_cases i <;> rfl

private lemma det4_add_fst {R : Type*} [CommRing R] (a₁ a₂ b c d : Fin 4 → R) :
    det4 (a₁ + a₂) b c d = det4 a₁ b c d + det4 a₂ b c d := by
  simp only [det4_eq, Pi.add_apply]; ring
private lemma det4_smul_fst {R : Type*} [CommRing R] (t : R) (a b c d : Fin 4 → R) :
    det4 (t • a) b c d = t * det4 a b c d := by
  simp only [det4_eq, Pi.smul_apply, smul_eq_mul]; ring
private lemma det4_add_fourth {R : Type*} [CommRing R] (a b c d₁ d₂ : Fin 4 → R) :
    det4 a b c (d₁ + d₂) = det4 a b c d₁ + det4 a b c d₂ := by
  simp only [det4_eq, Pi.add_apply]; ring
private lemma det4_smul_fourth {R : Type*} [CommRing R] (t : R) (a b c d : Fin 4 → R) :
    det4 a b c (t • d) = t * det4 a b c d := by
  simp only [det4_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma det4_ne_zero_of_li {a b c d : Fin 4 → K}
    (h : LinearIndependent K ![a, b, c, d]) : det4 a b c d ≠ 0 := by
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of ![a, b, c, d]
  have hinj : Function.Injective (Matrix.mulVecLin Mᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    refine funext (Fintype.linearIndependent_iff.mp h x ?_); ext j
    simpa [M, Matrix.mulVec, dotProduct, mul_comm, Fin.sum_univ_four,
      Matrix.vecHead, Matrix.vecTail, add_assoc] using congrFun hx j
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero] at hu

private lemma det4_eq_zero_of_mem_span_mid {x v₀ v₁ y : Fin 4 → K}
    (h : x ∈ Submodule.span K ({v₀, v₁} : Set (Fin 4 → K)) ∨
      y ∈ Submodule.span K ({v₀, v₁} : Set (Fin 4 → K))) : det4 x v₀ v₁ y = 0 := by
  rcases h with h | h <;> obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp h <;>
    simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Two projective lines spanned by `{u₀, u₁}` and `{v₀, v₁}` are skew iff
`det4 u₀ u₁ v₀ v₁ ≠ 0`. -/
theorem areSkew_span_iff_det4_ne_zero {L₁ L₂ : Projectivization.Line K (Fin 4 → K)}
    {u₀ u₁ v₀ v₁ : Fin 4 → K}
    (hu : Submodule.span K {u₀, u₁} = L₁.coe.submodule)
    (hv : Submodule.span K {v₀, v₁} = L₂.coe.submodule) :
    AreSkew L₁ L₂ ↔ det4 u₀ u₁ v₀ v₁ ≠ 0 := by
  constructor
  · intro hskew
    have hrange : Set.range ![u₀, u₁, v₀, v₁] = {u₀, u₁} ∪ {v₀, v₁} := by
      ext x; simp [eq_comm]; tauto
    let M : Matrix (Fin 4) (Fin 4) K := Matrix.of ![u₀, u₁, v₀, v₁]
    have hsurj : Function.Surjective (Matrix.mulVecLin Mᵀ) := by
      rw [← LinearMap.range_eq_top, eq_top_iff,
        show (⊤ : Submodule K (Fin 4 → K)) = Submodule.span K (Set.range ![u₀, u₁, v₀, v₁]) by
          rw [hrange, Submodule.span_union, hu, hv, hskew.isCompl.sup_eq_top], Submodule.span_le]
      rintro _ ⟨i, rfl⟩; refine ⟨Pi.single i 1, ?_⟩; ext j; simp [M]
    have hu_mat :=
      Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.injective_iff_surjective.mpr hsurj)
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero] at hu_mat
  · intro hdet; rw [areSkew_def, Submodule.disjoint_def]; intro x hx₁ hx₂
    rw [← hu, Submodule.mem_span_pair] at hx₁; rw [← hv, Submodule.mem_span_pair] at hx₂
    obtain ⟨a₀, a₁, rfl⟩ := hx₁; obtain ⟨b₀, b₁, hb⟩ := hx₂
    have hli : LinearIndependent K ![u₀, u₁, v₀, v₁] :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of ![u₀, u₁, v₀, v₁]) hdet
    have hc := Fintype.linearIndependent_iff.mp hli ![a₀, a₁, -b₀, -b₁] (by
      simpa [Fin.sum_univ_four, add_assoc] using
        show a₀ • u₀ + a₁ • u₁ + (-b₀) • v₀ + (-b₁) • v₁ = 0 by
          rw [show a₀ • u₀ + a₁ • u₁ + (-b₀) • v₀ + (-b₁) • v₁ =
            (a₀ • u₀ + a₁ • u₁) - (b₀ • v₀ + b₁ • v₁) by module, hb, sub_self])
    simp [show a₀ = 0 by simpa using hc 0, show a₁ = 0 by simpa using hc 1]

private noncomputable def projAuxLinear
    {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)} (h₂₃ : AreSkew L₂ L₃) :
    L₁.coe.submodule →ₗ[K] L₃.coe.submodule :=
  (LinearMap.linearProjOfIsCompl L₂.coe.submodule L₃.coe.submodule.subtype
    (Submodule.subtype_injective _)
    (by simpa [Submodule.range_subtype] using h₂₃.symm.isCompl)).comp L₁.coe.submodule.subtype

private lemma projAuxLinear_sub_mem {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₂₃ : AreSkew L₂ L₃) (v : L₁.coe.submodule) :
    (v : Fin 4 → K) - (projAuxLinear (L₁ := L₁) h₂₃ v : Fin 4 → K) ∈ L₂.coe.submodule := by
  obtain ⟨w, u, hwu, _⟩ :=
    Submodule.existsUnique_add_of_isCompl h₂₃.symm.isCompl (v : Fin 4 → K)
  have hpi : projAuxLinear (L₁ := L₁) h₂₃ v = w := by
    dsimp only [projAuxLinear, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [show (v : Fin 4 → K) = L₃.coe.submodule.subtype w + u from hwu.symm, map_add,
      LinearMap.linearProjOfIsCompl_apply_left, LinearMap.linearProjOfIsCompl_apply_right,
      add_zero]
  rw [hpi, show (v : Fin 4 → K) - w = u from sub_eq_of_eq_add' hwu.symm]; exact u.2

private lemma projAuxLinear_eq_of_sub_mem {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₂₃ : AreSkew L₂ L₃) {v : L₁.coe.submodule} {w : L₃.coe.submodule}
    (hvw : (v : Fin 4 → K) - (w : Fin 4 → K) ∈ L₂.coe.submodule) :
    projAuxLinear (L₁ := L₁) h₂₃ v = w := by
  let u : L₂.coe.submodule := ⟨(v : Fin 4 → K) - (w : Fin 4 → K), hvw⟩
  dsimp only [projAuxLinear, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [show (v : Fin 4 → K) = L₃.coe.submodule.subtype w + u by simp [u], map_add,
    LinearMap.linearProjOfIsCompl_apply_left, LinearMap.linearProjOfIsCompl_apply_right,
    add_zero]

/-- Linear projection isomorphism `L₁.coe.submodule ≃ₗ[K] L₃.coe.submodule` along a skew line `L₂`.
-/
noncomputable def lineProjLinearEquiv {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    L₁.coe.submodule ≃ₗ[K] L₃.coe.submodule where
  toLinearMap := projAuxLinear h₂₃; invFun := projAuxLinear h₁₂.symm
  left_inv v := projAuxLinear_eq_of_sub_mem h₁₂.symm (by
    change (projAuxLinear h₂₃ v : Fin 4 → K) - v ∈ L₂.coe.submodule
    rw [← neg_sub]; exact L₂.coe.submodule.neg_mem (projAuxLinear_sub_mem h₂₃ v))
  right_inv w := projAuxLinear_eq_of_sub_mem h₂₃ (by
    rw [← neg_sub]; exact L₂.coe.submodule.neg_mem (projAuxLinear_sub_mem h₁₂.symm w))

/-- For `v ∈ L₁.coe.submodule`, `v - lineProjLinearEquiv h₁₂ h₂₃ v ∈ L₂.coe.submodule`. -/
theorem lineProjLinearEquiv_sub_mem {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (v : L₁.coe.submodule) :
    (v : Fin 4 → K) - (lineProjLinearEquiv h₁₂ h₂₃ v : Fin 4 → K) ∈ L₂.coe.submodule :=
  projAuxLinear_sub_mem h₂₃ v
/-- Uniqueness of `lineProjLinearEquiv`: if `v - w ∈ L₂.coe.submodule`, then
`lineProjLinearEquiv h₁₂ h₂₃ v = w`. -/
theorem lineProjLinearEquiv_eq_of_sub_mem {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) {v : L₁.coe.submodule} {w : L₃.coe.submodule}
    (hvw : (v : Fin 4 → K) - (w : Fin 4 → K) ∈ L₂.coe.submodule) :
    lineProjLinearEquiv h₁₂ h₂₃ v = w := projAuxLinear_eq_of_sub_mem h₂₃ hvw
/-- Inverting `lineProjLinearEquiv h₁₂ h₂₃` reverses `(L₁, L₂, L₃)` to `(L₃, L₂, L₁)`. -/
theorem lineProjLinearEquiv_symm {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    (lineProjLinearEquiv h₁₂ h₂₃).symm = lineProjLinearEquiv h₂₃.symm h₁₂.symm := by rfl
/-- Projecting from `L₁` to `L₁` via any skew line `L₂` is `LinearEquiv.refl`. -/
theorem lineProjLinearEquiv_self {L₁ L₂ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) :
    lineProjLinearEquiv h₁₂ h₁₂.symm = LinearEquiv.refl K L₁.coe.submodule := by
  ext1 v; exact lineProjLinearEquiv_eq_of_sub_mem h₁₂ h₁₂.symm (by simp)

/-- Projective line projection $\pi(L_1, L_2, L_3) : L_1 \xrightarrow{\sim} L_3$ along `L₂`. -/
noncomputable def lineProjEquiv {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    ℙ K L₁.coe.submodule ≃ ℙ K L₃.coe.submodule :=
  Projectivization.mapEquiv (lineProjLinearEquiv h₁₂ h₂₃)
/-- Definitional unfolding of `lineProjEquiv`. -/
theorem lineProjEquiv_def {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    lineProjEquiv h₁₂ h₂₃ = Projectivization.mapEquiv (lineProjLinearEquiv h₁₂ h₂₃) := by rfl
/-- Applying `lineProjEquiv h₁₂ h₂₃` applies `Projectivization.mapEquiv`. -/
@[simp] theorem lineProjEquiv_apply {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (P : ℙ K L₁.coe.submodule) :
    lineProjEquiv h₁₂ h₂₃ P = Projectivization.mapEquiv (lineProjLinearEquiv h₁₂ h₂₃) P := by rfl

/-- Geometric characterization of $\pi(L_1, L_2, L_3)(P)$ as $L_3 \cap (P \vee L_2)$. -/
theorem lineProjEquiv_spec {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃)
    (P : ℙ K L₁.coe.submodule) (X : ℙ K (Fin 4 → K)) :
    X ∈ L₃.coe ⊓ spanPlaneOfPointLine (lineEmbed L₁ P) L₂ ↔
      X = lineEmbed L₃ (lineProjEquiv h₁₂ h₂₃ P) := by
  induction P using Projectivization.ind with | h v hv =>
  induction X using Projectivization.ind with | h x hx =>
  let w : L₃.coe.submodule := lineProjLinearEquiv h₁₂ h₂₃ v
  have hw_amb : (w : Fin 4 → K) ≠ 0 := Subtype.coe_injective.ne
    (map_zero (lineProjLinearEquiv h₁₂ h₂₃) ▸ (lineProjLinearEquiv h₁₂ h₂₃).injective.ne hv)
  rw [show lineEmbed L₃ (lineProjEquiv h₁₂ h₂₃ (Projectivization.mk K v hv)) =
      Projectivization.mk K (w : Fin 4 → K) hw_amb by
      rw [lineProjEquiv_apply, Projectivization.mapEquiv_mk, lineEmbed_mk],
    Projectivization.Subspace.mem_inf_iff,
    ← Projectivization.Subspace.mem_submodule_iff L₃.coe hx,
    ← Projectivization.Subspace.mem_submodule_iff _ hx, spanPlaneOfPointLine_def,
    subspace_submodule_sup, Projectivization.Subspace.submodule_span_singleton,
    lineEmbed_mk, Projectivization.submodule_mk,
    Projectivization.mk_eq_mk_iff K x (w : Fin 4 → K) hx hw_amb]
  constructor
  · rintro ⟨hxL₃, hxQL₂⟩
    obtain ⟨v', hv', u', hu', rfl⟩ := Submodule.mem_sup.mp hxQL₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have hc : c ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hxL₃ hx; exact hx (h₂₃.le_bot ⟨hu', hxL₃⟩)
    have hval := congrArg Subtype.val (lineProjLinearEquiv_eq_of_sub_mem h₁₂ h₂₃
      (w := ⟨c⁻¹ • (c • (v : Fin 4 → K) + u'), L₃.coe.submodule.smul_mem c⁻¹ hxL₃⟩) (by
        rw [show (v : Fin 4 → K) - c⁻¹ • (c • (v : Fin 4 → K) + u') = -(c⁻¹ • u') by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]; abel]
        exact L₂.coe.submodule.neg_mem (L₂.coe.submodule.smul_mem c⁻¹ hu')))
    refine ⟨Units.mk0 c hc, ?_⟩; dsimp only [w] at hval ⊢
    rw [hval, Units.smul_def, Units.val_mk0, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨u, hu⟩
    rw [show x = (u : K) • (w : Fin 4 → K) by simpa [Units.smul_def] using hu.symm]
    exact ⟨L₃.coe.submodule.smul_mem (u : K) w.2, Submodule.smul_mem _ (u : K)
      (Submodule.mem_sup.mpr ⟨(v : Fin 4 → K), Submodule.mem_span_singleton_self _,
        -((v : Fin 4 → K) - (w : Fin 4 → K)),
        L₂.coe.submodule.neg_mem (lineProjLinearEquiv_sub_mem h₁₂ h₂₃ v), by abel⟩)⟩

/-- Inverting `lineProjEquiv h₁₂ h₂₃` reverses the triple `(L₁, L₂, L₃)`. -/
theorem lineProjEquiv_symm {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    (lineProjEquiv h₁₂ h₂₃).symm = lineProjEquiv h₂₃.symm h₁₂.symm := by
  rw [lineProjEquiv_def, Projectivization.mapEquiv_symm, lineProjLinearEquiv_symm,
    ← lineProjEquiv_def]
/-- Projecting from `L₁` to `L₁` via any skew line `L₂` is the identity equivalence. -/
theorem lineProjEquiv_self {L₁ L₂ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) :
    lineProjEquiv h₁₂ h₁₂.symm = Equiv.refl (ℙ K L₁.coe.submodule) := by
  rw [lineProjEquiv_def, lineProjLinearEquiv_self, Projectivization.mapEquiv_refl]
/-- Two-step projection inverse identity:
`π(L₃, L₂', L₁) ∘ π(L₁, L₂, L₃) = (π(L₃, L₂, L₁) ∘ π(L₁, L₂', L₃))⁻¹`. -/
theorem lineProjEquiv_comp_inv {L₁ L₂ L₂' L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (h₁₂' : AreSkew L₁ L₂')
    (h₂'₃ : AreSkew L₂' L₃) :
    (lineProjEquiv h₁₂ h₂₃).trans (lineProjEquiv h₂'₃.symm h₁₂'.symm) =
      ((lineProjEquiv h₁₂' h₂'₃).trans (lineProjEquiv h₂₃.symm h₁₂.symm)).symm := by
  rw [Equiv.symm_trans, ← lineProjEquiv_symm h₁₂' h₂'₃, ← lineProjEquiv_symm h₁₂ h₂₃,
    Equiv.symm_symm]

end P3Lines

end ProjectiveLines

/-! ### Groupoid $(\mathcal{L}, \Pi)$ of Configurations of Lines -/

section ConfigGroupoid

section GeneralLineGroupoid

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Morphisms between canonical projective lines `Projectivization.Line K V`: projective
equivalences induced by $K$-linear equivalences of the underlying $2$-dimensional submodules. -/
@[ext] structure ProjLineHom (L₁ L₂ : Projectivization.Line K V) where
  /-- The underlying projective equivalence `ℙ K L₁.coe.submodule ≃ ℙ K L₂.coe.submodule`. -/
  toEquiv : ℙ K L₁.coe.submodule ≃ ℙ K L₂.coe.submodule
  /-- Witness that `toEquiv` is induced by a $K$-linear equivalence. -/
  exists_linearEquiv : ∃ e : L₁.coe.submodule ≃ₗ[K] L₂.coe.submodule,
    toEquiv = Projectivization.mapEquiv e

/-- Canonical projective lines `Projectivization.Line K V` with linear projective equivalences form
a scoped groupoid within `Papers.arxiv_2511_05454`. -/
scoped instance instGroupoidLine : Groupoid (Projectivization.Line K V) where
  Hom L₁ L₂ := ProjLineHom L₁ L₂
  id L := ⟨Equiv.refl _, ⟨LinearEquiv.refl K L.coe.submodule, Projectivization.mapEquiv_refl.symm⟩⟩
  comp f g := ⟨f.toEquiv.trans g.toEquiv, by
    obtain ⟨e₁, he₁⟩ := f.exists_linearEquiv; obtain ⟨e₂, he₂⟩ := g.exists_linearEquiv
    exact ⟨e₁.trans e₂, by rw [Projectivization.mapEquiv_trans, ← he₁, ← he₂]⟩⟩
  inv f := ⟨f.toEquiv.symm, by
    obtain ⟨e, he⟩ := f.exists_linearEquiv
    exact ⟨e.symm, by rw [he, Projectivization.mapEquiv_symm]⟩⟩
  id_comp f := by apply ProjLineHom.ext; exact Equiv.refl_trans f.toEquiv
  comp_id f := by apply ProjLineHom.ext; exact Equiv.trans_refl f.toEquiv
  assoc f g h := by apply ProjLineHom.ext; exact Equiv.trans_assoc f.toEquiv g.toEquiv h.toEquiv
  inv_comp f := by apply ProjLineHom.ext; exact Equiv.symm_trans_self f.toEquiv
  comp_inv f := by apply ProjLineHom.ext; exact Equiv.self_trans_symm f.toEquiv

/-- The underlying equivalence of the identity morphism `𝟙 L` is `Equiv.refl`. -/
@[simp] theorem ProjLineHom.id_toEquiv (L : Projectivization.Line K V) :
    (𝟙 L : L ⟶ L).toEquiv = Equiv.refl (ℙ K L.coe.submodule) := by rfl
/-- Composition in `Projectivization.Line K V` corresponds to `Equiv.trans` on `toEquiv`. -/
@[simp] theorem ProjLineHom.comp_toEquiv {L₁ L₂ L₃ : Projectivization.Line K V}
    (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).toEquiv = f.toEquiv.trans g.toEquiv := by rfl
/-- Inversion in `Projectivization.Line K V` corresponds to `Equiv.symm` on `toEquiv`. -/
@[simp] theorem ProjLineHom.inv_toEquiv {L₁ L₂ : Projectivization.Line K V} (f : L₁ ⟶ L₂) :
    (inv f).toEquiv = f.toEquiv.symm := by rw [← Groupoid.inv_eq_inv]; rfl

end GeneralLineGroupoid

variable {K : Type*} [Field K]

/-- The line projection $\pi(L_1, L_2, L_3)$ viewed as a morphism `L₁ ⟶ L₃` on
`Projectivization.Line K (Fin 4 → K)`. -/
noncomputable def lineProjHom {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) : L₁ ⟶ L₃ where
  toEquiv := lineProjEquiv h₁₂ h₂₃; exists_linearEquiv := ⟨lineProjLinearEquiv h₁₂ h₂₃, rfl⟩
/-- The underlying equivalence of `lineProjHom h₁₂ h₂₃` is `lineProjEquiv h₁₂ h₂₃`. -/
@[simp] theorem lineProjHom_toEquiv {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    (lineProjHom h₁₂ h₂₃).toEquiv = lineProjEquiv h₁₂ h₂₃ := by rfl
/-- The inverse of `lineProjHom h₁₂ h₂₃` is `lineProjHom h₂₃.symm h₁₂.symm`. -/
theorem lineProjHom_symm {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    inv (lineProjHom h₁₂ h₂₃) = lineProjHom h₂₃.symm h₁₂.symm := by
  apply ProjLineHom.ext; simp [lineProjEquiv_symm]
/-- Projecting from `L₁` to `L₁` via any skew line `L₂` gives `𝟙 L₁`. -/
theorem lineProjHom_self {L₁ L₂ : Projectivization.Line K (Fin 4 → K)} (h₁₂ : AreSkew L₁ L₂) :
    lineProjHom h₁₂ h₁₂.symm = 𝟙 L₁ := by apply ProjLineHom.ext; simp [lineProjEquiv_self]
/-- Two-step projection inverse identity on `Projectivization.Line K (Fin 4 → K)`. -/
theorem lineProjHom_comp_inv {L₁ L₂ L₂' L₃ : Projectivization.Line K (Fin 4 → K)}
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (h₁₂' : AreSkew L₁ L₂')
    (h₂'₃ : AreSkew L₂' L₃) :
    lineProjHom h₁₂ h₂₃ ≫ lineProjHom h₂'₃.symm h₁₂'.symm =
      inv (lineProjHom h₁₂' h₂'₃ ≫ lineProjHom h₂₃.symm h₁₂.symm) := by
  apply ProjLineHom.ext; simp [lineProjEquiv_comp_inv h₁₂ h₂₃ h₁₂' h₂'₃]

private def lineConfigGen (ℒ : Set (Projectivization.Line K (Fin 4 → K)))
    (L₁ L₃ : Projectivization.Line K (Fin 4 → K)) : Set (L₁ ⟶ L₃) :=
  {f | (L₁ ∈ ℒ ∧ ∃ h : L₁ = L₃, f = eqToHom h) ∨ ∃ L₂ ∈ ℒ,
    ∃ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃),
      L₁ ∈ ℒ ∧ L₃ ∈ ℒ ∧ f = lineProjHom h₁₂ h₂₃}
private def lineConfigDistinctGen (ℒ : Set (Projectivization.Line K (Fin 4 → K)))
    (L₁ L₃ : Projectivization.Line K (Fin 4 → K)) : Set (L₁ ⟶ L₃) :=
  {f | (L₁ ∈ ℒ ∧ ∃ h : L₁ = L₃, f = eqToHom h) ∨ ∃ L₂ ∈ ℒ,
    ∃ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃),
      L₁ ∈ ℒ ∧ L₃ ∈ ℒ ∧ L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧ f = lineProjHom h₁₂ h₂₃}
private def fullConfigSubgroupoid (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    Subgroupoid (Projectivization.Line K (Fin 4 → K)) where
  arrows c d := { _f | c ∈ ℒ ∧ d ∈ ℒ }; inv h := ⟨h.2, h.1⟩; mul h₁ _ h₂ := ⟨h₁.1, h₂.2⟩

/-- The configuration subgroupoid $(\mathcal{L}, \Pi)$ generated by $\pi(L_1, L_2, L_3)$ with
$L_1, L_2, L_3 \in \mathcal{L}$ and identities on $\mathcal{L}$. -/
def lineConfigSubgroupoid (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    Subgroupoid (Projectivization.Line K (Fin 4 → K)) :=
  Subgroupoid.generated (lineConfigGen ℒ)
/-- The restricted configuration subgroupoid $(\mathcal{L}, \Pi^*)$ generated by projections
between pairwise distinct lines $L_1, L_2, L_3 \in \mathcal{L}$ and identities on $\mathcal{L}$. -/
def lineConfigDistinctSubgroupoid (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    Subgroupoid (Projectivization.Line K (Fin 4 → K)) :=
  Subgroupoid.generated (lineConfigDistinctGen ℒ)

/-- `lineConfigDistinctSubgroupoid ℒ` is a subgroupoid of `lineConfigSubgroupoid ℒ`. -/
theorem lineConfigDistinctSubgroupoid_le (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    lineConfigDistinctSubgroupoid ℒ ≤ lineConfigSubgroupoid ℒ := by
  refine sInf_le_sInf fun S hS c d f hf ↦ hS c d ?_
  rcases hf with h | ⟨L₂, hL₂, h₁₂, h₂₃, hL₁, hL₃, _, _, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨L₂, hL₂, h₁₂, h₂₃, hL₁, hL₃, rfl⟩
/-- The objects of `lineConfigSubgroupoid ℒ` are precisely the lines in `ℒ`. -/
theorem mem_lineConfigSubgroupoid_objs_iff (ℒ : Set (Projectivization.Line K (Fin 4 → K)))
    (L : Projectivization.Line K (Fin 4 → K)) :
    L ∈ (lineConfigSubgroupoid ℒ).objs ↔ L ∈ ℒ := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ((Subgroupoid.le_iff _ (fullConfigSubgroupoid ℒ)).mp
      (sInf_le fun c d f hf ↦ ?_) hγ).1,
    fun hL ↦ ⟨𝟙 L, Subgroupoid.subset_generated _ L L (Or.inl ⟨hL, rfl, rfl⟩)⟩⟩
  rcases hf with ⟨hc, rfl, rfl⟩ | ⟨_, _, _, _, hc, hd, rfl⟩ <;> [exact ⟨hc, hc⟩; exact ⟨hc, hd⟩]
/-- The objects of `lineConfigDistinctSubgroupoid ℒ` are precisely the lines in `ℒ`. -/
theorem mem_lineConfigDistinctSubgroupoid_objs_iff (ℒ : Set (Projectivization.Line K (Fin 4 → K)))
    (L : Projectivization.Line K (Fin 4 → K)) :
    L ∈ (lineConfigDistinctSubgroupoid ℒ).objs ↔ L ∈ ℒ :=
  ⟨fun ⟨γ, hγ⟩ ↦ (mem_lineConfigSubgroupoid_objs_iff ℒ L).mp
    ⟨γ, (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le ℒ) hγ⟩,
  fun hL ↦ ⟨𝟙 L, Subgroupoid.subset_generated _ L L (Or.inl ⟨hL, rfl, rfl⟩)⟩⟩
/-- Every `lineProjHom h₁₂ h₂₃` with `L₁, L₂, L₃ ∈ ℒ` belongs to `lineConfigSubgroupoid ℒ`. -/
theorem lineProjHom_mem_lineConfigSubgroupoid {ℒ : Set (Projectivization.Line K (Fin 4 → K))}
    {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)} (hL₁ : L₁ ∈ ℒ) (hL₂ : L₂ ∈ ℒ) (hL₃ : L₃ ∈ ℒ)
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) :
    lineProjHom h₁₂ h₂₃ ∈ (lineConfigSubgroupoid ℒ).arrows L₁ L₃ :=
  Subgroupoid.subset_generated _ L₁ L₃ <| Or.inr ⟨L₂, hL₂, h₁₂, h₂₃, hL₁, hL₃, rfl⟩
/-- Every `lineProjHom h₁₂ h₂₃` with distinct `L₁, L₂, L₃ ∈ ℒ` belongs to
`lineConfigDistinctSubgroupoid ℒ`. -/
theorem lineProjHom_mem_lineConfigDistinctSubgroupoid
    {ℒ : Set (Projectivization.Line K (Fin 4 → K))}
    {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)} (hL₁ : L₁ ∈ ℒ) (hL₂ : L₂ ∈ ℒ) (hL₃ : L₃ ∈ ℒ)
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (hne : L₁ ≠ L₃) :
    lineProjHom h₁₂ h₂₃ ∈ (lineConfigDistinctSubgroupoid ℒ).arrows L₁ L₃ :=
  Subgroupoid.subset_generated _ L₁ L₃ <|
    Or.inr ⟨L₂, hL₂, h₁₂, h₂₃, hL₁, hL₃, h₁₂.ne, h₂₃.ne, hne, rfl⟩
/-- Universal property of `lineConfigSubgroupoid ℒ`. -/
theorem lineConfigSubgroupoid_le {ℒ : Set (Projectivization.Line K (Fin 4 → K))}
    {S : Subgroupoid (Projectivization.Line K (Fin 4 → K))}
    (hid : ∀ L ∈ ℒ, 𝟙 L ∈ S.arrows L L)
    (hproj : ∀ {L₁ L₂ L₃ : Projectivization.Line K (Fin 4 → K)}, L₁ ∈ ℒ → L₂ ∈ ℒ → L₃ ∈ ℒ →
      ∀ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃), lineProjHom h₁₂ h₂₃ ∈ S.arrows L₁ L₃) :
    lineConfigSubgroupoid ℒ ≤ S := by
  refine sInf_le fun c d f hf ↦ ?_
  rcases hf with ⟨hc, rfl, rfl⟩ | ⟨L₂, hL₂, h₁₂, h₂₃, hL₁, hL₃, rfl⟩
  · exact hid c hc
  · exact hproj hL₁ hL₂ hL₃ h₁₂ h₂₃
/-- The vertex group $\mathrm{Aut}_{(\mathcal{L}, \Pi)}(L)$ of a configuration `ℒ` at `L ∈ ℒ`. -/
abbrev projConfigVertexGroup (ℒ : Set (Projectivization.Line K (Fin 4 → K)))
    {L : Projectivization.Line K (Fin 4 → K)} (hL : L ∈ ℒ) : Type _ :=
  ↥((lineConfigSubgroupoid ℒ).vertexSubgroup ((mem_lineConfigSubgroupoid_objs_iff ℒ L).mpr hL))

/-- **Section 2 Proposition (`main.tex` L191–193)**: for any set of lines `ℒ` in $\mathbb{P}^3_K$,
the pair $(\mathcal{L}, \Pi)$ of lines in `ℒ` and compositions of projections `lineProjHom` is a
groupoid (and likewise for the distinct-triple configuration groupoid $(\mathcal{L}, \Pi^*)$). -/
@[instance_reducible]
noncomputable def lineConfigGroupoid (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    Groupoid ↥(lineConfigSubgroupoid ℒ).objs :=
  inferInstance

/-- **Section 2 Proposition (`main.tex` L191–193, restricted)**: $(\mathcal{L}, \Pi^*)$ is a
groupoid. -/
@[instance_reducible]
noncomputable def lineConfigDistinctGroupoid (ℒ : Set (Projectivization.Line K (Fin 4 → K))) :
    Groupoid ↥(lineConfigDistinctSubgroupoid ℒ).objs :=
  inferInstance

end ConfigGroupoid

/-! ### Parametrized Lines and the $2 \times 2$ Signature Matrix Formula -/

section ParametrizedLines

section GeneralParam

universe u_param

/-- A parametrized projective line $\overline{p_0 p_1}$ in $\mathbb{P}(V)$. -/
@[ext] structure ParamLine (K : Type u_param) (V : Type u_param := Fin 4 → K)
    [Field K] [AddCommGroup V] [Module K V] where
  /-- First spanning vector. -/
  p₀ : V
  /-- Second spanning vector. -/
  p₁ : V
  /-- Linear independence of `(p₀, p₁)`. -/
  linIndep : LinearIndependent K ![p₀, p₁]

variable {K V : Type u_param} [Field K] [AddCommGroup V] [Module K V]

omit [Field K] [AddCommGroup V] [Module K V] in
private lemma range_pair_vec_eq (a b : V) : Set.range ![a, b] = {a, b} := by
  ext x; simp [eq_comm]; tauto

/-- The canonical projective line `Projectivization.Line K V` of a parametrized line
`u : ParamLine K V`. -/
def ParamLine.line (u : ParamLine K V) : Projectivization.Line K V where
  coe := (Submodule.span K {u.p₀, u.p₁}).projectivization
  isLine' := by
    rw [Projectivization.isLine_iff, Projectivization.Subspace.submodule.apply_symm_apply,
      ← range_pair_vec_eq]
    simpa using finrank_span_eq_card u.linIndep
/-- The underlying submodule of `u.line` is `Submodule.span K {u.p₀, u.p₁}`. -/
@[simp] theorem ParamLine.line_submodule (u : ParamLine K V) :
    u.line.coe.submodule = Submodule.span K {u.p₀, u.p₁} := by
  rw [ParamLine.line, Projectivization.Subspace.submodule.apply_symm_apply]
/-- `u.p₀` lies in `u.line.coe.submodule`. -/
theorem ParamLine.p₀_mem_submodule (u : ParamLine K V) : u.p₀ ∈ u.line.coe.submodule := by
  rw [u.line_submodule]; exact Submodule.subset_span (Set.mem_insert _ _)
/-- `u.p₁` lies in `u.line.coe.submodule`. -/
theorem ParamLine.p₁_mem_submodule (u : ParamLine K V) : u.p₁ ∈ u.line.coe.submodule := by
  rw [u.line_submodule]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
/-- Membership in `u.line.coe.submodule` equals linear combinations of `u.p₀` and `u.p₁`. -/
theorem ParamLine.mem_line_submodule_iff (u : ParamLine K V) {x : V} :
    x ∈ u.line.coe.submodule ↔ ∃ a b : K, a • u.p₀ + b • u.p₁ = x := by
  rw [u.line_submodule, Submodule.mem_span_pair]

/-- The ordered $2$-element $K$-basis `(u.p₀, u.p₁)` of `u.line.coe.submodule`. -/
noncomputable def ParamLine.basis (u : ParamLine K V) :
    Module.Basis (Fin 2) K u.line.coe.submodule :=
  (Module.Basis.span u.linIndep).map
    (LinearEquiv.ofEq _ _ (by rw [u.line_submodule, range_pair_vec_eq]))
/-- Evaluating `u.basis` in `V` gives `![u.p₀, u.p₁]`. -/
@[simp] theorem ParamLine.coe_basis_apply (u : ParamLine K V) (i : Fin 2) :
    (u.basis i : V) = ![u.p₀, u.p₁] i := by simp [ParamLine.basis]
/-- The $K$-linear equivalence `(Fin 2 → K) ≃ₗ[K] u.line.coe.submodule`. -/
noncomputable def ParamLine.basisEquiv (u : ParamLine K V) :
    (Fin 2 → K) ≃ₗ[K] u.line.coe.submodule :=
  u.basis.equivFun.symm
/-- Definitional unfolding of `ParamLine.basisEquiv`. -/
theorem ParamLine.basisEquiv_def (u : ParamLine K V) :
    u.basisEquiv = u.basis.equivFun.symm := by rfl
/-- Evaluating `u.basisEquiv x` in `V` computes `x 0 • u.p₀ + x 1 • u.p₁`. -/
@[simp] theorem ParamLine.coe_basisEquiv_apply (u : ParamLine K V) (x : Fin 2 → K) :
    (u.basisEquiv x : V) = x 0 • u.p₀ + x 1 • u.p₁ := by
  rw [ParamLine.basisEquiv_def, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
    Fin.sum_univ_two]; simp

/-- The parametrization `OnePoint K ≃ ℙ K u.line.coe.submodule` of a parametrized line `u`. -/
noncomputable def ParamLine.paramEquiv [DecidableEq K] (u : ParamLine K V) :
    OnePoint K ≃ ℙ K u.line.coe.submodule :=
  (OnePoint.equivProjectivization K).trans (Projectivization.mapEquiv u.basisEquiv)
/-- Definitional unfolding of `ParamLine.paramEquiv`. -/
theorem ParamLine.paramEquiv_def [DecidableEq K] (u : ParamLine K V) : u.paramEquiv =
    (OnePoint.equivProjectivization K).trans (Projectivization.mapEquiv u.basisEquiv) := by rfl
/-- Point on `u.line` with homogeneous parameters `(a, b)` where `![a, b] ≠ 0`. -/
noncomputable def ParamLine.paramPoint (u : ParamLine K V) (a b : K) (hab : ![a, b] ≠ 0) :
    ℙ K u.line.coe.submodule :=
  Projectivization.mapEquiv u.basisEquiv (Projectivization.mk K ![a, b] hab)
/-- Explicit representative of `u.paramPoint a b hab`. -/
theorem ParamLine.paramPoint_eq_mk (u : ParamLine K V) (a b : K) (hab : ![a, b] ≠ 0) :
    u.paramPoint a b hab = Projectivization.mk K (u.basisEquiv ![a, b])
      (map_zero u.basisEquiv ▸ u.basisEquiv.injective.ne hab) := by rfl
/-- `u.paramEquiv ∞` is the projective point `[u.p₀]` on `u.line`. -/
@[simp] theorem ParamLine.paramEquiv_infty [DecidableEq K] (u : ParamLine K V) :
    u.paramEquiv ∞ = Projectivization.mk K ⟨u.p₀, u.p₀_mem_submodule⟩
      (fun h ↦ u.linIndep.ne_zero 0 (congrArg Subtype.val h)) := by
  rw [paramEquiv_def, Equiv.trans_apply, OnePoint.equivProjectivization_apply_infinity,
    Projectivization.mapEquiv_mk]
  congr 1; apply Subtype.ext; simp
/-- `u.paramEquiv (c : K)` is the projective point `[c • u.p₀ + u.p₁]` on `u.line`. -/
@[simp] theorem ParamLine.paramEquiv_coe [DecidableEq K] (u : ParamLine K V) (c : K) :
    u.paramEquiv (c : K) = Projectivization.mk K ⟨c • u.p₀ + u.p₁,
      u.line.coe.submodule.add_mem (u.line.coe.submodule.smul_mem c u.p₀_mem_submodule)
        u.p₁_mem_submodule⟩ (fun h ↦ by
      have hc := Fintype.linearIndependent_iff.mp u.linIndep ![c, 1]
        (by simpa [Fin.sum_univ_two] using congrArg Subtype.val h) 1
      simp at hc) := by
  rw [paramEquiv_def, Equiv.trans_apply, OnePoint.equivProjectivization_apply_coe,
    Projectivization.mapEquiv_mk]
  congr 1; apply Subtype.ext; simp

/-- The unique element of `PGL(2, K)` representing `f : u.line ⟶ v.line`, satisfying
`v.paramEquiv (homToPGL f • z) = f.toEquiv (u.paramEquiv z)`. -/
noncomputable def homToPGL {u v : ParamLine K V} (f : u.line ⟶ v.line) :
    PGL(2, K) :=
  let e := Classical.choose f.exists_linearEquiv
  let e' : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := (u.basisEquiv.trans e).trans v.basisEquiv.symm
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e'))

/-- Defining property of `homToPGL`:
`v.paramEquiv (homToPGL f • z) = f.toEquiv (u.paramEquiv z)`. -/
@[simp] theorem homToPGL_apply [DecidableEq K] {u v : ParamLine K V} (f : u.line ⟶ v.line)
    (z : OnePoint K) : v.paramEquiv (homToPGL f • z) = f.toEquiv (u.paramEquiv z) := by
  dsimp only [homToPGL]
  set e := Classical.choose f.exists_linearEquiv
  have he : f.toEquiv = Projectivization.mapEquiv e := Classical.choose_spec f.exists_linearEquiv
  set e' : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := (u.basisEquiv.trans e).trans v.basisEquiv.symm
  set gGL := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e')
  have hgGL : ∀ p : ℙ K (Fin 2 → K), gGL • p = Projectivization.mapEquiv e' p := by
    intro p; induction p using Projectivization.ind with | h r hr =>
    rw [Projectivization.smul_mk, Projectivization.mapEquiv_mk]
    congr 1; change Matrix.GeneralLinearGroup.toLin gGL • r = e' r; simp [gGL]
  rw [OnePoint.pglMk_smul, ParamLine.paramEquiv_def, ParamLine.paramEquiv_def,
    Equiv.trans_apply, Equiv.trans_apply, OnePoint.equivProjectivization_smul, hgGL,
    ← Equiv.trans_apply, ← Projectivization.mapEquiv_trans, he,
    show e'.trans v.basisEquiv = u.basisEquiv.trans e by ext1 x; simp [e'],
    Projectivization.mapEquiv_trans]; rfl

/-- `homToPGL` is injective on `u.line ⟶ v.line`. -/
theorem homToPGL_injective {u v : ParamLine K V} :
    Function.Injective (homToPGL (u := u) (v := v)) := by
  classical
  intro f g hfg; apply ProjLineHom.ext; apply Equiv.ext; intro p
  obtain ⟨z, rfl⟩ := u.paramEquiv.surjective p
  rw [← homToPGL_apply f z, ← homToPGL_apply g z, hfg]
/-- `homToPGL` sends `𝟙 u.line` to `1 : PGL(2, K)`. -/
@[simp] theorem homToPGL_id (u : ParamLine K V) : homToPGL (𝟙 u.line) = 1 := by
  classical
  apply eq_of_smul_eq_smul (α := OnePoint K); intro z
  apply u.paramEquiv.injective
  rw [homToPGL_apply, ProjLineHom.id_toEquiv, Equiv.refl_apply, one_smul]
/-- `homToPGL` reverses composition order: `homToPGL (f ≫ g) = homToPGL g * homToPGL f`. -/
theorem homToPGL_comp {u v w : ParamLine K V}
    (f : u.line ⟶ v.line) (g : v.line ⟶ w.line) :
    homToPGL (f ≫ g) = homToPGL g * homToPGL f := by
  classical
  apply eq_of_smul_eq_smul (α := OnePoint K); intro z
  apply w.paramEquiv.injective
  rw [homToPGL_apply, ProjLineHom.comp_toEquiv, Equiv.trans_apply,
    ← homToPGL_apply f z, ← homToPGL_apply g (homToPGL f • z), mul_smul]
/-- `homToPGL` sends categorical inverses to group inverses in `PGL(2, K)`. -/
@[simp] theorem homToPGL_inv {u v : ParamLine K V} (f : u.line ⟶ v.line) :
    homToPGL (inv f) = (homToPGL f)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← homToPGL_comp, IsIso.hom_inv_id, homToPGL_id]

/-- Injective group homomorphism `(u.line ⟶ u.line) →* PGL(2, K)` sending `f ↦ (homToPGL f)⁻¹`. -/
noncomputable def vertexGroupToPGL (u : ParamLine K V) :
    (u.line ⟶ u.line) →* PGL(2, K) where
  toFun f := (homToPGL f)⁻¹
  map_one' := by change (homToPGL (𝟙 u.line))⁻¹ = 1; rw [homToPGL_id, inv_one]
  map_mul' f g := by
    change (homToPGL (f ≫ g))⁻¹ = (homToPGL f)⁻¹ * (homToPGL g)⁻¹
    rw [homToPGL_comp, mul_inv_rev]
/-- Evaluating `vertexGroupToPGL u` gives `(homToPGL f)⁻¹`. -/
@[simp] theorem vertexGroupToPGL_apply (u : ParamLine K V) (f : u.line ⟶ u.line) :
    vertexGroupToPGL u f = (homToPGL f)⁻¹ := by rfl
/-- `vertexGroupToPGL u` is injective. -/
theorem vertexGroupToPGL_injective (u : ParamLine K V) :
    Function.Injective (vertexGroupToPGL u) := inv_injective.comp homToPGL_injective

end GeneralParam

section P3Signature

variable {K : Type*} [Field K]

/-- The $2 \times 2$ projection signature matrix of three pairs of $4$-vectors. -/
def projSignatureMatrix {R : Type*} [CommRing R] (u₀ u₁ v₀ v₁ w₀ w₁ : Fin 4 → R) :
    Matrix (Fin 2) (Fin 2) R :=
  ![![-det4 u₀ v₀ v₁ w₁, -det4 u₁ v₀ v₁ w₁], ![det4 u₀ v₀ v₁ w₀, det4 u₁ v₀ v₁ w₀]]
/-- Definitional unfolding of `projSignatureMatrix`. -/
theorem projSignatureMatrix_def {R : Type*} [CommRing R] (u₀ u₁ v₀ v₁ w₀ w₁ : Fin 4 → R) :
    projSignatureMatrix u₀ u₁ v₀ v₁ w₀ w₁ =
      ![![-det4 u₀ v₀ v₁ w₁, -det4 u₁ v₀ v₁ w₁],
        ![det4 u₀ v₀ v₁ w₀, det4 u₁ v₀ v₁ w₀]] := by rfl
/-- The $2 \times 2$ signature matrix of a triple `(u, v, w)` of parametrized lines. -/
def ParamLine.signatureMatrix (u v w : ParamLine K (Fin 4 → K)) : Matrix (Fin 2) (Fin 2) K :=
  projSignatureMatrix u.p₀ u.p₁ v.p₀ v.p₁ w.p₀ w.p₁
/-- Definitional unfolding of `ParamLine.signatureMatrix`. -/
theorem ParamLine.signatureMatrix_def (u v w : ParamLine K (Fin 4 → K)) :
    u.signatureMatrix v w = projSignatureMatrix u.p₀ u.p₁ v.p₀ v.p₁ w.p₀ w.p₁ := by rfl

private lemma signatureMatrix_mulVec (u v w : ParamLine K (Fin 4 → K)) (a b : K) :
    u.signatureMatrix v w *ᵥ ![a, b] =
      ![-det4 (a • u.p₀ + b • u.p₁) v.p₀ v.p₁ w.p₁,
        det4 (a • u.p₀ + b • u.p₁) v.p₀ v.p₁ w.p₀] := by
  ext i; fin_cases i <;>
    (simp [ParamLine.signatureMatrix_def, projSignatureMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, det4_add_fst, det4_smul_fst]; ring)

private lemma vecMul_signatureMatrix (u v w : ParamLine K (Fin 4 → K)) (c d : K) :
    ![-d, c] ᵥ* u.signatureMatrix v w =
      ![det4 u.p₀ v.p₀ v.p₁ (c • w.p₀ + d • w.p₁),
        det4 u.p₁ v.p₀ v.p₁ (c • w.p₀ + d • w.p₁)] := by
  ext i; fin_cases i <;>
    (simp [ParamLine.signatureMatrix_def, projSignatureMatrix_def, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, det4_add_fourth, det4_smul_fourth]; ring)

private lemma li_cons_span_pair {v : ParamLine K (Fin 4 → K)} {x : Fin 4 → K}
    (hx : x ∉ v.line.coe.submodule) : LinearIndependent K ![x, v.p₀, v.p₁] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc0 : c 0 = 0 := by
    by_contra h0; apply hx
    rw [show x = -(c 0)⁻¹ • (c 1 • v.p₀ + c 2 • v.p₁) from by
      have h1 : c 0 • x = -(c 1 • v.p₀ + c 2 • v.p₁) :=
        eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_three, add_assoc] using hc)
      rw [← inv_smul_smul₀ h0 x, h1, smul_neg, neg_smul]]
    exact v.line.coe.submodule.smul_mem _ (v.line.coe.submodule.add_mem
      (v.line.coe.submodule.smul_mem _ v.p₀_mem_submodule)
      (v.line.coe.submodule.smul_mem _ v.p₁_mem_submodule))
  have hvc := Fintype.linearIndependent_iff.mp v.linIndep ![c 1, c 2]
    (by simpa [Fin.sum_univ_three, Fin.sum_univ_two, hc0] using hc)
  intro i; fin_cases i <;> [exact hc0; exact hvc 0; exact hvc 1]

private lemma mem_insert_span_of_det4_eq_zero {x v₀ v₁ y : Fin 4 → K}
    (hli3 : LinearIndependent K ![x, v₀, v₁]) (hy : det4 x v₀ v₁ y = 0) :
    y ∈ Submodule.span K (insert x ({v₀, v₁} : Set (Fin 4 → K))) := by
  by_contra hny; refine det4_ne_zero_of_li (a := x) (b := v₀) (c := v₁) (d := y) ?_ hy
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc3 : c 3 = 0 := by
    by_contra h3; apply hny
    rw [show y = -(c 3)⁻¹ • (c 0 • x + c 1 • v₀ + c 2 • v₁) from by
      have h1 : c 3 • y = -(c 0 • x + c 1 • v₀ + c 2 • v₁) :=
        eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_four, add_assoc] using hc)
      rw [← inv_smul_smul₀ h3 y, h1, smul_neg, neg_smul]]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hsub := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 1, c 2]
    (by simpa [Fin.sum_univ_four, Fin.sum_univ_three, hc3, add_assoc] using hc)
  intro i; fin_cases i <;> [exact hsub 0; exact hsub 1; exact hsub 2; exact hc3]

/-- The signature matrix `(u.signatureMatrix v w)` is invertible iff `u.line` is skew to
`v.line` and `v.line` is skew to `w.line`. -/
theorem signatureMatrix_det_ne_zero_iff (u v w : ParamLine K (Fin 4 → K)) :
    (u.signatureMatrix v w).det ≠ 0 ↔ AreSkew u.line v.line ∧ AreSkew v.line w.line := by
  constructor
  · intro hdet
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    refine ⟨?_, ?_⟩ <;> by_contra hnot <;>
      rw [areSkew_def, Submodule.disjoint_def] at hnot <;> push Not at hnot
    · obtain ⟨x, hx_u, hx_v, hx0⟩ := hnot
      rw [u.line_submodule, Submodule.mem_span_pair] at hx_u; obtain ⟨a, b, rfl⟩ := hx_u
      rw [v.line_submodule] at hx_v
      have hmv : u.signatureMatrix v w *ᵥ ![a, b] = 0 := by
        rw [signatureMatrix_mulVec, det4_eq_zero_of_mem_span_mid (Or.inl hx_v),
          det4_eq_zero_of_mem_span_mid (Or.inl hx_v)]
        ext i; fin_cases i <;> simp
      have hab := Matrix.mulVec_injective_of_isUnit hu (hmv.trans (Matrix.mulVec_zero _).symm)
      exact hx0 (by simp [show a = 0 from congrFun hab 0, show b = 0 from congrFun hab 1])
    · obtain ⟨y, hy_v, hy_w, hy0⟩ := hnot
      rw [w.line_submodule, Submodule.mem_span_pair] at hy_w; obtain ⟨c, d, rfl⟩ := hy_w
      rw [v.line_submodule] at hy_v
      have hvm : ![-d, c] ᵥ* u.signatureMatrix v w = 0 := by
        rw [vecMul_signatureMatrix, det4_eq_zero_of_mem_span_mid (Or.inr hy_v),
          det4_eq_zero_of_mem_span_mid (Or.inr hy_v)]
        ext i; fin_cases i <;> simp
      have hcd := Matrix.vecMul_injective_of_isUnit hu (hvm.trans (Matrix.zero_vecMul _).symm)
      exact hy0 (by simp [show d = 0 by simpa using congrFun hcd 0,
        show c = 0 by simpa using congrFun hcd 1])
  · rintro ⟨h₁₂, h₂₃⟩ hdet
    obtain ⟨r, hr0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [← show ![r 0, r 1] = r by ext i; fin_cases i <;> rfl, signatureMatrix_mulVec,
      ← u.coe_basisEquiv_apply r] at hmul
    set x : Fin 4 → K := (u.basisEquiv r : Fin 4 → K)
    have hx0 : x ≠ 0 :=
      Subtype.coe_injective.ne ((LinearEquiv.map_ne_zero_iff u.basisEquiv).mpr hr0)
    have hli3 := li_cons_span_pair fun h ↦ hx0 (h₁₂.le_bot ⟨(u.basisEquiv r).2, h⟩)
    have hw_le : w.line.coe.submodule ≤ (K ∙ x) ⊔ v.line.coe.submodule := by
      rw [w.line_submodule, Submodule.span_le]; rintro y (rfl | rfl)
      · have h := mem_insert_span_of_det4_eq_zero hli3 (by simpa using congrFun hmul 1)
        rwa [Submodule.span_insert, ← v.line_submodule] at h
      · have h := mem_insert_span_of_det4_eq_zero hli3
          (neg_eq_zero.mp (by simpa using congrFun hmul 0))
        rwa [Submodule.span_insert, ← v.line_submodule] at h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) v.line.coe.submodule
    have h1 : Module.finrank K (K ∙ x) = 1 := finrank_span_singleton hx0
    have h2 : Module.finrank K v.line.coe.submodule = 2 := v.line.isLine'
    have hfin4 : Module.finrank K (⊤ : Submodule K (Fin 4 → K)) = 4 := by simp
    have hle4 := Submodule.finrank_mono (h₂₃.isCompl.sup_eq_top ▸ sup_le le_sup_right hw_le)
    omega

/-- The projective transformation in `PGL(2, K)` associated to `(u, v, w)`. -/
noncomputable def ParamLine.signaturePGL (u v w : ParamLine K (Fin 4 → K))
    (h₁₂ : AreSkew u.line v.line) (h₂₃ : AreSkew v.line w.line) : PGL(2, K) :=
  Matrix.ProjGenLinGroup.mk <| Matrix.GeneralLinearGroup.mkOfDetNeZero (u.signatureMatrix v w)
    ((signatureMatrix_det_ne_zero_iff u v w).mpr ⟨h₁₂, h₂₃⟩)
/-- Definitional unfolding of `ParamLine.signaturePGL`. -/
theorem ParamLine.signaturePGL_def (u v w : ParamLine K (Fin 4 → K))
    (h₁₂ : AreSkew u.line v.line) (h₂₃ : AreSkew v.line w.line) :
    u.signaturePGL v w h₁₂ h₂₃ = Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (u.signatureMatrix v w)
        ((signatureMatrix_det_ne_zero_iff u v w).mpr ⟨h₁₂, h₂₃⟩)) := by rfl

private lemma exists_sub_mem_of_det4_eq_zero {L₁ L₃ : Projectivization.Line K (Fin 4 → K)}
    (v : ParamLine K (Fin 4 → K)) (h₁₂ : AreSkew L₁ v.line) (h₂₃ : AreSkew v.line L₃)
    {x y : Fin 4 → K} (hx_mem : x ∈ L₁.coe.submodule) (hx0 : x ≠ 0)
    (hy_mem : y ∈ L₃.coe.submodule) (hy0 : y ≠ 0) (hdet : det4 x v.p₀ v.p₁ y = 0) :
    ∃ t : K, t ≠ 0 ∧ x - t • y ∈ v.line.coe.submodule := by
  have hli3 := li_cons_span_pair fun h ↦ hx0 (h₁₂.le_bot ⟨hx_mem, h⟩)
  obtain ⟨a, z, hz, hy⟩ :=
    Submodule.mem_span_insert.mp (mem_insert_span_of_det4_eq_zero hli3 hdet)
  rw [← v.line_submodule] at hz
  have ha : a ≠ 0 := fun h ↦ hy0 (h₂₃.symm.le_bot ⟨hy_mem, by rwa [hy, h, zero_smul, zero_add]⟩)
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [hy, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, sub_add_eq_sub_sub, sub_self,
    zero_sub]
  exact v.line.coe.submodule.neg_mem (v.line.coe.submodule.smul_mem _ hz)

/-- Commutative diagram for the $2 \times 2$ signature matrix:
$\pi(U, V, W)(f_U(z)) = f_W(\text{signaturePGL}(U, V, W) \cdot z)$. -/
theorem lineProjHom_paramEquiv [DecidableEq K] (u v w : ParamLine K (Fin 4 → K))
    (h₁₂ : AreSkew u.line v.line) (h₂₃ : AreSkew v.line w.line) (z : OnePoint K) :
    (lineProjHom h₁₂ h₂₃).toEquiv (u.paramEquiv z) =
      w.paramEquiv (u.signaturePGL v w h₁₂ h₂₃ • z) := by
  have hdet := (signatureMatrix_det_ne_zero_iff u v w).mpr ⟨h₁₂, h₂₃⟩
  set g : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (u.signatureMatrix v w) hdet
  change lineProjEquiv h₁₂ h₂₃ (Projectivization.mapEquiv u.basisEquiv
      (OnePoint.equivProjectivization K z)) = Projectivization.mapEquiv w.basisEquiv
      (OnePoint.equivProjectivization K (Matrix.ProjGenLinGroup.mk g • z))
  rw [OnePoint.pglMk_smul, OnePoint.equivProjectivization_smul]
  generalize OnePoint.equivProjectivization K z = p
  induction p using Projectivization.ind with | h r hr =>
  rw [Projectivization.smul_mk, Projectivization.mapEquiv_mk, Projectivization.mapEquiv_mk]
  set x : Fin 4 → K := (u.basisEquiv r : Fin 4 → K)
  set y : Fin 4 → K := (w.basisEquiv (g • r) : Fin 4 → K)
  have hgr : g • r = ![-det4 x v.p₀ v.p₁ w.p₁, det4 x v.p₀ v.p₁ w.p₀] := by
    change (g : Matrix (Fin 2) (Fin 2) K) *ᵥ r = _
    rw [show (g : Matrix (Fin 2) (Fin 2) K) = u.signatureMatrix v w from rfl,
      show r = ![r 0, r 1] by ext i; fin_cases i <;> rfl,
      signatureMatrix_mulVec, ← u.coe_basisEquiv_apply r]
  have hdet_xy : det4 x v.p₀ v.p₁ y = 0 := by
    rw [show y = (-det4 x v.p₀ v.p₁ w.p₁) • w.p₀ + (det4 x v.p₀ v.p₁ w.p₀) • w.p₁ by
      simp [y, hgr], det4_add_fourth, det4_smul_fourth, det4_smul_fourth]; ring
  obtain ⟨t, ht, hsub_v⟩ := exists_sub_mem_of_det4_eq_zero v h₁₂ h₂₃ (u.basisEquiv r).2
    (Subtype.coe_injective.ne ((LinearEquiv.map_ne_zero_iff u.basisEquiv).mpr hr))
    (w.basisEquiv (g • r)).2 (Subtype.coe_injective.ne
      ((LinearEquiv.map_ne_zero_iff w.basisEquiv).mpr ((smul_ne_zero_iff_ne g).mpr hr))) hdet_xy
  have hproj : lineProjLinearEquiv h₁₂ h₂₃ (u.basisEquiv r) = t • w.basisEquiv (g • r) :=
    lineProjLinearEquiv_eq_of_sub_mem h₁₂ h₂₃ hsub_v
  rw [lineProjEquiv_apply, Projectivization.mapEquiv_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 t ht, Subtype.ext (by simp [Units.smul_def, hproj])⟩

/-- `homToPGL` computes `lineProjHom` as the signature `PGL(2, K)` element. -/
@[simp] theorem homToPGL_lineProjHom {u v w : ParamLine K (Fin 4 → K)}
    (h₁₂ : AreSkew u.line v.line) (h₂₃ : AreSkew v.line w.line) :
    homToPGL (lineProjHom h₁₂ h₂₃) = u.signaturePGL v w h₁₂ h₂₃ := by
  classical
  apply eq_of_smul_eq_smul (α := OnePoint K); intro z
  apply w.paramEquiv.injective; rw [homToPGL_apply, lineProjHom_paramEquiv]

end P3Signature

end ParametrizedLines

end Papers.arxiv_2511_05454
