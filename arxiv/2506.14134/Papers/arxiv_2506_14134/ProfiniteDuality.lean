module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.Measurability
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Free Profinite Monoids, Profinite Duality, and Robustness of Group Varieties (arXiv:2506.14134)

This module constructs the free profinite monoid `ProfiniteWord α` (`\widehat{A^*}`) as the
topological closure of `FreeMonoid α` in the compact Hausdorff product of all finite monoid
quotients, proves the unique continuous extension `extHom` for finite monoid morphisms, and
proves two core theorems of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`):

- **Theorem 2.11 (`thm:duality`, Gehrke–Grigorieff–Pin 2008, Proposition 7.4)**: a family of
  regular languages over `α` is a local variety iff it is defined by a set of profinite equations
  `u = v` (`u, v ∈ ProfiniteWord α`).
- **Theorem 5.1 (`thm:group-robust`)**: for any local variety of group languages `C ⊆ G_A`,
  `RExt(C) ∩ G_A = C`, and in particular if `C ⊂ D ⊆ G_A` are local varieties, then
  `RExt(C) ∩ D = C`, `D ⊈ RExt(C)`, and `RExt(C) ⊂ RExt(D)`.
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 1. The free profinite monoid `ProfiniteWord α` and continuous extensions -/

/-- Carrier of size `n` without pre-existing algebraic instances, used to index finite monoid
quotients in the construction of `ProfiniteWord α`. -/
structure FinCarrier (n : ℕ) where
  /-- Underlying element of `Fin n`. -/
  val : Fin n

/-- Extensionality for `FinCarrier`. -/
theorem FinCarrier.ext {n : ℕ} {x y : FinCarrier n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- An index encoding a finite monoid structure on `FinCarrier card` together with a monoid
homomorphism from `FreeMonoid α`. -/
structure ProfiniteCode (α : Type) where
  /-- Cardinality of the finite monoid. -/
  card : ℕ
  /-- Monoid structure on `FinCarrier card`. -/
  mon : Monoid (FinCarrier card)
  /-- Morphism from `FreeMonoid α` into the encoded finite monoid. -/
  hom : @MonoidHom (FreeMonoid α) (FinCarrier card) _ mon.toMulOneClass.toMulOne

/-- Ambient product space of all finite monoid quotients of `FreeMonoid α`, carrying the product
of discrete topologies. -/
@[expose]
def ProfiniteAmbient (α : Type) : Type :=
  ∀ i : ProfiniteCode α, FinCarrier i.card

/-- Product of discrete topologies on `ProfiniteAmbient α`. -/
instance instTopologicalSpaceProfiniteAmbient (α : Type) :
    TopologicalSpace (ProfiniteAmbient α) :=
  @Pi.topologicalSpace (ProfiniteCode α) (fun i ↦ FinCarrier i.card) (fun _ ↦ ⊥)

/-- Pointwise monoid structure on `ProfiniteAmbient α`. -/
instance instMonoidProfiniteAmbient (α : Type) : Monoid (ProfiniteAmbient α) where
  one i := i.mon.one
  mul x y i := i.mon.mul (x i) (y i)
  one_mul x := funext fun i ↦ i.mon.one_mul (x i)
  mul_one x := funext fun i ↦ i.mon.mul_one (x i)
  mul_assoc x y z := funext fun i ↦ i.mon.mul_assoc (x i) (y i) (z i)

/-- Diagonal evaluation map from `FreeMonoid α` into `ProfiniteAmbient α`. -/
@[expose]
def profiniteDiag (α : Type) : FreeMonoid α →* ProfiniteAmbient α where
  toFun w i := i.hom w
  map_one' := funext fun i ↦ @MonoidHom.map_one _ _ _ i.mon.toMulOneClass.toMulOne i.hom
  map_mul' u v := funext fun i ↦ @MonoidHom.map_mul _ _ _ i.mon.toMulOneClass.toMulOne i.hom u v

private theorem continuous_profiniteAmbient_mul (α : Type) :
    Continuous (fun p : ProfiniteAmbient α × ProfiniteAmbient α ↦ p.1 * p.2) := by
  let _ : ∀ i : ProfiniteCode α, TopologicalSpace (FinCarrier i.card) := fun _ ↦ ⊥
  refine continuous_pi fun i ↦ ?_
  have h1 : Continuous (fun p : ProfiniteAmbient α × ProfiniteAmbient α ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h2 : Continuous (fun p : ProfiniteAmbient α × ProfiniteAmbient α ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have _ : DiscreteTopology (FinCarrier i.card) := ⟨rfl⟩
  have hpair : Continuous (fun p : ProfiniteAmbient α × ProfiniteAmbient α ↦ (p.1 i, p.2 i)) :=
    h1.prodMk h2
  have hmul : Continuous (fun q : FinCarrier i.card × FinCarrier i.card ↦ i.mon.mul q.1 q.2) :=
    continuous_of_discreteTopology
  exact hmul.comp hpair

private theorem profiniteAmbient_compact (α : Type) : CompactSpace (ProfiniteAmbient α) := by
  let _ : ∀ i : ProfiniteCode α, TopologicalSpace (FinCarrier i.card) := fun _ ↦ ⊥
  have _ : ∀ i : ProfiniteCode α, Finite (FinCarrier i.card) := fun i ↦
    Finite.of_equiv (Fin i.card) ⟨FinCarrier.mk, FinCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Pi.compactSpace

private theorem profiniteAmbient_t2 (α : Type) : T2Space (ProfiniteAmbient α) := by
  let _ : ∀ i : ProfiniteCode α, TopologicalSpace (FinCarrier i.card) := fun _ ↦ ⊥
  have _ : ∀ i : ProfiniteCode α, DiscreteTopology (FinCarrier i.card) := fun _ ↦ ⟨rfl⟩
  exact Pi.t2Space

/-- The closure of the image of `profiniteDiag α` is closed under multiplication. -/
theorem closure_range_profiniteDiag_mul {α : Type} {x y : ProfiniteAmbient α}
    (hx : x ∈ closure (Set.range (profiniteDiag α)))
    (hy : y ∈ closure (Set.range (profiniteDiag α))) :
    x * y ∈ closure (Set.range (profiniteDiag α)) := by
  have hxy : (x, y) ∈ closure (Set.range (profiniteDiag α) ×ˢ Set.range (profiniteDiag α)) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have himg := image_closure_subset_closure_image (continuous_profiniteAmbient_mul α)
    ⟨(x, y), hxy, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨_, _⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
  exact ⟨u * v, map_mul (profiniteDiag α) u v⟩

/-- The free profinite monoid `\widehat{A^*}` over an alphabet `α`, constructed as the
profinite completion (topological closure in the compact product of all finite monoid quotients)
of `FreeMonoid α` (Section 2.2). -/
structure ProfiniteWord (α : Type) where
  /-- Coordinates in all finite monoid quotients. -/
  val : ProfiniteAmbient α
  /-- Membership in the closure of the finite words. -/
  mem : val ∈ closure (Set.range (profiniteDiag α))

/-- Extensionality for `ProfiniteWord α`. -/
theorem ProfiniteWord.ext {α : Type} {x y : ProfiniteWord α} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Monoid structure on `ProfiniteWord α`. -/
instance instMonoidProfiniteWord (α : Type) : Monoid (ProfiniteWord α) where
  one := ⟨1, subset_closure ⟨1, map_one (profiniteDiag α)⟩⟩
  mul x y := ⟨x.val * y.val, closure_range_profiniteDiag_mul x.mem y.mem⟩
  one_mul x := ProfiniteWord.ext (one_mul x.val)
  mul_one x := ProfiniteWord.ext (mul_one x.val)
  mul_assoc x y z := ProfiniteWord.ext (mul_assoc x.val y.val z.val)

/-- Topological space structure on `ProfiniteWord α` (induced from `ProfiniteAmbient α`). -/
instance instTopologicalSpaceProfiniteWord (α : Type) : TopologicalSpace (ProfiniteWord α) :=
  TopologicalSpace.induced ProfiniteWord.val (instTopologicalSpaceProfiniteAmbient α)

/-- `ProfiniteWord α` is compact. -/
instance instCompactSpaceProfiniteWord (α : Type) : CompactSpace (ProfiniteWord α) := by
  have _ : CompactSpace (ProfiniteAmbient α) := profiniteAmbient_compact α
  let e : ProfiniteWord α ≃ₜ closure (Set.range (profiniteDiag α)) :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  have _ : CompactSpace (closure (Set.range (profiniteDiag α))) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact e.symm.compactSpace

/-- `ProfiniteWord α` is Hausdorff. -/
instance instT2SpaceProfiniteWord (α : Type) : T2Space (ProfiniteWord α) := by
  have _ : T2Space (ProfiniteAmbient α) := profiniteAmbient_t2 α
  exact T2Space.of_injective_continuous (fun _ _ h ↦ ProfiniteWord.ext h) continuous_induced_dom

/-- Multiplication on `ProfiniteWord α` is continuous. -/
instance instContinuousMulProfiniteWord (α : Type) : ContinuousMul (ProfiniteWord α) := by
  constructor
  refine continuous_induced_rng.mpr ?_
  have hval : Continuous (ProfiniteWord.val (α := α)) := continuous_induced_dom
  exact (continuous_profiniteAmbient_mul α).comp
    ((hval.comp continuous_fst).prodMk (hval.comp continuous_snd))

/-- Canonical monoid homomorphism embedding finite words `A*` into `\widehat{A^*}`. -/
def embedProfinite {α : Type} : FreeMonoid α →* ProfiniteWord α where
  toFun w := ⟨profiniteDiag α w, subset_closure ⟨w, rfl⟩⟩
  map_one' := ProfiniteWord.ext (profiniteDiag α).map_one
  map_mul' u v := ProfiniteWord.ext ((profiniteDiag α).map_mul u v)

/-- The finite words form a dense subset of `ProfiniteWord α`. -/
theorem denseRange_embedProfinite (α : Type) : DenseRange (embedProfinite (α := α)) := by
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, rfl⟩ := hU
  obtain ⟨_, hyV, w, rfl⟩ := mem_closure_iff.mp x.mem V hV_open hxU
  exact ⟨embedProfinite w, hyV, w, rfl⟩

/-- Transport a monoid structure across an equivalence `M ≃ Fin n`. -/
@[instance_reducible]
private def transportMonoid {M : Type*} [Monoid M] {n : ℕ} (e : M ≃ Fin n) :
    Monoid (FinCarrier n) where
  one := ⟨e 1⟩
  mul a b := ⟨e (e.symm a.val * e.symm b.val)⟩
  one_mul a := FinCarrier.ext (by
    change e (e.symm (e 1) * e.symm a.val) = a.val
    simp)
  mul_one a := FinCarrier.ext (by
    change e (e.symm a.val * e.symm (e 1)) = a.val
    simp)
  mul_assoc a b c := FinCarrier.ext (by
    change e (e.symm (e (e.symm a.val * e.symm b.val)) * e.symm c.val) =
      e (e.symm a.val * e.symm (e (e.symm b.val * e.symm c.val)))
    simp [mul_assoc])

private noncomputable def codeOfHom {α : Type} {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) :
    Σ i : ProfiniteCode α, (M ≃ Fin i.card) := by
  classical
  let h := Finite.exists_equiv_fin M
  let n : ℕ := Classical.choose h
  let e : M ≃ Fin n := Classical.choice (Classical.choose_spec h)
  let mFin : Monoid (FinCarrier n) := transportMonoid e
  let hFin : @MonoidHom (FreeMonoid α) (FinCarrier n) _ mFin.toMulOneClass.toMulOne :=
    { toFun := fun w ↦ ⟨e (η w)⟩
      map_one' := FinCarrier.ext (by change e (η 1) = e 1; rw [map_one])
      map_mul' := fun u v ↦ FinCarrier.ext (by
        change e (η (u * v)) = e (e.symm (e (η u)) * e.symm (e (η v)))
        simp [map_mul]) }
  exact ⟨⟨n, mFin, hFin⟩, e⟩

/-- The unique continuous monoid extension `\hat{η} : \widehat{A^*} →* M` of any morphism
`η : A* →* M` into a finite monoid `M` (Section 2.2). -/
noncomputable def extHom {α : Type} {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) : ProfiniteWord α →* M where
  toFun x := (codeOfHom η).2.symm (x.val (codeOfHom η).1).val
  map_one' := by
    let c := codeOfHom η
    have h1 : ((1 : ProfiniteWord α).val c.1).val = c.2 1 := rfl
    change c.2.symm ((1 : ProfiniteWord α).val c.1).val = 1
    rw [h1, Equiv.symm_apply_apply]
  map_mul' x y := by
    let c := codeOfHom η
    have hmul : ((x * y).val c.1).val =
        c.2 (c.2.symm (x.val c.1).val * c.2.symm (y.val c.1).val) := rfl
    change c.2.symm ((x * y).val c.1).val =
      c.2.symm (x.val c.1).val * c.2.symm (y.val c.1).val
    rw [hmul, Equiv.symm_apply_apply]

/-- `\hat{η}` extends `η` on finite words. -/
theorem extHom_embed {α : Type} {M : Type*} [Monoid M] [Finite M]
    (η : FreeMonoid α →* M) (w : FreeMonoid α) :
    extHom η (embedProfinite w) = η w := by
  let c := codeOfHom η
  have heval : ((embedProfinite w).val c.1).val = c.2 (η w) := rfl
  change c.2.symm ((embedProfinite w).val c.1).val = η w
  rw [heval, Equiv.symm_apply_apply]

/-- `\hat{η}` is continuous for any topology on `M` (in particular the discrete topology). -/
theorem continuous_extHom {α : Type} {M : Type*} [Monoid M] [Finite M]
    [TopologicalSpace M] (η : FreeMonoid α →* M) :
    Continuous (extHom η) := by
  let c := codeOfHom η
  let _ : ∀ i : ProfiniteCode α, TopologicalSpace (FinCarrier i.card) := fun _ ↦ ⊥
  have _ : DiscreteTopology (FinCarrier c.1.card) := ⟨rfl⟩
  have h1 : Continuous (fun x : ProfiniteWord α ↦ x.val c.1) :=
    (continuous_apply c.1).comp (continuous_induced_dom (f := ProfiniteWord.val))
  have h2 : Continuous (fun z : FinCarrier c.1.card ↦ c.2.symm z.val) :=
    continuous_of_discreteTopology
  exact h2.comp h1

/-- Two continuous maps from `ProfiniteWord α` to a discrete space that agree on finite words
are equal. -/
theorem eq_of_continuous_eq_embed {α : Type} {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {f g : ProfiniteWord α → Y} (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ w : FreeMonoid α, f (embedProfinite w) = g (embedProfinite w)) :
    f = g := by
  funext x
  by_contra hne
  have hopen : IsOpen {z : ProfiniteWord α | f z = f x ∧ g z = g x} :=
    (isOpen_discrete {f x} |>.preimage hf).inter (isOpen_discrete {g x} |>.preimage hg)
  have hmem : x ∈ {z : ProfiniteWord α | f z = f x ∧ g z = g x} := ⟨rfl, rfl⟩
  have hnhds : {z : ProfiniteWord α | f z = f x ∧ g z = g x} ∈ 𝓝 x := hopen.mem_nhds hmem
  have hdense : x ∈ closure (Set.range (embedProfinite (α := α))) :=
    denseRange_embedProfinite α x
  obtain ⟨z, ⟨hzf, hzg⟩, w, rfl⟩ := mem_closure_iff_nhds.mp hdense _ hnhds
  exact hne (hzf.symm.trans ((heq w).trans hzg))

/-- Uniqueness of the continuous extension `\hat{η}`. -/
theorem extHom_unique {α : Type} {M : Type*} [Monoid M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M]
    (η : FreeMonoid α →* M) (f : ProfiniteWord α → M) (hf : Continuous f)
    (hext : ∀ w : FreeMonoid α, f (embedProfinite w) = η w) :
    f = extHom η :=
  eq_of_continuous_eq_embed hf (continuous_extHom η) fun w ↦
    (hext w).trans (extHom_embed η w).symm

/-- Functoriality of `\hat{η}` under composition with a homomorphism between finite monoids. -/
theorem extHom_comp {α : Type} {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (ψ : M →* N) (η : FreeMonoid α →* M) (x : ProfiniteWord α) :
    extHom (ψ.comp η) x = ψ (extHom η x) := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let _ : TopologicalSpace N := ⊥
  let _ : DiscreteTopology N := ⟨rfl⟩
  have hcont : Continuous (fun z : ProfiniteWord α ↦ ψ (extHom η z)) :=
    continuous_of_discreteTopology.comp (continuous_extHom η)
  have heq := extHom_unique (ψ.comp η) (fun z ↦ ψ (extHom η z)) hcont fun w ↦ by
    simp [extHom_embed]
  exact (congrFun heq x).symm

/-- Compatibility of `\hat{η}` with direct products of finite monoids. -/
theorem extHom_prod {α : Type} {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (η₁ : FreeMonoid α →* M) (η₂ : FreeMonoid α →* N) (x : ProfiniteWord α) :
    extHom (η₁.prod η₂) x = (extHom η₁ x, extHom η₂ x) := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let _ : TopologicalSpace N := ⊥
  let _ : DiscreteTopology N := ⟨rfl⟩
  have hcont : Continuous (fun z : ProfiniteWord α ↦ (extHom η₁ z, extHom η₂ z)) :=
    (continuous_extHom η₁).prodMk (continuous_extHom η₂)
  have heq := extHom_unique (η₁.prod η₂) (fun z ↦ (extHom η₁ z, extHom η₂ z)) hcont fun w ↦ by
    simp [extHom_embed]
  exact (congrFun heq x).symm

/-! ### 2. Theorem 2.11 (`thm:duality`, Gehrke–Grigorieff–Pin 2008, Proposition 7.4) -/

/-- A regular language `L` satisfies a profinite equation `u = v` if its syntactic morphism `η`
satisfies `\hat{η}(u) = \hat{η}(v)` (Section 2.2). -/
def SatisfiesEquation {α : Type} (L : Language α) (u v : ProfiniteWord α) : Prop :=
  L.IsRegular ∧
    ∀ (_ : Finite L.SyntacticMonoid),
      extHom L.homSyntacticMonoid u = extHom L.homSyntacticMonoid v

/-- Characterization of `SatisfiesEquation` for a regular language `L`. -/
theorem satisfiesEquation_iff {α : Type} {L : Language α} {u v : ProfiniteWord α} :
    SatisfiesEquation L u v ↔
      L.IsRegular ∧
        ∀ (_ : Finite L.SyntacticMonoid),
          extHom L.homSyntacticMonoid u = extHom L.homSyntacticMonoid v :=
  Iff.rfl

/-- A family `C` of languages is defined by a set of profinite equations `E` (Section 2.2). -/
def DefinedByEquations {α : Type} (C : Set (Language α)) : Prop :=
  ∃ E : Set (ProfiniteWord α × ProfiniteWord α),
    C = {L : Language α | L.IsRegular ∧ ∀ p ∈ E, SatisfiesEquation L p.1 p.2}

/-- Characterization of `DefinedByEquations`. -/
theorem definedByEquations_iff {α : Type} {C : Set (Language α)} :
    DefinedByEquations C ↔
      ∃ E : Set (ProfiniteWord α × ProfiniteWord α),
        C = {L : Language α | L.IsRegular ∧ ∀ p ∈ E, SatisfiesEquation L p.1 p.2} :=
  Iff.rfl

/-- If a finite monoid morphism `η : A* →* M` recognizes `L` and `\hat{η}(u) = \hat{η}(v)`,
then `L` satisfies the profinite equation `u = v`. -/
theorem satisfiesEquation_of_recognizes {α : Type} {M : Type*} [Monoid M] [Finite M]
    {η : FreeMonoid α →* M} {P : Set M} {L : Language α}
    (hrec : (η ∘ FreeMonoid.ofList) ⁻¹' P = L) {u v : ProfiniteWord α}
    (huv : extHom η u = extHom η v) :
    SatisfiesEquation L u v := by
  have hreg : L.IsRegular := by
    rw [← hrec]
    exact Language.IsRegular.of_finite_monoid η P
  refine ⟨hreg, fun hfin ↦ ?_⟩
  let R : Submonoid M :=
    { carrier := Set.range η
      one_mem' := ⟨1, map_one η⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul η a b⟩ }
  let ηr : FreeMonoid α →* R :=
    { toFun := fun w ↦ ⟨η w, ⟨w, rfl⟩⟩
      map_one' := Subtype.ext (map_one η)
      map_mul' := fun a b ↦ Subtype.ext (map_mul η a b) }
  have hwell : ∀ w₁ w₂ : FreeMonoid α, η w₁ = η w₂ →
      L.homSyntacticMonoid w₁ = L.homSyntacticMonoid w₂ := by
    intro w₁ w₂ heq
    rw [Language.homSyntacticMonoid_iff_myhillCongruence]
    intro x y
    rw [← hrec]
    change η (FreeMonoid.ofList (x ++ w₁.toList ++ y)) ∈ P ↔
      η (FreeMonoid.ofList (x ++ w₂.toList ++ y)) ∈ P
    simp only [FreeMonoid.ofList_append, map_mul]
    change η (FreeMonoid.ofList x) * η w₁ * η (FreeMonoid.ofList y) ∈ P ↔
      η (FreeMonoid.ofList x) * η w₂ * η (FreeMonoid.ofList y) ∈ P
    rw [heq]
  let ψ : R →* L.SyntacticMonoid :=
    { toFun := fun m ↦ L.homSyntacticMonoid (Classical.choose m.2)
      map_one' := by
        have h1 : η (Classical.choose (1 : R).2) = η 1 := by
          rw [map_one]
          exact Classical.choose_spec (1 : R).2
        rw [hwell _ 1 h1, map_one]
      map_mul' := fun a b ↦ by
        have hm : η (Classical.choose (a * b).2) =
            η (Classical.choose a.2 * Classical.choose b.2) := by
          rw [map_mul, Classical.choose_spec a.2, Classical.choose_spec b.2]
          exact Classical.choose_spec (a * b).2
        rw [hwell _ _ hm, map_mul] }
  have hcomp : ψ.comp ηr = L.homSyntacticMonoid := by
    apply MonoidHom.ext
    intro w
    change L.homSyntacticMonoid (Classical.choose (ηr w).2) = L.homSyntacticMonoid w
    exact hwell _ w (Classical.choose_spec (ηr w).2)
  have hval_comp : R.subtype.comp ηr = η := by
    apply MonoidHom.ext
    intro w
    rfl
  have hrange_eq : extHom ηr u = extHom ηr v := by
    apply Subtype.ext
    have hu := extHom_comp R.subtype ηr u
    have hv := extHom_comp R.subtype ηr v
    rw [hval_comp] at hu hv
    exact hu.symm.trans (huv.trans hv)
  have hu' := extHom_comp ψ ηr u
  have hv' := extHom_comp ψ ηr v
  rw [hcomp] at hu' hv'
  rw [hu', hv', hrange_eq]

/-- The clopen subset of `ProfiniteWord α` corresponding to a regular language `L`. -/
private noncomputable def profiniteClopen {α : Type} {L : Language α} (hL : L.IsRegular) :
    Set (ProfiniteWord α) :=
  let _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
  (extHom L.homSyntacticMonoid) ⁻¹' ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L)

private theorem isClopen_profiniteClopen {α : Type} {L : Language α} (hL : L.IsRegular) :
    IsClopen (profiniteClopen hL) := by
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
  let _ : TopologicalSpace L.SyntacticMonoid := ⊥
  let _ : DiscreteTopology L.SyntacticMonoid := ⟨rfl⟩
  exact (isClopen_discrete _).preimage (continuous_extHom L.homSyntacticMonoid)

private theorem embed_mem_profiniteClopen {α : Type} {L : Language α} (hL : L.IsRegular)
    (w : List α) :
    embedProfinite (FreeMonoid.ofList w) ∈ profiniteClopen hL ↔ w ∈ L := by
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
  change extHom L.homSyntacticMonoid (embedProfinite (FreeMonoid.ofList w)) ∈
    (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L ↔ w ∈ L
  rw [extHom_embed]
  change w ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
    ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L) ↔ w ∈ L
  rw [syntacticMonoid_recognizes L]
  exact Iff.rfl

private theorem isClopen_biUnion_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → Set X) (hf : ∀ i ∈ s, IsClopen (f i)) :
    IsClopen (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      isClopen_empty
  | @insert a t hat ih =>
    have hstep : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (ha | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, ha⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isClopen_biInter_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → Set X) (hf : ∀ i ∈ s, IsClopen (f i)) :
    IsClopen (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      isClopen_univ
  | @insert a t hat ih =>
    have hstep : (⋂ i ∈ insert a t, f i) = f a ∩ ⋂ i ∈ t, f i := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩
      · rintro ⟨ha, ht⟩ i (rfl | hi)
        · exact ha
        · exact ht i hi
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a t)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem eq_of_isClopen_agree_embed {α : Type} {S T : Set (ProfiniteWord α)}
    (hS : IsClopen S) (hT : IsClopen T)
    (h : ∀ w : List α, embedProfinite (FreeMonoid.ofList w) ∈ S ↔
      embedProfinite (FreeMonoid.ofList w) ∈ T) :
    S = T := by
  classical
  let f : ProfiniteWord α → Bool := fun x ↦ decide (x ∈ S)
  let g : ProfiniteWord α → Bool := fun x ↦ decide (x ∈ T)
  have hf : Continuous f := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : f ⁻¹' {false} = Sᶜ := by
        ext x; simp [f]
      rw [hpre]
      exact hS.compl.isOpen
    · have hpre : f ⁻¹' {true} = S := by
        ext x; simp [f]
      rw [hpre]
      exact hS.isOpen
  have hg : Continuous g := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : g ⁻¹' {false} = Tᶜ := by
        ext x; simp [g]
      rw [hpre]
      exact hT.compl.isOpen
    · have hpre : g ⁻¹' {true} = T := by
        ext x; simp [g]
      rw [hpre]
      exact hT.isOpen
  have hfg : f = g := eq_of_continuous_eq_embed hf hg fun w ↦ by
    have hw := h w.toList
    change decide (embedProfinite w ∈ S) = decide (embedProfinite w ∈ T)
    exact propext hw ▸ rfl
  ext x
  have hx := congrFun hfg x
  simpa [f, g] using hx

/-- **Theorem 2.11 (`thm:duality`, Gehrke–Grigorieff–Pin 2008, Proposition 7.4)**:
a set `C` of languages over `α` is a local variety if and only if it is defined by a set of
profinite equations `u = v` (`u, v ∈ ProfiniteWord α`). -/
theorem isLocalVariety_iff_definedByEquations {α : Type} {C : Set (Language α)} :
    IsLocalVariety C ↔ DefinedByEquations C := by
  constructor
  · intro hC
    rw [isLocalVariety_iff] at hC
    obtain ⟨hC_reg, hC_bool, hC_quot⟩ := hC
    rw [definedByEquations_iff]
    let E : Set (ProfiniteWord α × ProfiniteWord α) :=
      {p | ∀ K ∈ C, SatisfiesEquation K p.1 p.2}
    refine ⟨E, Set.Subset.antisymm ?_ ?_⟩
    · intro K hK
      exact ⟨hC_reg K hK, fun p hp ↦ hp K hK⟩
    · rintro L ⟨hL_reg, hL_eq⟩
      have hsep : ∀ u ∈ profiniteClopen hL_reg, ∀ v ∈ (profiniteClopen hL_reg)ᶜ,
          ∃ K, ∃ (hK : K ∈ C), u ∈ profiniteClopen (hC_reg K hK) ∧
            v ∉ profiniteClopen (hC_reg K hK) := by
        intro u hu v hv
        have hnot_sat : ¬ SatisfiesEquation L u v := by
          intro hsat
          have _ : Finite L.SyntacticMonoid :=
            (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL_reg
          have huv := hsat.2 inferInstance
          have hv' : v ∈ profiniteClopen hL_reg := by
            change extHom L.homSyntacticMonoid v ∈
              (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
            rw [← huv]
            exact hu
          exact hv hv'
        have hnotE : (u, v) ∉ E := fun hE ↦ hnot_sat (hL_eq (u, v) hE)
        have hexK : ∃ K₀ ∈ C, ¬ SatisfiesEquation K₀ u v := by
          by_contra hall
          push Not at hall
          exact hnotE hall
        obtain ⟨K₀, hK₀C, hK₀_nsat⟩ := hexK
        have hK₀_reg : K₀.IsRegular := hC_reg K₀ hK₀C
        have _ : Finite K₀.SyntacticMonoid :=
          (Language.IsRegular.iff_finite_syntacticMonoid K₀).mp hK₀_reg
        have huv_ne : extHom K₀.homSyntacticMonoid u ≠ extHom K₀.homSyntacticMonoid v := by
          intro heq
          exact hK₀_nsat ⟨hK₀_reg, fun _ ↦ heq⟩
        let P₀ : Set K₀.SyntacticMonoid := (K₀.homSyntacticMonoid ∘ FreeMonoid.ofList) '' K₀
        have hex_cd : ∃ c d : K₀.SyntacticMonoid,
            ¬ (c * extHom K₀.homSyntacticMonoid u * d ∈ P₀ ↔
               c * extHom K₀.homSyntacticMonoid v * d ∈ P₀) := by
          by_contra hall
          push Not at hall
          exact huv_ne (syntacticImage_disjunctive K₀ _ _ hall)
        obtain ⟨c, d, hcd⟩ := hex_cd
        obtain ⟨wc, hwc⟩ := homSyntacticMonoid_surjective K₀ c
        obtain ⟨wd, hwd⟩ := homSyntacticMonoid_surjective K₀ d
        let K₁ : Language α := twoSidedQuotient K₀ wc.toList wd.toList
        have hK₁C : K₁ ∈ C := by
          have heq : K₁ = rightQuotient (K₀.leftQuotient wc.toList) wd.toList :=
            twoSidedQuotient_eq_right_left K₀ wc.toList wd.toList
          rw [heq]
          exact (hC_quot _ (hC_quot K₀ hK₀C wc.toList).1 wd.toList).2
        have hK₁_reg : K₁.IsRegular := hC_reg K₁ hK₁C
        let T : Set (ProfiniteWord α) :=
          {x | c * extHom K₀.homSyntacticMonoid x * d ∈ P₀}
        have hT_clopen : IsClopen T := by
          let _ : TopologicalSpace K₀.SyntacticMonoid := ⊥
          let _ : DiscreteTopology K₀.SyntacticMonoid := ⟨rfl⟩
          have hcont : Continuous (fun x : ProfiniteWord α ↦
              c * extHom K₀.homSyntacticMonoid x * d) :=
            (continuous_of_discreteTopology (f := fun y : K₀.SyntacticMonoid ↦ c * y * d)).comp
              (continuous_extHom K₀.homSyntacticMonoid)
          exact (isClopen_discrete P₀).preimage hcont
        have hK₁_clopen_eq : profiniteClopen hK₁_reg = T := by
          refine eq_of_isClopen_agree_embed (isClopen_profiniteClopen hK₁_reg) hT_clopen fun w ↦ ?_
          rw [embed_mem_profiniteClopen]
          dsimp only [K₁, T]
          rw [mem_twoSidedQuotient]
          change wc.toList ++ w ++ wd.toList ∈ K₀ ↔
            c * extHom K₀.homSyntacticMonoid (embedProfinite (FreeMonoid.ofList w)) * d ∈ P₀
          rw [extHom_embed, ← hwc, ← hwd]
          have hmul : K₀.homSyntacticMonoid wc * K₀.homSyntacticMonoid (FreeMonoid.ofList w) *
              K₀.homSyntacticMonoid wd =
              K₀.homSyntacticMonoid (FreeMonoid.ofList (wc.toList ++ w ++ wd.toList)) := by
            simp only [FreeMonoid.ofList_append, map_mul]
          rw [hmul]
          change wc.toList ++ w ++ wd.toList ∈ K₀ ↔
            wc.toList ++ w ++ wd.toList ∈ (K₀.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P₀
          rw [syntacticMonoid_recognizes K₀]
          exact Iff.rfl
        by_cases hu₁ : u ∈ profiniteClopen hK₁_reg
        · have hv₁ : v ∉ profiniteClopen hK₁_reg := by
            intro hv₁
            rw [hK₁_clopen_eq] at hu₁ hv₁
            exact hcd ⟨fun _ ↦ hv₁, fun _ ↦ hu₁⟩
          exact ⟨K₁, hK₁C, hu₁, hv₁⟩
        · have hv₁ : v ∈ profiniteClopen hK₁_reg := by
            by_contra hv₁
            rw [hK₁_clopen_eq] at hu₁ hv₁
            exact hcd ⟨fun h ↦ (hu₁ h).elim, fun h ↦ (hv₁ h).elim⟩
          have hK₁cC : K₁ᶜ ∈ C := (isBoolClosed_iff.mp hC_bool).2.1 K₁ hK₁C
          have hK₁c_reg : (K₁ᶜ).IsRegular := hC_reg K₁ᶜ hK₁cC
          have hcompl_clopen : profiniteClopen hK₁c_reg = (profiniteClopen hK₁_reg)ᶜ := by
            refine eq_of_isClopen_agree_embed (isClopen_profiniteClopen hK₁c_reg)
              (isClopen_profiniteClopen hK₁_reg).compl fun w ↦ ?_
            rw [Set.mem_compl_iff, embed_mem_profiniteClopen, embed_mem_profiniteClopen,
              mem_compl_lang]
          refine ⟨K₁ᶜ, hK₁cC, ?_, ?_⟩
          · rwa [hcompl_clopen]
          · rw [hcompl_clopen]
            exact fun h ↦ h hv₁
      have hU : ∀ u ∈ profiniteClopen hL_reg,
          ∃ U, ∃ (hUC : U ∈ C), u ∈ profiniteClopen (hC_reg U hUC) ∧
            profiniteClopen (hC_reg U hUC) ⊆ profiniteClopen hL_reg := by
        classical
        intro u hu
        let SLc : Set (ProfiniteWord α) := (profiniteClopen hL_reg)ᶜ
        have hcomp_c : IsCompact SLc :=
          (isClopen_profiniteClopen hL_reg).compl.isClosed.isCompact
        let Kv : SLc → Language α := fun v ↦ Classical.choose (hsep u hu v.1 v.2)
        have hKv_C : ∀ v : SLc, Kv v ∈ C :=
          fun v ↦ Classical.choose (Classical.choose_spec (hsep u hu v.1 v.2))
        have hKv_u : ∀ v : SLc, u ∈ profiniteClopen (hC_reg (Kv v) (hKv_C v)) :=
          fun v ↦ (Classical.choose_spec (Classical.choose_spec (hsep u hu v.1 v.2))).1
        have hKv_v : ∀ v : SLc, v.1 ∉ profiniteClopen (hC_reg (Kv v) (hKv_C v)) :=
          fun v ↦ (Classical.choose_spec (Classical.choose_spec (hsep u hu v.1 v.2))).2
        have hcov : SLc ⊆ ⋃ v : SLc, (profiniteClopen (hC_reg (Kv v) (hKv_C v)))ᶜ := by
          intro x hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hKv_v ⟨x, hx⟩⟩
        obtain ⟨t, ht⟩ := hcomp_c.elim_finite_subcover
          (fun v : SLc ↦ (profiniteClopen (hC_reg (Kv v) (hKv_C v)))ᶜ)
          (fun v ↦ (isClopen_profiniteClopen (hC_reg (Kv v) (hKv_C v))).compl.isOpen) hcov
        let U : Language α := ⨅ v ∈ t, Kv v
        have hUC : U ∈ C := hC_bool.biInf_mem t fun v _ ↦ hKv_C v
        have hU_reg : U.IsRegular := hC_reg U hUC
        have hU_clopen : profiniteClopen hU_reg =
            ⋂ v ∈ t, profiniteClopen (hC_reg (Kv v) (hKv_C v)) := by
          have hcl_inter : IsClopen (⋂ v ∈ t, profiniteClopen (hC_reg (Kv v) (hKv_C v))) :=
            isClopen_biInter_finset t _ fun v _ ↦ isClopen_profiniteClopen (hC_reg (Kv v) (hKv_C v))
          refine eq_of_isClopen_agree_embed (isClopen_profiniteClopen hU_reg) hcl_inter fun w ↦ ?_
          rw [embed_mem_profiniteClopen]
          simp only [U, mem_iInf_lang, Set.mem_iInter, embed_mem_profiniteClopen]
        refine ⟨U, hUC, ?_, ?_⟩
        · rw [hU_clopen]
          simp only [Set.mem_iInter]
          intro v _
          exact hKv_u v
        · rw [hU_clopen]
          intro x hx
          by_contra hx_not
          have hx_cov := ht hx_not
          simp only [Set.mem_iUnion, Set.mem_compl_iff] at hx_cov
          obtain ⟨v, hvt, hxv⟩ := hx_cov
          exact hxv ((Set.mem_iInter₂.mp hx) v hvt)
      classical
      let SL : Set (ProfiniteWord α) := profiniteClopen hL_reg
      have hcomp_L : IsCompact SL :=
        (isClopen_profiniteClopen hL_reg).isClosed.isCompact
      let Uu : SL → Language α := fun u ↦ Classical.choose (hU u.1 u.2)
      have hUu_C : ∀ u : SL, Uu u ∈ C :=
        fun u ↦ Classical.choose (Classical.choose_spec (hU u.1 u.2))
      have hUu_mem : ∀ u : SL, u.1 ∈ profiniteClopen (hC_reg (Uu u) (hUu_C u)) :=
        fun u ↦ (Classical.choose_spec (Classical.choose_spec (hU u.1 u.2))).1
      have hUu_sub : ∀ u : SL, profiniteClopen (hC_reg (Uu u) (hUu_C u)) ⊆ SL :=
        fun u ↦ (Classical.choose_spec (Classical.choose_spec (hU u.1 u.2))).2
      have hcov_L : SL ⊆ ⋃ u : SL, profiniteClopen (hC_reg (Uu u) (hUu_C u)) := by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hUu_mem ⟨x, hx⟩⟩
      obtain ⟨s, hs⟩ := hcomp_L.elim_finite_subcover
        (fun u : SL ↦ profiniteClopen (hC_reg (Uu u) (hUu_C u)))
        (fun u ↦ (isClopen_profiniteClopen (hC_reg (Uu u) (hUu_C u))).isOpen) hcov_L
      let W : Language α := ⨆ u ∈ s, Uu u
      have hWC : W ∈ C := hC_bool.biSup_mem s fun u _ ↦ hUu_C u
      have hW_reg : W.IsRegular := hC_reg W hWC
      have hW_clopen : profiniteClopen hW_reg =
          ⋃ u ∈ s, profiniteClopen (hC_reg (Uu u) (hUu_C u)) := by
        have hcl_union : IsClopen (⋃ u ∈ s, profiniteClopen (hC_reg (Uu u) (hUu_C u))) :=
          isClopen_biUnion_finset s _ fun u _ ↦ isClopen_profiniteClopen (hC_reg (Uu u) (hUu_C u))
        refine eq_of_isClopen_agree_embed (isClopen_profiniteClopen hW_reg) hcl_union fun w ↦ ?_
        rw [embed_mem_profiniteClopen]
        simp only [W, Language.mem_iSup, Set.mem_iUnion, embed_mem_profiniteClopen]
      have hWL_clopen : profiniteClopen hW_reg = profiniteClopen hL_reg := by
        rw [hW_clopen]
        refine Set.Subset.antisymm ?_ hs
        intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨u, _, hxu⟩ := hx
        exact hUu_sub u hxu
      have hWL : W = L := by
        apply Language.ext
        intro w
        rw [← embed_mem_profiniteClopen hW_reg, ← embed_mem_profiniteClopen hL_reg, hWL_clopen]
      rwa [← hWL]
  · intro hDef
    rw [definedByEquations_iff] at hDef
    obtain ⟨E, rfl⟩ := hDef
    rw [isLocalVariety_iff]
    refine ⟨fun _ hL ↦ hL.1, ?_, ?_⟩
    · rw [isBoolClosed_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨isRegular_of_recognizes (M := Unit) (recognizes_iff.mpr ⟨1, ∅, rfl⟩),
          fun p _ ↦ satisfiesEquation_of_recognizes (M := Unit) (η := 1) (P := ∅) rfl
            (Subsingleton.elim _ _)⟩
      · rintro L ⟨hL_reg, hL_eq⟩
        have _ : Finite L.SyntacticMonoid :=
          (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL_reg
        have hrec_c : (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
            ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L)ᶜ = Lᶜ := by
          rw [Set.preimage_compl, syntacticMonoid_recognizes L]
          rfl
        have hreg_c : (Lᶜ).IsRegular := by
          rw [← hrec_c]
          exact Language.IsRegular.of_finite_monoid L.homSyntacticMonoid _
        refine ⟨hreg_c, fun p hp ↦
          satisfiesEquation_of_recognizes hrec_c ((hL_eq p hp).2 inferInstance)⟩
      · rintro L₁ ⟨hL₁_reg, hL₁_eq⟩ L₂ ⟨hL₂_reg, hL₂_eq⟩
        have _ : Finite L₁.SyntacticMonoid :=
          (Language.IsRegular.iff_finite_syntacticMonoid L₁).mp hL₁_reg
        have _ : Finite L₂.SyntacticMonoid :=
          (Language.IsRegular.iff_finite_syntacticMonoid L₂).mp hL₂_reg
        let η := L₁.homSyntacticMonoid.prod L₂.homSyntacticMonoid
        let P₁ := (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₁
        let P₂ := (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₂
        let P : Set (L₁.SyntacticMonoid × L₂.SyntacticMonoid) := {q | q.1 ∈ P₁ ∨ q.2 ∈ P₂}
        have hrec_add : (η ∘ FreeMonoid.ofList) ⁻¹' P = L₁ + L₂ := by
          apply Language.ext
          intro w
          rw [Language.mem_add]
          change L₁.homSyntacticMonoid (FreeMonoid.ofList w) ∈ P₁ ∨
            L₂.homSyntacticMonoid (FreeMonoid.ofList w) ∈ P₂ ↔ w ∈ L₁ ∨ w ∈ L₂
          have h1 : w ∈ (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P₁ ↔ w ∈ L₁ := by
            rw [syntacticMonoid_recognizes L₁]; exact Iff.rfl
          have h2 : w ∈ (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P₂ ↔ w ∈ L₂ := by
            rw [syntacticMonoid_recognizes L₂]; exact Iff.rfl
          exact or_congr h1 h2
        have hreg_add : (L₁ + L₂).IsRegular := by
          rw [← hrec_add]
          exact Language.IsRegular.of_finite_monoid η P
        refine ⟨hreg_add, fun p hp ↦ ?_⟩
        refine satisfiesEquation_of_recognizes hrec_add ?_
        rw [extHom_prod, extHom_prod, (hL₁_eq p hp).2 inferInstance, (hL₂_eq p hp).2 inferInstance]
    · rintro L ⟨hL_reg, hL_eq⟩ u
      have _ : Finite L.SyntacticMonoid :=
        (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL_reg
      let P := (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L
      have hrec_l : (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
          {m : L.SyntacticMonoid | L.homSyntacticMonoid (FreeMonoid.ofList u) * m ∈ P} =
          L.leftQuotient u := by
        apply Language.ext
        intro w
        rw [Language.mem_leftQuotient]
        change L.homSyntacticMonoid (FreeMonoid.ofList u) *
          L.homSyntacticMonoid (FreeMonoid.ofList w) ∈ P ↔ u ++ w ∈ L
        rw [← map_mul, ← FreeMonoid.ofList_append]
        change u ++ w ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P ↔ u ++ w ∈ L
        rw [syntacticMonoid_recognizes L]
        exact Iff.rfl
      have hrec_r : (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
          {m : L.SyntacticMonoid | m * L.homSyntacticMonoid (FreeMonoid.ofList u) ∈ P} =
          rightQuotient L u := by
        apply Language.ext
        intro w
        rw [mem_rightQuotient]
        change L.homSyntacticMonoid (FreeMonoid.ofList w) *
          L.homSyntacticMonoid (FreeMonoid.ofList u) ∈ P ↔ w ++ u ∈ L
        rw [← map_mul, ← FreeMonoid.ofList_append]
        change w ++ u ∈ (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' P ↔ w ++ u ∈ L
        rw [syntacticMonoid_recognizes L]
        exact Iff.rfl
      have hreg_l : (L.leftQuotient u).IsRegular := by
        rw [← hrec_l]
        exact Language.IsRegular.of_finite_monoid L.homSyntacticMonoid _
      have hreg_r : (rightQuotient L u).IsRegular := by
        rw [← hrec_r]
        exact Language.IsRegular.of_finite_monoid L.homSyntacticMonoid _
      exact ⟨⟨hreg_l, fun p hp ↦
          satisfiesEquation_of_recognizes hrec_l ((hL_eq p hp).2 inferInstance)⟩,
        ⟨hreg_r, fun p hp ↦
          satisfiesEquation_of_recognizes hrec_r ((hL_eq p hp).2 inferInstance)⟩⟩

/-! ### 3. Theorem 5.1 (`thm:group-robust`): Robustness of local varieties of group languages -/

/-- For any `u, v ∈ ProfiniteWord α`, there exists `w ∈ ProfiniteWord α` such that for every
finite group `G` and morphism `θ : A* →* G`, `\hat{θ}(w) = \hat{θ}(u) · \hat{θ}(v)⁻¹`
(the profinite element `u · v^{ω - 1}` in Section 5). -/
private theorem exists_profinite_mul_inv {α : Type} (u v : ProfiniteWord α) :
    ∃ w : ProfiniteWord α,
      ∀ (G : Type*) [Group G] [Finite G] (θ : FreeMonoid α →* G),
        extHom θ w = extHom θ u * (extHom θ v)⁻¹ := by
  let seq : ℕ → ProfiniteWord α := fun n ↦ u * v ^ (n.factorial - 1)
  have hne : (Filter.map seq atTop).NeBot := Filter.map_neBot
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_clusterPt (f := Filter.map seq atTop) (by simp)
  refine ⟨w, fun G _ _ θ ↦ ?_⟩
  let _ : Fintype G := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  have hnhds : (extHom θ) ⁻¹' {extHom θ w} ∈ 𝓝 w :=
    ((isOpen_discrete {extHom θ w}).preimage (continuous_extHom θ)).mem_nhds rfl
  have htop : seq '' Set.Ici (Fintype.card G) ∈ Filter.map seq atTop :=
    Filter.image_mem_map (Filter.Ici_mem_atTop (Fintype.card G))
  have hinter : (((extHom θ) ⁻¹' {extHom θ w}) ∩ (seq '' Set.Ici (Fintype.card G))).Nonempty :=
    Filter.NeBot.nonempty_of_mem hw (Filter.inter_mem_inf hnhds htop)
  obtain ⟨_, hmem, n, hn, rfl⟩ := hinter
  have heq : extHom θ (u * v ^ (n.factorial - 1)) = extHom θ w := hmem
  rw [map_mul, map_pow] at heq
  have hdvd : Fintype.card G ∣ n.factorial := Nat.dvd_factorial Fintype.card_pos hn
  have hfac_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  have hpow_one : (extHom θ v) ^ n.factorial = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, pow_card_eq_one, one_pow]
  have hpow_inv : (extHom θ v) ^ (n.factorial - 1) = (extHom θ v)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hfac_pos, hpow_one]
  rw [← heq, hpow_inv]

/-- **Theorem 5.1 (`thm:group-robust`, main statement)**: for any local variety `C ⊆ G_A` of group
languages, `RExt(C) ∩ G_A = C`. -/
theorem rext_inter_groupLang_eq {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} (hC_loc : IsLocalVariety C) (hC_grp : C ⊆ groupLang α) :
    rext C ∩ groupLang α = C := by
  classical
  apply Set.Subset.antisymm
  · intro L ⟨hL_rext, hL_grp⟩
    by_contra hL_notC
    have hL_reg : L.IsRegular := (mem_rext_iff.mp hL_rext).2
    have hL_meas : IsCMeasurable C L := (mem_rext_iff.mp hL_rext).1
    obtain ⟨E, hC_eq⟩ := isLocalVariety_iff_definedByEquations.mp hC_loc
    have hex_eq : ∃ p ∈ E, ¬ SatisfiesEquation L p.1 p.2 := by
      by_contra hall
      push Not at hall
      exact hL_notC (hC_eq.symm ▸ ⟨hL_reg, hall⟩)
    obtain ⟨⟨u, v⟩, hpE, hnsat⟩ := hex_eq
    obtain ⟨hfinG, hinvG⟩ := mem_groupLang_iff_syntacticMonoid.mp hL_grp
    let _ : Group L.SyntacticMonoid := groupOfExistsInv hinvG
    let _ : Fintype L.SyntacticMonoid := Fintype.ofFinite L.SyntacticMonoid
    let η : FreeMonoid α →* L.SyntacticMonoid := L.homSyntacticMonoid
    have hsurj : Function.Surjective η := homSyntacticMonoid_surjective L
    let P : Set L.SyntacticMonoid := (η ∘ FreeMonoid.ofList) '' L
    have huv_ne : extHom η u ≠ extHom η v := fun heq ↦ hnsat ⟨hL_reg, fun _ ↦ heq⟩
    obtain ⟨w, hw_grp⟩ := exists_profinite_mul_inv u v
    have hw_ne1 : extHom η w ≠ 1 := by
      rw [hw_grp L.SyntacticMonoid η]
      intro h1
      exact huv_ne (eq_of_mul_inv_eq_one h1)
    have hex_cd : ∃ c d : L.SyntacticMonoid,
        ¬ (c * extHom η w * d ∈ P ↔ c * 1 * d ∈ P) := by
      by_contra hall
      push Not at hall
      exact hw_ne1 (syntacticImage_disjunctive L _ _ hall)
    obtain ⟨c, d, hcd⟩ := hex_cd
    obtain ⟨x, hx⟩ := hsurj c
    obtain ⟨y, hy⟩ := hsurj d
    have hxy_diff : ¬ (η x * extHom η w * η y ∈ P ↔ η (x * y) ∈ P) := by
      rw [hx, hy, map_mul, hx, hy]
      simpa only [mul_one] using hcd
    let fibY : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {η y}
    let I₀ : Language α := ({x.toList} : Language α) * fibY * {[]}
    let r₀ : ℝ := (Fintype.card L.SyntacticMonoid : ℝ)⁻¹ *
      ((Fintype.card α : ℝ) ^ (x.toList.length + ([] : List α).length))⁻¹
    have hr₀_pos : 0 < r₀ := by positivity
    have hI₀_dens : HasDensity I₀ r₀ :=
      (hasDensity_group_fiber η hsurj (η y)).mul_singleton_mul x.toList []
    rw [isCMeasurable_iff_forall_eps] at hL_meas
    obtain ⟨L₁, hL₁C, L₂, hL₂C, hL₁L, hLL₂, r₁, r₂, hr₁, hr₂, hdiff⟩ := hL_meas r₀ hr₀_pos
    obtain ⟨hfin₁, hinv₁⟩ := mem_groupLang_iff_syntacticMonoid.mp (hC_grp hL₁C)
    obtain ⟨hfin₂, hinv₂⟩ := mem_groupLang_iff_syntacticMonoid.mp (hC_grp hL₂C)
    let _ : Group L₁.SyntacticMonoid := groupOfExistsInv hinv₁
    let _ : Group L₂.SyntacticMonoid := groupOfExistsInv hinv₂
    let θ₁ : FreeMonoid α →* L₁.SyntacticMonoid := L₁.homSyntacticMonoid
    let θ₂ : FreeMonoid α →* L₂.SyntacticMonoid := L₂.homSyntacticMonoid
    have hθ₁_w : extHom θ₁ w = 1 := by
      have huv₁ : extHom θ₁ u = extHom θ₁ v :=
        ((hC_eq ▸ hL₁C).2 (u, v) hpE).2 inferInstance
      rw [hw_grp L₁.SyntacticMonoid θ₁, huv₁, mul_inv_cancel]
    have hθ₂_w : extHom θ₂ w = 1 := by
      have huv₂ : extHom θ₂ u = extHom θ₂ v :=
        ((hC_eq ▸ hL₂C).2 (u, v) hpE).2 inferInstance
      rw [hw_grp L₂.SyntacticMonoid θ₂, huv₂, mul_inv_cancel]
    have hex_wk : ∃ wk : FreeMonoid α, η wk = extHom η w ∧ θ₁ wk = 1 ∧ θ₂ wk = 1 := by
      let _ : TopologicalSpace L.SyntacticMonoid := ⊥
      let _ : DiscreteTopology L.SyntacticMonoid := ⟨rfl⟩
      let _ : TopologicalSpace L₁.SyntacticMonoid := ⊥
      let _ : DiscreteTopology L₁.SyntacticMonoid := ⟨rfl⟩
      let _ : TopologicalSpace L₂.SyntacticMonoid := ⊥
      let _ : DiscreteTopology L₂.SyntacticMonoid := ⟨rfl⟩
      let U : Set (ProfiniteWord α) :=
        {z | extHom η z = extHom η w ∧ extHom θ₁ z = 1 ∧ extHom θ₂ z = 1}
      have hU_open : IsOpen U :=
        ((isOpen_discrete {extHom η w}).preimage (continuous_extHom η)).inter
          (((isOpen_discrete {1}).preimage (continuous_extHom θ₁)).inter
            ((isOpen_discrete {1}).preimage (continuous_extHom θ₂)))
      have hwU : w ∈ U := ⟨rfl, hθ₁_w, hθ₂_w⟩
      have hdense : w ∈ closure (Set.range (embedProfinite (α := α))) :=
        denseRange_embedProfinite α w
      obtain ⟨_, ⟨h1, h2, h3⟩, wk, rfl⟩ := mem_closure_iff_nhds.mp hdense U (hU_open.mem_nhds hwU)
      rw [extHom_embed] at h1 h2 h3
      exact ⟨wk, h1, h2, h3⟩
    obtain ⟨wk, hwk_η, hwk₁, hwk₂⟩ := hex_wk
    have hI₀_sub : I₀ ≤ L₂ - L₁ := by
      intro z hz
      change z ∈ L₂ - L₁
      rw [Language.mem_sub]
      obtain ⟨y', hy', rfl⟩ := mem_mul_singleton_mul.mp hz
      have hy'_eq : η (FreeMonoid.ofList y') = η y := hy'
      let z' : List α := x.toList ++ wk.toList ++ y'
      have hθ₁_eq : θ₁ (FreeMonoid.ofList z') =
          θ₁ (FreeMonoid.ofList (x.toList ++ y' ++ [])) := by
        simp only [z', List.append_nil, FreeMonoid.ofList_append, map_mul]
        change θ₁ x * θ₁ wk * θ₁ (FreeMonoid.ofList y') = θ₁ x * θ₁ (FreeMonoid.ofList y')
        rw [hwk₁, mul_one]
      have hθ₂_eq : θ₂ (FreeMonoid.ofList z') =
          θ₂ (FreeMonoid.ofList (x.toList ++ y' ++ [])) := by
        simp only [z', List.append_nil, FreeMonoid.ofList_append, map_mul]
        change θ₂ x * θ₂ wk * θ₂ (FreeMonoid.ofList y') = θ₂ x * θ₂ (FreeMonoid.ofList y')
        rw [hwk₂, mul_one]
      have hL₁_iff : x.toList ++ y' ++ [] ∈ L₁ ↔ z' ∈ L₁ := by
        have h1 : ∀ t : List α, t ∈ L₁ ↔ θ₁ (FreeMonoid.ofList t) ∈
            (θ₁ ∘ FreeMonoid.ofList) '' L₁ := fun t ↦ by
          change t ∈ L₁ ↔ t ∈ (θ₁ ∘ FreeMonoid.ofList) ⁻¹' ((θ₁ ∘ FreeMonoid.ofList) '' L₁)
          rw [syntacticMonoid_recognizes L₁]
          exact Iff.rfl
        rw [h1, h1, hθ₁_eq]
      have hL₂_iff : x.toList ++ y' ++ [] ∈ L₂ ↔ z' ∈ L₂ := by
        have h2 : ∀ t : List α, t ∈ L₂ ↔ θ₂ (FreeMonoid.ofList t) ∈
            (θ₂ ∘ FreeMonoid.ofList) '' L₂ := fun t ↦ by
          change t ∈ L₂ ↔ t ∈ (θ₂ ∘ FreeMonoid.ofList) ⁻¹' ((θ₂ ∘ FreeMonoid.ofList) '' L₂)
          rw [syntacticMonoid_recognizes L₂]
          exact Iff.rfl
        rw [h2, h2, hθ₂_eq]
      have hL_not_iff : ¬ (x.toList ++ y' ++ [] ∈ L ↔ z' ∈ L) := by
        have hL_rec : ∀ t : List α, t ∈ L ↔ η (FreeMonoid.ofList t) ∈ P := fun t ↦ by
          change t ∈ L ↔ t ∈ (η ∘ FreeMonoid.ofList) ⁻¹' P
          rw [syntacticMonoid_recognizes L]
          exact Iff.rfl
        rw [hL_rec, hL_rec]
        have hηz : η (FreeMonoid.ofList (x.toList ++ y' ++ [])) = η (x * y) := by
          simp only [List.append_nil, FreeMonoid.ofList_append, map_mul]
          change η x * η (FreeMonoid.ofList y') = η x * η y
          rw [hy'_eq]
        have hηz' : η (FreeMonoid.ofList z') = η x * extHom η w * η y := by
          simp only [z', FreeMonoid.ofList_append, map_mul]
          change η x * η wk * η (FreeMonoid.ofList y') = η x * extHom η w * η y
          rw [hwk_η, hy'_eq]
        rw [hηz, hηz']
        exact fun hiff ↦ hxy_diff hiff.symm
      by_cases hzL : x.toList ++ y' ++ [] ∈ L
      · refine ⟨hLL₂ hzL, fun hzL₁ ↦ ?_⟩
        have hz'L₁ : z' ∈ L₁ := hL₁_iff.mp hzL₁
        have hz'L : z' ∈ L := hL₁L hz'L₁
        exact hL_not_iff ⟨fun _ ↦ hz'L, fun _ ↦ hzL⟩
      · refine ⟨?_, fun hzL₁ ↦ hzL (hL₁L hzL₁)⟩
        have hz'L : z' ∈ L := by
          by_contra hz'nL
          exact hL_not_iff ⟨fun h ↦ (hzL h).elim, fun h ↦ (hz'nL h).elim⟩
        exact hL₂_iff.mpr (hLL₂ hz'L)
    have hsdiff_dens : HasDensity (L₂ - L₁) (r₂ - r₁) := hr₁.sdiff (hL₁L.trans hLL₂) hr₂
    have hle : r₀ ≤ r₂ - r₁ := hI₀_dens.mono hI₀_sub hsdiff_dens
    linarith
  · intro L hLC
    refine ⟨?_, hC_grp hLC⟩
    rw [mem_rext_iff]
    have hreg := (isLocalVariety_iff.mp hC_loc).1 L hLC
    exact ⟨mem_ext_iff.mp (ext_extensive_of_regular (isLocalVariety_iff.mp hC_loc).1 hLC), hreg⟩

/-- **Theorem 5.1 (`thm:group-robust`, consequence 1)**: if `C ⊂ D ⊆ G_A` are local varieties,
then `RExt(C) ∩ D = C`. -/
theorem rext_inter_eq_of_ssubset_groupLang {α : Type} [Fintype α] [Nonempty α]
    {C D : Set (Language α)} (hC_loc : IsLocalVariety C) (hCD : C ⊆ D) (hD_grp : D ⊆ groupLang α) :
    rext C ∩ D = C := by
  apply Set.Subset.antisymm
  · intro L ⟨hL_rext, hLD⟩
    have h := rext_inter_groupLang_eq hC_loc (hCD.trans hD_grp)
    exact h ▸ ⟨hL_rext, hD_grp hLD⟩
  · intro L hLC
    have h := rext_inter_groupLang_eq hC_loc (hCD.trans hD_grp)
    exact ⟨(h.symm ▸ hLC).1, hCD hLC⟩

/-- **Theorem 5.1 (`thm:group-robust`, consequence 2)**: if `C ⊂ D ⊆ G_A` are local varieties,
then `D ⊈ RExt(C)`. -/
theorem not_subset_rext_of_ssubset_groupLang {α : Type} [Fintype α] [Nonempty α]
    {C D : Set (Language α)} (hC_loc : IsLocalVariety C) (hCD : C ⊂ D) (hD_grp : D ⊆ groupLang α) :
    ¬ (D ⊆ rext C) := by
  intro hsub
  have heq : D = C := by
    have h1 := rext_inter_eq_of_ssubset_groupLang hC_loc hCD.1 hD_grp
    have h2 : rext C ∩ D = D := Set.inter_eq_right.mpr hsub
    exact h2.symm.trans h1
  exact hCD.2 (heq ▸ subset_rfl)

/-- **Theorem 5.1 (`thm:group-robust`, consequence 3)**: if `C ⊂ D ⊆ G_A` are local varieties,
then `RExt(C) ⊂ RExt(D)`. -/
theorem rext_ssubset_of_ssubset_groupLang {α : Type} [Fintype α] [Nonempty α]
    {C D : Set (Language α)} (hC_loc : IsLocalVariety C) (hD_loc : IsLocalVariety D)
    (hCD : C ⊂ D) (hD_grp : D ⊆ groupLang α) :
    rext C ⊂ rext D := by
  refine ⟨fun L hL ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_rext_iff] at hL ⊢
    exact ⟨mem_ext_iff.mp (ext_mono hCD.1 (mem_ext_iff.mpr hL.1)), hL.2⟩
  · apply not_subset_rext_of_ssubset_groupLang hC_loc hCD hD_grp
    intro L hLD
    apply hsub
    rw [mem_rext_iff]
    exact ⟨mem_ext_iff.mp (ext_extensive_of_regular (isLocalVariety_iff.mp hD_loc).1 hLD),
      (isLocalVariety_iff.mp hD_loc).1 L hLD⟩

end Papers.arxiv_2506_14134
