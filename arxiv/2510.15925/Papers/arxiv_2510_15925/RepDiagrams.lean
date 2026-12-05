module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.UniversalAlgebra

/-!
# Diagrams of Representations of Universal Algebras

Formalization of Chapter 1, Section 1.4 (diagrams of representations, vertex depth levels and
induction over levels, commutative diagrams, morphisms of diagrams, and coordinated composition
`f_{ijk}`) of Aleks Kleyn, *Continuous Group of Transformations* (`arXiv:2510.15925v1`).

## Main declarations

- `RepDiagram`, `RepDiagram.Path`, `RepDiagram.IsInitial`, `RepDiagram.HasDepth`,
  `RepDiagram.hasDepth_zero_iff`, `RepDiagram.induction_over_levels`,
  `RepDiagram.exists_hasDepth_of_finite_acyclic`, `RepDiagram.IsCommutative`.
- `DiagramMorphism`, `DiagramMorphism.toRepMorphism`, `DiagramMorphism.map_act`,
  `DiagramMorphism.id`, `DiagramMorphism.comp`.
- `RepImage`, `compDiagramRangeEquiv`, `compDiagramEndEquiv`, `compDiagramEndStruct`,
  `compDiagramEnd`, `compDiagramRep`, `compDiagramRep_apply`, `compDiagramRep_free`,
  `compDiagramMap`, `coe_compDiagramMap_eq`, `compDiagramMap_apply`,
  `compDiagramMap_well_defined`, `compDiagramMap_free`.

## Source correspondence

Corresponds to `Preliminary.Representation.English.tex` (`\Section{Diagram of Representations of
Universal Algebras}`) and `Stmt.Representation.English.tex` (`diagram of representations`,
`commutative diagram of representations`, `diagram of representations, define map fik`,
`Morphism of Diagram of Representations`).

-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open FirstOrder

/-! ### §1.4 Diagram of Representations -/

section Diagrams

universe u v uI w w' w₁ w₂ w₃

/-- A diagram of representations over vertex set `I` with vertex languages `L`. -/
structure RepDiagram (I : Type uI) (L : I → FirstOrder.Language.{u, v}) where
  /-- Carrier type at each vertex `i : I`. -/
  Carrier : I → Type w
  /-- First-order `(L i)`-structure at each vertex `i : I`. -/
  struct : ∀ i, (L i).Structure (Carrier i)
  /-- Directed edges between vertices. -/
  Edge : I → I → Type w'
  /-- The underlying graph has no self-loops. -/
  loopless : ∀ i, IsEmpty (Edge i i)
  /-- Representation associated to each directed edge. -/
  rep : ∀ {i j}, Edge i j →
    @AlgebraRep (L i) (L j) (Carrier i) (Carrier j) (struct i) (struct j)

namespace RepDiagram

instance instStruct {I : Type uI} {L : I → FirstOrder.Language.{u, v}}
    (D : RepDiagram.{u, v, uI, w, w'} I L) (i : I) : (L i).Structure (D.Carrier i) := D.struct i

variable {I : Type uI} {L : I → FirstOrder.Language.{u, v}}

/-- Directed paths of length `n` in a `RepDiagram`. -/
inductive Path (D : RepDiagram.{u, v, uI, w, w'} I L) : I → I → ℕ → Type (max uI w') where
  | nil (i : I) : Path D i i 0
  | cons {i j k : I} {n : ℕ} (e : D.Edge i j) (p : Path D j k n) : Path D i k (n + 1)

/-- Vertex `i` is initial (`A_[0]`) if it has no incoming edges. -/
def IsInitial (D : RepDiagram.{u, v, uI, w, w'} I L) (i : I) : Prop :=
  ∀ j : I, IsEmpty (D.Edge j i)

/-- Vertex `i` has diagram depth `k` (`i ∈ A_[k]`). -/
def HasDepth (D : RepDiagram.{u, v, uI, w, w'} I L) (i : I) (k : ℕ) : Prop :=
  (∀ j n, Nonempty (Path D j i n) → n ≤ k) ∧ (∃ j, D.IsInitial j ∧ Nonempty (Path D j i k))

private theorem Path.incoming {D : RepDiagram.{u, v, uI, w, w'} I L} {j i : I} {m : ℕ}
    (p : Path D j i m) (hm : 0 < m) : ∃ k, Nonempty (D.Edge k i) := by
  induction p with
  | nil => cases hm
  | cons e q ih => cases q with | nil => exact ⟨_, ⟨e⟩⟩ | cons _ _ => exact ih (Nat.succ_pos _)

/-- `HasDepth D i 0 ↔ IsInitial D i`. -/
theorem hasDepth_zero_iff (D : RepDiagram.{u, v, uI, w, w'} I L) (i : I) :
    D.HasDepth i 0 ↔ D.IsInitial i := by
  refine ⟨fun ⟨hle, _⟩ j ↦ ⟨fun e ↦ ?_⟩, fun hinit ↦ ⟨fun j n ⟨p⟩ ↦ ?_, ⟨i, hinit, ⟨.nil i⟩⟩⟩⟩
  · have := hle j 1 ⟨.cons e (.nil i)⟩; omega
  · cases n with
    | zero => exact le_rfl
    | succ m => obtain ⟨k, ⟨e⟩⟩ := p.incoming (Nat.succ_pos m); exact (hinit k).elim e

/-- Induction over diagram levels (`A_[0]`, `A_[k] → A_[k+1]`). -/
theorem induction_over_levels (D : RepDiagram.{u, v, uI, w, w'} I L)
    (hdepth : ∀ i, ∃ k, D.HasDepth i k) {P : I → Prop}
    (h0 : ∀ i, D.IsInitial i → P i)
    (hstep : ∀ k, (∀ i, D.HasDepth i k → P i) → ∀ i, D.HasDepth i (k + 1) → P i) :
    ∀ i, P i := fun i ↦ by
  have hlev : ∀ k i, D.HasDepth i k → P i := fun k ↦ by
    induction k with
    | zero => exact fun i hi ↦ h0 i ((hasDepth_zero_iff D i).mp hi)
    | succ k ih => exact hstep k ih
  obtain ⟨k, hk⟩ := hdepth i; exact hlev k i hk

private def Path.vertices {D : RepDiagram.{u, v, uI, w, w'} I L} {i j : I} {n : ℕ} :
    Path D i j n → List I
  | .nil i => [i]
  | .cons (i := i) _ p => i :: p.vertices

private theorem Path.vertices_length {D : RepDiagram.{u, v, uI, w, w'} I L} {i j : I} {n : ℕ}
    (p : Path D i j n) : p.vertices.length = n + 1 := by
  induction p with | nil => rfl | cons _ _ ih => simp [Path.vertices, ih]

private theorem Path.split_mem {D : RepDiagram.{u, v, uI, w, w'} I L} {i j : I} {n : ℕ}
    (p : Path D i j n) {v : I} (hv : v ∈ p.vertices) :
    ∃ m₁ m₂, m₁ + m₂ = n ∧ Nonempty (Path D i v m₁) ∧ Nonempty (Path D v j m₂) := by
  induction p with
  | nil a => obtain rfl : v = a := List.mem_singleton.mp hv; exact ⟨0, 0, rfl, ⟨.nil v⟩, ⟨.nil v⟩⟩
  | cons e q ih =>
      rcases List.mem_cons.mp hv with rfl | hvq
      · exact ⟨0, _, zero_add _, ⟨.nil _⟩, ⟨.cons e q⟩⟩
      · obtain ⟨m₁, m₂, hm, ⟨p₁⟩, ⟨p₂⟩⟩ := ih hvq
        exact ⟨m₁ + 1, m₂, by omega, ⟨.cons e p₁⟩, ⟨p₂⟩⟩

private theorem Path.cycle_of_not_nodup {D : RepDiagram.{u, v, uI, w, w'} I L} {i j : I} {n : ℕ}
    (p : Path D i j n) (hdup : ¬ p.vertices.Nodup) : ∃ v m, Nonempty (Path D v v (m + 1)) := by
  induction p with
  | nil a => exact (hdup (List.nodup_singleton a)).elim
  | @cons a _ _ _ e q ih =>
      rw [Path.vertices, List.nodup_cons] at hdup
      by_cases hmem : a ∈ q.vertices
      · obtain ⟨m₁, _, _, ⟨p₁⟩, _⟩ := q.split_mem hmem; exact ⟨_, m₁, ⟨.cons e p₁⟩⟩
      · exact ih fun hq ↦ hdup ⟨hmem, hq⟩

/-- In a finite acyclic `RepDiagram`, every vertex admits a diagram depth `HasDepth D i k`. -/
theorem exists_hasDepth_of_finite_acyclic [Finite I] (D : RepDiagram.{u, v, uI, w, w'} I L)
    (hacyc : ∀ i n, IsEmpty (Path D i i (n + 1))) (i : I) : ∃ k, D.HasDepth i k := by
  classical
  let F : Fintype I := Fintype.ofFinite I
  have hbound : ∀ {a b : I} {n : ℕ}, Nonempty (Path D a b n) → n < @Fintype.card I F := by
    intro a b n ⟨p⟩; by_contra hge
    have hlt : @Fintype.card I F < p.vertices.length := by rw [p.vertices_length]; omega
    have hnd : ¬ p.vertices.Nodup := fun hnodup ↦ by
      have hlen : p.vertices.length = p.vertices.toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
      exact Nat.not_le_of_lt hlt (hlen ▸ @Finset.card_le_univ _ F p.vertices.toFinset)
    obtain ⟨v, m, ⟨c⟩⟩ := p.cycle_of_not_nodup hnd; exact (hacyc v m).elim c
  let S := (Finset.range (@Fintype.card I F + 1)).filter fun k ↦ ∃ j, Nonempty (Path D j i k)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    i, ⟨.nil i⟩⟩⟩
  let k := S.max' hS
  have hk_mem := Finset.mem_filter.mp (S.max'_mem hS)
  have hle : ∀ j n, Nonempty (Path D j i n) → n ≤ k := fun j n hn ↦
    Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (hbound hn)), j, hn⟩)
  obtain ⟨j, ⟨p⟩⟩ := hk_mem.2
  refine ⟨k, hle, j, fun a ↦ ⟨fun e ↦ ?_⟩, ⟨p⟩⟩
  have := hle a (k + 1) ⟨.cons e p⟩; omega

/-- A `RepDiagram` is commutative when operations along edges into a shared target commute. -/
def IsCommutative (D : RepDiagram.{u, v, uI, w, w'} I L) : Prop :=
  ∀ {i j k : I} (e₁ : D.Edge i k) (e₂ : D.Edge j k)
    (aᵢ : D.Carrier i) (aⱼ : D.Carrier j) (aₖ : D.Carrier k),
    D.rep e₁ aᵢ (D.rep e₂ aⱼ aₖ) = D.rep e₂ aⱼ (D.rep e₁ aᵢ aₖ)

end RepDiagram

/-- Morphism of diagrams of representations over a common vertex/language family `(I, L)`. -/
structure DiagramMorphism {I : Type uI} {L : I → FirstOrder.Language.{u, v}}
    (D₁ D₂ : RepDiagram.{u, v, uI, w, w'} I L)
    (edgeMap : ∀ {i j}, D₁.Edge i j → D₂.Edge i j) where
  /-- Family of vertex homomorphisms `D₁.Carrier i →[L i] D₂.Carrier i`. -/
  hom : ∀ i : I, D₁.Carrier i →[L i] D₂.Carrier i
  /-- Equivariance along every directed edge `e : D₁.Edge i j`. -/
  comm' : ∀ {i j : I} (e : D₁.Edge i j),
    IsRepMorphism (D₁.rep e) (D₂.rep (edgeMap e)) (hom i) (hom j)

namespace DiagramMorphism

variable {I : Type uI} {L : I → FirstOrder.Language.{u, v}}

/-- Extract the `RepMorphism` associated to an edge `e : D₁.Edge i j`. -/
def toRepMorphism {D₁ D₂ : RepDiagram.{u, v, uI, w, w'} I L}
    {edgeMap : ∀ {i j}, D₁.Edge i j → D₂.Edge i j} (φ : DiagramMorphism D₁ D₂ edgeMap)
    {i j : I} (e : D₁.Edge i j) : RepMorphism (D₁.rep e) (D₂.rep (edgeMap e)) :=
  ⟨φ.hom i, φ.hom j, φ.comm' e⟩

@[simp] theorem map_act {D₁ D₂ : RepDiagram.{u, v, uI, w, w'} I L}
    {edgeMap : ∀ {i j}, D₁.Edge i j → D₂.Edge i j} (φ : DiagramMorphism D₁ D₂ edgeMap)
    {i j : I} (e : D₁.Edge i j) (aᵢ : D₁.Carrier i) (aⱼ : D₁.Carrier j) :
    φ.hom j (D₁.rep e aᵢ aⱼ) = D₂.rep (edgeMap e) (φ.hom i aᵢ) (φ.hom j aⱼ) :=
  (φ.toRepMorphism e).map_act aᵢ aⱼ

/-- Identity morphism on a `RepDiagram`. -/
def id (D : RepDiagram.{u, v, uI, w, w'} I L) : DiagramMorphism D D (fun e ↦ e) where
  hom i := FirstOrder.Language.Hom.id (L i) (D.Carrier i)
  comm' _ _ := rfl

/-- Composition of morphisms of `RepDiagram`s. -/
def comp {D₁ D₂ D₃ : RepDiagram.{u, v, uI, w, w'} I L}
    {e₁ : ∀ {i j}, D₁.Edge i j → D₂.Edge i j} {e₂ : ∀ {i j}, D₂.Edge i j → D₃.Edge i j}
    (ψ : DiagramMorphism D₂ D₃ e₂) (φ : DiagramMorphism D₁ D₂ e₁) :
    DiagramMorphism D₁ D₃ (fun e ↦ e₂ (e₁ e)) where
  hom i := (ψ.hom i).comp (φ.hom i)
  comm' {i j} e := (isRepMorphism_iff _ _ _ _).mpr fun aᵢ aⱼ ↦ by
    change ψ.hom j (φ.hom j (D₁.rep e aᵢ aⱼ)) =
      D₃.rep (e₂ (e₁ e)) (ψ.hom i (φ.hom i aᵢ)) (ψ.hom j (φ.hom j aⱼ))
    rw [φ.map_act e, ψ.map_act (e₁ e)]

end DiagramMorphism

section CompDiagram

variable {Lᵢ Lⱼ Lₖ : FirstOrder.Language.{u, v}}
variable {Aᵢ : Type w₁} {Aⱼ : Type w₂} {Aₖ : Type w₃}
variable [Lᵢ.Structure Aᵢ] [Lⱼ.Structure Aⱼ] [Lₖ.Structure Aₖ]

/-- Image of a representation `f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ` inside `AlgEnd Lₖ Aₖ`. -/
@[ext] structure RepImage (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) where
  /-- Underlying endomorphism in `AlgEnd Lₖ Aₖ`. -/
  val : AlgEnd Lₖ Aₖ
  /-- Witness that `val` lies in `Set.range f_jk`. -/
  mem : val ∈ Set.range f_jk

/-- Induced `Lⱼ`-structure on `RepImage f_jk`. -/
instance instStructureRepImage (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) :
    Lⱼ.Structure (RepImage f_jk) where
  funMap {n} ω y :=
    ⟨@FirstOrder.Language.Structure.funMap Lⱼ _ f_jk.endStruct n ω (fun k ↦ (y k).val), by
      choose a ha using fun k ↦ (y k).mem
      exact ⟨FirstOrder.Language.Structure.funMap ω a,
        by rw [f_jk.map_fun ω a]; exact congrArg _ (funext ha)⟩⟩
  RelMap {n} r y :=
    @FirstOrder.Language.Structure.RelMap Lⱼ _ f_jk.endStruct n r (fun k ↦ (y k).val)

/-- When `f_jk` is effective and `Lⱼ` is algebraic, `f_jk` gives `Aⱼ ≃[Lⱼ] RepImage f_jk`. -/
noncomputable def compDiagramRangeEquiv [Lⱼ.IsAlgebraic]
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) : Aⱼ ≃[Lⱼ] RepImage f_jk :=
  isomorphismOfBijectiveHom
    { toFun := fun a ↦ ⟨f_jk a, a, rfl⟩
      map_fun' := fun ω x ↦ RepImage.ext (f_jk.map_fun ω x)
      map_rel' := fun {_} r ↦ isEmptyElim r }
    ⟨fun _ _ h ↦ hf_jk (congrArg RepImage.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, RepImage.ext ha⟩⟩

/-- Conjugation equivalence `AlgEnd Lⱼ Aⱼ ≃ AlgEnd Lⱼ (RepImage f_jk)` induced by `f_jk`. -/
noncomputable def compDiagramEndEquiv [Lⱼ.IsAlgebraic]
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) :
    AlgEnd Lⱼ Aⱼ ≃ AlgEnd Lⱼ (RepImage f_jk) where
  toFun ψ := ⟨(compDiagramRangeEquiv f_jk hf_jk).toHom.comp
    (ψ.toHom.comp (compDiagramRangeEquiv f_jk hf_jk).symm.toHom)⟩
  invFun χ := ⟨(compDiagramRangeEquiv f_jk hf_jk).symm.toHom.comp
    (χ.toHom.comp (compDiagramRangeEquiv f_jk hf_jk).toHom)⟩
  left_inv ψ := AlgEnd.ext fun a ↦ by
    change (compDiagramRangeEquiv f_jk hf_jk).symm (compDiagramRangeEquiv f_jk hf_jk
      (ψ ((compDiagramRangeEquiv f_jk hf_jk).symm (compDiagramRangeEquiv f_jk hf_jk a)))) = ψ a
    simp
  right_inv χ := AlgEnd.ext fun y ↦ by
    change compDiagramRangeEquiv f_jk hf_jk ((compDiagramRangeEquiv f_jk hf_jk).symm
      (χ (compDiagramRangeEquiv f_jk hf_jk ((compDiagramRangeEquiv f_jk hf_jk).symm y)))) = χ y
    simp

/-- Transported `Lᵢ`-structure on `AlgEnd Lⱼ (RepImage f_jk)` induced from `f_ij.endStruct`. -/
@[instance_reducible]
noncomputable def compDiagramEndStruct [Lⱼ.IsAlgebraic] (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) :
    Lᵢ.Structure (AlgEnd Lⱼ (RepImage f_jk)) :=
  @Equiv.inducedStructure Lᵢ (AlgEnd Lⱼ Aⱼ) (AlgEnd Lⱼ (RepImage f_jk))
    f_ij.endStruct (compDiagramEndEquiv f_jk hf_jk)

/-- In an algebraic language `Lⱼ`, `f_ij aᵢ` conjugates to an endomorphism of `RepImage f_jk`. -/
noncomputable def compDiagramEnd [Lⱼ.IsAlgebraic] (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (aᵢ : Aᵢ) :
    AlgEnd Lⱼ (RepImage f_jk) :=
  compDiagramEndEquiv f_jk hf_jk (f_ij aᵢ)

/-- Canonical representation `Aᵢ →* RepImage f_jk` induced by `f_ij` and effective `f_jk`. -/
noncomputable def compDiagramRep [Lⱼ.IsAlgebraic] (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) :
    AlgebraRep Lᵢ Lⱼ Aᵢ (RepImage f_jk) where
  endStruct := compDiagramEndStruct f_ij f_jk hf_jk
  toHom := @FirstOrder.Language.Hom.mk Lᵢ Aᵢ (AlgEnd Lⱼ (RepImage f_jk)) _
    (compDiagramEndStruct f_ij f_jk hf_jk) (compDiagramEnd f_ij f_jk hf_jk)
    (fun {n} ω x ↦ by
      change compDiagramEndEquiv f_jk hf_jk (f_ij (FirstOrder.Language.Structure.funMap ω x)) =
        compDiagramEndEquiv f_jk hf_jk
          (@FirstOrder.Language.Structure.funMap Lᵢ _ f_ij.endStruct n ω
            (fun k ↦ (compDiagramEndEquiv f_jk hf_jk).symm
              (compDiagramEndEquiv f_jk hf_jk (f_ij (x k)))))
      simp [f_ij.map_fun ω x])
    (fun {n} r x hx ↦ by
      change @FirstOrder.Language.Structure.RelMap Lᵢ _ f_ij.endStruct n r
        (fun k ↦ (compDiagramEndEquiv f_jk hf_jk).symm
          (compDiagramEndEquiv f_jk hf_jk (f_ij (x k))))
      simp only [_root_.Equiv.symm_apply_apply]
      exact @FirstOrder.Language.Hom.map_rel Lᵢ Aᵢ (AlgEnd Lⱼ Aⱼ) _ f_ij.endStruct
        f_ij.toHom n r x hx)

/-- Evaluation of `compDiagramRep f_ij f_jk hf_jk` on `⟨f_jk aⱼ, aⱼ, rfl⟩`. -/
theorem compDiagramRep_apply [Lⱼ.IsAlgebraic] (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (aᵢ : Aᵢ) (aⱼ : Aⱼ) :
    (compDiagramRep f_ij f_jk hf_jk aᵢ ⟨f_jk aⱼ, aⱼ, rfl⟩).val = f_jk (f_ij aᵢ aⱼ) := by
  have hy : (⟨f_jk aⱼ, aⱼ, rfl⟩ : RepImage f_jk) = compDiagramRangeEquiv f_jk hf_jk aⱼ := rfl
  rw [hy]
  change (compDiagramRangeEquiv f_jk hf_jk (f_ij aᵢ ((compDiagramRangeEquiv f_jk hf_jk).symm
    (compDiagramRangeEquiv f_jk hf_jk aⱼ)))).val = _
  rw [FirstOrder.Language.Equiv.symm_apply_apply]; rfl

/-- If `f_jk` is effective and `f_ij` is free, then `compDiagramRep f_ij f_jk hf_jk` is free. -/
theorem compDiagramRep_free [Lⱼ.IsAlgebraic] (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (hf_ij : f_ij.Free) :
    (compDiagramRep f_ij f_jk hf_jk).Free := fun a₁ b₁ ⟨_, aⱼ, ha⟩ h ↦ by
  subst ha
  exact hf_ij a₁ b₁ aⱼ (hf_jk ((compDiagramRep_apply f_ij f_jk hf_jk a₁ aⱼ).symm.trans
    ((congrArg RepImage.val h).trans (compDiagramRep_apply f_ij f_jk hf_jk b₁ aⱼ))))

/-- Theorem (`diagram of representations, define map fik`): given `f_ij : Aᵢ →* Aⱼ` and an
effective `f_jk : Aⱼ →* Aₖ`, define `f_ijk aᵢ` on `Set.range f_jk` sending `f_jk aⱼ` to
`f_jk (f_ij aᵢ aⱼ)`. -/
noncomputable def compDiagramMap (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (_hf_jk : f_jk.Effective) (aᵢ : Aᵢ)
    (y : Set.range f_jk) : Set.range f_jk :=
  ⟨f_jk (f_ij aᵢ (Set.mem_range.mp y.2).choose), f_ij aᵢ (Set.mem_range.mp y.2).choose, rfl⟩

/-- Coordinatewise value of `compDiagramMap f_ij f_jk hf_jk aᵢ y` when `y = f_jk aⱼ`. -/
theorem coe_compDiagramMap_eq (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (aᵢ : Aᵢ)
    {y : Set.range f_jk} {aⱼ : Aⱼ} (hy : (y : AlgEnd Lₖ Aₖ) = f_jk aⱼ) :
    (compDiagramMap f_ij f_jk hf_jk aᵢ y : AlgEnd Lₖ Aₖ) = f_jk (f_ij aᵢ aⱼ) :=
  congrArg (fun x ↦ f_jk (f_ij aᵢ x)) (hf_jk ((Set.mem_range.mp y.2).choose_spec.trans hy))

/-- Evaluation formula `f_ijk aᵢ (f_jk aⱼ) = f_jk (f_ij aᵢ aⱼ)`. -/
theorem compDiagramMap_apply (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (aᵢ : Aᵢ) (aⱼ : Aⱼ) :
    compDiagramMap f_ij f_jk hf_jk aᵢ ⟨f_jk aⱼ, aⱼ, rfl⟩ =
      ⟨f_jk (f_ij aᵢ aⱼ), f_ij aᵢ aⱼ, rfl⟩ :=
  Subtype.ext (coe_compDiagramMap_eq f_ij f_jk hf_jk aᵢ rfl)

/-- Well-definedness: `f_jk a₁ = f_jk a₂ → f_jk (f_ij aᵢ a₁) = f_jk (f_ij aᵢ a₂)`. -/
theorem compDiagramMap_well_defined (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ)
    (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ) (hf_jk : f_jk.Effective) (aᵢ : Aᵢ) {a₁ a₂ : Aⱼ}
    (h : f_jk a₁ = f_jk a₂) : f_jk (f_ij aᵢ a₁) = f_jk (f_ij aᵢ a₂) := by
  rw [hf_jk h]

/-- If `f_jk` is effective and `f_ij` is free, then `compDiagramMap f_ij f_jk hf_jk` is free. -/
theorem compDiagramMap_free (f_ij : AlgebraRep Lᵢ Lⱼ Aᵢ Aⱼ) (f_jk : AlgebraRep Lⱼ Lₖ Aⱼ Aₖ)
    (hf_jk : f_jk.Effective) (hf_ij : f_ij.Free)
    {a₁ b₁ : Aᵢ} (y : Set.range f_jk)
    (h : compDiagramMap f_ij f_jk hf_jk a₁ y = compDiagramMap f_ij f_jk hf_jk b₁ y) :
    a₁ = b₁ :=
  hf_ij a₁ b₁ _ (hf_jk (congrArg Subtype.val h))

end CompDiagram

end Diagrams

end Papers.arxiv_2510_15925
