module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_17263.Defs

/-!
# Enumeration Carriers, Topology Operations, and Finite $T_0$ Separation

Canonical enumeration carriers (`UnlabeledTopology`, `UnlabeledT0Topology`, and the counts
$T(n), f(n), T_0(n), f_0(n)$), direct-sum, intersection, shift, inverse-shift, and co-topology
operations, and finite $T_0$ separation and permanence lemmas for Ibtsam A. R. Alroily and Brahim
Chaourar, *A super-multiplicative inequality for the number of finite unlabeled arbitrary and
$T_0$ topologies* (`arXiv:2511.17263v1`).

## Main declarations

* **Canonical enumeration carriers and counts**:
  - `Papers.arxiv_2511_17263.homeomorphSetoid`, `Papers.arxiv_2511_17263.UnlabeledTopology`,
    `Papers.arxiv_2511_17263.labeledTopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledTopologyCount`: unlabeled topology classes
    $\mathcal{T}(n)$ on `Fin n` and counts $T(n), f(n)$.
  - `Papers.arxiv_2511_17263.t0HomeomorphSetoid`,
    `Papers.arxiv_2511_17263.UnlabeledT0Topology`,
    `Papers.arxiv_2511_17263.labeledT0TopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount`: unlabeled $T_0$ topology classes on
    `Fin n` and counts $T_0(n), f_0(n)$.
* **Direct sum, intersection, shift, inverse-shift, and co-topology operations**:
  - `Papers.arxiv_2511_17263.directSumTopology`,
    `Papers.arxiv_2511_17263.directSumTopology_comm`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.directSumTopology`.
  - `Papers.arxiv_2511_17263.interTopology`, `Papers.arxiv_2511_17263.shiftTopology`,
    `Papers.arxiv_2511_17263.invShiftTopology`, `Papers.arxiv_2511_17263.coTopology`.
  - `Papers.arxiv_2511_17263.IsFiniteTopologyOn.coTopology`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.interTopology`,
    `Papers.arxiv_2511_17263.shiftTopology_eq_coTopology_interTopology_coTopology`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.shiftTopology`,
    `Papers.arxiv_2511_17263.invShiftTopology_union_mem`,
    `Papers.arxiv_2511_17263.invShiftTopology_inter_mem`.
* **$T_0$ finite topologies and `T0Space` permanence**:
  - `Papers.arxiv_2511_17263.IsT0TopologyOn`,
    `Papers.arxiv_2511_17263.ncard_pair_inter_eq_one_iff`,
    `Papers.arxiv_2511_17263.isT0TopologyOn_iff_t0Space`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies.isT0TopologyOn_iff`.
  - `Papers.arxiv_2511_17263.IsT0TopologyOn.interTopology`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.coTopology`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.shiftTopology`.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 1
  (line 58) and Section 2 (lines 90–139):
  - Section 1, line 58 (direct sum $\tau_1 \oplus \tau_2$):
    `Papers.arxiv_2511_17263.directSumTopology`,
    `Papers.arxiv_2511_17263.directSumTopology_comm`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.directSumTopology`.
  - Section 2, line 90 ($T(n), f(n), \mathcal{T}(n)$):
    `Papers.arxiv_2511_17263.UnlabeledTopology`,
    `Papers.arxiv_2511_17263.labeledTopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledTopologyCount`.
  - `\label{shiftTopo}` (Definition 2.4, lines 92–97) and co-topology (Definition 2.5,
    lines 101–105): `Papers.arxiv_2511_17263.interTopology`,
    `Papers.arxiv_2511_17263.shiftTopology`, `Papers.arxiv_2511_17263.invShiftTopology`,
    `Papers.arxiv_2511_17263.coTopology`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.coTopology`.
  - `\label{subWtopo}` (Lemma 2.6, lines 107–119):
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.interTopology`,
    `Papers.arxiv_2511_17263.shiftTopology_eq_coTopology_interTopology_coTopology`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.shiftTopology`,
    `Papers.arxiv_2511_17263.invShiftTopology_union_mem`,
    `Papers.arxiv_2511_17263.invShiftTopology_inter_mem`.
  - `\label{T0Topo}` (Definition 2.7, lines 121–124) and line 126 ($f_0(n), T_0(n)$):
    `Papers.arxiv_2511_17263.IsT0TopologyOn`,
    `Papers.arxiv_2511_17263.isT0TopologyOn_iff_t0Space`,
    `Papers.arxiv_2511_17263.UnlabeledT0Topology`,
    `Papers.arxiv_2511_17263.labeledT0TopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount`.
  - `\label{subT0topo}` (Lemma 2.8, lines 129–139):
    `Papers.arxiv_2511_17263.IsT0TopologyOn.interTopology`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.coTopology`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.shiftTopology`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Canonical enumeration carriers and labeled/unlabeled counts -/

section EnumerationCarriers

/-- On a finite carrier `X`, there are only finitely many `TopologicalSpace X` structures. -/
scoped instance instFiniteTopologicalSpace {X : Type*} [Finite X] :
    Finite (TopologicalSpace X) :=
  Finite.of_injective (fun t : TopologicalSpace X ↦ @IsOpen X t) fun _ _ h ↦
    TopologicalSpace.ext h

/-- Setoid of topologies on `X` up to homeomorphism. -/
def homeomorphSetoid (X : Type*) : Setoid (TopologicalSpace X) where
  r t₁ t₂ := Nonempty (@Homeomorph X X t₁ t₂)
  iseqv :=
    ⟨fun t ↦ ⟨@Homeomorph.refl X t⟩,
     fun {t₁ t₂} ⟨h⟩ ↦ ⟨@Homeomorph.symm X X t₁ t₂ h⟩,
     fun {t₁ t₂ t₃} ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨@Homeomorph.trans X X X t₁ t₂ t₃ h₁ h₂⟩⟩

@[simp, grind =] theorem homeomorphSetoid_rel_iff {X : Type*} {t₁ t₂ : TopologicalSpace X} :
    (homeomorphSetoid X).r t₁ t₂ ↔ Nonempty (@Homeomorph X X t₁ t₂) := Iff.rfl

/-- Homeomorphism classes of topologies on `Fin n`, modeling $\mathcal{T}(n)$. -/
def UnlabeledTopology (n : ℕ) : Type := Quotient (homeomorphSetoid (Fin n))

/-- The quotient of unlabeled topologies on `Fin n` is finite. -/
instance instFiniteUnlabeledTopology (n : ℕ) : Finite (UnlabeledTopology n) :=
  Quotient.finite (homeomorphSetoid (Fin n))

/-- Canonical projection from a labeled topology on `Fin n` to its unlabeled class. -/
def UnlabeledTopology.mk {n : ℕ} (t : TopologicalSpace (Fin n)) : UnlabeledTopology n :=
  Quotient.mk (homeomorphSetoid (Fin n)) t

/-- `UnlabeledTopology n` is nonempty for every `n : ℕ` (witnessed by the discrete topology). -/
instance instNonemptyUnlabeledTopology (n : ℕ) : Nonempty (UnlabeledTopology n) :=
  ⟨UnlabeledTopology.mk ⊥⟩

@[simp, grind =] theorem UnlabeledTopology.mk_eq_mk_iff {n : ℕ}
    {t₁ t₂ : TopologicalSpace (Fin n)} :
    UnlabeledTopology.mk t₁ = UnlabeledTopology.mk t₂ ↔
      Nonempty (@Homeomorph (Fin n) (Fin n) t₁ t₂) := Quotient.eq

/-- Quotient induction principle for `UnlabeledTopology n`. -/
theorem UnlabeledTopology.ind {n : ℕ} {motive : UnlabeledTopology n → Prop}
    (h : ∀ t : TopologicalSpace (Fin n), motive (UnlabeledTopology.mk t))
    (q : UnlabeledTopology n) : motive q :=
  Quotient.ind h q

/-- Lift a homeomorphism-invariant function on `TopologicalSpace (Fin n)` to
`UnlabeledTopology n`. -/
def UnlabeledTopology.lift {n : ℕ} {α : Sort*} (f : TopologicalSpace (Fin n) → α)
    (hf : ∀ a b : TopologicalSpace (Fin n),
      Nonempty (@Homeomorph (Fin n) (Fin n) a b) → f a = f b) :
    UnlabeledTopology n → α :=
  Quotient.lift f hf

@[simp] theorem UnlabeledTopology.lift_mk {n : ℕ} {α : Sort*} (f : TopologicalSpace (Fin n) → α)
    (hf : ∀ a b : TopologicalSpace (Fin n),
      Nonempty (@Homeomorph (Fin n) (Fin n) a b) → f a = f b)
    (t : TopologicalSpace (Fin n)) :
    UnlabeledTopology.lift f hf (UnlabeledTopology.mk t) = f t := by rfl

/-- Lift a homeomorphism-invariant binary operation on `TopologicalSpace (Fin n)` and
`TopologicalSpace (Fin m)` to `UnlabeledTopology n → UnlabeledTopology m → α`. -/
def UnlabeledTopology.lift₂ {n m : ℕ} {α : Sort*}
    (f : TopologicalSpace (Fin n) → TopologicalSpace (Fin m) → α)
    (hf : ∀ (a₁ : TopologicalSpace (Fin n)) (b₁ : TopologicalSpace (Fin m))
      (a₂ : TopologicalSpace (Fin n)) (b₂ : TopologicalSpace (Fin m)),
      Nonempty (@Homeomorph (Fin n) (Fin n) a₁ a₂) →
      Nonempty (@Homeomorph (Fin m) (Fin m) b₁ b₂) → f a₁ b₁ = f a₂ b₂) :
    UnlabeledTopology n → UnlabeledTopology m → α :=
  Quotient.lift₂ f hf

@[simp] theorem UnlabeledTopology.lift₂_mk {n m : ℕ} {α : Sort*}
    (f : TopologicalSpace (Fin n) → TopologicalSpace (Fin m) → α)
    (hf : ∀ (a₁ : TopologicalSpace (Fin n)) (b₁ : TopologicalSpace (Fin m))
      (a₂ : TopologicalSpace (Fin n)) (b₂ : TopologicalSpace (Fin m)),
      Nonempty (@Homeomorph (Fin n) (Fin n) a₁ a₂) →
      Nonempty (@Homeomorph (Fin m) (Fin m) b₁ b₂) → f a₁ b₁ = f a₂ b₂)
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m)) :
    UnlabeledTopology.lift₂ f hf (UnlabeledTopology.mk t₁) (UnlabeledTopology.mk t₂) =
      f t₁ t₂ := by rfl

/-- Number $T(n)$ of labeled topologies on `n` points (`Fin n`). -/
noncomputable def labeledTopologyCount (n : ℕ) : ℕ := Nat.card (TopologicalSpace (Fin n))

theorem labeledTopologyCount_def (n : ℕ) :
    labeledTopologyCount n = Nat.card (TopologicalSpace (Fin n)) := by rfl

/-- For every `n : ℕ`, there is at least one labeled topology on `Fin n`. -/
theorem labeledTopologyCount_pos (n : ℕ) : 0 < labeledTopologyCount n := Nat.card_pos

/-- Number $f(n)$ of unlabeled topologies on `n` points (`Fin n`). -/
noncomputable def unlabeledTopologyCount (n : ℕ) : ℕ := Nat.card (UnlabeledTopology n)

theorem unlabeledTopologyCount_def (n : ℕ) :
    unlabeledTopologyCount n = Nat.card (UnlabeledTopology n) := by rfl

/-- For every `n : ℕ`, there is at least one unlabeled topology class on `Fin n`. -/
theorem unlabeledTopologyCount_pos (n : ℕ) : 0 < unlabeledTopologyCount n := Nat.card_pos

/-- Setoid of $T_0$ topologies on `X` up to homeomorphism. -/
def t0HomeomorphSetoid (X : Type*) : Setoid {t : TopologicalSpace X // @T0Space X t} where
  r t₁ t₂ := Nonempty (@Homeomorph X X t₁.1 t₂.1)
  iseqv :=
    ⟨fun t ↦ ⟨@Homeomorph.refl X t.1⟩,
     fun {t₁ t₂} ⟨h⟩ ↦ ⟨@Homeomorph.symm X X t₁.1 t₂.1 h⟩,
     fun {t₁ t₂ t₃} ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨@Homeomorph.trans X X X t₁.1 t₂.1 t₃.1 h₁ h₂⟩⟩

@[simp, grind =] theorem t0HomeomorphSetoid_rel_iff {X : Type*}
    {t₁ t₂ : {t : TopologicalSpace X // @T0Space X t}} :
    (t0HomeomorphSetoid X).r t₁ t₂ ↔ Nonempty (@Homeomorph X X t₁.1 t₂.1) := Iff.rfl

/-- Every type `X` admits at least one $T_0$ topology (namely the discrete topology `⊥`). -/
scoped instance instNonemptyT0TopologicalSpace (X : Type*) :
    Nonempty {t : TopologicalSpace X // @T0Space X t} := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact ⟨⟨⊥, inferInstance⟩⟩

/-- Homeomorphism classes of $T_0$ topologies on `Fin n`. -/
def UnlabeledT0Topology (n : ℕ) : Type := Quotient (t0HomeomorphSetoid (Fin n))

/-- The quotient of unlabeled $T_0$ topologies on `Fin n` is finite. -/
instance instFiniteUnlabeledT0Topology (n : ℕ) : Finite (UnlabeledT0Topology n) :=
  Quotient.finite (t0HomeomorphSetoid (Fin n))

/-- Canonical projection from a labeled $T_0$ topology on `Fin n` to its unlabeled class. -/
def UnlabeledT0Topology.mk {n : ℕ} (t : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}) :
    UnlabeledT0Topology n :=
  Quotient.mk (t0HomeomorphSetoid (Fin n)) t

/-- `UnlabeledT0Topology n` is nonempty for every `n : ℕ`. -/
instance instNonemptyUnlabeledT0Topology (n : ℕ) : Nonempty (UnlabeledT0Topology n) := by
  let _ : TopologicalSpace (Fin n) := ⊥
  have : DiscreteTopology (Fin n) := ⟨rfl⟩
  exact ⟨UnlabeledT0Topology.mk ⟨⊥, inferInstance⟩⟩

@[simp, grind =] theorem UnlabeledT0Topology.mk_eq_mk_iff {n : ℕ}
    {t₁ t₂ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}} :
    UnlabeledT0Topology.mk t₁ = UnlabeledT0Topology.mk t₂ ↔
      Nonempty (@Homeomorph (Fin n) (Fin n) t₁.1 t₂.1) := Quotient.eq

/-- Quotient induction principle for `UnlabeledT0Topology n`. -/
theorem UnlabeledT0Topology.ind {n : ℕ} {motive : UnlabeledT0Topology n → Prop}
    (h : ∀ t : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t},
      motive (UnlabeledT0Topology.mk t))
    (q : UnlabeledT0Topology n) : motive q :=
  Quotient.ind h q

/-- Lift a homeomorphism-invariant function on $T_0$ topologies on `Fin n` to
`UnlabeledT0Topology n`. -/
def UnlabeledT0Topology.lift {n : ℕ} {α : Sort*}
    (f : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} → α)
    (hf : ∀ a b : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t},
      Nonempty (@Homeomorph (Fin n) (Fin n) a.1 b.1) → f a = f b) :
    UnlabeledT0Topology n → α :=
  Quotient.lift f hf

@[simp] theorem UnlabeledT0Topology.lift_mk {n : ℕ} {α : Sort*}
    (f : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} → α)
    (hf : ∀ a b : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t},
      Nonempty (@Homeomorph (Fin n) (Fin n) a.1 b.1) → f a = f b)
    (t : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}) :
    UnlabeledT0Topology.lift f hf (UnlabeledT0Topology.mk t) = f t := by rfl

/-- Lift a homeomorphism-invariant binary operation on $T_0$ topologies on `Fin n` and `Fin m`
to `UnlabeledT0Topology n → UnlabeledT0Topology m → α`. -/
def UnlabeledT0Topology.lift₂ {n m : ℕ} {α : Sort*}
    (f : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} →
      {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t} → α)
    (hf : ∀ (a₁ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
      (b₁ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t})
      (a₂ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
      (b₂ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}),
      Nonempty (@Homeomorph (Fin n) (Fin n) a₁.1 a₂.1) →
      Nonempty (@Homeomorph (Fin m) (Fin m) b₁.1 b₂.1) → f a₁ b₁ = f a₂ b₂) :
    UnlabeledT0Topology n → UnlabeledT0Topology m → α :=
  Quotient.lift₂ f hf

@[simp] theorem UnlabeledT0Topology.lift₂_mk {n m : ℕ} {α : Sort*}
    (f : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} →
      {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t} → α)
    (hf : ∀ (a₁ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
      (b₁ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t})
      (a₂ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
      (b₂ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}),
      Nonempty (@Homeomorph (Fin n) (Fin n) a₁.1 a₂.1) →
      Nonempty (@Homeomorph (Fin m) (Fin m) b₁.1 b₂.1) → f a₁ b₁ = f a₂ b₂)
    (t₁ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
    (t₂ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}) :
    UnlabeledT0Topology.lift₂ f hf (UnlabeledT0Topology.mk t₁) (UnlabeledT0Topology.mk t₂) =
      f t₁ t₂ := by rfl

/-- Canonical forgetful map sending an unlabeled $T_0$ topology class to its unlabeled topology
class. -/
def UnlabeledT0Topology.toUnlabeledTopology {n : ℕ} :
    UnlabeledT0Topology n → UnlabeledTopology n :=
  UnlabeledT0Topology.lift (fun t ↦ UnlabeledTopology.mk t.1) fun _ _ h ↦
    UnlabeledTopology.mk_eq_mk_iff.mpr h

@[simp] theorem UnlabeledT0Topology.toUnlabeledTopology_mk {n : ℕ}
    (t : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}) :
    UnlabeledT0Topology.toUnlabeledTopology (UnlabeledT0Topology.mk t) =
      UnlabeledTopology.mk t.1 := by rfl

/-- The forgetful map `UnlabeledT0Topology n → UnlabeledTopology n` is injective. -/
theorem UnlabeledT0Topology.toUnlabeledTopology_injective (n : ℕ) :
    Function.Injective (@UnlabeledT0Topology.toUnlabeledTopology n) := fun q₁ q₂ ↦
  Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
    UnlabeledT0Topology.mk_eq_mk_iff.mpr (UnlabeledTopology.mk_eq_mk_iff.mp h)

/-- Number $T_0(n)$ of labeled $T_0$ topologies on `n` points (`Fin n`). -/
noncomputable def labeledT0TopologyCount (n : ℕ) : ℕ :=
  Nat.card {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}

theorem labeledT0TopologyCount_def (n : ℕ) :
    labeledT0TopologyCount n =
      Nat.card {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} := by rfl

/-- For every `n : ℕ`, there is at least one labeled $T_0$ topology on `Fin n`. -/
theorem labeledT0TopologyCount_pos (n : ℕ) : 0 < labeledT0TopologyCount n := Nat.card_pos

/-- Number $f_0(n)$ of unlabeled $T_0$ topologies on `n` points (`Fin n`). -/
noncomputable def unlabeledT0TopologyCount (n : ℕ) : ℕ := Nat.card (UnlabeledT0Topology n)

theorem unlabeledT0TopologyCount_def (n : ℕ) :
    unlabeledT0TopologyCount n = Nat.card (UnlabeledT0Topology n) := by rfl

/-- For every `n : ℕ`, there is at least one unlabeled $T_0$ topology class on `Fin n`. -/
theorem unlabeledT0TopologyCount_pos (n : ℕ) : 0 < unlabeledT0TopologyCount n := Nat.card_pos

end EnumerationCarriers

/-! ### 2. Direct sum, intersection, shift, inverse-shift, and co-topologies -/

section Operations

variable {α : Type*}

/-- Direct sum $\tau_1 \oplus \tau_2 = \{O_1 \cup O_2 \mid O_1 \in \tau_1,\; O_2 \in \tau_2\}$ of
two ground-set families. -/
def directSumTopology (τ₁ τ₂ : Set (Set α)) : Set (Set α) :=
  {U | ∃ O₁ ∈ τ₁, ∃ O₂ ∈ τ₂, U = O₁ ∪ O₂}

theorem directSumTopology_def (τ₁ τ₂ : Set (Set α)) :
    directSumTopology τ₁ τ₂ = {U | ∃ O₁ ∈ τ₁, ∃ O₂ ∈ τ₂, U = O₁ ∪ O₂} := by rfl

@[simp, grind =] theorem mem_directSumTopology_iff {τ₁ τ₂ : Set (Set α)} {U : Set α} :
    U ∈ directSumTopology τ₁ τ₂ ↔ ∃ O₁ ∈ τ₁, ∃ O₂ ∈ τ₂, U = O₁ ∪ O₂ := Iff.rfl

/-- Commutativity of the direct sum $\tau_1 \oplus \tau_2 = \tau_2 \oplus \tau_1$. -/
theorem directSumTopology_comm (τ₁ τ₂ : Set (Set α)) :
    directSumTopology τ₁ τ₂ = directSumTopology τ₂ τ₁ := by
  ext U
  simp only [mem_directSumTopology_iff]
  exact ⟨fun ⟨O₁, hO₁, O₂, hO₂, hU⟩ ↦ ⟨O₂, hO₂, O₁, hO₁, hU.trans (Set.union_comm O₁ O₂)⟩,
    fun ⟨O₂, hO₂, O₁, hO₁, hU⟩ ↦ ⟨O₁, hO₁, O₂, hO₂, hU.trans (Set.union_comm O₂ O₁)⟩⟩

/-- For finite topologies `τ₁` on `E₁` and `τ₂` on `E₂` with disjoint ground sets `E₁` and `E₂`,
the direct sum `directSumTopology τ₁ τ₂` is a finite topology on `E₁ ∪ E₂`. -/
theorem IsFiniteTopologyOn.directSumTopology {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    IsFiniteTopologyOn (E₁ ∪ E₂) (Papers.arxiv_2511_17263.directSumTopology τ₁ τ₂) := by
  refine isFiniteTopologyOn_iff.mpr ⟨hτ₁.finite_ground.union hτ₂.finite_ground, ?_,
    ⟨∅, hτ₁.empty_mem, ∅, hτ₂.empty_mem, (Set.empty_union ∅).symm⟩,
    ⟨E₁, hτ₁.ground_mem, E₂, hτ₂.ground_mem, rfl⟩, ?_, ?_⟩
  · rintro U ⟨O₁, hO₁, O₂, hO₂, rfl⟩
    exact Set.union_subset_union (hτ₁.subset_ground hO₁) (hτ₂.subset_ground hO₂)
  · rintro A B ⟨O₁, hO₁, O₂, hO₂, rfl⟩ ⟨O₁', hO₁', O₂', hO₂', rfl⟩
    exact ⟨O₁ ∪ O₁', hτ₁.union_mem hO₁ hO₁', O₂ ∪ O₂', hτ₂.union_mem hO₂ hO₂',
      Set.union_union_union_comm O₁ O₂ O₁' O₂'⟩
  · rintro A B ⟨O₁, hO₁, O₂, hO₂, rfl⟩ ⟨O₁', hO₁', O₂', hO₂', rfl⟩
    refine ⟨O₁ ∩ O₁', hτ₁.inter_mem hO₁ hO₁', O₂ ∩ O₂', hτ₂.inter_mem hO₂ hO₂', ?_⟩
    have hd₁ : Disjoint O₁ O₂' := hd.mono (hτ₁.subset_ground hO₁) (hτ₂.subset_ground hO₂')
    have hd₂ : Disjoint O₂ O₁' := hd.symm.mono (hτ₂.subset_ground hO₂) (hτ₁.subset_ground hO₁')
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨hx₁ | hx₂, hx₁' | hx₂'⟩
      · exact Or.inl ⟨hx₁, hx₁'⟩
      · exact (Set.disjoint_left.mp hd₁ hx₁ hx₂').elim
      · exact (Set.disjoint_left.mp hd₂ hx₂ hx₁').elim
      · exact Or.inr ⟨hx₂, hx₂'⟩
    · rintro (⟨hx₁, hx₁'⟩ | ⟨hx₂, hx₂'⟩)
      · exact ⟨Or.inl hx₁, Or.inl hx₁'⟩
      · exact ⟨Or.inr hx₂, Or.inr hx₂'⟩

/-- Intersection-topology $\tau \cap X = \{O \cap X \mid O \in \tau\}$. -/
def interTopology (τ : Set (Set α)) (X : Set α) : Set (Set α) := (· ∩ X) '' τ

theorem interTopology_def (τ : Set (Set α)) (X : Set α) : interTopology τ X = (· ∩ X) '' τ := by rfl

@[simp, grind =] theorem mem_interTopology_iff {τ : Set (Set α)} {X A : Set α} :
    A ∈ interTopology τ X ↔ ∃ O ∈ τ, O ∩ X = A := Iff.rfl

/-- When `X ∈ τ` is open in a finite topology `τ` on `E`, the members of `interTopology τ X` are
precisely the open sets `A ∈ τ` contained in `X`. -/
theorem mem_interTopology_iff_of_mem {E X A : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ∈ τ) :
    A ∈ interTopology τ X ↔ A ∈ τ ∧ A ⊆ X := by
  rw [mem_interTopology_iff]
  refine ⟨?_, fun ⟨hA, hAX⟩ ↦ ⟨A, hA, Set.inter_eq_self_of_subset_left hAX⟩⟩
  rintro ⟨O, hO, rfl⟩
  exact ⟨hτ.inter_mem hO hX, Set.inter_subset_right⟩

/-- Shift topology $\tau - X = \{O \setminus X \mid O \in \tau\}$. -/
def shiftTopology (τ : Set (Set α)) (X : Set α) : Set (Set α) := (· \ X) '' τ

theorem shiftTopology_def (τ : Set (Set α)) (X : Set α) : shiftTopology τ X = (· \ X) '' τ := by rfl

@[simp, grind =] theorem mem_shiftTopology_iff {τ : Set (Set α)} {X B : Set α} :
    B ∈ shiftTopology τ X ↔ ∃ O ∈ τ, O \ X = B := Iff.rfl

/-- When `X ∈ τ` is open in a finite topology `τ` on `E`, a set `B` belongs to `shiftTopology τ X`
if and only if `B ⊆ E \ X` and `B ∪ X ∈ τ`. -/
theorem mem_shiftTopology_iff_of_mem {E X B : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ∈ τ) :
    B ∈ shiftTopology τ X ↔ B ⊆ E \ X ∧ B ∪ X ∈ τ := by
  rw [mem_shiftTopology_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨O, hO, rfl⟩
    refine ⟨Set.sdiff_subset_sdiff_left (hτ.subset_ground hO), ?_⟩
    rw [Set.sdiff_union_self]
    exact hτ.union_mem hO hX
  · rintro ⟨hBE, hBU⟩
    refine ⟨B ∪ X, hBU, ?_⟩
    rw [Set.union_sdiff_right, sdiff_eq_left.mpr]
    exact Set.disjoint_of_subset_left hBE disjoint_sdiff_self_left

/-- Inverse shift family $\tau + Y = \{O \cup Y \mid O \in \tau\}$. -/
def invShiftTopology (τ : Set (Set α)) (Y : Set α) : Set (Set α) := (· ∪ Y) '' τ

theorem invShiftTopology_def (τ : Set (Set α)) (Y : Set α) :
    invShiftTopology τ Y = (· ∪ Y) '' τ := by rfl

@[simp, grind =] theorem mem_invShiftTopology_iff {τ : Set (Set α)} {Y A : Set α} :
    A ∈ invShiftTopology τ Y ↔ ∃ O ∈ τ, O ∪ Y = A := Iff.rfl

/-- Co-topology $\tau^C = \{E \setminus X \mid X \in \tau\}$ of `τ` relative to ground set `E`. -/
def coTopology (E : Set α) (τ : Set (Set α)) : Set (Set α) := (E \ ·) '' τ

theorem coTopology_def (E : Set α) (τ : Set (Set α)) : coTopology E τ = (E \ ·) '' τ := by rfl

@[simp, grind =] theorem mem_coTopology_iff {E : Set α} {τ : Set (Set α)} {A : Set α} :
    A ∈ coTopology E τ ↔ ∃ O ∈ τ, E \ O = A := Iff.rfl

/-- Taking the co-topology twice on `E` recovers `τ` whenever every member of `τ` is contained in
`E`. -/
theorem coTopology_coTopology {E : Set α} {τ : Set (Set α)}
    (hτ : ∀ ⦃A⦄, A ∈ τ → A ⊆ E) : coTopology E (coTopology E τ) = τ := by
  ext A
  simp only [mem_coTopology_iff, exists_exists_and_eq_and]
  constructor
  · rintro ⟨O, hO, rfl⟩
    rwa [Set.sdiff_sdiff_cancel_left (hτ hO)]
  · intro hA
    exact ⟨A, hA, Set.sdiff_sdiff_cancel_left (hτ hA)⟩

/-- For `A ⊆ E` and `τ` consisting of subsets of `E`, `A ∈ coTopology E τ` iff `E \ A ∈ τ`. -/
theorem mem_coTopology_iff_of_subset {E A : Set α} {τ : Set (Set α)}
    (hA : A ⊆ E) (hτ : ∀ ⦃O⦄, O ∈ τ → O ⊆ E) :
    A ∈ coTopology E τ ↔ E \ A ∈ τ := by
  rw [mem_coTopology_iff]
  constructor
  · rintro ⟨O, hO, rfl⟩
    rwa [Set.sdiff_sdiff_cancel_left (hτ hO)]
  · intro hEA
    exact ⟨E \ A, hEA, Set.sdiff_sdiff_cancel_left hA⟩

/-- The co-topology of a finite topology `τ` on `E` is again a finite topology on `E`. -/
theorem IsFiniteTopologyOn.coTopology {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) :
    IsFiniteTopologyOn E (Papers.arxiv_2511_17263.coTopology E τ) := by
  refine isFiniteTopologyOn_iff.mpr ⟨hτ.finite_ground, ?_, ⟨E, hτ.ground_mem, Set.sdiff_self⟩,
    ⟨∅, hτ.empty_mem, Set.sdiff_empty⟩, ?_, ?_⟩
  · rintro A ⟨O, _, rfl⟩; exact Set.sdiff_subset
  · rintro A B ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩
    refine ⟨O₁ ∩ O₂, hτ.inter_mem hO₁ hO₂, ?_⟩
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]; tauto
  · rintro A B ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩
    exact ⟨O₁ ∪ O₂, hτ.union_mem hO₁ hO₂, Set.sdiff_inter_sdiff.symm⟩

/-- For any subset `X ⊆ E`, the subspace family `interTopology τ X` is a finite topology on `X`. -/
theorem IsFiniteTopologyOn.interTopology_of_subset {E X : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ⊆ E) :
    IsFiniteTopologyOn X (Papers.arxiv_2511_17263.interTopology τ X) := by
  refine isFiniteTopologyOn_iff.mpr ⟨hτ.finite_ground.subset hX, ?_,
    ⟨∅, hτ.empty_mem, Set.empty_inter X⟩,
    ⟨E, hτ.ground_mem, Set.inter_eq_self_of_subset_right hX⟩, ?_, ?_⟩
  · rintro A ⟨O, _, rfl⟩; exact Set.inter_subset_right
  · rintro A B ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩
    exact ⟨O₁ ∪ O₂, hτ.union_mem hO₁ hO₂, Set.union_inter_distrib_right O₁ O₂ X⟩
  · rintro A B ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩
    refine ⟨O₁ ∩ O₂, hτ.inter_mem hO₁ hO₂, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto

/-- For any open set `X ∈ τ` of a finite topology `τ` on `E`, `interTopology τ X` is a finite
topology on `X`. -/
theorem IsFiniteTopologyOn.interTopology {E X : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ∈ τ) :
    IsFiniteTopologyOn X (Papers.arxiv_2511_17263.interTopology τ X) :=
  hτ.interTopology_of_subset (hτ.subset_ground hX)

/-- Duality identity $\tau - X = [\tau^C \cap (E \setminus X)]^C$ expressing the shift topology via
co-topologies and the intersection topology on `E \ X`. -/
theorem shiftTopology_eq_coTopology_interTopology_coTopology {E X : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) :
    shiftTopology τ X = coTopology (E \ X) (interTopology (coTopology E τ) (E \ X)) := by
  ext Y
  simp only [mem_shiftTopology_iff, mem_coTopology_iff, mem_interTopology_iff,
    exists_exists_and_eq_and]
  refine exists_congr fun O ↦ and_congr_right fun hO ↦ ?_
  have hOE : O ⊆ E := hτ.subset_ground hO
  have hset : (E \ X) \ ((E \ O) ∩ (E \ X)) = O \ X := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨_, hzX⟩, h⟩ ↦ ⟨by by_contra hzO; exact h ⟨⟨‹_›, hzO⟩, ⟨‹_›, hzX⟩⟩, hzX⟩,
      fun ⟨hzO, hzX⟩ ↦ ⟨⟨hOE hzO, hzX⟩, fun ⟨⟨_, hnotO⟩, _⟩ ↦ hnotO hzO⟩⟩
  rw [hset]

/-- For any open set `X ∈ τ` of a finite topology `τ` on `E`, the shift family `shiftTopology τ X`
is a finite topology on `E \ X`. -/
theorem IsFiniteTopologyOn.shiftTopology {E X : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ∈ τ) :
    IsFiniteTopologyOn (E \ X) (Papers.arxiv_2511_17263.shiftTopology τ X) := by
  rw [shiftTopology_eq_coTopology_interTopology_coTopology hτ]
  exact (hτ.coTopology.interTopology ⟨X, hX, rfl⟩).coTopology

/-- `Y` belongs to `invShiftTopology τ Y` as its smallest member whenever `τ` is a finite topology
on `E`. -/
theorem self_mem_invShiftTopology {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (Y : Set α) : Y ∈ invShiftTopology τ Y :=
  ⟨∅, hτ.empty_mem, Set.empty_union Y⟩

/-- `E ∪ Y` belongs to `invShiftTopology τ Y` as its largest member whenever `τ` is a finite
topology on `E`. -/
theorem union_ground_mem_invShiftTopology {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (Y : Set α) : E ∪ Y ∈ invShiftTopology τ Y :=
  ⟨E, hτ.ground_mem, rfl⟩

/-- `invShiftTopology τ Y` is closed under binary unions when `τ` is a finite topology on `E`. -/
theorem invShiftTopology_union_mem {E : Set α} {τ : Set (Set α)} {Y A B : Set α}
    (hτ : IsFiniteTopologyOn E τ)
    (hA : A ∈ invShiftTopology τ Y) (hB : B ∈ invShiftTopology τ Y) :
    A ∪ B ∈ invShiftTopology τ Y := by
  rcases hA with ⟨O₁, hO₁, rfl⟩
  rcases hB with ⟨O₂, hO₂, rfl⟩
  refine ⟨O₁ ∪ O₂, hτ.union_mem hO₁ hO₂, ?_⟩
  ext x; simp only [Set.mem_union]; tauto

/-- `invShiftTopology τ Y` is closed under binary intersections when `τ` is a finite topology on
`E`. -/
theorem invShiftTopology_inter_mem {E : Set α} {τ : Set (Set α)} {Y A B : Set α}
    (hτ : IsFiniteTopologyOn E τ)
    (hA : A ∈ invShiftTopology τ Y) (hB : B ∈ invShiftTopology τ Y) :
    A ∩ B ∈ invShiftTopology τ Y := by
  rcases hA with ⟨O₁, hO₁, rfl⟩
  rcases hB with ⟨O₂, hO₂, rfl⟩
  exact ⟨O₁ ∩ O₂, hτ.inter_mem hO₁ hO₂, Set.inter_union_distrib_right O₁ O₂ Y⟩

end Operations

/-! ### 3. Finite $T_0$ topologies, `T0Space` bridge, and subtopology permanence -/

section T0Topologies

variable {α β : Type*}

/-- A ground-set topology `τ` on `E` is a finite $T_0$ topology if `IsFiniteTopologyOn E τ` holds
and for every pair of distinct points `x, y ∈ E` there exists `A ∈ τ` such that
`({x, y} ∩ A).ncard = 1`. -/
def IsT0TopologyOn (E : Set α) (τ : Set (Set α)) : Prop :=
  IsFiniteTopologyOn E τ ∧
    ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ∃ A ∈ τ, ({x, y} ∩ A).ncard = 1

theorem isT0TopologyOn_def (E : Set α) (τ : Set (Set α)) :
    IsT0TopologyOn E τ =
      (IsFiniteTopologyOn E τ ∧
        ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ∃ A ∈ τ, ({x, y} ∩ A).ncard = 1) := by
  rfl

@[grind =] theorem isT0TopologyOn_iff {E : Set α} {τ : Set (Set α)} :
    IsT0TopologyOn E τ ↔
      IsFiniteTopologyOn E τ ∧
        ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ∃ A ∈ τ, ({x, y} ∩ A).ncard = 1 := Iff.rfl

/-- Every finite $T_0$ topology on `E` is a finite topology on `E`. -/
theorem IsT0TopologyOn.isFiniteTopologyOn {E : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) : IsFiniteTopologyOn E τ := hτ.1

/-- Separating open-set witness for two distinct points `x, y ∈ E` of a finite $T_0$ topology. -/
theorem IsT0TopologyOn.exists_ncard_pair_inter_eq_one {E : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) {x y : α} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ∃ A ∈ τ, ({x, y} ∩ A).ncard = 1 := hτ.2 hx hy hxy

/-- For distinct elements `x ≠ y`, the intersection `{x, y} ∩ A` has cardinality `1` if and only
if `A` contains exactly one of `x` and `y`. -/
theorem ncard_pair_inter_eq_one_iff {x y : α} (hxy : x ≠ y) (A : Set α) :
    ({x, y} ∩ A).ncard = 1 ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) := by
  classical
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · have hpair : ({x, y} : Set α) ∩ A = {x, y} :=
      Set.inter_eq_self_of_subset_left (Set.pair_subset hx hy)
    rw [hpair, Set.ncard_pair hxy]
    simp [hx, hy]
  · have hsing : ({x, y} : Set α) ∩ A = {x} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hzA⟩ ↦ hz.resolve_right fun hzy ↦ hy (hzy ▸ hzA),
        fun hz ↦ ⟨Or.inl hz, hz.symm ▸ hx⟩⟩
    rw [hsing, Set.ncard_singleton]
    simp [hx, hy]
  · have hsing : ({x, y} : Set α) ∩ A = {y} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hzA⟩ ↦ hz.resolve_left fun hzx ↦ hx (hzx ▸ hzA),
        fun hz ↦ ⟨Or.inr hz, hz.symm ▸ hy⟩⟩
    rw [hsing, Set.ncard_singleton]
    simp [hx, hy]
  · have hemp : ({x, y} : Set α) ∩ A = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl)
      · exact hx
      · exact hy
    rw [hemp, Set.ncard_empty]
    simp [hx, hy]

/-- A finite ground-set topology `τ` on `E` satisfies `IsT0TopologyOn E τ` if and only if
`(↥E, hτ.toTopologicalSpace)` is a Mathlib `T0Space`. -/
theorem isT0TopologyOn_iff_t0Space {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) :
    IsT0TopologyOn E τ ↔ @T0Space ↥E hτ.toTopologicalSpace := by
  let _ := hτ.toTopologicalSpace
  rw [isT0TopologyOn_iff, t0Space_iff_exists_isOpen_xor_mem]
  refine ⟨fun ⟨_, hsep⟩ u v huv ↦ ?_, fun hsep ↦ ⟨hτ, fun x hx y hy hxy ↦ ?_⟩⟩
  · obtain ⟨A, hA, hcard⟩ := hsep u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
    refine ⟨(↑) ⁻¹' A,
      (isOpen_preimage_toTopologicalSpace_iff hτ (hτ.subset_ground hA)).mpr hA, ?_⟩
    rw [ncard_pair_inter_eq_one_iff (Subtype.coe_ne_coe.mpr huv)] at hcard
    exact hcard.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hu, hv⟩) fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩
  · have huv : (⟨x, hx⟩ : ↥E) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    obtain ⟨U, hU, hxor⟩ := hsep huv
    rw [isOpen_toTopologicalSpace_iff] at hU
    refine ⟨Subtype.val '' U, hU, (ncard_pair_inter_eq_one_iff hxy _).mpr ?_⟩
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, hx, hy,
      exists_true_left]
    exact hxor.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hu, hv⟩) fun ⟨hv, hu⟩ ↦ Or.inr ⟨hu, hv⟩

@[simp] theorem isT0TopologyOn_opensOnGround_iff {E : Set α} (hE : E.Finite)
    (t : TopologicalSpace ↥E) :
    IsT0TopologyOn E (opensOnGround E t) ↔ @T0Space ↥E t := by
  rw [isT0TopologyOn_iff_t0Space (isFiniteTopologyOn_opensOnGround hE t),
    toTopologicalSpace_opensOnGround hE t]

/-- Homeomorphism invariance of `IsT0TopologyOn` across finite ground-set topologies. -/
theorem AreHomeomorphicTopologies.isT0TopologyOn_iff {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (h : AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂) :
    IsT0TopologyOn E₁ τ₁ ↔ IsT0TopologyOn E₂ τ₂ := by
  obtain ⟨e⟩ := (areHomeomorphicTopologies_iff_nonempty_homeomorph hτ₁ hτ₂).mp h
  rw [isT0TopologyOn_iff_t0Space hτ₁, isT0TopologyOn_iff_t0Space hτ₂]
  let _ := hτ₁.toTopologicalSpace
  let _ := hτ₂.toTopologicalSpace
  exact ⟨fun _ ↦ e.t0Space, fun _ ↦ e.symm.t0Space⟩

/-- For any subset `X ⊆ E`, the subspace family `interTopology τ X` of a finite $T_0$ topology is
a finite $T_0$ topology on `X`. -/
theorem IsT0TopologyOn.interTopology_of_subset {E X : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) (hX : X ⊆ E) :
    IsT0TopologyOn X (Papers.arxiv_2511_17263.interTopology τ X) := by
  refine ⟨hτ.isFiniteTopologyOn.interTopology_of_subset hX, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := hτ.exists_ncard_pair_inter_eq_one (hX hx) (hX hy) hxy
  refine ⟨A ∩ X, ⟨A, hA, rfl⟩, ?_⟩
  have hpair : ({x, y} : Set α) ∩ (A ∩ X) = ({x, y} : Set α) ∩ A := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzA, _⟩ ↦ ⟨hz, hzA⟩,
      fun ⟨hz, hzA⟩ ↦ ⟨hz, hzA, hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)⟩⟩
  rwa [hpair]

/-- For any open set `X ∈ τ` of a finite $T_0$ topology `τ` on `E`, `interTopology τ X` is a
finite $T_0$ topology on `X`. -/
theorem IsT0TopologyOn.interTopology {E X : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) (hX : X ∈ τ) :
    IsT0TopologyOn X (Papers.arxiv_2511_17263.interTopology τ X) :=
  hτ.interTopology_of_subset (hτ.isFiniteTopologyOn.subset_ground hX)

/-- The co-topology `coTopology E τ` of a finite $T_0$ topology `τ` on `E` is again a finite $T_0$
topology on `E`. -/
theorem IsT0TopologyOn.coTopology {E : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) :
    IsT0TopologyOn E (Papers.arxiv_2511_17263.coTopology E τ) := by
  refine ⟨hτ.isFiniteTopologyOn.coTopology, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := hτ.exists_ncard_pair_inter_eq_one hx hy hxy
  refine ⟨E \ A, ⟨A, hA, rfl⟩, (ncard_pair_inter_eq_one_iff hxy _).mpr ?_⟩
  rw [ncard_pair_inter_eq_one_iff hxy] at hcard
  simp only [Set.mem_sdiff, hx, hy, true_and, not_not]
  exact hcard.symm

/-- For any open set `X ∈ τ` of a finite $T_0$ topology `τ` on `E`, the shift topology
`shiftTopology τ X` is a finite $T_0$ topology on `E \ X`. -/
theorem IsT0TopologyOn.shiftTopology {E X : Set α} {τ : Set (Set α)}
    (hτ : IsT0TopologyOn E τ) (hX : X ∈ τ) :
    IsT0TopologyOn (E \ X) (Papers.arxiv_2511_17263.shiftTopology τ X) := by
  rw [shiftTopology_eq_coTopology_interTopology_coTopology hτ.isFiniteTopologyOn]
  exact (hτ.coTopology.interTopology ⟨X, hX, rfl⟩).coTopology

end T0Topologies

end Papers.arxiv_2511_17263
