module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Krokhin, Danny Vagnozzi,
   "Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard",
   arXiv:2508.14606, https://arxiv.org/abs/2508.14606. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Promise CSPs, Relational Structures, Polymorphisms, and Section 2 Examples

Formalizes Section 2 (`Preliminaries`, `sec:defs`, `sec:pcsp`) of arXiv:2508.14606:

- Relational structures `RelStruct`, homomorphisms `RelStruct.Hom` / `HasHom`, and PCSP templates
  `PCSPTemplate` (Definition at `main.tex:208-210`).
- Decision promise problems `pcspProblem` over `Cslib.Logic.PL.CSP` instances, compatible with
  `Cslib.Complexity.PromiseProblem` and `Cslib.Complexity.PromiseProblem.NPHard`.
- Polymorphisms `Polymorphism`, minors `Polymorphism.minor`, function minions `IsMinion`, and
  chains of minors `MinorChain` (Definitions at `main.tex:272-275`, `297-305`, `311`).
- Examples from Section 2: approximate graph colouring `cliqueStruct`, approximate hypergraph
  colouring `naeStruct`, approximate linearly ordered hypergraph colouring `loStruct` (`ex:lo`),
  the integer 1-in-3 structure `intOneInThreeStruct` together with `no_hom_intOneInThree_lo`
  (`main.tex:257`), the Approximate 1-in-3 SAT Conjecture (`main.tex:253-255`), the projection
  characterization of `Pol(LO_2)` (`ex:pollo2`, `main.tex:281-286`), and the `(3n + 1)`-ary
  threshold polymorphism of `(LO_2, H_2)` (`main.tex:287-294`).
-/

public section

namespace Papers.arxiv_2508_14606

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Relational Structures and Homomorphisms -/

/-- A relational structure with relation symbols `Rel`, arities `arity : Rel → ℕ`, and domain `A`.
Each relation symbol `r` is interpreted as a subset of `Fin (arity r) → A`. -/
@[ext]
structure RelStruct (Rel : Type*) (arity : Rel → ℕ) (A : Type*) where
  /-- The interpretation of each relation symbol as a set of `arity r`-tuples over `A`. -/
  rel : ∀ r : Rel, Set (Fin (arity r) → A)

namespace RelStruct

variable {Rel : Type*} {arity : Rel → ℕ} {A B C : Type*}

/-- A homomorphism between similar relational structures `𝒜` and `ℬ` is a map `A → B` preserving
every relation component-wise. -/
@[ext]
structure Hom (𝒜 : RelStruct Rel arity A) (ℬ : RelStruct Rel arity B) where
  /-- The underlying function on domains. -/
  toFun : A → B
  /-- Preservation of every relation component-wise. -/
  map_rel' : ∀ (r : Rel) (x : Fin (arity r) → A), x ∈ 𝒜.rel r → (toFun ∘ x) ∈ ℬ.rel r

instance {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B} :
    FunLike (Hom 𝒜 ℬ) A B where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Homomorphisms preserve every relation component-wise. -/
theorem Hom.map_rel {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    (f : Hom 𝒜 ℬ) (r : Rel) {x : Fin (arity r) → A} (hx : x ∈ 𝒜.rel r) :
    (f ∘ x) ∈ ℬ.rel r :=
  f.map_rel' r x hx

/-- The identity homomorphism on a relational structure. -/
def Hom.id (𝒜 : RelStruct Rel arity A) : Hom 𝒜 𝒜 where
  toFun := _root_.id
  map_rel' _ _ hx := hx

/-- Evaluation of the identity homomorphism. -/
@[simp]
theorem Hom.id_apply (𝒜 : RelStruct Rel arity A) (a : A) : Hom.id 𝒜 a = a := by
  exact rfl

/-- Composition of homomorphisms between similar relational structures. -/
def Hom.comp {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (g : Hom ℬ 𝒞) (f : Hom 𝒜 ℬ) : Hom 𝒜 𝒞 where
  toFun := g ∘ f
  map_rel' r _ hx := g.map_rel r (f.map_rel r hx)

/-- Evaluation of composed homomorphisms. -/
@[simp]
theorem Hom.comp_apply {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (g : Hom ℬ 𝒞) (f : Hom 𝒜 ℬ) (a : A) :
    (g.comp f) a = g (f a) := by
  exact rfl

/-- `HasHom 𝒜 ℬ` expresses the existence of a homomorphism `𝒜 → ℬ`. -/
@[expose]
def HasHom (𝒜 : RelStruct Rel arity A) (ℬ : RelStruct Rel arity B) : Prop :=
  Nonempty (Hom 𝒜 ℬ)

/-- Reflexivity of homomorphism existence. -/
theorem HasHom.refl (𝒜 : RelStruct Rel arity A) : HasHom 𝒜 𝒜 :=
  ⟨Hom.id 𝒜⟩

/-- Transitivity of homomorphism existence. -/
theorem HasHom.trans {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (h₁ : HasHom 𝒜 ℬ) (h₂ : HasHom ℬ 𝒞) : HasHom 𝒜 𝒞 :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

end RelStruct

/-! ### PCSP Templates and Decision Promise Problems -/

/-- A PCSP template is a pair `(left, right)` of similar relational structures with a homomorphism
`left → right` (Definition at `main.tex:208-210`). -/
@[ext]
structure PCSPTemplate (Rel : Type*) (arity : Rel → ℕ) (A B : Type*) where
  /-- The promise (stronger) structure `A`. -/
  left : RelStruct Rel arity A
  /-- The target (weaker) structure `B`. -/
  right : RelStruct Rel arity B
  /-- Existence of a homomorphism `left → right`. -/
  hom : RelStruct.HasHom left right

/-- The relational structure on `ℕ` induced by a finite `CSP Rel ℕ` constraint list. -/
@[expose]
def cspToRelStruct {Rel : Type*} (arity : Rel → ℕ) (F : CSP Rel ℕ) :
    RelStruct Rel arity ℕ where
  rel r := {t | ∃ c ∈ F, ∃ (_ : c.rel = r) (hl : c.scope.length = arity r),
    ∀ i : Fin (arity r), t i = c.scope[i.1]'(hl.symm ▸ i.2)}

/-- Characterization of homomorphisms from a well-formed `CSP Rel ℕ` instance to a relational
structure `𝒜`. -/
theorem hasHom_cspToRelStruct_iff {Rel A : Type*} {arity : Rel → ℕ} {F : CSP Rel ℕ}
    (hF : F.WellFormed arity) {𝒜 : RelStruct Rel arity A} :
    RelStruct.HasHom (cspToRelStruct arity F) 𝒜 ↔
      ∃ h : ℕ → A, ∀ c (hc : c ∈ F),
        (fun i : Fin (arity c.rel) ↦ h (c.scope[i.1]'((hF c hc).symm ▸ i.2))) ∈ 𝒜.rel c.rel := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f, fun c hc ↦ ?_⟩
    have hl : c.scope.length = arity c.rel := hF c hc
    have hmem : (fun i : Fin (arity c.rel) ↦ c.scope[i.1]'(hl.symm ▸ i.2)) ∈
        (cspToRelStruct arity F).rel c.rel :=
      ⟨c, hc, rfl, hl, fun _ ↦ rfl⟩
    exact f.map_rel c.rel hmem
  · rintro ⟨h, hh⟩
    refine ⟨⟨h, fun r x hx ↦ ?_⟩⟩
    rcases hx with ⟨c, hc, rfl, hl, hxt⟩
    have heq : (h ∘ x) = fun i : Fin (arity c.rel) ↦ h (c.scope[i.1]'((hF c hc).symm ▸ i.2)) := by
      funext i
      simp only [Function.comp_apply, hxt i]
    rw [heq]
    exact hh c hc

/-- The decision version of `PCSP(A, B)` as a `Cslib.Complexity.PromiseProblem` over `CSP Rel ℕ`:
yes-instances are well-formed instances admitting a homomorphism to `T.left`, and no-instances are
well-formed instances admitting no homomorphism to `T.right` (`main.tex:211`). -/
@[expose]
def pcspProblem {Rel A B : Type*} {arity : Rel → ℕ} (T : PCSPTemplate Rel arity A B) :
    PromiseProblem (CSP Rel ℕ) where
  yes := {F | F.WellFormed arity ∧ RelStruct.HasHom (cspToRelStruct arity F) T.left}
  no := {F | F.WellFormed arity ∧ ¬ RelStruct.HasHom (cspToRelStruct arity F) T.right}
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦ hno.2 (hyes.2.trans T.hom)

/-- Membership characterization for yes-instances of `pcspProblem`. -/
theorem mem_yes_pcspProblem_iff {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (pcspProblem T).yes ↔
      F.WellFormed arity ∧ RelStruct.HasHom (cspToRelStruct arity F) T.left :=
  Iff.rfl

/-- Membership characterization for no-instances of `pcspProblem`. -/
theorem mem_no_pcspProblem_iff {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (pcspProblem T).no ↔
      F.WellFormed arity ∧ ¬ RelStruct.HasHom (cspToRelStruct arity F) T.right :=
  Iff.rfl

/-! ### Polymorphisms, Minions, and Chains of Minors -/

/-- An `n`-ary polymorphism of a PCSP template `(A, B)` is a function `A^n → B` such that for
every relation symbol `r` and every `arity r × n` matrix whose columns lie in `A.rel r`, applying
`f` row-wise yields a tuple in `B.rel r` (Definition at `main.tex:272-275`). -/
@[ext]
structure Polymorphism {Rel A B : Type*} {arity : Rel → ℕ}
    (T : PCSPTemplate Rel arity A B) (n : ℕ) where
  /-- The underlying `n`-ary operation `A^n → B`. -/
  toFun : (Fin n → A) → B
  /-- Preservation of every relation column-to-row. -/
  map_rel' : ∀ (r : Rel) (M : Fin (arity r) → Fin n → A),
    (∀ j : Fin n, (fun i ↦ M i j) ∈ T.left.rel r) →
    (fun i ↦ toFun (M i)) ∈ T.right.rel r

instance {Rel A B : Type*} {arity : Rel → ℕ} {T : PCSPTemplate Rel arity A B} {n : ℕ} :
    FunLike (Polymorphism T n) (Fin n → A) B where
  coe := Polymorphism.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Polymorphisms preserve every relation column-to-row. -/
theorem Polymorphism.map_rel {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n : ℕ} (f : Polymorphism T n)
    (r : Rel) (M : Fin (arity r) → Fin n → A)
    (hM : ∀ j : Fin n, (fun i ↦ M i j) ∈ T.left.rel r) :
    (fun i ↦ f (M i)) ∈ T.right.rel r :=
  f.map_rel' r M hM

/-- The `π`-minor `f^π` of a function `f : (Fin n → A) → B` along `π : Fin n → Fin m`
(Definition at `main.tex:297-305`). -/
@[expose]
def minorFn {A B : Type*} {n m : ℕ} (f : (Fin n → A) → B) (π : Fin n → Fin m) :
    (Fin m → A) → B :=
  fun a ↦ f (fun i ↦ a (π i))

/-- Taking a minor of a polymorphism yields a polymorphism (`Pol(A, B)` is a function minion,
`main.tex:307-308`). -/
def Polymorphism.minor {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) : Polymorphism T m where
  toFun := minorFn f π
  map_rel' r M hM := f.map_rel r (fun i j ↦ M i (π j)) (fun j ↦ hM (π j))

/-- Evaluation of a minor polymorphism. -/
@[simp]
theorem Polymorphism.minor_apply {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) (a : Fin m → A) :
    f.minor π a = f (fun i ↦ a (π i)) := by
  exact rfl

/-- Minor formation respects identity maps. -/
@[simp]
theorem Polymorphism.minor_id {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n : ℕ} (f : Polymorphism T n) :
    f.minor id = f := by
  ext a
  exact rfl

/-- Minor formation is functorial with respect to composition of minor maps. -/
@[simp]
theorem Polymorphism.minor_comp {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m p : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) (σ : Fin m → Fin p) :
    (f.minor π).minor σ = f.minor (σ ∘ π) := by
  ext a
  exact rfl

/-- A set of finitary functions from `A` to `B` is a function minion if it is closed under taking
minors (Definition at `main.tex:304`). -/
@[expose]
def IsMinion {A B : Type*} (ℳ : ∀ n : ℕ, Set ((Fin n → A) → B)) : Prop :=
  ∀ {n m : ℕ} {f : (Fin n → A) → B}, f ∈ ℳ n → ∀ π : Fin n → Fin m, minorFn f π ∈ ℳ m

/-- The set of all polymorphisms of a PCSP template forms a function minion (`main.tex:307-308`). -/
theorem isMinion_pol {Rel A B : Type*} {arity : Rel → ℕ} (T : PCSPTemplate Rel arity A B) :
    IsMinion (fun n ↦ {f : (Fin n → A) → B | ∃ p : Polymorphism T n, p.toFun = f}) := by
  rintro n m f ⟨p, rfl⟩ π
  exact ⟨p.minor π, rfl⟩

/-- Any homomorphism `φ : A → B` induces `n`-ary dictator/projection-like polymorphisms
`x ↦ φ (x i)` (`main.tex:277-279`). -/
def Polymorphism.ofHom {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} (φ : RelStruct.Hom T.left T.right)
    {n : ℕ} (i : Fin n) : Polymorphism T n where
  toFun a := φ (a i)
  map_rel' r _ hM := φ.map_rel r (hM i)

/-- Evaluation of `Polymorphism.ofHom`. -/
@[simp]
theorem Polymorphism.ofHom_apply {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} (φ : RelStruct.Hom T.left T.right)
    {n : ℕ} (i : Fin n) (a : Fin n → A) :
    Polymorphism.ofHom φ i a = φ (a i) := by
  exact rfl

/-- A chain of minors of length `l` in `Pol(A, B)` is a sequence of `l` polymorphisms `f_0, ...,
f_{l-1}` together with minor maps `π_i : Fin (arity i) → Fin (arity (i + 1))` such that
`(f_i)^{π_i} = f_{i+1}` (`main.tex:311`). -/
structure MinorChain {Rel A B : Type*} {arity : Rel → ℕ}
    (T : PCSPTemplate Rel arity A B) (l : ℕ) where
  /-- The arity of the `i`-th polymorphism in the chain. -/
  ar : Fin l → ℕ
  /-- The `i`-th polymorphism in the chain. -/
  pol : ∀ i : Fin l, Polymorphism T (ar i)
  /-- The minor map from step `i` to step `i + 1`. -/
  map : ∀ (i : ℕ) (hi : i + 1 < l), Fin (ar ⟨i, Nat.lt_of_succ_lt hi⟩) → Fin (ar ⟨i + 1, hi⟩)
  /-- Each step is the minor of the previous polymorphism along `map`. -/
  isMinor : ∀ (i : ℕ) (hi : i + 1 < l),
    (pol ⟨i, Nat.lt_of_succ_lt hi⟩).minor (map i hi) = pol ⟨i + 1, hi⟩

/-- Composed minor map `π_{i, j} : Fin (ar i) → Fin (ar j)` along a `MinorChain` for `i ≤ j`. -/
def MinorChain.compMap {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l) :
    ∀ {i j : Fin l}, i ≤ j → Fin (c.ar i) → Fin (c.ar j)
  | ⟨i, hi⟩, ⟨j, hj⟩, hij =>
    if h : i = j then
      fun x ↦ x.cast (by subst h; rfl)
    else
      have hlt : i < j := lt_of_le_of_ne hij h
      have hsucc : i + 1 < l := lt_of_le_of_lt hlt hj
      c.compMap (i := ⟨i + 1, hsucc⟩) (j := ⟨j, hj⟩) hlt ∘ c.map i hsucc
termination_by i j _ => j.1 - i.1

/-- `compMap` on equal indices is the identity. -/
@[simp]
theorem MinorChain.compMap_refl {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l) (i : Fin l) :
    c.compMap (le_refl i) = id := by
  funext x
  cases i with
  | mk i hi =>
    rw [MinorChain.compMap]
    simp

/-- `compMap` unfolds one step from the left when `i < j`. -/
theorem MinorChain.compMap_step {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j : Fin l} (hij : i < j) :
    c.compMap hij.le =
      c.compMap (i := ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩) (j := j) hij ∘
        c.map i.1 (lt_of_le_of_lt hij j.2) := by
  cases i with
  | mk i hi =>
    cases j with
    | mk j hj =>
      have hne : i ≠ j := ne_of_lt hij
      conv_lhs => rw [MinorChain.compMap]
      simp [hne]

/-- `compMap` satisfies transitivity `π_{j, k} ∘ π_{i, j} = π_{i, k}`. -/
theorem MinorChain.compMap_trans {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j k : Fin l} (hij : i ≤ j) (hjk : j ≤ k) :
    c.compMap hjk ∘ c.compMap hij = c.compMap (hij.trans hjk) := by
  obtain ⟨d, hd⟩ : ∃ d, j.1 - i.1 = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hlt' : i < k := lt_of_lt_of_le hlt hjk
    rw [c.compMap_step hlt, c.compMap_step hlt', ← Function.comp_assoc]
    congr 1
    exact ih (i := ⟨i.1 + 1, lt_of_le_of_lt hlt j.2⟩) hlt (by simp; omega)

/-- The `j`-th polymorphism in a chain is the `compMap`-minor of the `i`-th polymorphism. -/
theorem MinorChain.pol_minor_compMap {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j : Fin l} (hij : i ≤ j) :
    (c.pol i).minor (c.compMap hij) = c.pol j := by
  obtain ⟨d, hd⟩ : ∃ d, j.1 - i.1 = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hsucc : i.1 + 1 < l := lt_of_le_of_lt hlt j.2
    rw [c.compMap_step hlt, ← Polymorphism.minor_comp, c.isMinor i.1 hsucc]
    exact ih (i := ⟨i.1 + 1, hsucc⟩) hlt (by simp; omega)

/-! ### Section 2.1 Examples: Cliques, NAE, Linearly Ordered Colouring, and `Z` -/

/-- The single-relation arity map for undirected graphs (binary relation). -/
abbrev binaryArity : Unit → ℕ := fun _ ↦ 2

/-- The single-relation arity map for 3-uniform hypergraphs (ternary relation). -/
abbrev ternaryArity : Unit → ℕ := fun _ ↦ 3

/-- The `k`-clique relational structure `K_k = (Fin k; ≠)` (Example at `main.tex:213-215`). -/
@[expose]
def cliqueStruct (k : ℕ) : RelStruct Unit binaryArity (Fin k) where
  rel _ := {t | t 0 ≠ t 1}

/-- The `k`-clique PCSP template `(K_k, K_l)` for `k ≤ l`. -/
def cliqueTemplate {k l : ℕ} (hkl : k ≤ l) : PCSPTemplate Unit binaryArity (Fin k) (Fin l) where
  left := cliqueStruct k
  right := cliqueStruct l
  hom := ⟨⟨Fin.castLE hkl, fun _ _ hx h ↦ hx (Fin.castLE_injective hkl h)⟩⟩

/-- The not-all-equal ternary relation `NAE_k` on `Fin k` (Example at `main.tex:216-224`). -/
@[expose]
def naeRel (k : ℕ) : Set (Fin 3 → Fin k) :=
  {t | ¬ (t 0 = t 1 ∧ t 1 = t 2)}

/-- The hypergraph `k`-colouring relational structure `H_k = (Fin k; NAE_k)`. -/
@[expose]
def naeStruct (k : ℕ) : RelStruct Unit ternaryArity (Fin k) where
  rel _ := naeRel k

/-- The linearly ordered (unique-maximum) ternary relation `LO_k` on `Fin k`
(Example `ex:lo`, `main.tex:226-236`). -/
@[expose]
def loRel (k : ℕ) : Set (Fin 3 → Fin k) :=
  {t | ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → t j < t i}

/-- The linearly ordered hypergraph `k`-colouring relational structure `LO_k = (Fin k; LO_k)`. -/
@[expose]
def loStruct (k : ℕ) : RelStruct Unit ternaryArity (Fin k) where
  rel _ := loRel k

/-- `LO_k` is a subrelation of `NAE_k` (`main.tex:229`). -/
theorem loRel_subset_naeRel (k : ℕ) : loRel k ⊆ naeRel k := by
  rintro t ⟨i, hi⟩ ⟨h01, h12⟩
  fin_cases i
  · exact (hi 1 (by decide)).ne h01.symm
  · exact (hi 0 (by decide)).ne h01
  · exact (hi 1 (by decide)).ne h12

/-- `LO_k` is symmetric (invariant under all permutations of `Fin 3`). -/
theorem loRel_perm {k : ℕ} {t : Fin 3 → Fin k} (ht : t ∈ loRel k) (σ : Equiv.Perm (Fin 3)) :
    (t ∘ σ) ∈ loRel k := by
  obtain ⟨i, hi⟩ := ht
  refine ⟨σ.symm i, fun j hj ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact hi (σ j) fun h ↦ hj (σ.injective (by simpa using h))

/-- Explicit characterization of `LO_2` as `{(1,0,0), (0,1,0), (0,0,1)}` (`main.tex:234`). -/
theorem mem_loRel_two_iff (t : Fin 3 → Fin 2) :
    t ∈ loRel 2 ↔
      (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0) ∨
      (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0) ∨
      (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1) := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h1 : (t 1).1 < (t 0).1 := hi 1 (by decide)
      have h2 : (t 2).1 < (t 0).1 := hi 2 (by decide)
      left; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · have h0 : (t 0).1 < (t 1).1 := hi 0 (by decide)
      have h2 : (t 2).1 < (t 1).1 := hi 2 (by decide)
      right; left; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · have h0 : (t 0).1 < (t 2).1 := hi 0 (by decide)
      have h1 : (t 1).1 < (t 2).1 := hi 1 (by decide)
      right; right; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨2, fun j hj ↦ by fin_cases j <;> simp_all⟩

/-- Explicit characterization of `LO_3` (`main.tex:234`). -/
theorem mem_loRel_three_iff (t : Fin 3 → Fin 3) :
    t ∈ loRel 3 ↔
      (t 0 = 2 ∧ t 1 ≠ 2 ∧ t 2 ≠ 2) ∨
      (t 1 = 2 ∧ t 0 ≠ 2 ∧ t 2 ≠ 2) ∨
      (t 2 = 2 ∧ t 0 ≠ 2 ∧ t 1 ≠ 2) ∨
      (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0) ∨
      (t 1 = 1 ∧ t 0 = 0 ∧ t 2 = 0) ∨
      (t 2 = 1 ∧ t 0 = 0 ∧ t 1 = 0) := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h1 : (t 1).1 < (t 0).1 := hi 1 (by decide)
      have h2 : (t 2).1 < (t 0).1 := hi 2 (by decide)
      have ht0 : (t 0).1 = 1 ∨ (t 0).1 = 2 := by omega
      rcases ht0 with h | h
      · right; right; right; left
        exact ⟨Fin.ext h, Fin.ext (by omega), Fin.ext (by omega)⟩
      · left
        exact ⟨Fin.ext h, fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega,
          fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega⟩
    · have h0 : (t 0).1 < (t 1).1 := hi 0 (by decide)
      have h2 : (t 2).1 < (t 1).1 := hi 2 (by decide)
      have ht1 : (t 1).1 = 1 ∨ (t 1).1 = 2 := by omega
      rcases ht1 with h | h
      · right; right; right; right; left
        exact ⟨Fin.ext h, Fin.ext (by omega), Fin.ext (by omega)⟩
      · right; left
        exact ⟨Fin.ext h, fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega,
          fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega⟩
    · have h0 : (t 0).1 < (t 2).1 := hi 0 (by decide)
      have h1 : (t 1).1 < (t 2).1 := hi 1 (by decide)
      have ht2 : (t 2).1 = 1 ∨ (t 2).1 = 2 := by omega
      rcases ht2 with h | h
      · right; right; right; right; right
        exact ⟨Fin.ext h, Fin.ext (by omega), Fin.ext (by omega)⟩
      · right; right; left
        exact ⟨Fin.ext h, fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega,
          fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩ |
      ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩)
    · refine ⟨0, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all <;> omega
    · refine ⟨1, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all <;> omega
    · refine ⟨2, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all <;> omega
    · refine ⟨0, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
    · refine ⟨1, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
    · refine ⟨2, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all

/-- Inclusion `Fin.castLE` is a homomorphism `LO_k → LO_l` for `k ≤ l`. -/
@[expose]
def loHomOfLe {k l : ℕ} (hkl : k ≤ l) : RelStruct.Hom (loStruct k) (loStruct l) where
  toFun := Fin.castLE hkl
  map_rel' _ _ := fun ⟨i, hi⟩ ↦ ⟨i, fun j hj ↦ hi j hj⟩

/-- The approximate linearly ordered hypergraph colouring PCSP template `(LO_k, LO_l)` for
`k ≤ l` (`ex:lo`, `main.tex:226-236`). -/
@[expose]
def loTemplate {k l : ℕ} (hkl : k ≤ l) : PCSPTemplate Unit ternaryArity (Fin k) (Fin l) where
  left := loStruct k
  right := loStruct l
  hom := ⟨loHomOfLe hkl⟩

/-- The template `(LO_2, H_2)` for approximating 1-in-3 SAT by NAE SAT (`main.tex:287-294`). -/
def lo2Nae2Template : PCSPTemplate Unit ternaryArity (Fin 2) (Fin 2) where
  left := loStruct 2
  right := naeStruct 2
  hom := ⟨⟨id, fun _ _ hx ↦ loRel_subset_naeRel 2 hx⟩⟩

/-- The infinite structure `Z = (ℤ; {(x, y, z) | x + y + z = 1})` (`main.tex:244`). -/
@[expose]
def intOneInThreeStruct : RelStruct Unit ternaryArity ℤ where
  rel _ := {t | t 0 + t 1 + t 2 = 1}

/-- The natural inclusion `{0, 1} ↪ ℤ` is a homomorphism `LO_2 → Z` (`main.tex:244`). -/
theorem hasHom_lo2_intOneInThree : RelStruct.HasHom (loStruct 2) intOneInThreeStruct := by
  refine ⟨⟨fun a ↦ (a.1 : ℤ), fun _ t ht ↦ ?_⟩⟩
  change (t 0).1 + (t 1).1 + (t 2).1 = (1 : ℤ)
  rcases (mem_loRel_two_iff t).mp ht with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    simp [h0, h1, h2]

/-- There is no homomorphism `Z → LO_k` for any `k` (`main.tex:257`): iterating `a ↦ 1 - 2a` on
triples `(a, a, 1 - 2a)` forces a strictly increasing sequence in `Fin k`. -/
theorem not_hasHom_intOneInThree_lo (k : ℕ) :
    ¬ RelStruct.HasHom intOneInThreeStruct (loStruct k) := by
  rintro ⟨φ⟩
  have hstep : ∀ a : ℤ, φ a < φ (1 - 2 * a) := by
    intro a
    let t : Fin 3 → ℤ := ![a, a, 1 - 2 * a]
    have ht : t ∈ intOneInThreeStruct.rel () := by
      change t 0 + t 1 + t 2 = 1
      dsimp [t]; omega
    obtain ⟨i, hi⟩ := φ.map_rel () ht
    fin_cases i
    · exact absurd rfl (hi 1 (by decide)).ne
    · exact absurd rfl (hi 0 (by decide)).ne
    · simpa [t, Function.comp_apply] using hi 0 (by decide)
  let seq : ℕ → ℤ := fun n ↦ (fun a ↦ 1 - 2 * a)^[n] 0
  have hinc : ∀ n : ℕ, n ≤ (φ (seq n)).1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : φ (seq n) < φ (seq (n + 1)) := by
        simpa [seq, Function.iterate_succ_apply'] using hstep (seq n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  exact absurd (hinc k) (not_le_of_gt (φ (seq k)).2)

/-- The Approximate 1-in-3 SAT Conjecture (Conjecture at `main.tex:253-255`): for every finite
ternary relational structure `ℬ` with a homomorphism `LO_2 → ℬ`, either `Z → ℬ` (and
`PCSP(LO_2, ℬ)` is in `PromiseP`) or `PCSP(LO_2, ℬ)` is `NP`-hard. -/
def ApproximateOneInThreeSATConjecture : Prop :=
  ∀ (B : Type) [Fintype B] (ℬ : RelStruct Unit ternaryArity B)
    (h : RelStruct.HasHom (loStruct 2) ℬ),
    let T : PCSPTemplate Unit ternaryArity (Fin 2) B := ⟨loStruct 2, ℬ, h⟩
    (RelStruct.HasHom intOneInThreeStruct ℬ ∧ pcspProblem T ∈ PromiseP (encCSP encUnit encNat)) ∨
      PromiseProblem.NPHard (encCSP encUnit encNat) (pcspProblem T)

/-! ### Example `ex:pollo2`: Every Polymorphism of `LO_2` is a Projection -/

/-- Characteristic indicator `Fin n → Fin 2` of a subset `S : Finset (Fin n)`. -/
@[expose]
def subsetToTuple {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- `subsetToTuple S i = 1` when `i ∈ S`. -/
@[simp]
theorem subsetToTuple_apply_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    subsetToTuple S i = 1 := by
  simp [subsetToTuple, hi]

/-- `subsetToTuple S i = 0` when `i ∉ S`. -/
@[simp]
theorem subsetToTuple_apply_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    subsetToTuple S i = 0 := by
  simp [subsetToTuple, hi]

/-- Support subset of a Boolean tuple `a : Fin n → Fin 2`. -/
@[expose]
def tupleToSubset {n : ℕ} (a : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = 1

/-- Membership characterization for `tupleToSubset`. -/
@[simp]
theorem mem_tupleToSubset {n : ℕ} {a : Fin n → Fin 2} {i : Fin n} :
    i ∈ tupleToSubset a ↔ a i = 1 := by
  simp [tupleToSubset]

/-- `tupleToSubset` is left-inverse to `subsetToTuple`. -/
@[simp]
theorem tupleToSubset_subsetToTuple {n : ℕ} (S : Finset (Fin n)) :
    tupleToSubset (subsetToTuple S) = S := by
  ext i
  simp [tupleToSubset, subsetToTuple]

/-- `subsetToTuple` is left-inverse to `tupleToSubset`. -/
@[simp]
theorem subsetToTuple_tupleToSubset {n : ℕ} (a : Fin n → Fin 2) :
    subsetToTuple (tupleToSubset a) = a := by
  funext i
  simp only [subsetToTuple, tupleToSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · have : (a i).1 < 2 := (a i).2
    have : (a i).1 ≠ 1 := fun h1 ↦ h (Fin.ext h1)
    exact Fin.ext (by omega)

/-- A triple `(X, Y, Z)` of subsets of `Fin n` is a 3-partition of `Fin n` if they are pairwise
disjoint and cover `Finset.univ`. -/
@[expose]
def IsPartition3 {n : ℕ} (X Y Z : Finset (Fin n)) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ

/-- Equivalence between `LO_2` matrix columns and 3-partitions of `Fin n`. -/
theorem partition3_to_lo2_matrix {n : ℕ} {X Y Z : Finset (Fin n)} (hP : IsPartition3 X Y Z)
    (j : Fin n) :
    (fun i : Fin 3 ↦ ![subsetToTuple X, subsetToTuple Y, subsetToTuple Z] i j) ∈ loRel 2 := by
  rcases hP with ⟨hXY, hXZ, hYZ, hcov⟩
  rw [mem_loRel_two_iff]
  have hj : j ∈ X ∪ Y ∪ Z := by rw [hcov]; exact Finset.mem_univ j
  simp only [Finset.mem_union] at hj
  rcases hj with (hjX | hjY) | hjZ
  · have hY : j ∉ Y := Finset.disjoint_left.mp hXY hjX
    have hZ : j ∉ Z := Finset.disjoint_left.mp hXZ hjX
    left; simp [subsetToTuple, hjX, hY, hZ]
  · have hX : j ∉ X := Finset.disjoint_right.mp hXY hjY
    have hZ : j ∉ Z := Finset.disjoint_left.mp hYZ hjY
    right; left; simp [subsetToTuple, hX, hjY, hZ]
  · have hX : j ∉ X := Finset.disjoint_right.mp hXZ hjZ
    have hY : j ∉ Y := Finset.disjoint_right.mp hYZ hjZ
    right; right; simp [subsetToTuple, hX, hY, hjZ]

/-- Every polymorphism of `LO_2` is a projection (Example `ex:pollo2`, `main.tex:281-286`). -/
theorem pol_lo2_eq_projection {n : ℕ} (f : Polymorphism (loTemplate (le_refl 2)) n) :
    ∃ t : Fin n, ∀ a : Fin n → Fin 2, f a = a t := by
  let g : Finset (Fin n) → Fin 2 := fun S ↦ f (subsetToTuple S)
  have hpart : ∀ X Y Z : Finset (Fin n), IsPartition3 X Y Z →
      (g X = 1 ∧ g Y = 0 ∧ g Z = 0) ∨
      (g X = 0 ∧ g Y = 1 ∧ g Z = 0) ∨
      (g X = 0 ∧ g Y = 0 ∧ g Z = 1) := by
    intro X Y Z hP
    have h := f.map_rel () ![subsetToTuple X, subsetToTuple Y, subsetToTuple Z]
      (partition3_to_lo2_matrix hP)
    exact (mem_loRel_two_iff _).mp h
  have hempty : g ∅ = 0 ∧ g Finset.univ = 1 := by
    have h := hpart ∅ ∅ Finset.univ ⟨by simp, by simp, by simp, by simp⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact ⟨h1, h3⟩
  have hcompl : ∀ S : Finset (Fin n), g S = 1 ↔ g Sᶜ = 0 := by
    intro S
    have h := hpart S Sᶜ ∅ ⟨disjoint_compl_right, by simp, by simp, by simp⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h' ↦ absurd (h1.symm.trans h') (by decide),
        fun h' ↦ absurd (h2.symm.trans h') (by decide)⟩
    · exact absurd (hempty.1.symm.trans h3) (by decide)
  have hunion : ∀ {A B : Finset (Fin n)}, Disjoint A B →
      (g (A ∪ B) = 1 ↔ g A = 1 ∨ g B = 1) := by
    intro A B hAB
    have h := hpart A B (A ∪ B)ᶜ ⟨hAB, disjoint_compl_right.mono_left Finset.subset_union_left,
      disjoint_compl_right.mono_left Finset.subset_union_right, sup_compl_eq_top⟩
    rw [hcompl (A ∪ B)]
    rcases h with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
    · exact ⟨fun _ ↦ Or.inl hA, fun _ ↦ hC⟩
    · exact ⟨fun _ ↦ Or.inr hB, fun _ ↦ hC⟩
    · refine ⟨fun h0 ↦ absurd (hC.symm.trans h0) (by decide), ?_⟩
      rintro (h1 | h1)
      · exact absurd (hA.symm.trans h1) (by decide)
      · exact absurd (hB.symm.trans h1) (by decide)
  have hdisj_one : ∀ {A B : Finset (Fin n)}, Disjoint A B → g A = 1 → g B = 1 → False := by
    intro A B hAB hA hB
    have h := hpart A B (A ∪ B)ᶜ ⟨hAB, disjoint_compl_right.mono_left Finset.subset_union_left,
      disjoint_compl_right.mono_left Finset.subset_union_right, sup_compl_eq_top⟩
    rcases h with ⟨_, hB', _⟩ | ⟨hA', _, _⟩ | ⟨hA', _, _⟩
    · exact absurd (hB.symm.trans hB') (by decide)
    · exact absurd (hA.symm.trans hA') (by decide)
    · exact absurd (hA.symm.trans hA') (by decide)
  have hmem_iff : ∀ S : Finset (Fin n), g S = 1 ↔ ∃ i ∈ S, g {i} = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hempty.1]
    | @insert a S ha ih =>
      rw [← Finset.singleton_union, hunion (Finset.disjoint_singleton_left.mpr ha), ih]
      simp
  obtain ⟨t, -, ht⟩ := (hmem_iff Finset.univ).mp hempty.2
  refine ⟨t, fun a ↦ ?_⟩
  have hfa : f a = g (tupleToSubset a) := by
    change f a = f (subsetToTuple (tupleToSubset a))
    rw [subsetToTuple_tupleToSubset]
  rw [hfa]
  by_cases hat : a t = 1
  · rw [hat]
    exact (hmem_iff _).mpr ⟨t, by simp [tupleToSubset, hat], ht⟩
  · have hat0 : a t = 0 := by
      have : (a t).1 < 2 := (a t).2
      have : (a t).1 ≠ 1 := fun h1 ↦ hat (Fin.ext h1)
      exact Fin.ext (by omega)
    rw [hat0]
    by_contra hne
    have h1 : g (tupleToSubset a) = 1 := by
      have : (g (tupleToSubset a)).1 < 2 := (g (tupleToSubset a)).2
      have : (g (tupleToSubset a)).1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      exact Fin.ext (by omega)
    obtain ⟨u, hu, hgu⟩ := (hmem_iff _).mp h1
    have hut : u ≠ t := by
      intro h; subst h
      simp [tupleToSubset, hat0] at hu
    exact hdisj_one (Finset.disjoint_singleton.mpr hut) hgu ht

/-! ### Example at `main.tex:287-294`: `(3n + 1)`-ary Threshold Polymorphism of `(LO_2, H_2)` -/

/-- The `(3n + 1)`-ary threshold polymorphism of `(LO_2, H_2)` that outputs `1` iff at least `n + 1`
coordinates equal `1` (Example at `main.tex:287-294`). -/
def lo2Nae2ThresholdPol (n : ℕ) : Polymorphism lo2Nae2Template (3 * n + 1) where
  toFun a := if n + 1 ≤ (Finset.univ.filter fun j ↦ a j = 1).card then 1 else 0
  map_rel' _ M hM := by
    change ¬ (_ = _ ∧ _ = _)
    have hsum : ∑ i : Fin 3, (Finset.univ.filter fun j : Fin (3 * n + 1) ↦ M i j = 1).card =
        3 * n + 1 := by
      have hcard : ∀ j : Fin (3 * n + 1),
          (Finset.univ.filter fun i : Fin 3 ↦ M i j = 1).card = 1 := by
        intro j
        rcases (mem_loRel_two_iff _).mp (hM j) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · have : (Finset.univ.filter fun i : Fin 3 ↦ M i j = 1) = {0} := by
            ext i; fin_cases i <;> simp [h0, h1, h2]
          simp [this]
        · have : (Finset.univ.filter fun i : Fin 3 ↦ M i j = 1) = {1} := by
            ext i; fin_cases i <;> simp [h0, h1, h2]
          simp [this]
        · have : (Finset.univ.filter fun i : Fin 3 ↦ M i j = 1) = {2} := by
            ext i; fin_cases i <;> simp [h0, h1, h2]
          simp [this]
      calc ∑ i : Fin 3, (Finset.univ.filter fun j : Fin (3 * n + 1) ↦ M i j = 1).card
          = ∑ i : Fin 3, ∑ j : Fin (3 * n + 1), if M i j = 1 then 1 else 0 := by
            simp only [Finset.card_filter]
        _ = ∑ j : Fin (3 * n + 1), ∑ i : Fin 3, if M i j = 1 then 1 else 0 := Finset.sum_comm
        _ = ∑ j : Fin (3 * n + 1), 1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.card_filter, hcard j]
        _ = 3 * n + 1 := by simp
    rw [Fin.sum_univ_three] at hsum
    rintro ⟨h01, h12⟩
    dsimp only at h01 h12
    split_ifs at h01 h12 with c0 c1 c2 <;> omega

end Papers.arxiv_2508_14606
