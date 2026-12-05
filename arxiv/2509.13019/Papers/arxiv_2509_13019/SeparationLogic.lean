module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fort, David Nowak, Vlad Rusu,
   "Pleasant Imperative Program Proofs with GallinaC", arXiv:2509.13019,
   https://arxiv.org/abs/2509.13019, DOI: https://doi.org/10.4204/EPTCS.427.2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13019.MemoryModel

/-!
# GallinaC Shallow Separation Logic and Hoare Logic

Formalization of Section 4 (`sec:seplog`, `fig:seplog/shallow`, `main.tex:330-426`) of
Frédéric Fort, David Nowak, and Vlad Rusu, *Pleasant Imperative Program Proofs with GallinaC*
(`arXiv:2509.13019`, DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `Pred`: state predicates `State → Prop` (`main.tex:346`).
- `star`, `wand`: separating conjunction (`**`) and separating implication (`-*`) directly
  matching `fig:seplog/shallow` (`main.tex:348-360`).
- `emp`, `pure`, `pointsTo`, `blockPointsTo`, `entails`: standard separation-logic assertions.
- `Hoare`: partial-correctness and crash-freedom Hoare triple (`main.tex:336-343, 370-375`).
- `HeapLocal`, `ModifiesVars`, `StoreIndependent`: heap locality and store-modification
  conditions for the Frame Rule (`main.tex:387-391`).

## Main results

- Separation algebra laws: `star_comm`, `star_assoc`, `star_emp_left`, `star_emp_right`,
  `star_mono`, `wand_adj`, `star_wand_mp`.
- Core Hoare rules: `hoare_ret`, `hoare_bind`, `hoare_seq`, `hoare_consequence`, `hoare_if`,
  `hoare_loop`, `hoare_fail`, `hoare_ωSup`, and the unbounded loop rule `hoare_while`.
- Store and heap rules: `hoare_readVar`, `hoare_writeVar`, `hoare_varBind`, `hoare_readPtr`,
  `hoare_writePtr`, `hoare_free`, `hoare_alloc`, `hoare_alloc_frame`.
- `hoare_frame` and `hoare_frame_modVars`: the separation-logic Frame Rule (`main.tex:387-391`),
  together with closure of `HeapLocal` and `ModifiesVars` across all non-allocating GallinaC
  commands including unbounded `whileProg`.
-/

public section

namespace Papers.arxiv_2509_13019

open OmegaCompletePartialOrder

universe u v

/-- Shallow separation-logic state predicate (`main.tex:346`). -/
public abbrev Pred := State → Prop

/-- Entailment between state predicates. -/
public def entails (P Q : Pred) : Prop :=
  ∀ s : State, P s → Q s

/-- Characterization of entailment. -/
theorem entails_iff {P Q : Pred} : entails P Q ↔ ∀ s : State, P s → Q s := Iff.rfl

/-- Separating conjunction `P ** R` (`fig:seplog/shallow`, `main.tex:348-354`): `s` splits into
two substates with the same store as `s` and disjoint heaps partitioning `s.heap`, satisfying `P`
and `R` respectively. -/
public def star (P R : Pred) : Pred :=
  fun s ↦ ∃ s₁ s₂ : State,
    s.store = s₁.store ∧ s.store = s₂.store ∧
    Heap.Partition s.heap s₁.heap s₂.heap ∧
    P s₁ ∧ R s₂

/-- Characterization of separating conjunction `star`. -/
theorem star_iff {P R : Pred} {s : State} :
    star P R s ↔
      ∃ s₁ s₂ : State,
        s.store = s₁.store ∧ s.store = s₂.store ∧
        Heap.Partition s.heap s₁.heap s₂.heap ∧
        P s₁ ∧ R s₂ := Iff.rfl

/-- Separating implication (magic wand) `P -* R` (`fig:seplog/shallow`, `main.tex:356-360`):
whenever `s.heap` is disjointly extended by `s'.heap` with equal store satisfying `P s'`, the
combined state satisfies `R`. -/
public def wand (P R : Pred) : Pred :=
  fun s ↦ ∀ (s' : State) (hp : Heap),
    Heap.Partition hp s.heap s'.heap →
    s'.store = s.store →
    P s' → R ⟨s'.store, hp⟩

/-- Characterization of separating implication `wand`. -/
theorem wand_iff {P R : Pred} {s : State} :
    wand P R s ↔
      ∀ (s' : State) (hp : Heap),
        Heap.Partition hp s.heap s'.heap →
        s'.store = s.store →
        P s' → R ⟨s'.store, hp⟩ := Iff.rfl

/-- Empty-heap assertion `emp`. -/
public def emp : Pred :=
  fun s ↦ s.heap = Heap.empty

/-- Characterization of `emp`. -/
theorem emp_iff {s : State} : emp s ↔ s.heap = Heap.empty := Iff.rfl

/-- Pure proposition embedded on an empty heap. -/
public def pure (φ : Prop) : Pred :=
  fun s ↦ φ ∧ s.heap = Heap.empty

/-- Singleton points-to assertion `p ↦ v` asserting ownership of cell `(b, off)` with value `v`. -/
public def pointsTo (p : Ptr) (v : Val) : Pred :=
  fun s ↦ ∃ b off, p = Ptr.addr b off ∧ s.heap = Heap.singletonCell (b, off) v

/-- Characterization of `pointsTo`. -/
theorem pointsTo_iff {p : Ptr} {v : Val} {s : State} :
    pointsTo p v s ↔ ∃ b off, p = Ptr.addr b off ∧ s.heap = Heap.singletonCell (b, off) v :=
  Iff.rfl

/-- Full allocated block assertion for `alloc n v`: owns block token `b ↦ n` and cells
`(b, 0), ..., (b, n - 1)` all holding `v`, with `p = Ptr.addr b 0`. -/
public def blockPointsTo (p : Ptr) (n : ℕ) (v : Val) : Pred :=
  fun s ↦ ∃ b, p = Ptr.addr b 0 ∧ s.heap = Heap.allocBlock b n v

/-- Store-only predicate asserting that a predicate depends at most on the heap and store
variables outside `vars`. -/
public def StoreIndependent (vars : Set String) (R : Pred) : Prop :=
  ∀ (σ₁ σ₂ : Store) (h : Heap), (∀ x, x ∉ vars → σ₁ x = σ₂ x) → R ⟨σ₁, h⟩ → R ⟨σ₂, h⟩

/-- Every predicate is trivially `StoreIndependent` of the empty set of variables. -/
theorem storeIndependent_empty (R : Pred) : StoreIndependent ∅ R := by
  intro σ₁ σ₂ h hEq hR
  have hst : σ₁ = σ₂ := funext fun x ↦ hEq x (by simp)
  simpa [hst] using hR

/-- Separating conjunction is commutative. -/
theorem star_comm (P Q : Pred) : star P Q = star Q P := by
  funext s
  apply propext
  constructor
  · rintro ⟨s₁, s₂, hst₁, hst₂, hp, hP, hQ⟩
    exact ⟨s₂, s₁, hst₂, hst₁, hp.comm, hQ, hP⟩
  · rintro ⟨s₁, s₂, hst₁, hst₂, hp, hQ, hP⟩
    exact ⟨s₂, s₁, hst₂, hst₁, hp.comm, hP, hQ⟩

/-- Separating conjunction is associative. -/
theorem star_assoc (P Q R : Pred) : star (star P Q) R = star P (star Q R) := by
  funext s
  apply propext
  constructor
  · rintro ⟨s₁₂, s₃, hst₁₂, hst₃, hp₁, ⟨s₁, s₂, hst₁, hst₂, hp₂, hP, hQ⟩, hR⟩
    obtain ⟨h₂₃, hpA, hpB⟩ := Heap.Partition.assoc_left hp₁ hp₂
    exact ⟨s₁, ⟨s.store, h₂₃⟩, hst₁₂.trans hst₁, rfl, hpA, hP,
      ⟨s₂, s₃, hst₁₂.trans hst₂, hst₃, hpB, hQ, hR⟩⟩
  · rintro ⟨s₁, s₂₃, hst₁, hst₂₃, hp₁, hP, ⟨s₂, s₃, hst₂, hst₃, hp₂, hQ, hR⟩⟩
    obtain ⟨h₁₂, hpA, hpB⟩ := Heap.Partition.assoc_right hp₁ hp₂
    exact ⟨⟨s.store, h₁₂⟩, s₃, rfl, hst₂₃.trans hst₃, hpA,
      ⟨s₁, s₂, hst₁, hst₂₃.trans hst₂, hpB, hP, hQ⟩, hR⟩

/-- `emp` is a left identity for `star`. -/
theorem star_emp_left (P : Pred) : star emp P = P := by
  funext s
  apply propext
  constructor
  · rintro ⟨s₁, s₂, _, hst₂, hp, hemp, hP⟩
    have hheap : s.heap = s₂.heap := by
      rw [hp.eq_union, hemp, Heap.union_empty_left]
    have hEq : s = s₂ := State.ext hst₂ hheap
    simpa [hEq] using hP
  · intro hP
    exact ⟨⟨s.store, Heap.empty⟩, s, rfl, rfl, Heap.Partition.empty_left s.heap, rfl, hP⟩

/-- `emp` is a right identity for `star`. -/
theorem star_emp_right (P : Pred) : star P emp = P := by
  rw [star_comm, star_emp_left]

/-- Separating conjunction is monotone with respect to entailment. -/
theorem star_mono {P₁ P₂ Q₁ Q₂ : Pred} (hP : entails P₁ P₂) (hQ : entails Q₁ Q₂) :
    entails (star P₁ Q₁) (star P₂ Q₂) := by
  rintro s ⟨s₁, s₂, hst₁, hst₂, hp, h1, h2⟩
  exact ⟨s₁, s₂, hst₁, hst₂, hp, hP s₁ h1, hQ s₂ h2⟩

/-- Residuation (adjunction) between separating conjunction and magic wand:
`P ** Q ⊢ R ↔ P ⊢ Q -* R`. -/
theorem wand_adj (P Q R : Pred) :
    entails (star P Q) R ↔ entails P (wand Q R) := by
  constructor
  · intro h s hP s' hp hpart hst hQ
    exact h ⟨s'.store, hp⟩ ⟨s, s', hst, rfl, hpart, hP, hQ⟩
  · intro h s ⟨s₁, s₂, hst₁, hst₂, hp, hP, hQ⟩
    have hR := h s₁ hP s₂ s.heap hp (hst₂.symm.trans hst₁) hQ
    have hEq : (⟨s₂.store, s.heap⟩ : State) = s := State.ext hst₂.symm rfl
    simpa [hEq] using hR

/-- Modus ponens for separating implication: `P ** (P -* Q) ⊢ Q`. -/
theorem star_wand_mp (P Q : Pred) : entails (star P (wand P Q)) Q := by
  rw [star_comm, wand_adj]
  intro _ h
  exact h

/-- Magic wand is contravariant in the antecedent and covariant in the consequent. -/
theorem wand_mono {P₁ P₂ Q₁ Q₂ : Pred} (hP : entails P₂ P₁) (hQ : entails Q₁ Q₂) :
    entails (wand P₁ Q₁) (wand P₂ Q₂) := by
  intro s hw s' hp hpart hst hP₂
  exact hQ _ (hw s' hp hpart hst (hP s' hP₂))

/-- Hoare triple `{{ P }} c {{ Q }}` (`main.tex:336-343, 370-375`): starting from any state `s`
satisfying `P`, executing `c` never crashes (never yields `Option.none`), and if it terminates with
value `a` and state `s'`, then `Q a s'` holds. Non-termination (`Part.none`) satisfies partial
correctness vacuously. -/
public def Hoare {A : Type u} (P : Pred) (c : Program State A) (Q : A → Pred) : Prop :=
  ∀ s : State, P s → ∀ r : Option (A × State), r ∈ c s →
    ∃ a s', r = Option.some (a, s') ∧ Q a s'

/-- Characterization of `Hoare`. -/
theorem hoare_iff {A : Type u} {P : Pred} {c : Program State A} {Q : A → Pred} :
    Hoare P c Q ↔
      ∀ s : State, P s → ∀ r : Option (A × State), r ∈ c s →
        ∃ a s', r = Option.some (a, s') ∧ Q a s' := Iff.rfl

/-- Hoare rule for `ret`. -/
theorem hoare_ret {A : Type u} (P : Pred) (a : A) (Q : A → Pred)
    (h : ∀ s, P s → Q a s) :
    Hoare P (ret a) Q := by
  intro s hP r hr
  simp only [ret_eval, Part.mem_some_iff] at hr
  exact ⟨a, s, hr, h s hP⟩

/-- Hoare rule for `bind`. -/
theorem hoare_bind {A : Type u} {B : Type v}
    {P : Pred} {M : A → Pred} {Q : B → Pred}
    {m : Program State A} {f : A → Program State B}
    (hm : Hoare P m M) (hf : ∀ a, Hoare (M a) (f a) Q) :
    Hoare P (bind m f) Q := by
  intro s hP r hr
  rw [mem_bind_iff] at hr
  rcases hr with ⟨rfl, hnone⟩ | ⟨a, s₁, hsome, hr'⟩
  · obtain ⟨a, s₁, hEq, _⟩ := hm s hP Option.none hnone
    cases hEq
  · obtain ⟨a', s₁', hEq, hM⟩ := hm s hP _ hsome
    cases hEq
    exact hf a s₁ hM r hr'

/-- Hoare rule for sequential composition `seq`. -/
theorem hoare_seq {A : Type u} {B : Type v}
    {P M : Pred} {Q : B → Pred}
    {m₁ : Program State A} {m₂ : Program State B}
    (h₁ : Hoare P m₁ (fun _ ↦ M)) (h₂ : Hoare M m₂ Q) :
    Hoare P (seq m₁ m₂) Q :=
  hoare_bind h₁ (fun _ ↦ h₂)

/-- Rule of consequence. -/
theorem hoare_consequence {A : Type u} {P P' : Pred} {Q Q' : A → Pred} {c : Program State A}
    (hP : entails P' P) (h : Hoare P c Q) (hQ : ∀ a, entails (Q a) (Q' a)) :
    Hoare P' c Q' := by
  intro s hP' r hr
  obtain ⟨a, s', rfl, hQa⟩ := h s (hP s hP') r hr
  exact ⟨a, s', rfl, hQ a s' hQa⟩

/-- Existential elimination rule for preconditions. -/
theorem hoare_exists {A : Type u} {ι : Sort*} {P : ι → Pred} {c : Program State A} {Q : A → Pred}
    (h : ∀ i, Hoare (P i) c Q) :
    Hoare (fun s ↦ ∃ i, P i s) c Q := by
  rintro s ⟨i, hPi⟩ r hr
  exact h i s hPi r hr

/-- Hoare rule for `ifProg` with a potentially effectful boolean condition command. -/
theorem hoare_if {A : Type u} {P : Pred} {C : Bool → Pred} {Q : A → Pred}
    {cond : Program State Bool} {t e : Program State A}
    (hc : Hoare P cond C) (ht : Hoare (C true) t Q) (he : Hoare (C false) e Q) :
    Hoare P (ifProg cond t e) Q := by
  refine hoare_bind hc (fun b ↦ ?_)
  cases b
  · exact he
  · exact ht

/-- Hoare rule for non-terminating `loop`: satisfies any partial-correctness specification. -/
theorem hoare_loop {A : Type u} (P : Pred) (Q : A → Pred) :
    Hoare P (loop (S := State) (A := A)) Q := by
  intro _ _ _ hr
  exact False.elim hr.1

/-- Hoare rule for `fail`: only the unsatisfiable precondition prevents a crash. -/
theorem hoare_fail {A : Type u} (Q : A → Pred) :
    Hoare (fun _ ↦ False) (fail (S := State) (A := A)) Q := by
  intro _ hF
  exact False.elim hF

/-- Admissibility of Hoare triples under `ω`-chains in the `ω`-CPO `Program State A`. -/
theorem hoare_ωSup {A : Type u} {P : Pred} {Q : A → Pred}
    (c : Chain (Program State A)) (h : ∀ n : ℕ, Hoare P (c n) Q) :
    Hoare P (ωSup c) Q := by
  intro s hP r hr
  rw [Pi.ωSup_apply, Part.mem_ωSup] at hr
  rcases hr with ⟨n, hn⟩
  change Part.some r = c n s at hn
  exact h n s hP r (Part.eq_some_iff.mp hn.symm)

/-- Hoare invariant rule for GallinaC's unbounded `while` loop (`main.tex:243-248, 305-306`),
supporting effectful condition commands and proved by induction over Kleene iterations. -/
theorem hoare_while {I : Pred} {C : Bool → Pred}
    {cond : Program State Bool} {body : Program State Unit}
    (hcond : Hoare I cond C)
    (hbody : Hoare (C true) body (fun _ ↦ I)) :
    Hoare I (whileProg cond body) (fun _ ↦ C false) := by
  have hiter : ∀ n : ℕ, Hoare I (whileIter cond body n) (fun _ ↦ C false) := by
    intro n
    induction n with
    | zero =>
      rw [whileIter_zero]
      exact hoare_loop I (fun _ ↦ C false)
    | succ n ih =>
      rw [whileIter_succ]
      exact hoare_if hcond (hoare_seq hbody ih) (hoare_ret _ () _ (fun _ h ↦ h))
  intro s hI r hr
  rw [whileProg_mem_iff_exists_iter] at hr
  rcases hr with ⟨n, hn⟩
  exact hiter n s hI r hn

/-- Hoare rule for `readVar`. -/
theorem hoare_readVar (v : String) (val : Val) (P : Pred) :
    Hoare (fun s ↦ s.store v = some val ∧ P s) (readVar v)
      (fun a s ↦ a = val ∧ s.store v = some val ∧ P s) := by
  rintro s ⟨hv, hP⟩ r hr
  simp only [readVar_eval, hv, Part.mem_some_iff] at hr
  exact ⟨val, s, hr, rfl, hv, hP⟩

/-- Hoare rule for `writeVar`. -/
theorem hoare_writeVar (v : String) (val : Val) (P : Pred) :
    Hoare (fun s ↦ (∃ old, s.store v = some old) ∧ P { s with store := s.store.set v val })
      (writeVar v val) (fun _ ↦ P) := by
  rintro s ⟨⟨old, hv⟩, hP⟩ r hr
  simp only [writeVar_eval, hv, Part.mem_some_iff] at hr
  exact ⟨(), { s with store := s.store.set v val }, hr, hP⟩

/-- Hoare rule for scoped variable declaration `varBind v init body`. -/
theorem hoare_varBind {A : Type*} (v : String)
    {P : Pred} {M : Val → Pred} {Q : A → Pred}
    {init : Program State Val} {body : Program State A}
    (hinit : Hoare P init M)
    (hbody : ∀ initVal (old : Option Val),
      Hoare (fun s ↦ s.store v = some initVal ∧ M initVal { s with store := s.store.update v old })
        body (fun a s ↦ Q a { s with store := s.store.update v old })) :
    Hoare P (varBind v init body) Q := by
  intro s hP r hr
  rw [varBind_eval, mem_bind_iff] at hr
  rcases hr with ⟨rfl, hnone⟩ | ⟨initVal, s₁, hsome, hr'⟩
  · obtain ⟨_, _, hEq, _⟩ := hinit s hP Option.none hnone
    cases hEq
  · obtain ⟨_, _, hEq, hM⟩ := hinit s hP _ hsome
    cases hEq
    simp only [Part.mem_bind_iff] at hr'
    rcases hr' with ⟨r₀, hr₀, hr₁⟩
    have hpre : ({ s₁ with store := s₁.store.set v initVal } : State).store v = some initVal ∧
        M initVal { { s₁ with store := s₁.store.set v initVal } with
          store := (s₁.store.set v initVal).update v (s₁.store v) } := by
      refine ⟨by simp, ?_⟩
      have hrest : (s₁.store.set v initVal).update v (s₁.store v) = s₁.store :=
        Store.update_restore s₁.store v (some initVal)
      simpa [hrest] using hM
    obtain ⟨a, s₂, rfl, hQ⟩ := hbody initVal (s₁.store v) _ hpre r₀ hr₀
    simp only [Part.mem_some_iff] at hr₁
    exact ⟨a, { s₂ with store := s₂.store.update v (s₁.store v) }, hr₁, hQ⟩

/-- Hoare rule for reading a single heap cell (`readPtr`). -/
theorem hoare_readPtr (p : Ptr) (v : Val) :
    Hoare (pointsTo p v) (readPtr p) (fun a s ↦ a = v ∧ pointsTo p v s) := by
  rintro s ⟨b, off, rfl, hh⟩ r hr
  simp only [readPtr_eval, hh, Heap.singletonCell_cells_same, Part.mem_some_iff] at hr
  exact ⟨v, s, hr, rfl, b, off, rfl, hh⟩

/-- Hoare rule for writing a single heap cell (`writePtr`). -/
theorem hoare_writePtr (p : Ptr) (v₀ v : Val) :
    Hoare (pointsTo p v₀) (writePtr p v) (fun _ ↦ pointsTo p v) := by
  rintro s ⟨b, off, rfl, hh⟩ r hr
  simp only [writePtr_eval, hh, Heap.singletonCell_cells_same, Part.mem_some_iff] at hr
  refine ⟨(), { s with heap := (Heap.singletonCell (b, off) v₀).writeCell (b, off) v }, hr, ?_⟩
  refine ⟨b, off, rfl, ?_⟩
  apply Heap.ext
  · funext ℓ
    by_cases hEq : ℓ = (b, off)
    · subst hEq
      simp
    · simp [hEq]
  · funext b'
    simp

/-- Hoare rule for freeing a full allocated block (`free`). -/
theorem hoare_free (p : Ptr) (n : ℕ) (v : Val) :
    Hoare (blockPointsTo p n v) (free p) (fun _ ↦ emp) := by
  rintro s ⟨b, rfl, hh⟩ r hr
  have hall : (List.range n).all (fun k ↦ (s.heap.cells (b, k)).isSome) = true := by
    rw [List.all_eq_true]
    intro k hk
    rw [List.mem_range] at hk
    simp [hh, hk]
  have hblk : s.heap.blocks b = some n := by simp [hh]
  simp only [free_eval, ↓reduceIte, hblk, hall, Part.mem_some_iff] at hr
  refine ⟨(), { s with heap := s.heap.freeBlock b n }, hr, ?_⟩
  apply Heap.ext
  · funext ℓ
    simp only [Heap.freeBlock_cells, hh, Heap.allocBlock_cells, Heap.empty_cells]
    split_ifs <;> rfl
  · funext b'
    simp only [Heap.freeBlock_blocks, hh, Heap.allocBlock_blocks, Heap.empty_blocks]
    split_ifs <;> rfl

/-- Framed separation-logic rule for `alloc n v`: extends any existing state satisfying `R` with
a disjoint freshly allocated block `blockPointsTo p n v`. -/
theorem hoare_alloc_frame (n : ℕ) (v : Val) (R : Pred) :
    Hoare R (alloc n v) (fun p ↦ star (blockPointsTo p n v) R) := by
  intro s hR r hr
  rw [alloc_eq] at hr
  simp only [Part.mem_some_iff] at hr
  refine ⟨Ptr.addr s.heap.freshBlock 0,
    { s with heap := s.heap.union (Heap.allocBlock s.heap.freshBlock n v) }, hr, ?_⟩
  have hdisj := s.heap.disjoint_allocBlock_fresh n v
  refine ⟨⟨s.store, Heap.allocBlock s.heap.freshBlock n v⟩, s, rfl, rfl, ?_,
    ⟨s.heap.freshBlock, rfl, rfl⟩, hR⟩
  exact (Heap.Partition.of_disjoint hdisj).comm

/-- Base separation-logic rule for `alloc n v` on an empty heap. -/
theorem hoare_alloc (n : ℕ) (v : Val) :
    Hoare emp (alloc n v) (fun p ↦ blockPointsTo p n v) := by
  refine hoare_consequence (fun _ h ↦ h) (hoare_alloc_frame n v emp) (fun p s hs ↦ ?_)
  rwa [star_emp_right] at hs

/-- Heap-locality (Yang–O'Hearn safety monotonicity + frame property) for shallow GallinaC
programs: if `c` does not fail on subheap `h₁`, then every outcome on `h₁ ⊔ h₂` originates from
`h₁` while leaving the frame heap `h₂` untouched. -/
public def HeapLocal {A : Type u} (c : Program State A) : Prop :=
  ∀ (s s₁ : State) (h₂ : Heap),
    s.store = s₁.store →
    Heap.Partition s.heap s₁.heap h₂ →
    Option.none ∉ c s₁ →
    ∀ r : Option (A × State), r ∈ c s →
      ∃ (a : A) (s₁' s' : State),
        r = Option.some (a, s') ∧
        Option.some (a, s₁') ∈ c s₁ ∧
        s'.store = s₁'.store ∧
        Heap.Partition s'.heap s₁'.heap h₂

/-- Store-preservation predicate for a command `c` with respect to frame predicate `R`. -/
public def PreservesStoreFor {A : Type u} (c : Program State A) (R : Pred) : Prop :=
  ∀ (s : State) (a : A) (s' : State) (h : Heap),
    Option.some (a, s') ∈ c s → R ⟨s.store, h⟩ → R ⟨s'.store, h⟩

/-- Syntactic/semantic modified-variable bound: `c` only alters store variables in `vars`. -/
public def ModifiesVars {A : Type u} (vars : Set String) (c : Program State A) : Prop :=
  ∀ (s : State) (a : A) (s' : State),
    Option.some (a, s') ∈ c s → ∀ x, x ∉ vars → s.store x = s'.store x

/-- Characterization of `ModifiesVars`. -/
theorem modifiesVars_iff {A : Type u} {vars : Set String} {c : Program State A} :
    ModifiesVars vars c ↔
      ∀ (s : State) (a : A) (s' : State),
        Option.some (a, s') ∈ c s → ∀ x, x ∉ vars → s.store x = s'.store x := Iff.rfl

theorem preservesStoreFor_of_modifiesVars {A : Type u} {vars : Set String}
    {c : Program State A} {R : Pred}
    (hmod : ModifiesVars vars c) (hind : StoreIndependent vars R) :
    PreservesStoreFor c R :=
  fun s a s' h hmem hR ↦ hind s.store s'.store h (hmod s a s' hmem) hR

/-- Separation-logic Frame Rule (`main.tex:387-391`): any Hoare triple `{{ P }} c {{ Q }}` for a
heap-local command `c` extends to `{{ P ** R }} c {{ fun a ↦ Q a ** R }}` for every frame `R`
whose store dependencies are preserved by `c`. -/
theorem hoare_frame {A : Type u} {P R : Pred} {Q : A → Pred} {c : Program State A}
    (hloc : HeapLocal c) (hpres : PreservesStoreFor c R) (h : Hoare P c Q) :
    Hoare (star P R) c (fun a ↦ star (Q a) R) := by
  rintro s ⟨s₁, s₂, hst₁, hst₂, hp, hP, hR⟩ r hr
  have hsafe : Option.none ∉ c s₁ := by
    intro hnone
    obtain ⟨_, _, hEq, _⟩ := h s₁ hP Option.none hnone
    cases hEq
  obtain ⟨a, s₁', s', rfl, hmem₁, hst', hp'⟩ := hloc s s₁ s₂.heap hst₁ hp hsafe r hr
  obtain ⟨_, _, hEq, hQ⟩ := h s₁ hP _ hmem₁
  cases hEq
  have hR₁ : R ⟨s₁.store, s₂.heap⟩ := by
    have hEqS : (⟨s₁.store, s₂.heap⟩ : State) = s₂ := State.ext (hst₁.symm.trans hst₂) rfl
    simpa [hEqS] using hR
  have hR' : R ⟨s₁'.store, s₂.heap⟩ := hpres s₁ a s₁' s₂.heap hmem₁ hR₁
  exact ⟨a, s', rfl, s₁', ⟨s₁'.store, s₂.heap⟩, hst', hst', hp', hQ, hR'⟩

/-- Frame Rule stated directly with modified variables `vars` and `StoreIndependent vars R`
(`main.tex:389-391`). -/
theorem hoare_frame_modVars {A : Type u} {vars : Set String} {P R : Pred} {Q : A → Pred}
    {c : Program State A}
    (hloc : HeapLocal c) (hmod : ModifiesVars vars c) (hind : StoreIndependent vars R)
    (h : Hoare P c Q) :
    Hoare (star P R) c (fun a ↦ star (Q a) R) :=
  hoare_frame hloc (preservesStoreFor_of_modifiesVars hmod hind) h

theorem heapLocal_ret {A : Type u} (a : A) : HeapLocal (ret (S := State) a) := by
  intro s s₁ h₂ hst hp _ r hr
  simp only [ret_eval, Part.mem_some_iff] at hr
  exact ⟨a, s₁, s, hr, Part.mem_some _, hst, hp⟩

theorem heapLocal_fail {A : Type u} : HeapLocal (fail (S := State) (A := A)) := by
  intro _ _ _ _ _ hsafe
  exact False.elim (hsafe (Part.mem_some _))

theorem heapLocal_loop {A : Type u} : HeapLocal (loop (S := State) (A := A)) := by
  intro _ _ _ _ _ _ _ hr
  exact False.elim hr.1

theorem heapLocal_bind {A : Type u} {B : Type v}
    {m : Program State A} {f : A → Program State B}
    (hm : HeapLocal m) (hf : ∀ a, HeapLocal (f a)) :
    HeapLocal (bind m f) := by
  intro s s₁ h₂ hst hp hsafe r hr
  have hm_safe : Option.none ∉ m s₁ := fun hnone ↦
    hsafe (mem_bind_iff.mpr (Or.inl ⟨rfl, hnone⟩))
  rw [mem_bind_iff] at hr
  rcases hr with ⟨rfl, hnone⟩ | ⟨a, sm, hsm, hrf⟩
  · obtain ⟨_, _, _, hEq, _, _, _⟩ := hm s s₁ h₂ hst hp hm_safe Option.none hnone
    cases hEq
  · obtain ⟨a', sm₁, sm', hEq, hsm₁, hstm, hpm⟩ := hm s s₁ h₂ hst hp hm_safe _ hsm
    cases hEq
    have hf_safe : Option.none ∉ f a sm₁ := fun hnone ↦
      hsafe (mem_bind_iff.mpr (Or.inr ⟨a, sm₁, hsm₁, hnone⟩))
    obtain ⟨b, s₁', s', rfl, hrf₁, hst', hp'⟩ := hf a sm sm₁ h₂ hstm hpm hf_safe r hrf
    exact ⟨b, s₁', s', rfl, mem_bind_iff.mpr (Or.inr ⟨a, sm₁, hsm₁, hrf₁⟩), hst', hp'⟩

theorem heapLocal_seq {A : Type u} {B : Type v}
    {m₁ : Program State A} {m₂ : Program State B}
    (h₁ : HeapLocal m₁) (h₂ : HeapLocal m₂) :
    HeapLocal (seq m₁ m₂) :=
  heapLocal_bind h₁ (fun _ ↦ h₂)

theorem heapLocal_ifProg {A : Type u}
    {cond : Program State Bool} {t e : Program State A}
    (hc : HeapLocal cond) (ht : HeapLocal t) (he : HeapLocal e) :
    HeapLocal (ifProg cond t e) :=
  heapLocal_bind hc (fun b ↦ by cases b <;> assumption)

theorem heapLocal_whileProg {cond : Program State Bool} {body : Program State Unit}
    (hc : HeapLocal cond) (hb : HeapLocal body) :
    HeapLocal (whileProg cond body) := by
  have hiter : ∀ n : ℕ, HeapLocal (whileIter cond body n) := by
    intro n
    induction n with
    | zero =>
      rw [whileIter_zero]
      exact heapLocal_loop
    | succ n ih =>
      rw [whileIter_succ]
      exact heapLocal_ifProg hc (heapLocal_seq hb ih) (heapLocal_ret ())
  intro s s₁ h₂ hst hp hsafe r hr
  rw [whileProg_mem_iff_exists_iter] at hr
  rcases hr with ⟨n, hn⟩
  have hn_safe : Option.none ∉ whileIter cond body n s₁ := fun hnone ↦
    hsafe ((whileProg_mem_iff_exists_iter cond body s₁ Option.none).mpr ⟨n, hnone⟩)
  obtain ⟨a, s₁', s', rfl, hmem₁, hst', hp'⟩ := hiter n s s₁ h₂ hst hp hn_safe r hn
  exact ⟨a, s₁', s', rfl, (whileProg_mem_iff_exists_iter cond body s₁ _).mpr ⟨n, hmem₁⟩, hst', hp'⟩

theorem heapLocal_readVar (v : String) : HeapLocal (readVar v) := by
  intro s s₁ h₂ hst hp hsafe r hr
  simp only [readVar_eval] at hsafe hr ⊢
  cases hv : s₁.store v with
  | none =>
    simp [hv] at hsafe
  | some val =>
    rw [hst, hv] at hr
    simp only [Part.mem_some_iff] at hr
    exact ⟨val, s₁, s, hr, Part.mem_some _, hst, hp⟩

theorem heapLocal_writeVar (v : String) (val : Val) : HeapLocal (writeVar v val) := by
  intro s s₁ h₂ hst hp hsafe r hr
  simp only [writeVar_eval] at hsafe hr ⊢
  cases hv : s₁.store v with
  | none =>
    simp [hv] at hsafe
  | some old =>
    have hv' : s.store v = some old := by rw [hst, hv]
    rw [hv'] at hr
    simp only [Part.mem_some_iff] at hr
    exact ⟨(), { s₁ with store := s₁.store.set v val }, { s with store := s.store.set v val },
      hr, Part.mem_some _, by simp [hst], hp⟩

theorem heapLocal_varBind {A : Type*} (v : String)
    {init : Program State Val} {body : Program State A}
    (hi : HeapLocal init) (hb : HeapLocal body) :
    HeapLocal (varBind v init body) := by
  refine heapLocal_bind hi (fun initVal s s₁ h₂ hst hp hsafe r hr ↦ ?_)
  have hb_safe : Option.none ∉ body { s₁ with store := s₁.store.set v initVal } := by
    intro hnone
    apply hsafe
    simp only [Part.mem_bind_iff]
    exact ⟨Option.none, hnone, Part.mem_some _⟩
  simp only [Part.mem_bind_iff] at hr
  rcases hr with ⟨r₀, hr₀, hr₁⟩
  obtain ⟨a, s₁', s', rfl, hmem₁, hst', hp'⟩ :=
    hb { s with store := s.store.set v initVal } { s₁ with store := s₁.store.set v initVal }
      h₂ (by simp [hst]) hp hb_safe r₀ hr₀
  simp only [Part.mem_some_iff] at hr₁
  refine ⟨a, { s₁' with store := s₁'.store.update v (s₁.store v) },
    { s' with store := s'.store.update v (s.store v) }, hr₁, ?_, ?_, hp'⟩
  · simp only [Part.mem_bind_iff]
    exact ⟨Option.some (a, s₁'), hmem₁, Part.mem_some _⟩
  · simp [hst, hst']

theorem heapLocal_readPtr (p : Ptr) : HeapLocal (readPtr p) := by
  intro s s₁ h₂ hst hp hsafe r hr
  cases p with
  | null => exact False.elim (hsafe (Part.mem_some _))
  | addr b off =>
    simp only [readPtr_eval] at hsafe hr ⊢
    cases hc : s₁.heap.cells (b, off) with
    | none => simp [hc] at hsafe
    | some v =>
      have hc' : s.heap.cells (b, off) = some v := hp.cells_left_some hc
      rw [hc'] at hr
      simp only [Part.mem_some_iff] at hr
      exact ⟨v, s₁, s, hr, Part.mem_some _, hst, hp⟩

theorem heapLocal_writePtr (p : Ptr) (v : Val) : HeapLocal (writePtr p v) := by
  intro s s₁ h₂ hst hp hsafe r hr
  cases p with
  | null => exact False.elim (hsafe (Part.mem_some _))
  | addr b off =>
    simp only [writePtr_eval] at hsafe hr ⊢
    cases hc : s₁.heap.cells (b, off) with
    | none => simp [hc] at hsafe
    | some v₀ =>
      have hc' : s.heap.cells (b, off) = some v₀ := hp.cells_left_some hc
      rw [hc'] at hr
      simp only [Part.mem_some_iff] at hr
      exact ⟨(), { s₁ with heap := s₁.heap.writeCell (b, off) v },
        { s with heap := s.heap.writeCell (b, off) v },
        hr, Part.mem_some _, hst, Heap.writeCell_partition hp hc v⟩

theorem heapLocal_free (p : Ptr) : HeapLocal (free p) := by
  intro s s₁ h₂ hst hp hsafe r hr
  cases p with
  | null => exact False.elim (hsafe (Part.mem_some _))
  | addr b off =>
    simp only [free_eval] at hsafe hr ⊢
    by_cases hoff : off = 0
    · simp only [hoff, ↓reduceIte] at hsafe hr ⊢
      cases hb : s₁.heap.blocks b with
      | none => simp [hb] at hsafe
      | some n =>
        simp only [hb] at hsafe ⊢
        by_cases hall : (List.range n).all (fun k ↦ (s₁.heap.cells (b, k)).isSome) = true
        · have hb' : s.heap.blocks b = some n := hp.blocks_left_some hb
          have hcells : ∀ k < n, s₁.heap.cells (b, k) ≠ none := by
            intro k hk
            have hk' := (List.all_eq_true.mp hall) k (List.mem_range.mpr hk)
            exact Option.isSome_iff_ne_none.mp hk'
          have hall' : (List.range n).all (fun k ↦ (s.heap.cells (b, k)).isSome) = true := by
            rw [List.all_eq_true]
            intro k hk
            rw [List.mem_range] at hk
            cases hck : s₁.heap.cells (b, k) with
            | none => exact False.elim (hcells k hk hck)
            | some v => simp [hp.cells_left_some hck]
          simp only [hb', hall', ↓reduceIte, Part.mem_some_iff] at hr
          simp only [hall, ↓reduceIte]
          exact ⟨(), { s₁ with heap := s₁.heap.freeBlock b n },
            { s with heap := s.heap.freeBlock b n },
            hr, Part.mem_some _, hst, Heap.freeBlock_partition hp hb hcells⟩
        · simp [hall] at hsafe
    · simp [hoff] at hsafe

theorem modifiesVars_ret {A : Type u} (vars : Set String) (a : A) :
    ModifiesVars vars (ret (S := State) a) := by
  intro s a' s' hmem _ _
  simp only [ret_eval, Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
  exact congrArg (fun st : State ↦ st.store _) hmem.2.symm

theorem modifiesVars_readVar (vars : Set String) (v : String) :
    ModifiesVars vars (readVar v) := by
  intro s a s' hmem _ _
  simp only [readVar_eval] at hmem
  cases hv : s.store v with
  | none => simp [hv] at hmem
  | some val =>
    simp only [hv, Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
    exact congrArg (fun st : State ↦ st.store _) hmem.2.symm

theorem modifiesVars_writeVar {vars : Set String} {v : String} (hv : v ∈ vars) (val : Val) :
    ModifiesVars vars (writeVar v val) := by
  intro s a s' hmem x hx
  simp only [writeVar_eval] at hmem
  cases hst : s.store v with
  | none => simp [hst] at hmem
  | some old =>
    simp only [hst, Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
    rw [hmem.2]
    have hne : x ≠ v := fun hEq ↦ hx (hEq ▸ hv)
    simp [hne]

theorem modifiesVars_readPtr (vars : Set String) (p : Ptr) :
    ModifiesVars vars (readPtr p) := by
  intro s a s' hmem _ _
  cases p with
  | null => simp [readPtr_eval] at hmem
  | addr b off =>
    simp only [readPtr_eval] at hmem
    cases hc : s.heap.cells (b, off) with
    | none => simp [hc] at hmem
    | some val =>
      simp only [hc, Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
      exact congrArg (fun st : State ↦ st.store _) hmem.2.symm

theorem modifiesVars_writePtr (vars : Set String) (p : Ptr) (val : Val) :
    ModifiesVars vars (writePtr p val) := by
  intro s a s' hmem _ _
  cases p with
  | null => simp [writePtr_eval] at hmem
  | addr b off =>
    simp only [writePtr_eval] at hmem
    cases hc : s.heap.cells (b, off) with
    | none => simp [hc] at hmem
    | some old =>
      simp only [hc, Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
      rw [hmem.2]

theorem modifiesVars_free (vars : Set String) (p : Ptr) :
    ModifiesVars vars (free p) := by
  intro s a s' hmem _ _
  cases p with
  | null => simp [free_eval] at hmem
  | addr b off =>
    simp only [free_eval] at hmem
    split_ifs at hmem
    · cases hb : s.heap.blocks b with
      | none => simp [hb] at hmem
      | some n =>
        simp only [hb] at hmem
        split_ifs at hmem
        · simp only [Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hmem
          rw [hmem.2]
        · simp at hmem
    · simp at hmem

theorem modifiesVars_bind {A : Type u} {B : Type v} {vars : Set String}
    {m : Program State A} {f : A → Program State B}
    (hm : ModifiesVars vars m) (hf : ∀ a, ModifiesVars vars (f a)) :
    ModifiesVars vars (bind m f) := by
  intro s b s' hmem x hx
  rw [mem_bind_iff] at hmem
  rcases hmem with ⟨hEq, _⟩ | ⟨a, s₁, hsm, hrf⟩
  · cases hEq
  · exact (hm s a s₁ hsm x hx).trans (hf a s₁ b s' hrf x hx)

theorem modifiesVars_seq {A : Type u} {B : Type v} {vars : Set String}
    {m₁ : Program State A} {m₂ : Program State B}
    (h₁ : ModifiesVars vars m₁) (h₂ : ModifiesVars vars m₂) :
    ModifiesVars vars (seq m₁ m₂) :=
  modifiesVars_bind h₁ (fun _ ↦ h₂)

theorem modifiesVars_ifProg {A : Type u} {vars : Set String}
    {cond : Program State Bool} {t e : Program State A}
    (hc : ModifiesVars vars cond) (ht : ModifiesVars vars t) (he : ModifiesVars vars e) :
    ModifiesVars vars (ifProg cond t e) :=
  modifiesVars_bind hc (fun b ↦ by cases b <;> assumption)

theorem modifiesVars_whileProg {vars : Set String}
    {cond : Program State Bool} {body : Program State Unit}
    (hc : ModifiesVars vars cond) (hb : ModifiesVars vars body) :
    ModifiesVars vars (whileProg cond body) := by
  have hiter : ∀ n : ℕ, ModifiesVars vars (whileIter cond body n) := by
    intro n
    induction n with
    | zero =>
      rw [whileIter_zero]
      intro _ _ _ hmem
      exact False.elim hmem.1
    | succ n ih =>
      rw [whileIter_succ]
      exact modifiesVars_ifProg hc (modifiesVars_seq hb ih) (modifiesVars_ret vars ())
  intro s a s' hmem x hx
  rw [whileProg_mem_iff_exists_iter] at hmem
  rcases hmem with ⟨n, hn⟩
  exact hiter n s a s' hn x hx

/-- Scoped variable declaration `varBind v init body` restores `v` on exit, so `v` is excluded
from its externally visible modified variables. -/
theorem modifiesVars_varBind {A : Type*} {vars : Set String} (v : String)
    {init : Program State Val} {body : Program State A}
    (hi : ModifiesVars vars init) (hb : ModifiesVars (insert v vars) body) :
    ModifiesVars vars (varBind v init body) := by
  intro s a s' hmem x hx
  rw [varBind_eval, mem_bind_iff] at hmem
  rcases hmem with ⟨hEq, _⟩ | ⟨initVal, s₁, hsi, hrb⟩
  · cases hEq
  · simp only [Part.mem_bind_iff] at hrb
    rcases hrb with ⟨r₀, hr₀, hr₁⟩
    cases r₀ with
    | none => simp at hr₁
    | some p =>
      rcases p with ⟨a₀, s₂⟩
      simp only [Part.mem_some_iff, Option.some.injEq, Prod.mk.injEq] at hr₁
      rcases hr₁ with ⟨_, hs'⟩
      rw [hs']
      by_cases hxv : x = v
      · subst hxv
        simpa using hi s initVal s₁ hsi x hx
      · have hxins : x ∉ insert v vars := by
          simp [hxv, hx]
        have h1 := hi s initVal s₁ hsi x hx
        have h2 := hb { s₁ with store := s₁.store.set v initVal } a₀ s₂ hr₀ x hxins
        simpa [hxv] using h1.trans (by simpa [hxv] using h2)

/-- Framed read rule derived directly from `hoare_readPtr` and `hoare_frame`. -/
theorem hoare_readPtr_frame (p : Ptr) (v : Val) (R : Pred) :
    Hoare (star (pointsTo p v) R) (readPtr p)
      (fun a s ↦ a = v ∧ star (pointsTo p v) R s) := by
  refine hoare_consequence (fun _ h ↦ h)
    (hoare_frame_modVars (vars := ∅) (heapLocal_readPtr p) (modifiesVars_readPtr ∅ p)
      (fun σ₁ σ₂ h hEq hR ↦ by
        have hst : σ₁ = σ₂ := funext fun x ↦ hEq x (by simp)
        simpa [hst] using hR)
      (hoare_readPtr p v)) ?_
  rintro a s ⟨s₁, s₂, hst₁, hst₂, hp, ⟨rfl, hpt⟩, hR⟩
  exact ⟨rfl, s₁, s₂, hst₁, hst₂, hp, hpt, hR⟩

/-- Framed write rule derived directly from `hoare_writePtr` and `hoare_frame`. -/
theorem hoare_writePtr_frame (p : Ptr) (v₀ v : Val) (R : Pred) :
    Hoare (star (pointsTo p v₀) R) (writePtr p v) (fun _ ↦ star (pointsTo p v) R) :=
  hoare_frame_modVars (vars := ∅) (heapLocal_writePtr p v) (modifiesVars_writePtr ∅ p v)
    (fun σ₁ σ₂ h hEq hR ↦ by
      have hst : σ₁ = σ₂ := funext fun x ↦ hEq x (by simp)
      simpa [hst] using hR)
    (hoare_writePtr p v₀ v)

/-- Joint non-vacuity witness for `star`, `wand`, `pointsTo`, and `hoare_frame` on a concrete
two-cell provenance heap (`block 1`, offsets `0` and `1`). -/
theorem separationLogic_nonvacuity_witness :
    let p0 := Ptr.addr 1 0
    let p1 := Ptr.addr 1 1
    let s : State := ⟨Store.empty,
      (Heap.singletonCell (1, 0) (Val.uint 10)).union (Heap.singletonCell (1, 1) (Val.uint 20))⟩
    star (pointsTo p0 (Val.uint 10)) (pointsTo p1 (Val.uint 20)) s ∧
    wand (pointsTo p1 (Val.uint 20))
      (star (pointsTo p0 (Val.uint 10)) (pointsTo p1 (Val.uint 20)))
      ⟨Store.empty, Heap.singletonCell (1, 0) (Val.uint 10)⟩ := by
  dsimp only
  have hdisj : (Heap.singletonCell (1, 0) (Val.uint 10)).disjoint
      (Heap.singletonCell (1, 1) (Val.uint 20)) := by
    rw [Heap.disjoint_iff]
    refine ⟨fun ℓ ↦ ?_, fun b ↦ Or.inl (Heap.singletonCell_blocks _ _ b)⟩
    by_cases h : ℓ = (1, 0)
    · subst h
      exact Or.inr (by simp)
    · exact Or.inl (by simp [h])
  refine ⟨⟨⟨Store.empty, Heap.singletonCell (1, 0) (Val.uint 10)⟩,
      ⟨Store.empty, Heap.singletonCell (1, 1) (Val.uint 20)⟩,
      rfl, rfl, Heap.Partition.of_disjoint hdisj, ⟨1, 0, rfl, rfl⟩, ⟨1, 1, rfl, rfl⟩⟩, ?_⟩
  intro s' hp hpart hst hpt
  exact ⟨⟨Store.empty, Heap.singletonCell (1, 0) (Val.uint 10)⟩, s', hst, rfl, hpart,
    ⟨1, 0, rfl, rfl⟩, hpt⟩

end Papers.arxiv_2509_13019
