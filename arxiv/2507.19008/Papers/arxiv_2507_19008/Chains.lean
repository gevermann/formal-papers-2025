module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Jurgensen, "A Proof of the
   Schröder-Bernstein Theorem in ACL2", arXiv:2507.19008, https://arxiv.org/abs/2507.19008,
   DOI: https://doi.org/10.4204/EPTCS.423.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19008.Inverses

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Formal ACL2 Theory of Tagged Chains

Formalization of Section 3.3 ("The Theory of Chains") of Grant Jurgensen, *"A Proof of the
Schröder–Bernstein Theorem in ACL2"* (`arXiv:2507.19008`). Formalizes tagged chain elements
(`Bool × α` with `polarity` and `val`), validity predicate `chainElemp`, single/iterated forward
step operations `chainStep` / `chainSteps`, chain preorder `chainLe` (`chain<=`), equivalence
relation `chainEq` (`chain=`), initial-element predicates `initialp` and `initialpAlt`, the
minimality theorem `chainLe_of_initialp` (`chain<=-of-arg1-and-initial`), `initialWrt`, chosen
`getInitial`, `existsInitial`, and membership in a $Q$-stopper `inQStopper`.

## Main declarations

- `Papers.arxiv_2507_19008.ChainElem`, `Papers.arxiv_2507_19008.chainElemp`,
  `Papers.arxiv_2507_19008.chainElem`, `Papers.arxiv_2507_19008.polarity`,
  `Papers.arxiv_2507_19008.val`: tagged chain elements and accessors.
- `Papers.arxiv_2507_19008.chainStep`, `Papers.arxiv_2507_19008.chainSteps`,
  `Papers.arxiv_2507_19008.chainLe`, `Papers.arxiv_2507_19008.chainEq`: chain step
  iteration, preorder `chain<=`, and equivalence relation `chain=`.
- `Papers.arxiv_2507_19008.initialp`, `Papers.arxiv_2507_19008.initialpAlt`,
  `Papers.arxiv_2507_19008.chainLe_of_initialp`,
  `Papers.arxiv_2507_19008.initialp_iff_initialpAlt`,
  `Papers.arxiv_2507_19008.initialWrt`, `Papers.arxiv_2507_19008.getInitial`,
  `Papers.arxiv_2507_19008.existsInitial`, `Papers.arxiv_2507_19008.inQStopper`: initial
  elements, minimality equivalence, chosen initial witness, and $Q$-stopper membership.

## Source correspondence

- `formal.tex`:
  - `chain-elemp`, `chain-elem`, `polarity`, `val`: `ChainElem`, `chainElemp`, `chainElem`,
    `polarity`, `val`
  - `chain-step`, `chain-steps`: `chainStep`, `chainSteps`
  - `chain<=`: `chainLe`
  - `chain=`: `chainEq`, `equivalence_chainEq`
  - `initialp`: `initialp`
  - `initialp-alt`: `initialpAlt`
  - `chain<=-of-arg1-and-initial`: `chainLe_of_initialp`
  - `initial-wrt`, `get-initial`, `exists-initial`: `initialWrt`, `getInitial`,
    `existsInitial`, `initialWrt_unique`, `getInitial_congr`
  - `in-q-stopper`: `inQStopper`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19008

universe u

section TaggedChains

variable {α : Type u}

/-- Tagged chain element `(polarity, val) : Bool × α` matching `(cons (and polarity t) val)`. -/
abbrev ChainElem (α : Type u) := Bool × α

/-- Construct a chain element (`chain-elem`). -/
def chainElem (pol : Bool) (x : α) : ChainElem α :=
  (pol, x)

/-- Definitional unfolding of `chainElem`. -/
lemma chainElem_def (pol : Bool) (x : α) : chainElem pol x = (pol, x) :=
  rfl

/-- Polarity accessor (`polarity`): `true` indicates association with $P$, `false` with $Q$. -/
def polarity (elem : ChainElem α) : Bool :=
  elem.1

/-- Definitional unfolding of `polarity`. -/
lemma polarity_def (elem : ChainElem α) : polarity elem = elem.1 :=
  rfl

/-- Value accessor (`val`). -/
def val (elem : ChainElem α) : α :=
  elem.2

/-- Definitional unfolding of `val`. -/
lemma val_def (elem : ChainElem α) : val elem = elem.2 :=
  rfl

/-- Evaluating `polarity` on `chainElem`. -/
@[simp, grind =]
lemma polarity_chainElem (pol : Bool) (x : α) : polarity (chainElem pol x) = pol :=
  rfl

/-- Evaluating `val` on `chainElem`. -/
@[simp, grind =]
lemma val_chainElem (pol : Bool) (x : α) : val (chainElem pol x) = x :=
  rfl

/-- Rebuilding a chain element from `polarity` and `val`. -/
@[simp, grind =]
lemma chainElem_polarity_val (elem : ChainElem α) :
    chainElem (polarity elem) (val elem) = elem :=
  rfl

/-- Validity predicate (`chain-elemp`): `true`-tagged values belong to `P` and `false`-tagged values
belong to `Q`. -/
def chainElemp (P Q : Set α) (elem : ChainElem α) : Prop :=
  if elem.1 then elem.2 ∈ P else elem.2 ∈ Q

/-- Definitional unfolding of `chainElemp`. -/
lemma chainElemp_def (P Q : Set α) (elem : ChainElem α) :
    chainElemp P Q elem = if elem.1 then elem.2 ∈ P else elem.2 ∈ Q :=
  rfl

/-- Simp characterization of `chainElemp` on a `true`-tagged element. -/
@[simp, grind =]
lemma chainElemp_true_iff (P Q : Set α) (x : α) :
    chainElemp P Q (chainElem true x) ↔ x ∈ P :=
  Iff.rfl

/-- Simp characterization of `chainElemp` on a `false`-tagged element. -/
@[simp, grind =]
lemma chainElemp_false_iff (P Q : Set α) (x : α) :
    chainElemp P Q (chainElem false x) ↔ x ∈ Q :=
  Iff.rfl

/-- Single forward chain step (`chain-step`). -/
def chainStep (f g : α → α) (elem : ChainElem α) : ChainElem α :=
  let pol := polarity elem
  chainElem (!pol) (if pol then f (val elem) else g (val elem))

/-- Definitional unfolding of `chainStep`. -/
lemma chainStep_def (f g : α → α) (elem : ChainElem α) :
    chainStep f g elem =
      chainElem (!polarity elem) (if polarity elem then f (val elem) else g (val elem)) :=
  rfl

/-- Forward step on a `true`-tagged element applies `f` and flips polarity to `false`. -/
@[simp, grind =]
lemma chainStep_true (f g : α → α) (x : α) :
    chainStep f g (chainElem true x) = chainElem false (f x) :=
  rfl

/-- Forward step on a `false`-tagged element applies `g` and flips polarity to `true`. -/
@[simp, grind =]
lemma chainStep_false (f g : α → α) (x : α) :
    chainStep f g (chainElem false x) = chainElem true (g x) :=
  rfl

/-- `chainStep` never fixes any chain element because polarity flips. -/
lemma chainStep_ne_self (f g : α → α) (elem : ChainElem α) :
    chainStep f g elem ≠ elem := by
  rcases elem with ⟨pol, x⟩
  intro h
  have hp := congrArg polarity h
  cases pol <;> simp [chainStep_def] at hp

/-- `chainStep` preserves `chainElemp` when `f` maps `P` into `Q` and `g` maps `Q` into `P`. -/
lemma chainElemp_chainStep {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {elem : ChainElem α} (helem : chainElemp P Q elem) :
    chainElemp P Q (chainStep f g elem) := by
  rcases elem with ⟨pol, x⟩
  cases pol with
  | true =>
    change x ∈ P at helem
    exact hf_map helem
  | false =>
    change x ∈ Q at helem
    exact hg_map helem

/-- `chainStep` is injective on valid chain elements when `f` is injective on `P` and `g` is
injective on `Q`. -/
lemma injOn_chainStep {P Q : Set α} {f g : α → α}
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    Set.InjOn (chainStep f g) {e | chainElemp P Q e} := by
  rintro ⟨pol₁, x₁⟩ hx₁ ⟨pol₂, x₂⟩ hx₂ hstep
  change (if pol₁ then x₁ ∈ P else x₁ ∈ Q) at hx₁
  change (if pol₂ then x₂ ∈ P else x₂ ∈ Q) at hx₂
  cases pol₁ <;> cases pol₂
  · have hval : g x₁ = g x₂ := congrArg val hstep
    exact congrArg (Prod.mk false) (hg_inj hx₁ hx₂ hval)
  · have hpol := congrArg polarity hstep
    cases hpol
  · have hpol := congrArg polarity hstep
    cases hpol
  · have hval : f x₁ = f x₂ := congrArg val hstep
    exact congrArg (Prod.mk true) (hf_inj hx₁ hx₂ hval)

/-- Iterated forward chain steps (`chain-steps`). -/
def chainSteps (f g : α → α) (elem : ChainElem α) : ℕ → ChainElem α
  | 0 => elem
  | n + 1 => chainSteps f g (chainStep f g elem) n

/-- Definitional unfolding of `chainSteps` at `0`. -/
@[simp, grind =]
lemma chainSteps_zero (f g : α → α) (elem : ChainElem α) :
    chainSteps f g elem 0 = elem :=
  rfl

/-- Definitional unfolding of `chainSteps` at `n + 1`. -/
@[simp, grind =]
lemma chainSteps_succ (f g : α → α) (elem : ChainElem α) (n : ℕ) :
    chainSteps f g elem (n + 1) = chainSteps f g (chainStep f g elem) n :=
  rfl

/-- `chainSteps` equals `Function.iterate (chainStep f g)`. -/
lemma chainSteps_eq_iterate (f g : α → α) (elem : ChainElem α) (n : ℕ) :
    chainSteps f g elem n = (chainStep f g)^[n] elem := by
  induction n generalizing elem with
  | zero => rfl
  | succ n ih => rw [chainSteps_succ, ih, Function.iterate_succ_apply]

/-- Composition law for `chainSteps`. -/
lemma chainSteps_add (f g : α → α) (elem : ChainElem α) (m n : ℕ) :
    chainSteps f g elem (m + n) = chainSteps f g (chainSteps f g elem m) n := by
  rw [chainSteps_eq_iterate, chainSteps_eq_iterate, chainSteps_eq_iterate,
    Nat.add_comm m n, Function.iterate_add_apply]

/-- Tail-step form for `chainSteps` at `n + 1`. -/
lemma chainSteps_succ' (f g : α → α) (elem : ChainElem α) (n : ℕ) :
    chainSteps f g elem (n + 1) = chainStep f g (chainSteps f g elem n) := by
  rw [chainSteps_eq_iterate, chainSteps_eq_iterate, Function.iterate_succ_apply']

/-- `chainSteps` preserves `chainElemp`. -/
lemma chainElemp_chainSteps {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {elem : ChainElem α} (helem : chainElemp P Q elem) (n : ℕ) :
    chainElemp P Q (chainSteps f g elem n) := by
  induction n generalizing elem with
  | zero => exact helem
  | succ n ih => exact ih (chainElemp_chainStep hf_map hg_map helem)

/-- `chainSteps f g · n` is injective on valid chain elements when `f` maps `P` into `Q`
injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma injOn_chainSteps {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) (n : ℕ) :
    Set.InjOn (fun elem ↦ chainSteps f g elem n) {e | chainElemp P Q e} := by
  induction n with
  | zero =>
    intro x _ y _ hxy
    exact hxy
  | succ n ih =>
    intro x hx y hy hxy
    simp only [chainSteps_succ] at hxy
    have hstep_eq := ih (chainElemp_chainStep hf_map hg_map hx)
      (chainElemp_chainStep hf_map hg_map hy) hxy
    exact injOn_chainStep hf_inj hg_inj hx hy hstep_eq

/-- Chain preorder (`chain<=`): `y` is reachable from `x` in finitely many forward steps. -/
def chainLe (f g : α → α) (x y : ChainElem α) : Prop :=
  ∃ n : ℕ, chainSteps f g x n = y

/-- Definitional unfolding of `chainLe`. -/
lemma chainLe_def (f g : α → α) (x y : ChainElem α) :
    chainLe f g x y = ∃ n : ℕ, chainSteps f g x n = y :=
  rfl

/-- Reflexivity of `chainLe`. -/
lemma chainLe_refl (f g : α → α) (x : ChainElem α) : chainLe f g x x :=
  ⟨0, rfl⟩

/-- Transitivity of `chainLe`. -/
lemma chainLe_trans {f g : α → α} {x y z : ChainElem α}
    (hxy : chainLe f g x y) (hyz : chainLe f g y z) : chainLe f g x z := by
  rcases hxy with ⟨m, hm⟩
  rcases hyz with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [chainSteps_add, hm, hn]

/-- Common predecessor implies comparability in `chainLe`. -/
lemma chainLe_total_of_le (f g : α → α) {z x y : ChainElem α}
    (hzx : chainLe f g z x) (hzy : chainLe f g z y) :
    chainLe f g x y ∨ chainLe f g y x := by
  rcases hzx with ⟨m, rfl⟩
  rcases hzy with ⟨n, rfl⟩
  rcases le_total m n with hle | hle
  · refine Or.inl ⟨n - m, ?_⟩
    rw [← chainSteps_add, Nat.add_sub_of_le hle]
  · refine Or.inr ⟨m - n, ?_⟩
    rw [← chainSteps_add, Nat.add_sub_of_le hle]

/-- Common successor among valid chain elements implies comparability in `chainLe` when `f` maps
`P` into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma chainLe_total_of_ge {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x y z : ChainElem α} (hx : chainElemp P Q x) (hy : chainElemp P Q y)
    (hxz : chainLe f g x z) (hyz : chainLe f g y z) :
    chainLe f g x y ∨ chainLe f g y x := by
  rcases hxz with ⟨m, hm⟩
  rcases hyz with ⟨n, hn⟩
  rcases le_total m n with hle | hle
  · refine Or.inr ⟨n - m, ?_⟩
    apply injOn_chainSteps hf_map hg_map hf_inj hg_inj m
      (chainElemp_chainSteps hf_map hg_map hy (n - m)) hx
    dsimp only
    rw [← chainSteps_add, Nat.add_comm (n - m) m, Nat.add_sub_of_le hle, hn, hm]
  · refine Or.inl ⟨m - n, ?_⟩
    apply injOn_chainSteps hf_map hg_map hf_inj hg_inj n
      (chainElemp_chainSteps hf_map hg_map hx (m - n)) hy
    dsimp only
    rw [← chainSteps_add, Nat.add_comm (m - n) n, Nat.add_sub_of_le hle, hm, hn]

/-- Chain equivalence relation (`chain=`): `chainLe x y ∨ chainLe y x` when both elements satisfy
`chainElemp`, falling back to `x = y` otherwise. -/
noncomputable def chainEq (P Q : Set α) (f g : α → α) (x y : ChainElem α) : Prop :=
  by
    classical
    exact if chainElemp P Q x ∧ chainElemp P Q y then
      chainLe f g x y ∨ chainLe f g y x
    else
      x = y

/-- Definitional unfolding of `chainEq`. -/
lemma chainEq_def (P Q : Set α) (f g : α → α) (x y : ChainElem α) :
    chainEq P Q f g x y =
      (by
        classical
        exact if chainElemp P Q x ∧ chainElemp P Q y then
          chainLe f g x y ∨ chainLe f g y x
        else
          x = y) :=
  rfl

/-- `chainEq` on valid chain elements reduces to comparability in `chainLe`. -/
@[simp, grind =]
lemma chainEq_iff_of_chainElemp {P Q : Set α} {f g : α → α} {x y : ChainElem α}
    (hx : chainElemp P Q x) (hy : chainElemp P Q y) :
    chainEq P Q f g x y ↔ chainLe f g x y ∨ chainLe f g y x := by
  classical
  rw [chainEq_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hx, hy⟩)

/-- Helper lemma: `chainEq` when at least one side fails `chainElemp`. -/
private lemma chainEq_iff_eq_of_not {P Q : Set α} {f g : α → α} {x y : ChainElem α}
    (h : ¬ (chainElemp P Q x ∧ chainElemp P Q y)) :
    chainEq P Q f g x y ↔ x = y := by
  classical
  rw [chainEq_def]
  simp only [h, ite_false]

/-- Reflexivity of `chainEq`. -/
lemma chainEq_refl (P Q : Set α) (f g : α → α) (x : ChainElem α) :
    chainEq P Q f g x x := by
  classical
  rw [chainEq_def]
  split_ifs
  · exact Or.inl (chainLe_refl f g x)
  · rfl

/-- Symmetry of `chainEq`. -/
lemma chainEq_symm {P Q : Set α} {f g : α → α} {x y : ChainElem α}
    (h : chainEq P Q f g x y) : chainEq P Q f g y x := by
  classical
  by_cases hxy : chainElemp P Q x ∧ chainElemp P Q y
  · rw [chainEq_iff_of_chainElemp hxy.1 hxy.2] at h
    rw [chainEq_iff_of_chainElemp hxy.2 hxy.1]
    exact h.symm
  · have hyx : ¬ (chainElemp P Q y ∧ chainElemp P Q x) := fun p ↦ hxy ⟨p.2, p.1⟩
    rw [chainEq_iff_eq_of_not hxy] at h
    rw [chainEq_iff_eq_of_not hyx]
    exact h.symm

/-- Transitivity of `chainEq` when `f` maps `P` into `Q` injectively on `P` and `g` maps `Q`
into `P` injectively on `Q`. -/
lemma chainEq_trans {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x y z : ChainElem α} (hxy : chainEq P Q f g x y) (hyz : chainEq P Q f g y z) :
    chainEq P Q f g x z := by
  classical
  by_cases hx : chainElemp P Q x <;> by_cases hy : chainElemp P Q y <;>
    by_cases hz : chainElemp P Q z
  · rw [chainEq_iff_of_chainElemp hx hy] at hxy
    rw [chainEq_iff_of_chainElemp hy hz] at hyz
    rw [chainEq_iff_of_chainElemp hx hz]
    rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy
    · exact Or.inl (chainLe_trans hxy hyz)
    · exact chainLe_total_of_ge hf_map hg_map hf_inj hg_inj hx hz hxy hzy
    · exact chainLe_total_of_le f g hyx hyz
    · exact Or.inr (chainLe_trans hzy hyx)
  · rw [chainEq_iff_eq_of_not (by tauto)] at hyz
    subst hyz
    exact False.elim (hz hy)
  · rw [chainEq_iff_eq_of_not (by tauto)] at hxy
    subst hxy
    exact False.elim (hy hx)
  · rw [chainEq_iff_eq_of_not (by tauto)] at hxy
    subst hxy
    exact False.elim (hy hx)
  · rw [chainEq_iff_eq_of_not (by tauto)] at hxy
    subst hxy
    exact hyz
  · rw [chainEq_iff_eq_of_not (by tauto)] at hyz
    subst hyz
    exact hxy
  · rw [chainEq_iff_eq_of_not (by tauto)] at hyz
    subst hyz
    exact hxy
  · rw [chainEq_iff_eq_of_not (by tauto)] at hxy hyz
    rw [chainEq_iff_eq_of_not (by tauto)]
    exact hxy.trans hyz

/-- `chainEq` is an equivalence relation on all tagged elements `ChainElem α` when `f` maps `P`
into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
theorem equivalence_chainEq {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    Equivalence (chainEq P Q f g) where
  refl := chainEq_refl P Q f g
  symm := chainEq_symm
  trans := chainEq_trans hf_map hg_map hf_inj hg_inj

end TaggedChains

section InitialElements

variable {α : Type u}

/-- Initial-element predicate (`initialp`): a `true`-tagged element is initial iff its value is
not in the image of `g`, and a `false`-tagged element is initial iff its value is not in the
image of `f`. -/
def initialp (P Q : Set α) (f g : α → α) (elem : ChainElem α) : Prop :=
  if elem.1 then ¬ inGImagep Q P g elem.2 else ¬ inFImagep P Q f elem.2

/-- Definitional unfolding of `initialp`. -/
lemma initialp_def (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    initialp P Q f g elem =
      if elem.1 then ¬ inGImagep Q P g elem.2 else ¬ inFImagep P Q f elem.2 :=
  rfl

/-- Simp characterization of `initialp` on a `true`-tagged element. -/
@[simp, grind =]
lemma initialp_true_iff (P Q : Set α) (f g : α → α) (x : α) :
    initialp P Q f g (chainElem true x) ↔ ¬ inGImagep Q P g x :=
  Iff.rfl

/-- Simp characterization of `initialp` on a `false`-tagged element. -/
@[simp, grind =]
lemma initialp_false_iff (P Q : Set α) (f g : α → α) (x : α) :
    initialp P Q f g (chainElem false x) ↔ ¬ inFImagep P Q f x :=
  Iff.rfl

/-- Alternative minimality characterization of initial elements (`initialp-alt`). -/
def initialpAlt (P Q : Set α) (f g : α → α) (elem : ChainElem α) : Prop :=
  ∀ x : ChainElem α, chainElemp P Q x → chainLe f g x elem → elem = x

/-- Definitional unfolding of `initialpAlt`. -/
lemma initialpAlt_def (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    initialpAlt P Q f g elem =
      ∀ x : ChainElem α, chainElemp P Q x → chainLe f g x elem → elem = x :=
  rfl

/-- Minimality of initial elements (`chain<=-of-arg1-and-initial`): when `f` maps `P` into `Q`
and `g` maps `Q` into `P`, if `x` is a valid chain element and `init` satisfies `initialp`, then
`chainLe f g x init ↔ x = init`. -/
theorem chainLe_of_initialp {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {x init : ChainElem α} (hx : chainElemp P Q x) (hinit : initialp P Q f g init) :
    chainLe f g x init ↔ x = init := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn
    | succ n =>
      exfalso
      rw [chainSteps_succ'] at hn
      let prev := chainSteps f g x n
      have hprev : chainElemp P Q prev := chainElemp_chainSteps hf_map hg_map hx n
      rcases init with ⟨pol, y⟩
      change chainStep f g prev = (pol, y) at hn
      rcases hprev_eq : prev with ⟨pol_p, x_p⟩
      rw [hprev_eq] at hn hprev
      cases pol_p <;> cases pol
      · have hpol := congrArg polarity hn
        cases hpol
      · have hval : g x_p = y := congrArg val hn
        change x_p ∈ Q at hprev
        change ¬ inGImagep Q P g y at hinit
        rw [← hval] at hinit
        exact hinit (inGImagep_g_of_mem hg_map hprev)
      · have hval : f x_p = y := congrArg val hn
        change x_p ∈ P at hprev
        change ¬ inFImagep P Q f y at hinit
        rw [← hval] at hinit
        exact hinit (inFImagep_f_of_mem hf_map hprev)
      · have hpol := congrArg polarity hn
        cases hpol
  · rintro rfl
    exact chainLe_refl f g x

/-- Equivalence of `initialp` and `initialpAlt` when `f` maps `P` into `Q` and `g` maps `Q` into
`P`. -/
theorem initialp_iff_initialpAlt {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P) (elem : ChainElem α) :
    initialp P Q f g elem ↔ initialpAlt P Q f g elem := by
  constructor
  · intro hinit x hx hle
    exact ((chainLe_of_initialp hf_map hg_map hx hinit).mp hle).symm
  · intro halt
    rcases elem with ⟨pol, y⟩
    cases pol with
    | true =>
      change ¬ inGImagep Q P g y
      intro hin
      have hg_dom : gInverse Q P g y ∈ Q := mem_dom_of_inGImagep hin
      have hgx : g (gInverse Q P g y) = y := g_gInverse_of_inGImagep hin
      have hstep : chainLe f g (chainElem false (gInverse Q P g y)) (chainElem true y) :=
        ⟨1, by simp only [chainSteps_succ, chainStep_false, chainSteps_zero, hgx]⟩
      have heq := halt (chainElem false (gInverse Q P g y)) hg_dom hstep
      have hpol := congrArg polarity heq
      cases hpol
    | false =>
      change ¬ inFImagep P Q f y
      intro hin
      have hf_dom : fInverse P Q f y ∈ P := mem_dom_of_inFImagep hin
      have hfx : f (fInverse P Q f y) = y := f_fInverse_of_inFImagep hin
      have hstep : chainLe f g (chainElem true (fInverse P Q f y)) (chainElem false y) :=
        ⟨1, by simp only [chainSteps_succ, chainStep_true, chainSteps_zero, hfx]⟩
      have heq := halt (chainElem true (fInverse P Q f y)) hf_dom hstep
      have hpol := congrArg polarity heq
      cases hpol

/-- Predicate stating that `init` is an initial element for `elem` (`initial-wrt`). -/
def initialWrt (P Q : Set α) (f g : α → α) (init elem : ChainElem α) : Prop :=
  chainElemp P Q init ∧ initialp P Q f g init ∧ chainLe f g init elem

/-- Definitional unfolding of `initialWrt`. -/
lemma initialWrt_def (P Q : Set α) (f g : α → α) (init elem : ChainElem α) :
    initialWrt P Q f g init elem =
      (chainElemp P Q init ∧ initialp P Q f g init ∧ chainLe f g init elem) :=
  rfl

/-- Characterization of `initialWrt`. -/
@[simp, grind =]
lemma initialWrt_iff (P Q : Set α) (f g : α → α) (init elem : ChainElem α) :
    initialWrt P Q f g init elem ↔
      chainElemp P Q init ∧ initialp P Q f g init ∧ chainLe f g init elem :=
  Iff.rfl

/-- `chainLe init x` and `chainEq init x` coincide when `f` maps `P` into `Q`, `g` maps `Q` into
`P`, `init` is a valid initial element, and `x` is a valid chain element. -/
lemma chainLe_iff_chainEq_of_initial {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {init x : ChainElem α} (hinit_elem : chainElemp P Q init)
    (hinit : initialp P Q f g init) (hx : chainElemp P Q x) :
    chainLe f g init x ↔ chainEq P Q f g init x := by
  rw [chainEq_iff_of_chainElemp hinit_elem hx]
  constructor
  · intro h
    exact Or.inl h
  · rintro (h | h)
    · exact h
    · rw [(chainLe_of_initialp hf_map hg_map hx hinit).mp h]
      exact chainLe_refl f g init

/-- Chosen initial element for `elem` via `Classical.epsilon` (`get-initial`). -/
noncomputable def getInitial (P Q : Set α) (f g : α → α) (elem : ChainElem α) : ChainElem α :=
  @Classical.epsilon (ChainElem α) ⟨elem⟩ (fun init ↦ initialWrt P Q f g init elem)

/-- Definitional unfolding of `getInitial`. -/
lemma getInitial_def (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    getInitial P Q f g elem =
      @Classical.epsilon (ChainElem α) ⟨elem⟩ (fun init ↦ initialWrt P Q f g init elem) :=
  rfl

/-- Predicate stating that `elem` belongs to a chain with an initial element (`exists-initial`). -/
def existsInitial (P Q : Set α) (f g : α → α) (elem : ChainElem α) : Prop :=
  initialWrt P Q f g (getInitial P Q f g elem) elem

/-- Definitional unfolding of `existsInitial`. -/
lemma existsInitial_def (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    existsInitial P Q f g elem = initialWrt P Q f g (getInitial P Q f g elem) elem :=
  rfl

/-- `existsInitial` holds iff there exists an `init` satisfying `initialWrt`. -/
lemma existsInitial_iff_exists (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    existsInitial P Q f g elem ↔ ∃ init : ChainElem α, initialWrt P Q f g init elem := by
  constructor
  · intro h
    exact ⟨getInitial P Q f g elem, h⟩
  · rintro ⟨init, hinit⟩
    exact @Classical.epsilon_spec (ChainElem α) (fun w ↦ initialWrt P Q f g w elem) ⟨init, hinit⟩

/-- Uniqueness of initial elements for `initialWrt` on comparable/related valid elements when `f`
maps `P` into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma initialWrt_unique {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {init₁ init₂ x y : ChainElem α} (hx : chainElemp P Q x) (hy : chainElemp P Q y)
    (hxy : chainEq P Q f g x y)
    (h₁ : initialWrt P Q f g init₁ x) (h₂ : initialWrt P Q f g init₂ y) :
    init₁ = init₂ := by
  have heq : chainEq P Q f g init₁ init₂ := by
    have hx₁ : chainEq P Q f g init₁ x :=
      (chainEq_iff_of_chainElemp h₁.1 hx).mpr (Or.inl h₁.2.2)
    have hy₂ : chainEq P Q f g y init₂ :=
      (chainEq_iff_of_chainElemp hy h₂.1).mpr (Or.inr h₂.2.2)
    exact chainEq_trans hf_map hg_map hf_inj hg_inj
      (chainEq_trans hf_map hg_map hf_inj hg_inj hx₁ hxy) hy₂
  rw [chainEq_iff_of_chainElemp h₁.1 h₂.1] at heq
  rcases heq with hle | hle
  · exact (chainLe_of_initialp hf_map hg_map h₁.1 h₂.2.1).mp hle
  · exact ((chainLe_of_initialp hf_map hg_map h₂.1 h₁.2.1).mp hle).symm

/-- `getInitial` is invariant along `chainEq` on valid chain elements when `f` maps `P` into `Q`
injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma getInitial_congr {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x y : ChainElem α} (hx : chainElemp P Q x) (hy : chainElemp P Q y)
    (hxy : chainEq P Q f g x y) (hex : existsInitial P Q f g x) :
    getInitial P Q f g x = getInitial P Q f g y := by
  have hex_y : existsInitial P Q f g y := by
    rw [existsInitial_iff_exists]
    refine ⟨getInitial P Q f g x, hex.1, hex.2.1, ?_⟩
    exact (chainLe_iff_chainEq_of_initial hf_map hg_map hex.1 hex.2.1 hy).mpr
      (chainEq_trans hf_map hg_map hf_inj hg_inj
        ((chainEq_iff_of_chainElemp hex.1 hx).mpr (Or.inl hex.2.2)) hxy)
  exact initialWrt_unique hf_map hg_map hf_inj hg_inj hx hy hxy hex hex_y

/-- `existsInitial` is invariant along `chainEq` on valid chain elements when `f` maps `P` into
`Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma existsInitial_congr {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x y : ChainElem α} (hx : chainElemp P Q x) (hy : chainElemp P Q y)
    (hxy : chainEq P Q f g x y) :
    existsInitial P Q f g x ↔ existsInitial P Q f g y := by
  constructor
  · intro hex
    rw [existsInitial_iff_exists]
    refine ⟨getInitial P Q f g x, hex.1, hex.2.1, ?_⟩
    exact (chainLe_iff_chainEq_of_initial hf_map hg_map hex.1 hex.2.1 hy).mpr
      (chainEq_trans hf_map hg_map hf_inj hg_inj
        ((chainEq_iff_of_chainElemp hex.1 hx).mpr (Or.inl hex.2.2)) hxy)
  · intro hex
    rw [existsInitial_iff_exists]
    refine ⟨getInitial P Q f g y, hex.1, hex.2.1, ?_⟩
    exact (chainLe_iff_chainEq_of_initial hf_map hg_map hex.1 hex.2.1 hx).mpr
      (chainEq_trans hf_map hg_map hf_inj hg_inj
        ((chainEq_iff_of_chainElemp hex.1 hy).mpr (Or.inl hex.2.2)) (chainEq_symm hxy))

/-- Membership in a $Q$-stopper (`in-q-stopper`): the chain element has an initial element whose
polarity is `false` (i.e., lies in $Q$). -/
def inQStopper (P Q : Set α) (f g : α → α) (elem : ChainElem α) : Prop :=
  existsInitial P Q f g elem ∧ ¬ polarity (getInitial P Q f g elem)

/-- Definitional unfolding of `inQStopper`. -/
lemma inQStopper_def (P Q : Set α) (f g : α → α) (elem : ChainElem α) :
    inQStopper P Q f g elem =
      (existsInitial P Q f g elem ∧ ¬ polarity (getInitial P Q f g elem)) :=
  rfl

/-- `inQStopper` is invariant along `chainEq` on valid chain elements when `f` maps `P` into `Q`
injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
lemma inQStopper_congr {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x y : ChainElem α} (hx : chainElemp P Q x) (hy : chainElemp P Q y)
    (hxy : chainEq P Q f g x y) :
    inQStopper P Q f g x ↔ inQStopper P Q f g y := by
  constructor
  · rintro ⟨hex, hpol⟩
    have hex_y := (existsInitial_congr hf_map hg_map hf_inj hg_inj hx hy hxy).mp hex
    have heq_init := getInitial_congr hf_map hg_map hf_inj hg_inj hx hy hxy hex
    exact ⟨hex_y, heq_init ▸ hpol⟩
  · rintro ⟨hex, hpol⟩
    have hex_x := (existsInitial_congr hf_map hg_map hf_inj hg_inj hx hy hxy).mpr hex
    have heq_init := getInitial_congr hf_map hg_map hf_inj hg_inj hy hx (chainEq_symm hxy) hex
    exact ⟨hex_x, heq_init ▸ hpol⟩

end InitialElements

end Papers.arxiv_2507_19008
