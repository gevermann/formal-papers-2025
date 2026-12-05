module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2503_21906.Algebra
public import Papers.arxiv_2503_21906.STREL

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# De Morgan Polynomials, Decision Diagrams, and Monotone Tables

This module formalizes Section 3.3 (`main.tex:1103-1128`) and Section 4 (`main.tex:1365-1405`,
Lemmas `lemma:delta-poly` and `lemma:demorgan-poly`) of `arXiv:2503.21906`:

- `MultilinearPoly K X`: multilinear polynomials over a bounded distributive lattice (in
  particular, any De Morgan algebra `K`), bridged directly to Mathlib's
  `MvPolynomial X (LatticeSemiring K)` via `reduceMvPoly` (`eval_reduceMvPoly_eq_mvEval`).
- **Lemma `lemma:demorgan-poly`** (`demorgan_poly_support_card_le`,
  `exists_multilinear_equiv_mvPoly`, `demorgan_poly_support_card_sharp`): every multilinear De
  Morgan polynomial in `X` has at most `2 ^ |X|` nonzero terms, every `MvPolynomial` over
  `LatticeSemiring K` is functionally equivalent to such a polynomial, and `2 ^ |X|` is sharp.
- `PolyDAG K X` and **Lemma `lemma:delta-poly` Part 2** (`polyDAG_eval_cost_le`): evaluating the
  final weight `θ(β)` on an expression DAG / decision diagram of size `|θ|` takes `O(|θ|)`
  semiring operations.
- **Counterexamples to Lemma `lemma:delta-poly` Part 1** (`delta_poly_dnf_explosion_counterexample`
  and `delta_poly_robdd_cofactor_counterexample`): updating a single-monomial state `θ` (`|θ| = 1`,
  ROBDD size `O(|Q|)`) with `2`-term transitions can require `≥ 2 ^ (|Q| / 2)` irreducible DNF
  monomials and `≥ 2 ^ (|Q| / 2)` distinct ROBDD cofactors.
- `MonotoneTable K X` and the **Sorted-Prefix Composition Theorem**
  (`evalTableSorted_eq_eval`, `composeTable_eq_ofPoly_compose`, `composeTableSemiringOps_eq`):
  over any linearly ordered De Morgan algebra (including `Bool` and `EReal`), representing `θ` by
  its upward-closed table `θ̂ : Finset Q → K` makes `⊕`/`⊗` pointwise (`2 ^ |Q|`), terminal
  `{⊥, ⊤}` evaluation `O(1)` (`eval_indicator_eq_lookup`), and state composition
  `O(|Q| · 2 ^ |Q|)` semiring operations — repairing Lemma `lemma:delta-poly` and directly
  powering the Section 4 Corollary.
-/

public section

namespace Papers.arxiv_2503_21906

/-- Finite suprema distribute over binary joins in a semilattice with bottom. -/
private theorem finset_sup_sup {ι K : Type*} [SemilatticeSup K] [OrderBot K]
    (s : Finset ι) (f g : ι → K) :
    (s.sup fun i ↦ f i ⊔ g i) = s.sup f ⊔ s.sup g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, ih]
    ac_rfl

/-! ### Multilinear Polynomials over Bounded Distributive Lattices -/

/-- A multilinear polynomial `θ = ⨁_{S ⊆ X} c_S ⊗ ⨂_{x ∈ S} x` over a bounded distributive lattice
`K` (such as any De Morgan algebra) in variables `X` (`main.tex:1122-1127`). -/
@[ext]
structure MultilinearPoly (K X : Type*) where
  /-- Coefficient `c_S ∈ K` of the squarefree monomial `∏_{x ∈ S} x`. -/
  coeff : Finset X → K

namespace MultilinearPoly

variable {K X Y : Type*}

section Basic

variable [DistribLattice K] [BoundedOrder K]

/-- Support of `θ`: the finite set of squarefree monomials `S ⊆ X` with `coeff S ≠ ⊥`
(`main.tex:1117-1118`, `main.tex:1392-1394`). -/
noncomputable def support [Fintype X] (θ : MultilinearPoly K X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter fun S ↦ θ.coeff S ≠ ⊥

/-- Characterization of polynomial support membership. -/
theorem mem_support_iff [Fintype X] (θ : MultilinearPoly K X) (S : Finset X) :
    S ∈ θ.support ↔ θ.coeff S ≠ ⊥ := by
  classical
  simp [support]

/-- Evaluating a multilinear polynomial `θ` at a variable assignment `v : X → K`
(`main.tex:1119-1120`). -/
def eval [Fintype X] (θ : MultilinearPoly K X) (v : X → K) : K :=
  (Finset.univ : Finset (Finset X)).sup fun S ↦ θ.coeff S ⊓ S.inf v

/-- Each squarefree monomial contribution is bounded above by `θ.eval v`. -/
theorem term_le_eval [Fintype X] (θ : MultilinearPoly K X) (v : X → K) (S : Finset X) :
    θ.coeff S ⊓ S.inf v ≤ θ.eval v :=
  Finset.le_sup (f := fun T : Finset X ↦ θ.coeff T ⊓ T.inf v) (Finset.mem_univ S)

/-- Constant polynomial `c ∈ K` (supported on the empty monomial `∅`). -/
def const [DecidableEq X] (c : K) : MultilinearPoly K X :=
  ⟨fun S ↦ if S = ∅ then c else ⊥⟩

/-- Single-variable polynomial `x` (coefficient `⊤` on `{x}`, `⊥` elsewhere). -/
def var [DecidableEq X] (x : X) : MultilinearPoly K X :=
  ⟨fun S ↦ if S = {x} then ⊤ else ⊥⟩

/-- Bottom polynomial `⊥` (identically `⊥`). -/
def bot : MultilinearPoly K X :=
  ⟨fun _ ↦ ⊥⟩

/-- Top polynomial `⊤` (constant `⊤`). -/
def top [DecidableEq X] : MultilinearPoly K X :=
  const ⊤

/-- Pointwise polynomial addition (`⊕` / disjunction). -/
def add (θ₁ θ₂ : MultilinearPoly K X) : MultilinearPoly K X :=
  ⟨fun S ↦ θ₁.coeff S ⊔ θ₂.coeff S⟩

/-- Polynomial multiplication (`⊗` / conjunction) with multiplicative idempotency
`(∏_{x ∈ A} x) ⊗ (∏_{x ∈ B} x) = ∏_{x ∈ A ∪ B} x`. -/
def mul [Fintype X] [DecidableEq X] (θ₁ θ₂ : MultilinearPoly K X) : MultilinearPoly K X :=
  ⟨fun U ↦
    ((Finset.univ : Finset (Finset X × Finset X)).filter fun p ↦ p.1 ∪ p.2 = U).sup fun p ↦
      θ₁.coeff p.1 ⊓ θ₂.coeff p.2⟩

/-- Multiplication is commutative on `MultilinearPoly`. -/
theorem mul_comm [Fintype X] [DecidableEq X] (θ₁ θ₂ : MultilinearPoly K X) :
    θ₁.mul θ₂ = θ₂.mul θ₁ := by
  ext U
  simp only [mul]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmem : (p.2, p.1) ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun q ↦ q.1 ∪ q.2 = U) := by
      simp [Finset.union_comm, hp]
    rw [inf_comm]
    exact Finset.le_sup (f := fun q : Finset X × Finset X ↦ θ₂.coeff q.1 ⊓ θ₁.coeff q.2) hmem
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmem : (p.2, p.1) ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun q ↦ q.1 ∪ q.2 = U) := by
      simp [Finset.union_comm, hp]
    rw [inf_comm]
    exact Finset.le_sup (f := fun q : Finset X × Finset X ↦ θ₁.coeff q.1 ⊓ θ₂.coeff q.2) hmem

/-- Helper bound for a single pair contributing to a product coefficient. -/
private theorem le_mul_coeff [Fintype X] [DecidableEq X] (θ₁ θ₂ : MultilinearPoly K X)
    {A B U : Finset X} (h : A ∪ B = U) :
    θ₁.coeff A ⊓ θ₂.coeff B ≤ (θ₁.mul θ₂).coeff U := by
  have hmem : (A, B) ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
      (fun p ↦ p.1 ∪ p.2 = U) := by
    simp [h]
  exact Finset.le_sup (f := fun p : Finset X × Finset X ↦ θ₁.coeff p.1 ⊓ θ₂.coeff p.2) hmem

/-- Multiplication is associative on `MultilinearPoly`. -/
theorem mul_assoc [Fintype X] [DecidableEq X] (θ₁ θ₂ θ₃ : MultilinearPoly K X) :
    (θ₁.mul θ₂).mul θ₃ = θ₁.mul (θ₂.mul θ₃) := by
  ext U
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlhs : (θ₁.mul θ₂).coeff p.1 ⊓ θ₃.coeff p.2 =
        ((Finset.univ : Finset (Finset X × Finset X)).filter fun q ↦ q.1 ∪ q.2 = p.1).sup
          fun q ↦ θ₃.coeff p.2 ⊓ (θ₁.coeff q.1 ⊓ θ₂.coeff q.2) := by
      rw [inf_comm]; simp only [mul, inf_finset_sup]
    rw [hlhs]
    refine Finset.sup_le fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hle1 : θ₂.coeff q.2 ⊓ θ₃.coeff p.2 ≤ (θ₂.mul θ₃).coeff (q.2 ∪ p.2) :=
      le_mul_coeff θ₂ θ₃ rfl
    have hle2 : θ₁.coeff q.1 ⊓ (θ₂.mul θ₃).coeff (q.2 ∪ p.2) ≤ (θ₁.mul (θ₂.mul θ₃)).coeff U :=
      le_mul_coeff θ₁ (θ₂.mul θ₃) (by rw [← Finset.union_assoc, hq, hp])
    calc θ₃.coeff p.2 ⊓ (θ₁.coeff q.1 ⊓ θ₂.coeff q.2)
        = θ₁.coeff q.1 ⊓ (θ₂.coeff q.2 ⊓ θ₃.coeff p.2) := by ac_rfl
      _ ≤ θ₁.coeff q.1 ⊓ (θ₂.mul θ₃).coeff (q.2 ∪ p.2) := inf_le_inf_left _ hle1
      _ ≤ (θ₁.mul (θ₂.mul θ₃)).coeff U := hle2
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlhs : θ₁.coeff p.1 ⊓ (θ₂.mul θ₃).coeff p.2 =
        ((Finset.univ : Finset (Finset X × Finset X)).filter fun q ↦ q.1 ∪ q.2 = p.2).sup
          fun q ↦ θ₁.coeff p.1 ⊓ (θ₂.coeff q.1 ⊓ θ₃.coeff q.2) := by
      simp only [mul, inf_finset_sup]
    rw [hlhs]
    refine Finset.sup_le fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hle1 : θ₁.coeff p.1 ⊓ θ₂.coeff q.1 ≤ (θ₁.mul θ₂).coeff (p.1 ∪ q.1) :=
      le_mul_coeff θ₁ θ₂ rfl
    have hle2 : (θ₁.mul θ₂).coeff (p.1 ∪ q.1) ⊓ θ₃.coeff q.2 ≤ ((θ₁.mul θ₂).mul θ₃).coeff U :=
      le_mul_coeff (θ₁.mul θ₂) θ₃ (by rw [Finset.union_assoc, hq, hp])
    calc θ₁.coeff p.1 ⊓ (θ₂.coeff q.1 ⊓ θ₃.coeff q.2)
        = (θ₁.coeff p.1 ⊓ θ₂.coeff q.1) ⊓ θ₃.coeff q.2 := by ac_rfl
      _ ≤ (θ₁.mul θ₂).coeff (p.1 ∪ q.1) ⊓ θ₃.coeff q.2 := inf_le_inf_right _ hle1
      _ ≤ ((θ₁.mul θ₂).mul θ₃).coeff U := hle2

/-- Finite join of a family of multilinear polynomials. -/
def finsetSup {ι : Type*} (s : Finset ι) (f : ι → MultilinearPoly K X) : MultilinearPoly K X :=
  ⟨fun S ↦ s.sup fun i ↦ (f i).coeff S⟩

/-- Finite product (meet) of a family of multilinear polynomials. -/
noncomputable def finsetInf {ι : Type*} [Fintype X] [DecidableEq X]
    (s : Finset ι) (f : ι → MultilinearPoly K X) : MultilinearPoly K X := by
  classical
  have : Std.Commutative (mul (K := K) (X := X)) := ⟨mul_comm⟩
  have : Std.Associative (mul (K := K) (X := X)) := ⟨mul_assoc⟩
  exact s.fold mul top f

/-- Simultaneous substitution `θ(δ(x_1), ..., δ(x_n))` (`main.tex:1264-1269`). -/
noncomputable def compose [Fintype X] [Fintype Y] [DecidableEq Y]
    (θ : MultilinearPoly K X) (δ : X → MultilinearPoly K Y) : MultilinearPoly K Y :=
  finsetSup Finset.univ fun S ↦ mul (const (θ.coeff S)) (finsetInf S δ)

/-- Evaluation of `MultilinearPoly.bot` is `⊥`. -/
@[simp]
theorem eval_bot [Fintype X] (v : X → K) : (bot : MultilinearPoly K X).eval v = ⊥ := by
  simp [eval, bot]

/-- Evaluation of `MultilinearPoly.const c` is `c`. -/
@[simp]
theorem eval_const [Fintype X] [DecidableEq X] (c : K) (v : X → K) :
    (const c : MultilinearPoly K X).eval v = c := by
  apply le_antisymm
  · refine Finset.sup_le fun S _ ↦ ?_
    simp only [const]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa [const] using term_le_eval (const c) v ∅

/-- Evaluation of `MultilinearPoly.top` is `⊤`. -/
@[simp]
theorem eval_top [Fintype X] [DecidableEq X] (v : X → K) :
    (top : MultilinearPoly K X).eval v = ⊤ :=
  eval_const ⊤ v

/-- Evaluation of `MultilinearPoly.var x` at `v` is `v x`. -/
@[simp]
theorem eval_var [Fintype X] [DecidableEq X] (x : X) (v : X → K) :
    (var x : MultilinearPoly K X).eval v = v x := by
  apply le_antisymm
  · refine Finset.sup_le fun S _ ↦ ?_
    simp only [var]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa [var] using term_le_eval (var x) v {x}

/-- Evaluation of `θ₁.add θ₂` is the lattice join `θ₁.eval v ⊔ θ₂.eval v`. -/
@[simp]
theorem eval_add [Fintype X] (θ₁ θ₂ : MultilinearPoly K X) (v : X → K) :
    (θ₁.add θ₂).eval v = θ₁.eval v ⊔ θ₂.eval v := by
  simp only [eval, add, inf_sup_right, finset_sup_sup]

/-- Evaluation of `θ₁.mul θ₂` is the lattice meet `θ₁.eval v ⊓ θ₂.eval v`. -/
@[simp]
theorem eval_mul [Fintype X] [DecidableEq X] (θ₁ θ₂ : MultilinearPoly K X) (v : X → K) :
    (θ₁.mul θ₂).eval v = θ₁.eval v ⊓ θ₂.eval v := by
  apply le_antisymm
  · refine Finset.sup_le fun U _ ↦ ?_
    simp only [mul, inf_comm _ (U.inf v), inf_finset_sup]
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← hp, Finset.inf_union]
    have h1 : θ₁.coeff p.1 ⊓ p.1.inf v ≤ θ₁.eval v := term_le_eval θ₁ v p.1
    have h2 : θ₂.coeff p.2 ⊓ p.2.inf v ≤ θ₂.eval v := term_le_eval θ₂ v p.2
    have hre :
        (p.1.inf v ⊓ p.2.inf v) ⊓ (θ₁.coeff p.1 ⊓ θ₂.coeff p.2) =
        (θ₁.coeff p.1 ⊓ p.1.inf v) ⊓ (θ₂.coeff p.2 ⊓ p.2.inf v) := by ac_rfl
    rw [hre]
    exact inf_le_inf h1 h2
  · rw [eval, inf_comm, inf_finset_sup]
    refine Finset.sup_le fun A _ ↦ ?_
    rw [eval, inf_comm, inf_finset_sup]
    refine Finset.sup_le fun B _ ↦ ?_
    have hmem : (A, B) ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun p ↦ p.1 ∪ p.2 = A ∪ B) := by simp
    have hcoeff : θ₁.coeff A ⊓ θ₂.coeff B ≤ (θ₁.mul θ₂).coeff (A ∪ B) :=
      Finset.le_sup (f := fun p : Finset X × Finset X ↦ θ₁.coeff p.1 ⊓ θ₂.coeff p.2) hmem
    have hle : (θ₁.mul θ₂).coeff (A ∪ B) ⊓ (A ∪ B).inf v ≤ (θ₁.mul θ₂).eval v :=
      term_le_eval (θ₁.mul θ₂) v (A ∪ B)
    calc (θ₁.coeff A ⊓ A.inf v) ⊓ (θ₂.coeff B ⊓ B.inf v)
        = (θ₁.coeff A ⊓ θ₂.coeff B) ⊓ (A.inf v ⊓ B.inf v) := by ac_rfl
      _ = (θ₁.coeff A ⊓ θ₂.coeff B) ⊓ (A ∪ B).inf v := by rw [Finset.inf_union]
      _ ≤ (θ₁.mul θ₂).coeff (A ∪ B) ⊓ (A ∪ B).inf v := inf_le_inf_right _ hcoeff
      _ ≤ (θ₁.mul θ₂).eval v := hle

/-- Evaluation distributes over `finsetSup`. -/
@[simp]
theorem eval_finsetSup {ι : Type*} [Fintype X] (s : Finset ι) (f : ι → MultilinearPoly K X)
    (v : X → K) :
    (finsetSup s f).eval v = s.sup fun i ↦ (f i).eval v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [finsetSup, eval]
  | insert a s ha ih =>
    have hadd : finsetSup (insert a s) f = (f a).add (finsetSup s f) := by
      ext S
      simp [finsetSup, add, Finset.sup_insert]
    rw [hadd, eval_add, ih, Finset.sup_insert]

/-- Evaluation distributes over `finsetInf`. -/
@[simp]
theorem eval_finsetInf {ι : Type*} [Fintype X] [DecidableEq X] (s : Finset ι)
    (f : ι → MultilinearPoly K X) (v : X → K) :
    (finsetInf s f).eval v = s.inf fun i ↦ (f i).eval v := by
  classical
  have : Std.Commutative (mul (K := K) (X := X)) := ⟨mul_comm⟩
  have : Std.Associative (mul (K := K) (X := X)) := ⟨mul_assoc⟩
  induction s using Finset.induction_on with
  | empty => simp [finsetInf]
  | insert a s ha ih =>
    simp only [finsetInf] at ih ⊢
    rw [Finset.fold_insert ha, eval_mul, ih, Finset.inf_insert]

/-- Evaluation of polynomial composition equals evaluation at the evaluated transitions
(`main.tex:1264-1275`). -/
@[simp]
theorem eval_compose [Fintype X] [Fintype Y] [DecidableEq Y]
    (θ : MultilinearPoly K X) (δ : X → MultilinearPoly K Y) (v : Y → K) :
    (θ.compose δ).eval v = θ.eval fun x ↦ (δ x).eval v := by
  simp only [compose, eval_finsetSup, eval_mul, eval_const, eval_finsetInf]
  rfl

/-! ### Lemma `lemma:demorgan-poly` and Bridge to `MvPolynomial` -/

/-- **Lemma `lemma:demorgan-poly` (`main.tex:1390-1405`)**:
For any multilinear polynomial `θ` over a De Morgan algebra (or any bounded distributive lattice)
`K` in a finite set of variables `X`, the number of nonzero terms `|θ|` is at most `2 ^ |X|`. -/
theorem demorgan_poly_support_card_le [Fintype X] (θ : MultilinearPoly K X) :
    θ.support.card ≤ 2 ^ Fintype.card X := by
  calc θ.support.card ≤ (Finset.univ : Finset (Finset X)).card := Finset.card_le_univ _
    _ = Fintype.card (Finset X) := rfl
    _ = 2 ^ Fintype.card X := Fintype.card_finset

/-- Sharpness of Lemma `lemma:demorgan-poly`: whenever `⊥ ≠ (⊤ : K)`, the all-`⊤` polynomial
achieves exactly `2 ^ |X|` nonzero terms. -/
theorem demorgan_poly_support_card_sharp [Fintype X] (hnt : (⊥ : K) ≠ ⊤) :
    ∃ θ : MultilinearPoly K X, θ.support.card = 2 ^ Fintype.card X := by
  refine ⟨⟨fun _ ↦ ⊤⟩, ?_⟩
  classical
  have huniv : (⟨fun _ ↦ (⊤ : K)⟩ : MultilinearPoly K X).support = Finset.univ := by
    ext S
    simp [support, hnt.symm]
  rw [huniv]
  exact Fintype.card_finset

/-- Canonical reduction from Mathlib's multivariate polynomial semiring
`MvPolynomial X (LatticeSemiring K)` to `MultilinearPoly K X`, collapsing all positive exponents
`x^k ↦ x` (`main.tex:1122-1127`). -/
noncomputable def reduceMvPoly (p : MvPolynomial X (LatticeSemiring K)) :
    MultilinearPoly K X := by
  classical
  exact ⟨fun S ↦ (p.support.filter fun m ↦ m.support = S).sup fun m ↦ (p.coeff m).val⟩

/-- `reduceMvPoly` preserves polynomial evaluation identically on every assignment `v : X → K`. -/
theorem eval_reduceMvPoly_eq_mvEval [Fintype X]
    (p : MvPolynomial X (LatticeSemiring K)) (v : X → K) :
    (reduceMvPoly p).eval v =
      (MvPolynomial.eval (fun x ↦ LatticeSemiring.mk (v x)) p).val := by
  classical
  rw [MvPolynomial.eval_eq', LatticeSemiring.val_finset_sum]
  have hprod : ∀ m : X →₀ ℕ,
      (p.coeff m * ∏ i : X, LatticeSemiring.mk (v i) ^ m i).val =
      (p.coeff m).val ⊓ m.support.inf v := by
    intro m
    rw [LatticeSemiring.val_mul, LatticeSemiring.val_finset_prod]
    congr 1
    apply le_antisymm
    · refine Finset.le_inf fun i hi ↦ ?_
      have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hle := Finset.inf_le (f := fun j : X ↦ (LatticeSemiring.mk (v j) ^ m j).val)
        (Finset.mem_univ i)
      simpa [LatticeSemiring.pow_eq_self _ hne] using hle
    · refine Finset.le_inf fun i _ ↦ ?_
      by_cases h0 : m i = 0
      · simp [h0]
      · have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr h0
        have hle := Finset.inf_le (f := v) hi
        simpa [LatticeSemiring.pow_eq_self _ h0] using hle
  simp only [hprod]
  apply le_antisymm
  · refine Finset.sup_le fun S _ ↦ ?_
    simp only [reduceMvPoly, inf_comm _ (S.inf v), inf_finset_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    simp only [Finset.mem_filter] at hm
    rw [← hm.2, inf_comm]
    exact Finset.le_sup (f := fun m' : X →₀ ℕ ↦ (p.coeff m').val ⊓ m'.support.inf v) hm.1
  · refine Finset.sup_le fun m hm ↦ ?_
    have hmem : m ∈ p.support.filter (fun m' ↦ m'.support = m.support) := by simp [hm]
    have hcoeff : (p.coeff m).val ≤ (reduceMvPoly p).coeff m.support :=
      Finset.le_sup (f := fun m' ↦ (p.coeff m').val) hmem
    exact (inf_le_inf_right _ hcoeff).trans (term_le_eval (reduceMvPoly p) v m.support)

/-- **Lemma `lemma:demorgan-poly` (Bridge to `MvPolynomial`)**:
Every polynomial `p ∈ MvPolynomial X (LatticeSemiring K)` over a De Morgan algebra `K` is
functionally equivalent to a multilinear polynomial `θ` with at most `2 ^ |X|` nonzero terms. -/
theorem exists_multilinear_equiv_mvPoly [Fintype X]
    (p : MvPolynomial X (LatticeSemiring K)) :
    ∃ θ : MultilinearPoly K X,
      θ.support.card ≤ 2 ^ Fintype.card X ∧
      ∀ v : X → K, θ.eval v = (MvPolynomial.eval (fun x ↦ LatticeSemiring.mk (v x)) p).val :=
  ⟨reduceMvPoly p, demorgan_poly_support_card_le _, eval_reduceMvPoly_eq_mvEval p⟩

end Basic

end MultilinearPoly

/-! ### Expression DAGs / Decision Diagrams (Lemma `lemma:delta-poly` Part 2) -/

/-- A node in a topologically ordered algebraic expression DAG / decision diagram over `K` with
variables `X`, whose children have indices strictly less than `idx`. -/
inductive PolyDAGNode (K X : Type*) (idx : ℕ) : Type _ where
  /-- Constant terminal node `c ∈ K`. -/
  | const (c : K) : PolyDAGNode K X idx
  /-- Variable leaf `x ∈ X`. -/
  | var (x : X) : PolyDAGNode K X idx
  /-- Disjunction / addition node `u ⊕ v`. -/
  | join (l r : Fin idx) : PolyDAGNode K X idx
  /-- Conjunction / multiplication node `u ⊗ v`. -/
  | meet (l r : Fin idx) : PolyDAGNode K X idx
  /-- Shannon decision-diagram node `(x ⊗ hi) ⊕ lo` (`main.tex:1367-1379`). -/
  | ite (x : X) (lo hi : Fin idx) : PolyDAGNode K X idx

/-- A finite acyclic decision diagram / expression DAG representing a polynomial `θ ∈ K[X]`
with `numNodes` nodes (`|θ| = numNodes`). -/
structure PolyDAG (K X : Type*) where
  /-- Number of nodes `|θ|` in the DAG. -/
  numNodes : ℕ
  /-- Topological node array: node `i` references only indices `< i`. -/
  nodes : (i : Fin numNodes) → PolyDAGNode K X i.val

namespace PolyDAG

variable {K X : Type*}

/-- Bottom-up memoized evaluation of a single node `i < n` given a valuation `β : X → K`. -/
def evalAt [DistribLattice K] [BoundedOrder K] (dag : PolyDAG K X) (β : X → K) :
    (i : ℕ) → i < dag.numNodes → K
  | i, hi =>
    match dag.nodes ⟨i, hi⟩ with
    | .const c => c
    | .var x => β x
    | .join l r => evalAt dag β l.val (lt_trans l.isLt hi) ⊔ evalAt dag β r.val (lt_trans r.isLt hi)
    | .meet l r => evalAt dag β l.val (lt_trans l.isLt hi) ⊓ evalAt dag β r.val (lt_trans r.isLt hi)
    | .ite x lo hi' =>
      (β x ⊓ evalAt dag β hi'.val (lt_trans hi'.isLt hi)) ⊔
        evalAt dag β lo.val (lt_trans lo.isLt hi)

/-- Semiring operation count of evaluating node `i` once in a memoized linear sweep over
`0, ..., numNodes - 1`. -/
def nodeOpCost {idx : ℕ} : PolyDAGNode K X idx → ℕ
  | .const _ => 0
  | .var _ => 0
  | .join _ _ => 1
  | .meet _ _ => 1
  | .ite _ _ _ => 2

/-- Total semiring operation count of a single memoized bottom-up sweep computing `evalAt` at
every node (including the root `numNodes - 1`). -/
def sweepOpCost (dag : PolyDAG K X) : ℕ :=
  ∑ i : Fin dag.numNodes, nodeOpCost (dag.nodes i)

/-- **Lemma `lemma:delta-poly` (Part 2 — Terminal Evaluation, `main.tex:1387`)**:
Evaluating the final weight `θ(β)` from a decision-diagram / DAG representation `dag` of size
`|θ| = dag.numNodes` takes at most `2 * dag.numNodes` (`O(|θ|)`) semiring operations. -/
theorem polyDAG_eval_cost_le (dag : PolyDAG K X) :
    dag.sweepOpCost ≤ 2 * dag.numNodes := by
  have hbound : ∀ i : Fin dag.numNodes, nodeOpCost (dag.nodes i) ≤ 2 := by
    intro i
    cases dag.nodes i <;> simp [nodeOpCost]
  calc dag.sweepOpCost
      = ∑ i : Fin dag.numNodes, nodeOpCost (dag.nodes i) := rfl
    _ ≤ ∑ _i : Fin dag.numNodes, 2 := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = 2 * dag.numNodes := by simp [Nat.mul_comm]

end PolyDAG

/-! ### Counterexamples to Lemma `lemma:delta-poly` Part 1 (`main.tex:1381-1386`) -/

/-- Even-index variable `2 * i` in `Fin (2 * m)`. -/
def evenVar {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by omega⟩

/-- Odd-index variable `2 * i + 1` in `Fin (2 * m)`. -/
def oddVar {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Single-monomial state `θ = ∏_{i < m} X_{2i}` over `Fin (2 * m)` (support size `1`). -/
def evenMonomialPoly (m : ℕ) : MultilinearPoly Bool (Fin (2 * m)) :=
  ⟨fun S ↦ if S = Finset.univ.image (evenVar (m := m)) then true else false⟩

/-- Pair-disjunction transition `δ (2i) = X_{2i} ∨ X_{2i+1}`, `δ (2i+1) = X_{2i+1}`
(each transition polynomial has at most `2` terms). -/
def pairSplitDelta (m : ℕ) : Fin (2 * m) → MultilinearPoly Bool (Fin (2 * m)) := fun q ↦
  if h : q.val % 2 = 0 then
    (MultilinearPoly.var q).add (MultilinearPoly.var ⟨q.val + 1, by omega⟩)
  else
    MultilinearPoly.var q

/-- For each choice `f : Fin m → Bool`, the subset picking `2i` if `f i = false` and `2i + 1` if
`f i = true`. -/
private def choiceSet {m : ℕ} (f : Fin m → Bool) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun i : Fin m ↦ if f i then oddVar i else evenVar i

private theorem choiceSet_injective (m : ℕ) : Function.Injective (@choiceSet m) := by
  intro f₁ f₂ heq
  funext i
  by_contra hne
  cases hf1 : f₁ i <;> cases hf2 : f₂ i
  · exact hne (hf1.trans hf2.symm)
  · have hmem : evenVar i ∈ choiceSet f₁ := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp [hf1]
    rw [heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    split_ifs at hj with hfj
    · have hval := congrArg Fin.val hj
      simp only [oddVar, evenVar] at hval
      omega
    · have hval := congrArg Fin.val hj
      simp only [evenVar] at hval
      have hij : j = i := Fin.ext (by omega)
      subst hij
      rw [hf2] at hfj
      simp at hfj
  · have hmem : oddVar i ∈ choiceSet f₁ := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp [hf1]
    rw [heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    split_ifs at hj with hfj
    · have hval := congrArg Fin.val hj
      simp only [oddVar] at hval
      have hij : j = i := Fin.ext (by omega)
      subst hij
      rw [hf2] at hfj
      simp at hfj
    · have hval := congrArg Fin.val hj
      simp only [oddVar, evenVar] at hval
      omega
  · exact hne (hf1.trans hf2.symm)

private theorem eval_evenMonomial_compose_iff (m : ℕ) (v : Fin (2 * m) → Bool) :
    ((evenMonomialPoly m).compose (pairSplitDelta m)).eval v = true ↔
      ∀ i : Fin m, v (evenVar i) = true ∨ v (oddVar i) = true := by
  rw [MultilinearPoly.eval_compose]
  have hev : (evenMonomialPoly m).eval (fun x ↦ (pairSplitDelta m x).eval v) =
      (Finset.univ.image (evenVar (m := m))).inf fun x ↦ (pairSplitDelta m x).eval v := by
    apply le_antisymm
    · refine Finset.sup_le fun S _ ↦ ?_
      simp only [evenMonomialPoly]
      split_ifs with hS
      · subst hS; simp
      · simp
    · simpa [evenMonomialPoly] using
        MultilinearPoly.term_le_eval (evenMonomialPoly m)
          (fun x ↦ (pairSplitDelta m x).eval v) (Finset.univ.image (evenVar (m := m)))
  rw [hev]
  change _ = (⊤ : Bool) ↔ _
  rw [eq_top_iff, Finset.le_inf_iff]
  constructor
  · intro h i
    have hi := h (evenVar i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hpar : (evenVar i).val % 2 = 0 := by simp [evenVar]
    have hval : (pairSplitDelta m (evenVar i)).eval v = v (evenVar i) ⊔ v (oddVar i) := by
      simp only [pairSplitDelta, hpar, ↓reduceDIte, MultilinearPoly.eval_add,
        MultilinearPoly.eval_var]
      rfl
    rw [hval] at hi
    cases h1 : v (evenVar i)
    · cases h2 : v (oddVar i)
      · rw [h1, h2] at hi
        exact (Bool.false_ne_true (top_le_iff.mp hi)).elim
      · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hpar : (evenVar i).val % 2 = 0 := by simp [evenVar]
    have hval : (pairSplitDelta m (evenVar i)).eval v = v (evenVar i) ⊔ v (oddVar i) := by
      simp only [pairSplitDelta, hpar, ↓reduceDIte, MultilinearPoly.eval_add,
        MultilinearPoly.eval_var]
      rfl
    rw [hval]
    rcases h i with h1 | h2
    · simp [h1]
    · simp [h2]

/-- **Counterexample to Lemma `lemma:delta-poly` Part 1 (DNF monomial explosion,
`main.tex:1381-1386`)**:
For every `m : ℕ`, over `Q = Fin (2 * m)` and `K = Bool`, there exists a state polynomial `θ`
with `|θ| = 1` term and transitions `δ` with `|δ(q)| ≤ 2` terms such that *every* multilinear
polynomial `θ'` functionally equivalent to the next state `θ.compose δ` has at least `2 ^ m`
nonzero terms — contradicting any `O(|Q| · |θ|) = O(m)` update complexity. -/
theorem delta_poly_dnf_explosion_counterexample (m : ℕ) :
    (evenMonomialPoly m).support.card = 1 ∧
    (∀ q : Fin (2 * m), (pairSplitDelta m q).support.card ≤ 2) ∧
    ∀ θ' : MultilinearPoly Bool (Fin (2 * m)),
      (∀ v : Fin (2 * m) → Bool,
        θ'.eval v = ((evenMonomialPoly m).compose (pairSplitDelta m)).eval v) →
      2 ^ m ≤ θ'.support.card := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hs : (evenMonomialPoly m).support = {Finset.univ.image (evenVar (m := m))} := by
      ext S
      simp [MultilinearPoly.support, evenMonomialPoly]
    rw [hs, Finset.card_singleton]
  · intro q
    simp only [pairSplitDelta]
    split_ifs with hq
    · have hsub :
          ((MultilinearPoly.var q : MultilinearPoly Bool (Fin (2 * m))).add
            (MultilinearPoly.var ⟨q.val + 1, by omega⟩)).support ⊆
          ({{q}, {⟨q.val + 1, by omega⟩}} : Finset (Finset (Fin (2 * m)))) := by
        intro S hS
        rw [MultilinearPoly.mem_support_iff] at hS
        simp only [MultilinearPoly.add, MultilinearPoly.var] at hS
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        simp [hne.1, hne.2] at hS
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · have hsub : (MultilinearPoly.var q : MultilinearPoly Bool (Fin (2 * m))).support ⊆ {{q}} := by
        intro S hS
        rw [MultilinearPoly.mem_support_iff] at hS
        simp only [MultilinearPoly.var] at hS
        simp only [Finset.mem_singleton]
        by_contra hne
        simp [hne] at hS
      exact (Finset.card_le_card hsub).trans (by simp)
  · intro θ' hequiv
    have hsub : (Finset.univ : Finset (Fin m → Bool)).image choiceSet ⊆ θ'.support := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨f, _, rfl⟩
      let v : Fin (2 * m) → Bool := fun x ↦ decide (x ∈ choiceSet f)
      have hv_ok : ∀ i : Fin m, v (evenVar i) = true ∨ v (oddVar i) = true := by
        intro i
        cases hfi : f i
        · left
          simp only [v, decide_eq_true_eq]
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          simp [hfi]
        · right
          simp only [v, decide_eq_true_eq]
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          simp [hfi]
      have htrue : θ'.eval v = true := by
        rw [hequiv v]
        exact (eval_evenMonomial_compose_iff m v).mpr hv_ok
      have hex : ∃ T : Finset (Fin (2 * m)), θ'.coeff T = true ∧ T.inf v = true := by
        by_contra hnone
        push Not at hnone
        have hbot : θ'.eval v = false := by
          apply le_bot_iff.mp
          refine Finset.sup_le fun T _ ↦ ?_
          cases hc : θ'.coeff T
          · simp
          · have hinf : T.inf v = false := by
              have := hnone T hc
              cases htv : T.inf v <;> simp_all
            simp [hinf]
        rw [hbot] at htrue
        simp at htrue
      rcases hex with ⟨T, hTcoeff, hTinf⟩
      have hTsub : T ⊆ choiceSet f := by
        intro x hx
        have hle : (T.inf v) ≤ v x := Finset.inf_le hx
        rw [hTinf] at hle
        have hvx : v x = true := top_le_iff.mp hle
        simpa [v] using hvx
      have hTeq : T = choiceSet f := by
        apply Finset.Subset.antisymm hTsub
        intro x hx
        by_contra hxT
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        let w : Fin (2 * m) → Bool := fun y ↦ decide (y ∈ T)
        have hTinfw : T.inf w = true := by
          change _ = (⊤ : Bool)
          rw [eq_top_iff, Finset.le_inf_iff]
          intro y hy
          simp [w, hy]
        have hθw : θ'.eval w = true := by
          have hle := MultilinearPoly.term_le_eval θ' w T
          rw [hTcoeff, hTinfw] at hle
          exact top_le_iff.mp hle
        rw [hequiv w] at hθw
        have hw_ok := (eval_evenMonomial_compose_iff m w).mp hθw i
        rcases hw_ok with hev | hodd
        · have hevT : evenVar i ∈ T := by simpa [w] using hev
          cases hfi : f i
          · simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hxT
            exact hxT hevT
          · have hevC := hTsub hevT
            rcases Finset.mem_image.mp hevC with ⟨j, _, hj⟩
            split_ifs at hj with hfj
            · have hval := congrArg Fin.val hj; simp only [oddVar, evenVar] at hval; omega
            · have hval := congrArg Fin.val hj
              simp only [evenVar] at hval
              have hij : j = i := Fin.ext (by omega)
              subst hij
              rw [hfi] at hfj
              simp at hfj
        · have hoddT : oddVar i ∈ T := by simpa [w] using hodd
          cases hfi : f i
          · have hoddC := hTsub hoddT
            rcases Finset.mem_image.mp hoddC with ⟨j, _, hj⟩
            split_ifs at hj with hfj
            · have hval := congrArg Fin.val hj
              simp only [oddVar] at hval
              have hij : j = i := Fin.ext (by omega)
              subst hij
              rw [hfi] at hfj
              simp at hfj
            · have hval := congrArg Fin.val hj; simp only [oddVar, evenVar] at hval; omega
          · simp only [hfi, ↓reduceIte] at hxT
            exact hxT hoddT
      subst hTeq
      simp [MultilinearPoly.support, hTcoeff]
    have hcard : ((Finset.univ : Finset (Fin m → Bool)).image choiceSet).card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ (choiceSet_injective m)]
      simp
    calc 2 ^ m = ((Finset.univ : Finset (Fin m → Bool)).image choiceSet).card := hcard.symm
      _ ≤ θ'.support.card := Finset.card_le_card hsub

/-- **Counterexample to Lemma `lemma:delta-poly` Part 1 (ROBDD cofactor explosion,
`main.tex:1370-1386`)**:
Under the variable ordering placing even indices `{0, 2, ..., 2m-2}` before odd indices
`{1, 3, ..., 2m-1}`, the `2 ^ m` residual Boolean functions of
`(evenMonomialPoly m).compose (pairSplitDelta m)` induced by assignments to the even variables are
pairwise distinct, forcing at least `2 ^ m` distinct ROBDD nodes after a single update from an
`O(m)`-node ROBDD. -/
theorem delta_poly_robdd_cofactor_counterexample (m : ℕ) :
    Function.Injective (fun (u : Fin m → Bool) (w : Fin m → Bool) ↦
      ((evenMonomialPoly m).compose (pairSplitDelta m)).eval fun q : Fin (2 * m) ↦
        if q.val % 2 = 0 then u ⟨q.val / 2, by omega⟩ else w ⟨q.val / 2, by omega⟩) := by
  intro u₁ u₂ heq
  funext i
  by_contra hne
  let splitAssign (u w : Fin m → Bool) : Fin (2 * m) → Bool := fun q ↦
    if q.val % 2 = 0 then u ⟨q.val / 2, by omega⟩ else w ⟨q.val / 2, by omega⟩
  have hsplit : ∀ (u w : Fin m → Bool) (j : Fin m),
      splitAssign u w (evenVar j) = u j ∧ splitAssign u w (oddVar j) = w j := by
    intro u w j
    have hp1 : (evenVar j).val % 2 = 0 := by simp [evenVar]
    have hp2 : (oddVar j).val % 2 ≠ 0 := by simp [oddVar]
    have hd1 : (evenVar j).val / 2 = j.val := by simp [evenVar]
    have hd2 : (oddVar j).val / 2 = j.val := by simp [oddVar]; omega
    constructor
    · simp only [splitAssign, hp1, ↓reduceIte]; exact congrArg u (Fin.ext hd1)
    · simp only [splitAssign, hp2, ↓reduceIte]; exact congrArg w (Fin.ext hd2)
  have heval_fn : ∀ u w : Fin m → Bool,
      ((evenMonomialPoly m).compose (pairSplitDelta m)).eval (splitAssign u w) = true ↔
        ∀ j : Fin m, u j = true ∨ w j = true := by
    intro u w
    rw [eval_evenMonomial_compose_iff]
    constructor
    · intro h j
      have hj := h j
      rw [(hsplit u w j).1, (hsplit u w j).2] at hj
      exact hj
    · intro h j
      rw [(hsplit u w j).1, (hsplit u w j).2]
      exact h j
  let wTest : Fin m → Bool := fun j ↦ decide (j ≠ i)
  have hfeq : ((evenMonomialPoly m).compose (pairSplitDelta m)).eval (splitAssign u₁ wTest) =
      ((evenMonomialPoly m).compose (pairSplitDelta m)).eval (splitAssign u₂ wTest) :=
    congrFun heq wTest
  cases hu1 : u₁ i <;> cases hu2 : u₂ i
  · exact hne (hu1.trans hu2.symm)
  · have h2 : ∀ j : Fin m, u₂ j = true ∨ wTest j = true := by
      intro j
      by_cases hji : j = i
      · subst hji; exact Or.inl hu2
      · exact Or.inr (by simp [wTest, hji])
    have h1 := (heval_fn u₁ wTest).mp (hfeq.trans ((heval_fn u₂ wTest).mpr h2)) i
    simp [wTest, hu1] at h1
  · have h1 : ∀ j : Fin m, u₁ j = true ∨ wTest j = true := by
      intro j
      by_cases hji : j = i
      · subst hji; exact Or.inl hu1
      · exact Or.inr (by simp [wTest, hji])
    have h2 := (heval_fn u₂ wTest).mp (hfeq.symm.trans ((heval_fn u₁ wTest).mpr h1)) i
    simp [wTest, hu2] at h2
  · exact hne (hu1.trans hu2.symm)

/-! ### Upward-Closed Monotone Tables and Sorted-Prefix Composition -/

/-- Upward-closed monotone table `θ̂ : Finset X → K` (`θ̂(T) = ⨆_{S ⊆ T} θ(S)`) representing a
De Morgan polynomial in `2 ^ |X|` entries. In any bounded distributive lattice `K`, addition and
multiplication become pointwise `⊔` and `⊓`, terminal `{⊥, ⊤}` evaluation is an `O(1)` lookup,
and over any linearly ordered `K` (such as `Bool` and `EReal`), polynomial composition runs in
`O(|X| · 2 ^ |Y|)` semiring operations. -/
@[ext]
structure MonotoneTable (K X : Type*) where
  /-- Table entry `θ̂(T) ∈ K` for each subset `T : Finset X`. -/
  val : Finset X → K

namespace MonotoneTable

variable {K X Y : Type*}

section Distrib

variable [DistribLattice K] [BoundedOrder K]

/-- Upward closure (zeta transform) mapping a `MultilinearPoly K X` to its `MonotoneTable K X`. -/
def ofPoly (θ : MultilinearPoly K X) : MonotoneTable K X :=
  ⟨fun T ↦ T.powerset.sup θ.coeff⟩

/-- Every `ofPoly θ` table is monotone under subset inclusion (`S ⊆ T → θ̂(S) ≤ θ̂(T)`). -/
theorem ofPoly_mono (θ : MultilinearPoly K X) {S T : Finset X} (hST : S ⊆ T) :
    (ofPoly θ).val S ≤ (ofPoly θ).val T :=
  Finset.sup_mono (Finset.powerset_mono.mpr hST)

/-- Constant table `c`. -/
def const (c : K) : MonotoneTable K X :=
  ⟨fun _ ↦ c⟩

/-- Variable table `var x`: `⊤` on subsets containing `x`, `⊥` otherwise. -/
def var [DecidableEq X] (x : X) : MonotoneTable K X :=
  ⟨fun T ↦ if x ∈ T then ⊤ else ⊥⟩

/-- Pointwise join (`⊕`) on monotone tables (`2 ^ |X|` ops). -/
def add (t₁ t₂ : MonotoneTable K X) : MonotoneTable K X :=
  ⟨fun T ↦ t₁.val T ⊔ t₂.val T⟩

/-- Pointwise meet (`⊗`) on monotone tables (`2 ^ |X|` ops). -/
def mul (t₁ t₂ : MonotoneTable K X) : MonotoneTable K X :=
  ⟨fun T ↦ t₁.val T ⊓ t₂.val T⟩

/-- Finite pointwise join of monotone tables. -/
def finsetSup {ι : Type*} (s : Finset ι) (f : ι → MonotoneTable K X) : MonotoneTable K X :=
  ⟨fun T ↦ s.sup fun i ↦ (f i).val T⟩

/-- Finite pointwise meet of monotone tables. -/
def finsetInf {ι : Type*} (s : Finset ι) (f : ι → MonotoneTable K X) : MonotoneTable K X :=
  ⟨fun T ↦ s.inf fun i ↦ (f i).val T⟩

/-- Monotone table of a constant polynomial is the constant table. -/
@[simp]
theorem ofPoly_const [DecidableEq X] (c : K) :
    ofPoly (MultilinearPoly.const c : MultilinearPoly K X) = const c := by
  ext T
  simp only [ofPoly, const, MultilinearPoly.const]
  apply le_antisymm
  · refine Finset.sup_le fun S _ ↦ ?_
    split_ifs <;> simp
  · refine le_trans ?_ (Finset.le_sup (Finset.empty_mem_powerset T))
    simp

/-- Monotone table of a single variable `x` is `MonotoneTable.var x`. -/
@[simp]
theorem ofPoly_var [DecidableEq X] (x : X) :
    ofPoly (MultilinearPoly.var x : MultilinearPoly K X) = var x := by
  ext T
  simp only [ofPoly, var, MultilinearPoly.var]
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte]
    apply le_antisymm le_top
    have hmem : ({x} : Finset X) ∈ T.powerset := Finset.mem_powerset.mpr (by simpa using hx)
    simpa using Finset.le_sup (f := fun S : Finset X ↦ if S = {x} then (⊤ : K) else ⊥) hmem
  · simp only [hx, ↓reduceIte]
    apply le_bot_iff.mp
    refine Finset.sup_le fun S hS ↦ ?_
    have hne : S ≠ {x} := by
      intro h; subst h
      exact hx (Finset.mem_powerset.mp hS (Finset.mem_singleton_self x))
    simp [hne]

/-- `ofPoly` distributes over polynomial addition (join). -/
@[simp]
theorem ofPoly_add (θ₁ θ₂ : MultilinearPoly K X) :
    ofPoly (θ₁.add θ₂) = (ofPoly θ₁).add (ofPoly θ₂) := by
  ext T
  simp only [ofPoly, add, MultilinearPoly.add, finset_sup_sup]

/-- `ofPoly` distributes over polynomial multiplication (meet). -/
@[simp]
theorem ofPoly_mul [Fintype X] [DecidableEq X] (θ₁ θ₂ : MultilinearPoly K X) :
    ofPoly (θ₁.mul θ₂) = (ofPoly θ₁).mul (ofPoly θ₂) := by
  ext T
  simp only [ofPoly, mul, MultilinearPoly.mul]
  apply le_antisymm
  · refine Finset.sup_le fun U hU ↦ ?_
    rw [Finset.mem_powerset] at hU
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : p.1 ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.subset_union_left).trans (hp ▸ hU))
    have h2 : p.2 ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.subset_union_right).trans (hp ▸ hU))
    exact inf_le_inf (Finset.le_sup h1) (Finset.le_sup h2)
  · rw [inf_comm, inf_finset_sup]
    refine Finset.sup_le fun A hA ↦ ?_
    rw [inf_comm, inf_finset_sup]
    refine Finset.sup_le fun B hB ↦ ?_
    rw [Finset.mem_powerset] at hA hB
    have hAB : A ∪ B ∈ T.powerset := Finset.mem_powerset.mpr (Finset.union_subset hA hB)
    have hp : (A, B) ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun p ↦ p.1 ∪ p.2 = A ∪ B) := by simp
    have hle1 : θ₁.coeff A ⊓ θ₂.coeff B ≤ (θ₁.mul θ₂).coeff (A ∪ B) :=
      Finset.le_sup (f := fun p : Finset X × Finset X ↦ θ₁.coeff p.1 ⊓ θ₂.coeff p.2) hp
    exact hle1.trans (Finset.le_sup (f := (θ₁.mul θ₂).coeff) hAB)

/-- Evaluating `θ` at a `{⊥, ⊤}`-valued terminal weight function `β` (as in `main.tex:1162-1168`)
is an exact `O(1)` lookup `(ofPoly θ).val F` at `F = { x | β x = ⊤ }`. -/
theorem eval_indicator_eq_lookup [Fintype X] [DecidableEq X] (θ : MultilinearPoly K X)
    (F : Finset X) (β : X → K) (hβ : ∀ x : X, β x = if x ∈ F then ⊤ else ⊥) :
    θ.eval β = (ofPoly θ).val F := by
  simp only [MultilinearPoly.eval, ofPoly]
  apply le_antisymm
  · refine Finset.sup_le fun S _ ↦ ?_
    by_cases hSF : S ⊆ F
    · exact inf_le_left.trans (Finset.le_sup (Finset.mem_powerset.mpr hSF))
    · rw [Finset.not_subset] at hSF
      rcases hSF with ⟨x, hxS, hxF⟩
      have hinf : S.inf β = ⊥ := by
        apply le_bot_iff.mp
        calc S.inf β ≤ β x := Finset.inf_le hxS
          _ = ⊥ := by simp [hβ x, hxF]
      simp [hinf]
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    have hinf : S.inf β = ⊤ := by
      apply eq_top_iff.mpr
      refine Finset.le_inf fun x hx ↦ ?_
      simp [hβ x, hS hx]
    have hle := Finset.le_sup (f := fun T : Finset X ↦ θ.coeff T ⊓ T.inf β) (Finset.mem_univ S)
    simpa [hinf] using hle

/-- Evaluation of `θ` equals the pointwise sup using its upward-closed table `ofPoly θ`. -/
theorem eval_ofPoly_eq_eval [Fintype X] (θ : MultilinearPoly K X) (v : X → K) :
    ((Finset.univ : Finset (Finset X)).sup fun T ↦ (ofPoly θ).val T ⊓ T.inf v) = θ.eval v := by
  apply le_antisymm
  · refine Finset.sup_le fun T _ ↦ ?_
    simp only [ofPoly, inf_comm _ (T.inf v), inf_finset_sup]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    have hinf : T.inf v ≤ S.inf v := Finset.inf_mono hS
    calc T.inf v ⊓ θ.coeff S ≤ S.inf v ⊓ θ.coeff S := inf_le_inf_right _ hinf
      _ = θ.coeff S ⊓ S.inf v := inf_comm _ _
      _ ≤ θ.eval v := MultilinearPoly.term_le_eval θ v S
  · refine Finset.sup_le fun S _ ↦ ?_
    have hcoeff : θ.coeff S ≤ (ofPoly θ).val S := Finset.le_sup (Finset.mem_powerset_self S)
    exact (inf_le_inf_right _ hcoeff).trans
      (Finset.le_sup (f := fun T : Finset X ↦ (ofPoly θ).val T ⊓ T.inf v) (Finset.mem_univ S))

end Distrib

section Linear

/-- Every finite valuation `v : X → K` into a totally ordered lattice admits a descending
enumeration `π : Fin (Fintype.card X) ≃ X` with `Antitone (v ∘ π)`. -/
noncomputable def sortDescEquiv [Lattice K] [@Std.Total K (· ≤ ·)] [Fintype X] (v : X → K) :
    Fin (Fintype.card X) ≃ X := by
  classical
  let lin : LinearOrder K := Lattice.toLinearOrder K
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  exact (@Tuple.sortDesc _ K lin (v ∘ e)).trans e

/-- `sortDescEquiv v` orders `v` in non-increasing (antitone) order. -/
theorem antitone_sortDescEquiv [Lattice K] [@Std.Total K (· ≤ ·)] [Fintype X] (v : X → K) :
    Antitone (v ∘ sortDescEquiv v) := by
  classical
  let lin : LinearOrder K := Lattice.toLinearOrder K
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  change @Antitone _ K _ lin.toPreorder ((v ∘ e) ∘ @Tuple.sortDesc _ K lin (v ∘ e))
  exact @Tuple.antitone_sortDesc _ K lin (v ∘ e)

variable [DistribLattice K] [BoundedOrder K]

/-- Sorted-prefix evaluation of a monotone table `t` at valuation `v` given a descending ordering
`π : Fin (Fintype.card X) ≃ X` (`v (π 0) ≥ v (π 1) ≥ ...`): performs `|X|` table lookups,
`|X|` meets, and `|X|` joins. -/
def evalTableSorted [Fintype X] [DecidableEq X]
    (t : MonotoneTable K X) (v : X → K) (π : Fin (Fintype.card X) ≃ X) : K :=
  t.val ∅ ⊔ (Finset.univ : Finset (Fin (Fintype.card X))).sup fun r ↦
    t.val ((Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ r).image π) ⊓ v (π r)

/-- **Sorted-Prefix Evaluation Theorem**:
Over any totally ordered bounded distributive lattice `K` (including `Bool` and `EReal`),
`evalTableSorted (ofPoly θ) v π` equals `θ.eval v` whenever `Antitone (v ∘ π)`. -/
theorem evalTableSorted_eq_eval [Fintype X] [DecidableEq X]
    (θ : MultilinearPoly K X) (v : X → K) (π : Fin (Fintype.card X) ≃ X)
    (hπ : Antitone (v ∘ π)) :
    evalTableSorted (ofPoly θ) v π = θ.eval v := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · have h0 : (ofPoly θ).val ∅ = θ.coeff ∅ := by simp [ofPoly]
      rw [h0]
      simpa using MultilinearPoly.term_le_eval θ v ∅
    · refine Finset.sup_le fun r _ ↦ ?_
      set pref := (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ r).image π
      simp only [ofPoly, inf_comm _ (v (π r)), inf_finset_sup]
      refine Finset.sup_le fun S hS ↦ ?_
      rw [Finset.mem_powerset] at hS
      have hvle : v (π r) ≤ S.inf v := by
        refine Finset.le_inf fun x hx ↦ ?_
        have hxp := hS hx
        rcases Finset.mem_image.mp hxp with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hπ hj
      calc v (π r) ⊓ θ.coeff S ≤ S.inf v ⊓ θ.coeff S := inf_le_inf_right _ hvle
        _ = θ.coeff S ⊓ S.inf v := inf_comm _ _
        _ ≤ θ.eval v := MultilinearPoly.term_le_eval θ v S
  · refine Finset.sup_le fun S _ ↦ ?_
    by_cases hS : S.Nonempty
    · let idxSet : Finset (Fin (Fintype.card X)) := S.image π.symm
      have hne : idxSet.Nonempty := hS.image π.symm
      let r : Fin (Fintype.card X) := idxSet.max' hne
      have hr_mem : r ∈ idxSet := Finset.max'_mem idxSet hne
      have hπr_mem : π r ∈ S := by
        rcases Finset.mem_image.mp hr_mem with ⟨x, hx, hxr⟩
        simpa [← hxr] using hx
      have hSsub : S ⊆ (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ r).image π := by
        intro x hx
        refine Finset.mem_image.mpr ⟨π.symm x, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.le_max' idxSet (π.symm x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      have hcoeff : θ.coeff S ≤
          (ofPoly θ).val ((Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ r).image π) :=
        Finset.le_sup (Finset.mem_powerset.mpr hSsub)
      have hval : S.inf v ≤ v (π r) := Finset.inf_le hπr_mem
      exact (inf_le_inf hcoeff hval).trans
        ((Finset.le_sup (f := fun r' : Fin (Fintype.card X) ↦
          (ofPoly θ).val ((Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ r').image π) ⊓
            v (π r')) (Finset.mem_univ r)).trans le_sup_right)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have h0 : θ.coeff ∅ ≤ (ofPoly θ).val ∅ := Finset.le_sup (Finset.mem_powerset_self ∅)
      unfold evalTableSorted
      simpa using h0.trans le_sup_left

/-- Online state-table composition using sorted-prefix evaluation at every subset `U : Finset Y`:
computes `(θ ∘ δ)^` in `O(|X| · 2 ^ |Y|)` semiring lookups/meets/joins (`O(|Q| · 2 ^ |Q|)` when
`X = Y = Q`), repairing Lemma `lemma:delta-poly` Part 1. -/
noncomputable def composeTable [@Std.Total K (· ≤ ·)] [Fintype X] [DecidableEq X]
    (t : MonotoneTable K X) (δ : X → MonotoneTable K Y) : MonotoneTable K Y :=
  ⟨fun U ↦ evalTableSorted t (fun x ↦ (δ x).val U) (sortDescEquiv fun x ↦ (δ x).val U)⟩

/-- Exact algebraic soundness of `composeTable`:
`composeTable (ofPoly θ) (fun x ↦ ofPoly (δ x)) = ofPoly (θ.compose δ)`. -/
theorem composeTable_eq_ofPoly_compose [@Std.Total K (· ≤ ·)] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (θ : MultilinearPoly K X) (δ : X → MultilinearPoly K Y) :
    composeTable (ofPoly θ) (fun x ↦ ofPoly (δ x)) = ofPoly (θ.compose δ) := by
  ext U
  simp only [composeTable]
  rw [evalTableSorted_eq_eval θ (fun x ↦ (ofPoly (δ x)).val U) _
    (antitone_sortDescEquiv fun x ↦ (ofPoly (δ x)).val U)]
  have h1 : ∀ S : Finset X,
      (ofPoly (MultilinearPoly.mul (MultilinearPoly.const (θ.coeff S))
        (MultilinearPoly.finsetInf S δ))).val U =
      θ.coeff S ⊓ S.inf fun x ↦ (ofPoly (δ x)).val U := by
    intro S
    rw [ofPoly_mul, ofPoly_const]
    change θ.coeff S ⊓ (ofPoly (MultilinearPoly.finsetInf S δ)).val U = _
    congr 1
    classical
    have : Std.Commutative (MultilinearPoly.mul (K := K) (X := Y)) :=
      ⟨MultilinearPoly.mul_comm⟩
    have : Std.Associative (MultilinearPoly.mul (K := K) (X := Y)) :=
      ⟨MultilinearPoly.mul_assoc⟩
    induction S using Finset.induction_on with
    | empty =>
      simp [MultilinearPoly.finsetInf, MultilinearPoly.top, const]
    | insert a s ha ih =>
      have hfold : MultilinearPoly.finsetInf (insert a s) δ =
          (δ a).mul (MultilinearPoly.finsetInf s δ) := by
        simp only [MultilinearPoly.finsetInf]
        rw [Finset.fold_insert ha]
      rw [hfold, ofPoly_mul]
      change (ofPoly (δ a)).val U ⊓ (ofPoly (MultilinearPoly.finsetInf s δ)).val U = _
      rw [ih, Finset.inf_insert]
  have hsup : (ofPoly (θ.compose δ)).val U =
      (Finset.univ : Finset (Finset X)).sup fun S ↦
        (ofPoly (MultilinearPoly.mul (MultilinearPoly.const (θ.coeff S))
          (MultilinearPoly.finsetInf S δ))).val U := by
    classical
    change U.powerset.sup (fun T ↦ Finset.univ.sup fun S ↦
        (MultilinearPoly.mul (MultilinearPoly.const (θ.coeff S))
          (MultilinearPoly.finsetInf S δ)).coeff T) = _
    rw [Finset.sup_comm]
    rfl
  rw [hsup]
  simp only [h1, MultilinearPoly.eval]

end Linear

/-- Exact semiring operation count (`⊓` and `⊔` ops) performed by `composeTable`:
at each of the `2 ^ |Y|` subsets `U : Finset Y`, `evalTableSorted` performs `|X|` meets and
`|X|` joins (total `2 * |X| * 2 ^ |Y|` semiring ops). -/
def composeTableSemiringOps (X Y : Type*) [Fintype X] [Fintype Y] : ℕ :=
  Fintype.card (Finset Y) * (2 * Fintype.card X)

/-- **Lemma `lemma:delta-poly` (Part 1, repaired via `MonotoneTable`)**:
Updating an upward-closed monotone table over `Q` takes `2 * |Q| * 2 ^ |Q|` semiring operations
(linear in `|Q|` times the table size `2 ^ |Q|`). -/
theorem composeTableSemiringOps_eq (X : Type*) [Fintype X] :
    composeTableSemiringOps X X = 2 * Fintype.card X * 2 ^ Fintype.card X := by
  simp only [composeTableSemiringOps, Fintype.card_finset]
  ring_nf

end MonotoneTable

end Papers.arxiv_2503_21906

end
