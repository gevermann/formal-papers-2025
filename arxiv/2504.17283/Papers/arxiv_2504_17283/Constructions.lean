module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Commuting degree for
   BCK-algebras", arXiv:2504.17283v1, https://arxiv.org/abs/2504.17283v1. Original paper copyright
   (c) 2025 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17283.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Constructions of BCK-Algebras: BCK-Unions, Iséki's Extension, and Hao's Theorem

This module formalizes the BCK-algebra constructions of Section 2 (indexed BCK-unions
$\bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$, binary BCK-unions
$\mathbf{A} \sqcup \mathbf{2}$, Iséki's extension $\mathbf{A} \oplus \top$, and Hao's
codimension-one subalgebra existence theorem) of C. Matthew Evans,
*Commuting degrees for BCK-algebras* (`arXiv:2504.17283v1`).

## Main definitions and results

- `BCKIndexedUnion`: the BCK-union
  $\mathcal{U} = \bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$ of an arbitrary indexed family
  of BCK-algebras intersecting pairwise only at $0$ (`Commuting_degrees.tex:153-155, 199-203`),
  with its `SubtractiveBCKAlgebra` instance and proof that elements in distinct components commute
  (`bckCommutes_ofComp_of_ne`).
- `BCKUnion2`: the binary BCK-union $\mathbf{A} \sqcup \mathbf{2}$ with the 2-element BCK-algebra
  $\mathbf{2}$, together with its `SubtractiveBCKAlgebra` instance and basic arithmetic.
- `IsekiExt`: Iséki's extension $\mathbf{A} \oplus \top$ (`Commuting_degrees.tex:156-162`), proved
  to be a bounded non-commutative BCK-algebra containing $\mathbf{A}$ as a maximal subalgebra, with
  $\mathbf{3}^{\text{p}} \cong \mathbf{2} \oplus \top$ (`bckEquiv_bck3p_isekiExt_bck2`).
- `exists_codim_one_subalgebra`: Hao's theorem (1986, `Commuting_degrees.tex:161-162, 285`) that
  every finite BCK-algebra of order $n + 1 \ge 2$ contains a subalgebra of order $n$.
-/

public section

namespace Papers.arxiv_2504_17283

open SubtractiveBCKAlgebra FirstOrder FirstOrder.Language

/-! ## Section 2.1: Indexed BCK-Union $\bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$ -/

/-- The BCK-union $\mathcal{U} = \bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$ of an indexed
family of BCK-algebras intersecting only at $0$ (`Commuting_degrees.tex:153-155`): `zero` is the
shared zero element $0$ and `nonzero i x hx` represents a non-zero element
$x \in A_i \setminus \{0\}$. -/
inductive BCKIndexedUnion {Λ : Type*} (A : Λ → Type*) [∀ i, SubtractiveBCKAlgebra (A i)] :
    Type _
  | zero : BCKIndexedUnion A
  | nonzero (i : Λ) (x : A i) (hx : x ≠ 0) : BCKIndexedUnion A

namespace BCKIndexedUnion

variable {Λ : Type*} {A : Λ → Type*} [∀ i, SubtractiveBCKAlgebra (A i)]

instance instZero : Zero (BCKIndexedUnion A) := ⟨zero⟩

theorem zero_def : (0 : BCKIndexedUnion A) = zero := by
  rfl

/-- Canonical embedding of the component $A_i$ into $\bigsqcup_{\lambda \in \Lambda} A_\lambda$
mapping $0 \in A_i$ to the shared zero `zero`. -/
@[expose] def ofComp [∀ i, DecidableEq (A i)] (i : Λ) (x : A i) : BCKIndexedUnion A :=
  if hx : x = 0 then zero else nonzero i x hx

@[simp]
theorem ofComp_zero [∀ i, DecidableEq (A i)] (i : Λ) : ofComp (A := A) i 0 = 0 := by
  simp [ofComp, zero_def]

theorem ofComp_ne_zero [∀ i, DecidableEq (A i)] {i : Λ} {x : A i} (hx : x ≠ 0) :
    ofComp (A := A) i x = nonzero i x hx := by
  simp [ofComp, hx]

@[simp]
theorem ofComp_eq_zero_iff [∀ i, DecidableEq (A i)] (i : Λ) (x : A i) :
    ofComp (A := A) i x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [ofComp, hx, zero_def]

variable [DecidableEq Λ] [∀ i, DecidableEq (A i)]

/-- BCK subtraction on $\bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$
(`Commuting_degrees.tex:153-155`):
$x \cdot y = x \cdot_\lambda y$ if $x, y \in A_\lambda$, and $x$ otherwise. -/
@[expose] def sub : BCKIndexedUnion A → BCKIndexedUnion A → BCKIndexedUnion A
  | zero, _ => zero
  | u, zero => u
  | nonzero i x hx, nonzero j y _ =>
    if h : i = j then
      ofComp i (bckSub x (h ▸ y))
    else
      nonzero i x hx

theorem sub_zero_left (u : BCKIndexedUnion A) : sub (0 : BCKIndexedUnion A) u = 0 := by
  rfl

theorem sub_zero_right (u : BCKIndexedUnion A) : sub u (0 : BCKIndexedUnion A) = u := by
  cases u <;> rfl

@[simp]
theorem sub_ofComp_same (i : Λ) (x y : A i) :
    sub (ofComp (A := A) i x) (ofComp (A := A) i y) = ofComp (A := A) i (bckSub x y) := by
  by_cases hx : x = 0
  · subst hx; simp [ofComp, sub]
  · by_cases hy : y = 0
    · subst hy; simp [ofComp, hx, sub]
    · simp [ofComp, hx, hy, sub]

theorem sub_ofComp_ne {i j : Λ} (hij : i ≠ j) (x : A i) {y : A j} (hy : y ≠ 0) :
    sub (ofComp (A := A) i x) (ofComp (A := A) j y) = ofComp (A := A) i x := by
  by_cases hx : x = 0
  · subst hx; simp [ofComp, hy, sub]
  · simp [ofComp, hx, hy, sub, hij]

omit [DecidableEq Λ] in
/-- Relative to a fixed component index $i \in \Lambda$, every element of
$\bigsqcup_{\lambda \in \Lambda} A_\lambda$ is either in $A_i$ (via `ofComp i y`) or a non-zero
element of $A_j$ for some $j \ne i$. -/
private theorem dichotomy (i : Λ) (u : BCKIndexedUnion A) :
    (∃ y : A i, u = ofComp i y) ∨
      (∃ (j : Λ) (_ : j ≠ i) (y : A j) (_ : y ≠ 0), u = ofComp j y) := by
  cases u with
  | zero => exact Or.inl ⟨0, (ofComp_zero i).symm⟩
  | nonzero j y hy0 =>
    by_cases hij : j = i
    · subst hij
      exact Or.inl ⟨y, (ofComp_ne_zero hy0).symm⟩
    · exact Or.inr ⟨j, hij, y, hy0, (ofComp_ne_zero hy0).symm⟩

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra (BCKIndexedUnion A) where
  bckSub := sub
  le u v := sub u v = 0
  bckSub_trans u v w := by
    cases u with
    | zero => rfl
    | nonzero i x hx =>
      have hu : (nonzero i x hx : BCKIndexedUnion A) = ofComp i x :=
        (ofComp_ne_zero hx).symm
      rw [hu]
      rcases dichotomy (A := A) i v with ⟨y, rfl⟩ | ⟨j, hji, y, hy0, rfl⟩ <;>
        rcases dichotomy (A := A) i w with ⟨z, rfl⟩ | ⟨k, hki, z, hz0, rfl⟩
      · simp only [sub_ofComp_same]
        rw [bckSub_trans, ofComp_zero]
      · rw [sub_ofComp_same, sub_ofComp_ne hki.symm _ hz0, sub_ofComp_same]
        have hle : bckSub (bckSub x y) x = 0 :=
          (le_iff_bckSub_eq_zero _ _).mp (bckSub_le_self x y)
        rw [hle, ofComp_zero, sub_zero_left]
      · rw [sub_ofComp_ne hji.symm _ hy0, sub_ofComp_same, sub_ofComp_same,
          sub_ofComp_ne hji.symm _ hy0, sub_ofComp_same, bckSub_bckSub_self, ofComp_zero]
      · rw [sub_ofComp_ne hji.symm _ hy0, sub_ofComp_ne hki.symm _ hz0, sub_ofComp_same,
          bckSub_self, ofComp_zero, sub_zero_left]
  bckSub_bckSub_self u v := by
    cases u with
    | zero => rfl
    | nonzero i x hx =>
      have hu : (nonzero i x hx : BCKIndexedUnion A) = ofComp i x :=
        (ofComp_ne_zero hx).symm
      rw [hu]
      rcases dichotomy (A := A) i v with ⟨y, rfl⟩ | ⟨j, hji, y, hy0, rfl⟩
      · simp only [sub_ofComp_same, bckSub_bckSub_self, ofComp_zero]
      · rw [sub_ofComp_ne hji.symm _ hy0, sub_ofComp_same, bckSub_self, ofComp_zero,
          sub_zero_left]
  bckSub_self u := by
    cases u with
    | zero => rfl
    | nonzero i x hx =>
      have hu : (nonzero i x hx : BCKIndexedUnion A) = ofComp i x :=
        (ofComp_ne_zero hx).symm
      rw [hu, sub_ofComp_same, bckSub_self, ofComp_zero]
  zero_bckSub _ := rfl
  bckSub_antisymm {u v} huv hvu := by
    cases u with
    | zero =>
      cases v with
      | zero => rfl
      | nonzero j y hy =>
        exfalso
        have hv : (nonzero j y hy : BCKIndexedUnion A) = ofComp j y :=
          (ofComp_ne_zero hy).symm
        rw [hv] at hvu
        change sub (ofComp j y) 0 = 0 at hvu
        rw [sub_zero_right, ofComp_eq_zero_iff] at hvu
        exact hy hvu
    | nonzero i x hx =>
      have hu : (nonzero i x hx : BCKIndexedUnion A) = ofComp i x :=
        (ofComp_ne_zero hx).symm
      rw [hu] at huv hvu ⊢
      rcases dichotomy (A := A) i v with ⟨y, rfl⟩ | ⟨j, hji, y, hy0, rfl⟩
      · change sub (ofComp i x) (ofComp i y) = 0 at huv
        change sub (ofComp i y) (ofComp i x) = 0 at hvu
        rw [sub_ofComp_same, ofComp_eq_zero_iff] at huv hvu
        rw [bckSub_antisymm huv hvu]
      · change sub (ofComp i x) (ofComp j y) = 0 at huv
        rw [sub_ofComp_ne hji.symm _ hy0, ofComp_eq_zero_iff] at huv
        exact (hx huv).elim
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

/-- If $a \in A_\lambda$ and $b \in A_\mu$ lie in distinct components ($\lambda \ne \mu$) of a
BCK-union $\bigsqcup_{\lambda \in \Lambda} \mathbf{A}_\lambda$, then $a \wedge b = 0 = b \wedge a$
and thus $a$ and $b$ commute (`Commuting_degrees.tex:199-203`). -/
theorem bckMeet_ofComp_eq_zero_of_ne {i j : Λ} (hij : i ≠ j) (x : A i) (y : A j) :
    bckMeet (ofComp (A := A) i x) (ofComp (A := A) j y) = 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [ofComp_zero, zero_bckMeet]
  · by_cases hy : y = 0
    · subst hy
      rw [ofComp_zero, bckMeet_zero]
    · change sub (ofComp j y) (sub (ofComp j y) (ofComp i x)) = 0
      rw [sub_ofComp_ne hij.symm y hx, sub_ofComp_same, bckSub_self, ofComp_zero]

theorem bckCommutes_ofComp_of_ne {i j : Λ} (hij : i ≠ j) (x : A i) (y : A j) :
    BCKCommutes (ofComp (A := A) i x) (ofComp (A := A) j y) := by
  rw [bckCommutes_iff, bckMeet_ofComp_eq_zero_of_ne hij, bckMeet_ofComp_eq_zero_of_ne hij.symm]

end BCKIndexedUnion

/-! ## Section 2.2: Binary BCK-Union $\mathbf{A} \sqcup \mathbf{2}$ -/

/-- The binary BCK-union $\mathbf{A} \sqcup \mathbf{2}$ of a BCK-algebra $\mathbf{A}$ with the
2-element BCK-algebra $\mathbf{2}$ (`Commuting_degrees.tex:153-155, 210-213`):
`inl x` is $x \in \mathbf{A}$ (with $0 = \mathrm{inl}\ 0$) and `atom` is the adjoined atom
$1 \in \mathbf{2} \setminus \{0\}$. -/
inductive BCKUnion2 (A : Type*) : Type _
  | inl (x : A) : BCKUnion2 A
  | atom : BCKUnion2 A
  deriving DecidableEq

namespace BCKUnion2

variable {A : Type*}

/-- Equivalence between `BCKUnion2 A` and `Option A`. -/
@[expose] def equivOption (A : Type*) : BCKUnion2 A ≃ Option A where
  toFun
    | inl x => some x
    | atom => none
  invFun
    | some x => inl x
    | none => atom
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl

instance instFintype [Fintype A] : Fintype (BCKUnion2 A) :=
  Fintype.ofEquiv (Option A) (equivOption A).symm

@[simp]
theorem card [Fintype A] : Fintype.card (BCKUnion2 A) = Fintype.card A + 1 := by
  rw [Fintype.card_congr (equivOption A), Fintype.card_option]

theorem inl_inj {x y : A} : inl x = inl y ↔ x = y :=
  ⟨inl.inj, congrArg inl⟩

@[simp]
theorem inl_ne_atom (x : A) : inl x ≠ atom := by
  rintro ⟨⟩

@[simp]
theorem atom_ne_inl (x : A) : atom ≠ inl x := by
  rintro ⟨⟩

variable [SubtractiveBCKAlgebra A]

instance instZero : Zero (BCKUnion2 A) := ⟨inl 0⟩

theorem zero_def : (0 : BCKUnion2 A) = inl 0 := by
  rfl

/-- BCK subtraction on $\mathbf{A} \sqcup \mathbf{2}$ (`Commuting_degrees.tex:153-155`):
- `inl x · inl y = inl (x · y)`
- `inl x · atom = inl x`
- `atom · inl x = atom`
- `atom · atom = inl 0`. -/
@[expose] def sub : BCKUnion2 A → BCKUnion2 A → BCKUnion2 A
  | inl x, inl y => inl (bckSub x y)
  | inl x, atom => inl x
  | atom, inl _ => atom
  | atom, atom => inl 0

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra (BCKUnion2 A) where
  bckSub := sub
  le u v := sub u v = 0
  bckSub_trans u v w := by
    have hle : ∀ x y : A, bckSub (bckSub x y) x = 0 := fun x y =>
      (le_iff_bckSub_eq_zero _ _).mp (bckSub_le_self x y)
    cases u <;> cases v <;> cases w <;> simp [sub, zero_def, hle]
  bckSub_bckSub_self u v := by
    cases u <;> cases v <;> simp [sub, zero_def]
  bckSub_self u := by
    cases u <;> simp [sub, zero_def]
  zero_bckSub u := by
    cases u <;> simp [sub, zero_def]
  bckSub_antisymm {u v} huv hvu := by
    cases u <;> cases v
    · simp only [sub, zero_def, inl_inj] at huv hvu
      exact congrArg inl (bckSub_antisymm huv hvu)
    · cases hvu
    · cases huv
    · rfl
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem inl_zero : inl (0 : A) = 0 := by
  rfl

@[simp]
theorem inl_eq_zero_iff (x : A) : inl x = 0 ↔ x = 0 := by
  rw [zero_def, inl_inj]

@[simp]
theorem atom_ne_zero : (atom : BCKUnion2 A) ≠ 0 :=
  atom_ne_inl 0

@[simp]
theorem bckSub_inl_inl (x y : A) : bckSub (inl x) (inl y) = inl (bckSub x y) := by
  rfl

@[simp]
theorem bckSub_inl_atom (x : A) : bckSub (inl x) atom = inl x := by
  rfl

@[simp]
theorem bckSub_atom_inl (x : A) : bckSub atom (inl x) = atom := by
  rfl

theorem bckSub_atom_atom : bckSub (atom : BCKUnion2 A) atom = 0 := by
  rfl

@[simp]
theorem bckMeet_inl_inl (x y : A) : bckMeet (inl x) (inl y) = inl (bckMeet x y) := by
  rfl

@[simp]
theorem bckMeet_inl_atom (x : A) : bckMeet (inl x) atom = 0 := by
  rfl

@[simp]
theorem bckMeet_atom_inl (x : A) : bckMeet atom (inl x) = 0 := by
  simp [bckMeet_def]

theorem bckMeet_atom_atom : bckMeet (atom : BCKUnion2 A) atom = atom := by
  rfl

theorem bckCommutes_inl_inl (x y : A) : BCKCommutes (inl x) (inl y) ↔ BCKCommutes x y := by
  simp

theorem bckCommutes_inl_atom (x : A) : BCKCommutes (inl x) atom := by
  simp

theorem bckCommutes_atom_inl (x : A) : BCKCommutes atom (inl x) := by
  simp

theorem bckCommutes_atom_atom : BCKCommutes (atom : BCKUnion2 A) atom :=
  bckCommutes_self atom

theorem not_isCommutative_of_not_isCommutative (hA : ¬IsCommutative A) :
    ¬IsCommutative (BCKUnion2 A) := by
  intro h
  apply hA
  rw [SubtractiveBCKAlgebra.isCommutative_iff] at h ⊢
  intro x y
  have hxy := h (inl x) (inl y)
  simpa using hxy

end BCKUnion2

/-! ## Section 2.3: Iséki's Extension $\mathbf{A} \oplus \top$ -/

/-- Iséki's extension $\mathbf{A} \oplus \top$ of a BCK-algebra $\mathbf{A}$
(`Commuting_degrees.tex:156-162`): `inl x` is $x \in \mathbf{A}$ (with $0 = \mathrm{inl}\ 0$) and
`top` is the adjoined top element $\top$. -/
inductive IsekiExt (A : Type*) : Type _
  | inl (x : A) : IsekiExt A
  | top : IsekiExt A
  deriving DecidableEq

namespace IsekiExt

variable {A : Type*}

/-- Equivalence between `IsekiExt A` and `Option A`. -/
@[expose] def equivOption (A : Type*) : IsekiExt A ≃ Option A where
  toFun
    | inl x => some x
    | top => none
  invFun
    | some x => inl x
    | none => top
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl

instance instFintype [Fintype A] : Fintype (IsekiExt A) :=
  Fintype.ofEquiv (Option A) (equivOption A).symm

@[simp]
theorem card [Fintype A] : Fintype.card (IsekiExt A) = Fintype.card A + 1 := by
  rw [Fintype.card_congr (equivOption A), Fintype.card_option]

theorem inl_inj {x y : A} : inl x = inl y ↔ x = y :=
  ⟨inl.inj, congrArg inl⟩

@[simp]
theorem inl_ne_top (x : A) : inl x ≠ top := by
  rintro ⟨⟩

@[simp]
theorem top_ne_inl (x : A) : top ≠ inl x := by
  rintro ⟨⟩

variable [SubtractiveBCKAlgebra A]

instance instZero : Zero (IsekiExt A) := ⟨inl 0⟩

theorem zero_def : (0 : IsekiExt A) = inl 0 := by
  rfl

/-- BCK subtraction on Iséki's extension $\mathbf{A} \oplus \top$
(`Commuting_degrees.tex:157-161`):
- $x \cdot y = x \cdot_{\mathbf{A}} y$ for $x, y \in \mathbf{A}$
- $x \cdot \top = 0$
- $\top \cdot \top = 0$
- $\top \cdot x = \top$ for $x \in \mathbf{A}$. -/
@[expose] def sub : IsekiExt A → IsekiExt A → IsekiExt A
  | inl x, inl y => inl (bckSub x y)
  | inl _, top => inl 0
  | top, inl _ => top
  | top, top => inl 0

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra (IsekiExt A) where
  bckSub := sub
  le u v := sub u v = 0
  bckSub_trans u v w := by
    cases u <;> cases v <;> cases w <;> simp [sub, zero_def]
  bckSub_bckSub_self u v := by
    cases u <;> cases v <;> simp [sub, zero_def]
  bckSub_self u := by
    cases u <;> simp [sub, zero_def]
  zero_bckSub u := by
    cases u <;> simp [sub, zero_def]
  bckSub_antisymm {u v} huv hvu := by
    cases u <;> cases v
    · simp only [sub, zero_def, inl_inj] at huv hvu
      exact congrArg inl (bckSub_antisymm huv hvu)
    · cases hvu
    · cases huv
    · rfl
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem inl_zero : inl (0 : A) = 0 := by
  rfl

@[simp]
theorem inl_eq_zero_iff (x : A) : inl x = 0 ↔ x = 0 := by
  rw [zero_def, inl_inj]

@[simp]
theorem top_ne_zero : (top : IsekiExt A) ≠ 0 :=
  top_ne_inl 0

@[simp]
theorem bckSub_inl_inl (x y : A) : bckSub (inl x) (inl y) = inl (bckSub x y) := by
  rfl

@[simp]
theorem bckSub_inl_top (x : A) : bckSub (inl x) top = 0 := by
  rfl

@[simp]
theorem bckSub_top_inl (x : A) : bckSub top (inl x) = top := by
  rfl

theorem bckSub_top_top : bckSub (top : IsekiExt A) top = 0 := by
  rfl

@[simp]
theorem bckMeet_inl_inl (x y : A) : bckMeet (inl x) (inl y) = inl (bckMeet x y) := by
  rfl

@[simp]
theorem bckMeet_inl_top (x : A) : bckMeet (inl x) top = 0 := by
  rfl

@[simp]
theorem bckMeet_top_inl (x : A) : bckMeet top (inl x) = inl x := by
  simp [bckMeet_def]

theorem bckMeet_top_top : bckMeet (top : IsekiExt A) top = top := by
  rfl

theorem bckCommutes_inl_inl (x y : A) : BCKCommutes (inl x) (inl y) ↔ BCKCommutes x y := by
  simp

theorem bckCommutes_inl_top (x : A) : BCKCommutes (inl x) top ↔ x = 0 := by
  rw [bckCommutes_iff, bckMeet_inl_top, bckMeet_top_inl, zero_def, inl_inj, eq_comm]

theorem bckCommutes_top_inl (x : A) : BCKCommutes top (inl x) ↔ x = 0 := by
  rw [bckCommutes_comm, bckCommutes_inl_top]

theorem bckCommutes_top_top : BCKCommutes (top : IsekiExt A) top :=
  bckCommutes_self top

/-- Iséki's extension $\mathbf{A} \oplus \top$ is always a bounded BCK-algebra
(`Commuting_degrees.tex:161`). -/
theorem isBoundedBCK : IsBoundedBCK (IsekiExt A) := by
  rw [isBoundedBCK_iff]
  exact ⟨top, fun u => by cases u <;> simp [le_iff_bckSub_eq_zero]⟩

/-- Iséki's extension $\mathbf{A} \oplus \top$ is non-commutative whenever $\mathbf{A}$ has at
least one non-zero element (`Commuting_degrees.tex:161, 262`). -/
theorem not_isCommutative [Nontrivial A] : ¬IsCommutative (IsekiExt A) := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : A, x ≠ 0 := exists_ne 0
  rw [SubtractiveBCKAlgebra.isCommutative_iff] at h
  have hxt : BCKCommutes (inl x) top := bckCommutes_iff.mpr (h (inl x) top)
  exact hx (bckCommutes_inl_top x |>.mp hxt)

/-- The base algebra $\mathbf{A}$ embedded as a `BCKSubalgebra` of $\mathbf{A} \oplus \top$
(`Commuting_degrees.tex:161`). -/
@[expose] def baseSubalgebra (X : Type*) [SubtractiveBCKAlgebra X] :
    BCKSubalgebra (IsekiExt X) where
  carrier := {u : IsekiExt X | u ≠ top}
  zero_mem' := top_ne_zero.symm
  bckSub_mem' {u v} hu hv := by
    cases u with
    | top => exact (hu rfl).elim
    | inl x =>
      cases v with
      | top => exact (hv rfl).elim
      | inl y => exact inl_ne_top (bckSub x y)

@[simp]
theorem mem_baseSubalgebra {u : IsekiExt A} : u ∈ baseSubalgebra A ↔ u ≠ top := by
  rfl

/-- The subalgebra $\mathbf{A}$ is a maximal proper subalgebra of $\mathbf{A} \oplus \top$
(`Commuting_degrees.tex:161`). -/
theorem baseSubalgebra_isMaximal {S : BCKSubalgebra (IsekiExt A)}
    (hS : baseSubalgebra A ≤ S) : S = baseSubalgebra A ∨ S = ⊤ := by
  by_cases htop : (top : IsekiExt A) ∈ S
  · right
    ext u
    simp only [BCKSubalgebra.mem_top, iff_true]
    cases u with
    | top => exact htop
    | inl x => exact hS (mem_baseSubalgebra.mpr (inl_ne_top x))
  · left
    ext u
    constructor
    · intro hu
      cases u with
      | top => exact (htop hu).elim
      | inl x => exact mem_baseSubalgebra.mpr (inl_ne_top x)
    · intro hu
      exact hS hu

end IsekiExt

/-- The isomorphism $\mathbf{3}^{\text{p}} \cong \mathbf{2} \oplus \top$ noted at the end of
Section 2 (`Commuting_degrees.tex:188, 449`). -/
def bckEquiv_bck3p_isekiExt_bck2 : BCKEquiv BCK3p (IsekiExt BCK2) where
  toFun
    | .e0 => IsekiExt.inl .e0
    | .e1 => IsekiExt.inl .e1
    | .e2 => IsekiExt.top
  invFun
    | IsekiExt.top => .e2
    | IsekiExt.inl .e0 => .e0
    | IsekiExt.inl .e1 => .e1
  left_inv x := by cases x <;> rfl
  right_inv u := by
    cases u with
    | top => rfl
    | inl x => cases x <;> rfl
  map_bckSub' x y := by cases x <;> cases y <;> rfl

/-! ## Section 2.4: Hao's Subalgebra Existence Theorem (1986) -/

/-- Every finite BCK-algebra $\mathbf{A}$ of order $\ge 2$ has a maximal element $a \ne 0$ with
respect to the BCK partial order. -/
theorem exists_maximal_ne_zero {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    (hcard : 2 ≤ Fintype.card A) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : A, a ≤ x → x = a := by
  classical
  let S : Finset A := Finset.univ.erase 0
  have hScard : 0 < S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  have hS : S.Nonempty := Finset.card_pos.mp hScard
  let upper (x : A) : Finset A := Finset.univ.filter (fun y : A => x ≤ y)
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun x => (upper x).card) hS
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp haS).1
  refine ⟨a, ha0, fun x hax => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hax
    exact ha0 (SubtractiveBCKAlgebra.le_zero_iff.mp hax)
  have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
  have hsub : upper x ⊆ upper a := by
    intro z hz
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact SubtractiveBCKAlgebra.le_trans hax hz
  have hle : (upper a).card ≤ (upper x).card := hamin x hxS
  have heq : upper x = upper a := Finset.eq_of_subset_of_card_le hsub hle
  have ha_in_a : a ∈ upper a := by
    simp [upper, SubtractiveBCKAlgebra.le_refl]
  have ha_in_x : a ∈ upper x := heq.symm ▸ ha_in_a
  have hxa : x ≤ a := (Finset.mem_filter.mp ha_in_x).2
  exact (SubtractiveBCKAlgebra.le_antisymm hax hxa).symm

/-- Removing a maximal non-zero element $a \in \mathbf{A}$ yields a `BCKSubalgebra`
$\mathbf{B} = \mathbf{A} \setminus \{a\}$, since $x \cdot y \le x$ for all $x, y \in \mathbf{A}$
(`Commuting_degrees.tex:161-162, 285`). -/
@[expose] def subalgebraEraseMaximal {A : Type*} [SubtractiveBCKAlgebra A] (a : A) (ha0 : a ≠ 0)
    (hamax : ∀ x : A, a ≤ x → x = a) : BCKSubalgebra A where
  carrier := {x : A | x ≠ a}
  zero_mem' := ha0.symm
  bckSub_mem' {x y} hx _ hsub := by
    have hle : a ≤ x := hsub ▸ bckSub_le_self x y
    exact hx (hamax x hle)

@[simp]
theorem mem_subalgebraEraseMaximal {A : Type*} [SubtractiveBCKAlgebra A] {a : A} (ha0 : a ≠ 0)
    (hamax : ∀ x : A, a ≤ x → x = a) {x : A} :
    x ∈ subalgebraEraseMaximal a ha0 hamax ↔ x ≠ a := by
  rfl

instance instDecidablePredMemSubalgebraEraseMaximal {A : Type*} [SubtractiveBCKAlgebra A]
    [DecidableEq A] (a : A) (ha0 : a ≠ 0) (hamax : ∀ x : A, a ≤ x → x = a) :
    DecidablePred (· ∈ subalgebraEraseMaximal a ha0 hamax) :=
  fun x => inferInstanceAs (Decidable (x ≠ a))

/-- Hao's theorem (1986, `\cite{hao86}`, `Commuting_degrees.tex:161-162, 285`): Every finite
BCK-algebra $\mathbf{A}$ of order $n + 1$ ($n \ge 1$) contains a subalgebra $\mathbf{B}$ of order
$n$ obtained by removing a single non-zero maximal element $a \notin \mathbf{B}$. -/
theorem exists_codim_one_subalgebra {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card A = n + 1) :
    ∃ (a : A) (_ : a ≠ 0) (B : BCKSubalgebra A) (_ : Fintype B),
      (∀ x : A, x ∈ B ↔ x ≠ a) ∧
      (∀ x : A, a ≤ x → x = a) ∧
      @Fintype.card B ‹_› = n := by
  classical
  obtain ⟨a, ha0, hamax⟩ := exists_maximal_ne_zero (A := A) (by omega)
  let B := subalgebraEraseMaximal a ha0 hamax
  let instFB : Fintype B := Subtype.fintype (fun x : A => x ≠ a)
  have hBcard : @Fintype.card B instFB = n := by
    change Fintype.card {x : A // x ≠ a} = n
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hcard]
    omega
  exact ⟨a, ha0, B, instFB, fun _ => Iff.rfl, hamax, hBcard⟩

end Papers.arxiv_2504_17283
