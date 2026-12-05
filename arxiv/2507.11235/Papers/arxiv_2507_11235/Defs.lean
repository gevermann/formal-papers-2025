module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Boris Khesin, Tanya Khovanova, "SET!
   From Groups to Games", arXiv:2507.11235 (v1), https://arxiv.org/abs/2507.11235v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Core Definitions for Group-Theoretic Generalizations of SET

This module defines the card decks, set predicates, torsor symmetry notions, and octahedral /
wreath-product group carriers studied in Khesin and Khovanova, *SET! From Groups to Games*
(`arXiv:2507.11235v1`, Sections 2–4).

## Main declarations

- `Papers.arxiv_2507_11235.ClassicSetCard`, `Papers.arxiv_2507_11235.AllSameOrAllDiff`,
  `Papers.arxiv_2507_11235.IsClassicSet`: classical 81-card SET over $(\mathbb{Z}/3\mathbb{Z})^4$.
- `Papers.arxiv_2507_11235.IsProdIdentityTriple`, `Papers.arxiv_2507_11235.IsAddIdentityTriple`,
  `Papers.arxiv_2507_11235.IsProdIdentityList`, `Papers.arxiv_2507_11235.IsAddIdentityList`:
  product-to-identity and zero-sum generalizations on arbitrary groups and monoids.
- `Papers.arxiv_2507_11235.PuncturedDeck`, `Papers.arxiv_2507_11235.AddPuncturedDeck`:
  card decks with the identity element removed.
- `Papers.arxiv_2507_11235.ProSetCard`, `Papers.arxiv_2507_11235.ProSetDeck`,
  `Papers.arxiv_2507_11235.EvenQuadCard`, `Papers.arxiv_2507_11235.IsEvenQuadCoord`,
  `Papers.arxiv_2507_11235.IsEvenQuad`: ProSet / Socks on
  $(\mathbb{Z}/2\mathbb{Z})^6 \setminus \{0\}$ and EvenQuads on $((\mathbb{Z}/2\mathbb{Z})^2)^3$.
- `Papers.arxiv_2507_11235.HasReflectionSymm`, `Papers.arxiv_2507_11235.C53TCard`,
  `Papers.arxiv_2507_11235.IsC53TSet`: dihedral reflection symmetry of multisets in
  $\mathbb{Z}/n\mathbb{Z}$ and 5-card sets in C53T over $(\mathbb{Z}/5\mathbb{Z})^3$.
- `Papers.arxiv_2507_11235.IsAPTriple`, `Papers.arxiv_2507_11235.IsAddAPTriple`,
  `Papers.arxiv_2507_11235.IsTorsorAPTriple`, `Papers.arxiv_2507_11235.IsAddTorsorAPTriple`:
  three-term arithmetic progression sets $b a^{-1} = c b^{-1}$ in arbitrary groups and torsors.
- `Papers.arxiv_2507_11235.WreathC2S3`, `Papers.arxiv_2507_11235.OctaDirectProduct`,
  `Papers.arxiv_2507_11235.CubeOctaOrthogonalGroup`:
  the three group realizations of the order-48 octahedral group for OCTA Set, built on
  `TauCeti.WreathProduct`, `Equiv.Perm`, and `Matrix.orthogonalGroup`.

## Source correspondence

- Section 2 (`sec:SET`), lines 79–91: `ClassicSetCard`, `AllSameOrAllDiff`, `IsClassicSet`.
- Section 3 (`sec:m2i`), lines 100–198: `IsProdIdentityTriple`, `IsProdIdentityList`,
  `PuncturedDeck`, `ProSetDeck`, `EvenQuadCard`, `IsEvenQuad`, `HasReflectionSymm`, `C53TCard`,
  `IsC53TSet`.
- Section 4 (`sec:ap`), lines 214–327: `IsAPTriple`, `IsAddAPTriple`, `IsTorsorAPTriple`,
  `IsAddTorsorAPTriple`, `WreathC2S3`, `OctaDirectProduct`, `CubeOctaOrthogonalGroup`.
-/

namespace Papers.arxiv_2507_11235

public section

/-! ### Classical SET (`sec:SET`) -/

/-- A card in the classical game of SET, encoded by 4 attributes taking values in
$\mathbb{Z}/3\mathbb{Z}$. -/
abbrev ClassicSetCard : Type := Fin 4 → ZMod 3

/-- Three elements of a type are either pairwise equal or pairwise distinct. -/
def AllSameOrAllDiff {α : Type*} (a b c : α) : Prop :=
  (a = b ∧ b = c) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c)

theorem allSameOrAllDiff_def {α : Type*} (a b c : α) :
    AllSameOrAllDiff a b c ↔ (a = b ∧ b = c) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c) :=
  Iff.rfl

/-- Three classical SET cards form a set iff in each of the 4 coordinates the values are
all equal or all pairwise distinct. -/
def IsClassicSet (a b c : ClassicSetCard) : Prop :=
  ∀ i : Fin 4, AllSameOrAllDiff (a i) (b i) (c i)

theorem isClassicSet_def (a b c : ClassicSetCard) :
    IsClassicSet a b c ↔ ∀ i : Fin 4, AllSameOrAllDiff (a i) (b i) (c i) :=
  Iff.rfl

/-! ### Product-to-Identity & Zero-Sum Sets (`sec:m2i`) -/

/-- An ordered triple `(a, b, c)` in a multiplicative group or monoid forms a
product-to-identity set iff $a \cdot b \cdot c = 1$. -/
def IsProdIdentityTriple {G : Type*} [Mul G] [One G] (a b c : G) : Prop :=
  a * b * c = 1

@[simp]
theorem isProdIdentityTriple_iff {G : Type*} [Mul G] [One G] (a b c : G) :
    IsProdIdentityTriple a b c ↔ a * b * c = 1 :=
  Iff.rfl

/-- An ordered triple `(a, b, c)` in an additive group or monoid forms a zero-sum set
iff $a + b + c = 0$. -/
def IsAddIdentityTriple {G : Type*} [Add G] [Zero G] (a b c : G) : Prop :=
  a + b + c = 0

@[simp]
theorem isAddIdentityTriple_iff {G : Type*} [Add G] [Zero G] (a b c : G) :
    IsAddIdentityTriple a b c ↔ a + b + c = 0 :=
  Iff.rfl

/-- An ordered list of cards in a monoid forms a generalized product-to-identity set iff
its product equals $1$. -/
def IsProdIdentityList {G : Type*} [Monoid G] (L : List G) : Prop :=
  L.prod = 1

@[simp]
theorem isProdIdentityList_iff {G : Type*} [Monoid G] (L : List G) :
    IsProdIdentityList L ↔ L.prod = 1 :=
  Iff.rfl

/-- A list of cards in an additive commutative monoid forms a generalized zero-sum set iff
its sum equals $0$. -/
def IsAddIdentityList {G : Type*} [AddCommMonoid G] (L : List G) : Prop :=
  L.sum = 0

@[simp]
theorem isAddIdentityList_iff {G : Type*} [AddCommMonoid G] (L : List G) :
    IsAddIdentityList L ↔ L.sum = 0 :=
  Iff.rfl

/-- A multiplicative deck obtained by removing the identity element $1$ from `G`. -/
abbrev PuncturedDeck (G : Type*) [One G] : Type _ :=
  {x : G // x ≠ 1}

/-- An additive deck obtained by removing the zero element $0$ from `G`. -/
abbrev AddPuncturedDeck (G : Type*) [Zero G] : Type _ :=
  {x : G // x ≠ 0}

/-! ### ProSet / Socks and EvenQuads (`sec:m2i`) -/

/-- A card in ProSet (Socks) including the empty card, encoded in $(\mathbb{Z}/2\mathbb{Z})^6$. -/
abbrev ProSetCard : Type := Fin 6 → ZMod 2

/-- The playable 63-card ProSet (Socks) deck $(\mathbb{Z}/2\mathbb{Z})^6 \setminus \{0\}$. -/
abbrev ProSetDeck : Type := AddPuncturedDeck ProSetCard

/-- A card in EvenQuads, having 3 attributes each taking values in $(\mathbb{Z}/2\mathbb{Z})^2$. -/
abbrev EvenQuadCard : Type := Fin 3 → (Fin 2 → ZMod 2)

/-- Four attribute values in $(\mathbb{Z}/2\mathbb{Z})^2$ satisfy the EvenQuads rule iff they
are all equal, all pairwise distinct, or partitioned into two pairs of equal values. -/
def IsEvenQuadCoord (a b c d : Fin 2 → ZMod 2) : Prop :=
  (a = b ∧ b = c ∧ c = d) ∨
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∨
  ((a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨ (a = d ∧ b = c ∧ a ≠ b))

theorem isEvenQuadCoord_def (a b c d : Fin 2 → ZMod 2) :
    IsEvenQuadCoord a b c d ↔
      (a = b ∧ b = c ∧ c = d) ∨
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∨
      ((a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨ (a = d ∧ b = c ∧ a ≠ b)) :=
  Iff.rfl

/-- Four EvenQuads cards form a quad iff each of the 3 coordinates satisfies `IsEvenQuadCoord`. -/
def IsEvenQuad (a b c d : EvenQuadCard) : Prop :=
  ∀ i : Fin 3, IsEvenQuadCoord (a i) (b i) (c i) (d i)

theorem isEvenQuad_def (a b c d : EvenQuadCard) :
    IsEvenQuad a b c d ↔ ∀ i : Fin 3, IsEvenQuadCoord (a i) (b i) (c i) (d i) :=
  Iff.rfl

/-! ### Dihedral Reflection Symmetry & C53T (`sec:m2i`) -/

/-- A multiset `M` of elements of $\mathbb{Z}/n\mathbb{Z}$ has a dihedral reflection axis of
symmetry iff there exists $k \in \mathbb{Z}/n\mathbb{Z}$ such that the reflection $x \mapsto k - x$
leaves `M` invariant. -/
def HasReflectionSymm {n : ℕ} (M : Multiset (ZMod n)) : Prop :=
  ∃ k : ZMod n, M.map (fun x ↦ k - x) = M

theorem hasReflectionSymm_def {n : ℕ} (M : Multiset (ZMod n)) :
    HasReflectionSymm M ↔ ∃ k : ZMod n, M.map (fun x ↦ k - x) = M :=
  Iff.rfl

/-- A card in C53T, encoded by 3 attributes in $\mathbb{Z}/5\mathbb{Z}$. -/
abbrev C53TCard : Type := Fin 3 → ZMod 5

/-- Five C53T cards (represented as a 5-element multiset) form a C53T set iff they sum to
zero in $(\mathbb{Z}/5\mathbb{Z})^3$. -/
def IsC53TSet (M : Multiset C53TCard) : Prop :=
  M.card = 5 ∧ M.sum = 0

theorem isC53TSet_def (M : Multiset C53TCard) :
    IsC53TSet M ↔ M.card = 5 ∧ M.sum = 0 :=
  Iff.rfl

/-! ### Arithmetic-Progression Sets, Torsors & Octahedral Realizations (`sec:ap`) -/

/-- An ordered triple `(a, b, c)` in a group `G` forms an arithmetic-progression set iff
$b a^{-1} = c b^{-1}$. -/
def IsAPTriple {G : Type*} [Group G] (a b c : G) : Prop :=
  b * a⁻¹ = c * b⁻¹

@[simp]
theorem isAPTriple_iff {G : Type*} [Group G] (a b c : G) :
    IsAPTriple a b c ↔ b * a⁻¹ = c * b⁻¹ :=
  Iff.rfl

/-- An ordered triple `(a, b, c)` in an additive group `G` forms an arithmetic-progression set
iff $b - a = c - b$. -/
def IsAddAPTriple {G : Type*} [AddGroup G] (a b c : G) : Prop :=
  b - a = c - b

@[simp]
theorem isAddAPTriple_iff {G : Type*} [AddGroup G] (a b c : G) :
    IsAddAPTriple a b c ↔ b - a = c - b :=
  Iff.rfl

/-- An ordered triple `(a, b, c)` in a multiplicative `G`-torsor `P` forms an
arithmetic-progression set iff $b /ₛ a = c /ₛ b$ in `G`, requiring no choice of identity card
in `P`. -/
def IsTorsorAPTriple {G P : Type*} [Group G] [Torsor G P] (a b c : P) : Prop :=
  b /ₛ a = c /ₛ b

@[simp]
theorem isTorsorAPTriple_iff {G P : Type*} [Group G] [Torsor G P] (a b c : P) :
    IsTorsorAPTriple (G := G) a b c ↔ b /ₛ a = c /ₛ b :=
  Iff.rfl

/-- An ordered triple `(a, b, c)` in an additive `G`-torsor `P` forms an arithmetic-progression
set iff $b -ᵥ a = c -ᵥ b$ in `G`, requiring no choice of zero card in `P`. -/
def IsAddTorsorAPTriple {G P : Type*} [AddGroup G] [AddTorsor G P] (a b c : P) : Prop :=
  b -ᵥ a = c -ᵥ b

@[simp]
theorem isAddTorsorAPTriple_iff {G P : Type*} [AddGroup G] [AddTorsor G P] (a b c : P) :
    IsAddTorsorAPTriple (G := G) a b c ↔ b -ᵥ a = c -ᵥ b :=
  Iff.rfl

/-- The canonical wreath product $C_2 \wr S_3$ of order 48 (`TauCeti.WreathProduct`), modeling
3 crossing wires with binary beads. -/
abbrev WreathC2S3 : Type :=
  TauCeti.WreathProduct (Multiplicative (ZMod 2)) (Fin 3)

/-- The direct product $C_2 \times S_4$ of order 48, modeling the octahedron face-color
permutations paired with spiral handedness. -/
abbrev OctaDirectProduct : Type :=
  Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)

/-- The full symmetry group of the cube $[-1, 1]^3$ and regular octahedron
$\{\pm e_1, \pm e_2, \pm e_3\}$, realized as $3 \times 3$ integer orthogonal matrices. -/
abbrev CubeOctaOrthogonalGroup : Type :=
  Matrix.orthogonalGroup (Fin 3) ℤ

end

end Papers.arxiv_2507_11235
