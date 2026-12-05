module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069,
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
"Duality of Codes over Non-unital Rings of Order Six",
arXiv:2502.18069 (v1), https://arxiv.org/abs/2502.18069.
Original paper copyright (c) 2025 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2502_18069/README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.Tactic.DeriveFintype

/-!
# The Non-unital Rings $H_{23}$ and $H_{32}$ of Order Six and Linear Codes over Finite Fields

This module formalizes Section 2 and Section 3 of
Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`).

We construct the two commutative non-unital rings $H_{23}$ and $H_{32}$ of order $6$:
$$H_{23} = \langle a, b \mid 2a = 0,\, 3b = 0,\, a^2 = a,\, b^2 = 0,\, ab = 0 = ba \rangle,$$
$$H_{32} = \langle a, b \mid 2a = 0,\, 3b = 0,\, a^2 = 0,\, b^2 = b,\, ab = 0 = ba \rangle,$$
with elements $\{0, a, b, c, d, e\}$ where $c = a + b$, $d = 2b$, and $e = a + 2b$, unique maximal
two-sided ideals $J_a = \{0, a\}$ and $J_b = \{0, b, d\}$ (establishing semi-locality), direct-sum
decompositions $H_{23} = J_a \oplus J_b$ and $H_{32} = J_a \oplus J_b$, and distributive actions of
$\mathbb{F}_2$ on $J_a$ and $\mathbb{F}_3$ on $J_b$. We also record the finite-field linear code
conventions from Section 3 (`BinaryCode`, `TernaryCode`, $[n, k]$-code dimension, dual code
dimension $n - k$, cardinality, LCD codes, and cyclic codes).

## Main declarations

* `Papers.arxiv_2502_18069.H23`: the commutative non-unital ring $H_{23}$ of order $6$, its
  `NonUnitalCommRing` instance, elements `H23.a`, `H23.b`, `H23.c`, `H23.d`, `H23.e`, presentation
  relations, non-unitality `H23.not_exists_mul_identity`, maximal two-sided ideals `H23.Ja` and
  `H23.Jb`, ideal-lattice decomposition `H23.Ja_inf_Jb_eq_bot` / `H23.Ja_sup_Jb_eq_top`,
  maximal-ideal classification `H23.isCoatom_iff`, embeddings `H23.ofF2` and `H23.ofF3`, direct-sum
  decomposition `H23.eq_ofF2_add_ofF3`, and distributive field actions `H23.f2Act` and `H23.f3Act`.
* `Papers.arxiv_2502_18069.H32`: the commutative non-unital ring $H_{32}$ of order $6$, its
  `NonUnitalCommRing` instance, elements `H32.a`, `H32.b`, `H32.c`, `H32.d`, `H32.e`, presentation
  relations, non-unitality `H32.not_exists_mul_identity`, maximal two-sided ideals `H32.Ja` and
  `H32.Jb`, ideal-lattice decomposition `H32.Ja_inf_Jb_eq_bot` / `H32.Ja_sup_Jb_eq_top`,
  maximal-ideal classification `H32.isCoatom_iff`, embeddings `H32.ofF2` and `H32.ofF3`, direct-sum
  decomposition `H32.eq_ofF2_add_ofF3`, and distributive field actions `H32.f2Act` and `H32.f3Act`.
* `Papers.arxiv_2502_18069.BinaryCode`, `Papers.arxiv_2502_18069.TernaryCode`,
  `Papers.arxiv_2502_18069.IsLinearCodeOfDim`,
  `Papers.arxiv_2502_18069.isLinearCodeOfDim_euclideanDual`,
  `Papers.arxiv_2502_18069.natCard_linearCode_zmod`: finite-field linear codes of length $n$ and
  dimension $k$, dual dimension $n - k$, and cardinality $p^k$.

## Source correspondence

* Section 2, Table 1, Table 2:
  `H23`, `H32`, their named elements, addition/multiplication laws, unique maximal two-sided ideals
  `Ja` and `Jb`, direct-sum decompositions, and actions of $\mathbb{F}_2$ and $\mathbb{F}_3$.
* Section 3: `BinaryCode`, `TernaryCode`, `IsLinearCodeOfDim`,
  `isLinearCodeOfDim_euclideanDual`, `natCard_linearCode_zmod`, `isLCD_linearCode_zmod_iff`,
  `isCyclicCode_linearCode_zmod_iff`.

## Formalization Notes

None in Sections 2 and 3.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

/-! ### Section 2: The non-unital ring $H_{23}$ of order six -/

/-- The commutative non-unital ring $H_{23}$ of order $6$ with presentation
$\langle a, b \mid 2a = 0,\, 3b = 0,\, a^2 = a,\, b^2 = 0,\, ab = 0 = ba \rangle$, represented via
its direct-sum decomposition $J_a \oplus J_b \cong \mathbb{Z}_2 \oplus \mathbb{Z}_3$. -/
@[ext]
structure H23 where
  /-- The binary ($J_a$) component of an element of $H_{23}$ in `ZMod 2`. -/
  aPart : ZMod 2
  /-- The ternary ($J_b$) component of an element of $H_{23}$ in `ZMod 3`. -/
  bPart : ZMod 3
  deriving DecidableEq, Fintype

namespace H23

/-- Zero element of $H_{23}$. -/
instance instZero : Zero H23 := ⟨⟨0, 0⟩⟩

/-- Addition on $H_{23}$, defined componentwise on $J_a \oplus J_b$. -/
instance instAdd : Add H23 := ⟨fun x y ↦ ⟨x.aPart + y.aPart, x.bPart + y.bPart⟩⟩

/-- Negation on $H_{23}$, defined componentwise on $J_a \oplus J_b$. -/
instance instNeg : Neg H23 := ⟨fun x ↦ ⟨-x.aPart, -x.bPart⟩⟩

/-- Subtraction on $H_{23}$, defined componentwise on $J_a \oplus J_b$. -/
instance instSub : Sub H23 := ⟨fun x y ↦ ⟨x.aPart - y.aPart, x.bPart - y.bPart⟩⟩

/-- Natural-number scalar multiplication on $H_{23}$. -/
instance instSMulNat : SMul ℕ H23 := ⟨fun n x ↦ ⟨n • x.aPart, n • x.bPart⟩⟩

/-- Integer scalar multiplication on $H_{23}$. -/
instance instSMulInt : SMul ℤ H23 := ⟨fun n x ↦ ⟨n • x.aPart, n • x.bPart⟩⟩

/-- Multiplication on $H_{23}$, induced by $a^2 = a$ and $ab = ba = b^2 = 0$. -/
instance instMul : Mul H23 := ⟨fun x y ↦ ⟨x.aPart * y.aPart, 0⟩⟩

/-- The `aPart` of `0 : H23` is `0`. -/
@[simp, grind =]
theorem zero_aPart : (0 : H23).aPart = 0 := rfl

/-- The `bPart` of `0 : H23` is `0`. -/
@[simp, grind =]
theorem zero_bPart : (0 : H23).bPart = 0 := rfl

/-- The `aPart` of a sum in $H_{23}$ is the sum of the `aPart`s. -/
@[simp, grind =]
theorem add_aPart (x y : H23) : (x + y).aPart = x.aPart + y.aPart := rfl

/-- The `bPart` of a sum in $H_{23}$ is the sum of the `bPart`s. -/
@[simp, grind =]
theorem add_bPart (x y : H23) : (x + y).bPart = x.bPart + y.bPart := rfl

/-- The `aPart` of a negation in $H_{23}$ is the negation of `aPart`. -/
@[simp, grind =]
theorem neg_aPart (x : H23) : (-x).aPart = -x.aPart := rfl

/-- The `bPart` of a negation in $H_{23}$ is the negation of `bPart`. -/
@[simp, grind =]
theorem neg_bPart (x : H23) : (-x).bPart = -x.bPart := rfl

/-- The `aPart` of a difference in $H_{23}$ is the difference of the `aPart`s. -/
@[simp, grind =]
theorem sub_aPart (x y : H23) : (x - y).aPart = x.aPart - y.aPart := rfl

/-- The `bPart` of a difference in $H_{23}$ is the difference of the `bPart`s. -/
@[simp, grind =]
theorem sub_bPart (x y : H23) : (x - y).bPart = x.bPart - y.bPart := rfl

/-- The `aPart` of `n • x` (`n : ℕ`) in $H_{23}$ is `n • x.aPart`. -/
@[simp, grind =]
theorem nsmul_aPart (n : ℕ) (x : H23) : (n • x).aPart = n • x.aPart := rfl

/-- The `bPart` of `n • x` (`n : ℕ`) in $H_{23}$ is `n • x.bPart`. -/
@[simp, grind =]
theorem nsmul_bPart (n : ℕ) (x : H23) : (n • x).bPart = n • x.bPart := rfl

/-- The `aPart` of `n • x` (`n : ℤ`) in $H_{23}$ is `n • x.aPart`. -/
@[simp, grind =]
theorem zsmul_aPart (n : ℤ) (x : H23) : (n • x).aPart = n • x.aPart := rfl

/-- The `bPart` of `n • x` (`n : ℤ`) in $H_{23}$ is `n • x.bPart`. -/
@[simp, grind =]
theorem zsmul_bPart (n : ℤ) (x : H23) : (n • x).bPart = n • x.bPart := rfl

/-- The `aPart` of a product in $H_{23}$ is the product of the `aPart`s. -/
@[simp, grind =]
theorem mul_aPart (x y : H23) : (x * y).aPart = x.aPart * y.aPart := rfl

/-- The `bPart` of any product in $H_{23}$ is `0`. -/
@[simp, grind =]
theorem mul_bPart (x y : H23) : (x * y).bPart = 0 := rfl

/-- $H_{23}$ is a commutative non-unital ring. -/
instance instNonUnitalCommRing : NonUnitalCommRing H23 where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_one_mul]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_one_mul]
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> simp [add_comm]
  left_distrib x y z := by ext <;> simp [mul_add]
  right_distrib x y z := by ext <;> simp [add_mul]
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp [mul_assoc]
  mul_comm x y := by ext <;> simp [mul_comm]

/-- The idempotent generator $a = (1, 0) \in H_{23}$. -/
def a : H23 := ⟨1, 0⟩

/-- The nilpotent generator $b = (0, 1) \in H_{23}$. -/
def b : H23 := ⟨0, 1⟩

/-- The element $c = a + b = (1, 1) \in H_{23}$. -/
def c : H23 := ⟨1, 1⟩

/-- The element $d = 2b = (0, 2) \in H_{23}$. -/
def d : H23 := ⟨0, 2⟩

/-- The element $e = a + 2b = (1, 2) \in H_{23}$. -/
def e : H23 := ⟨1, 2⟩

/-- The `aPart` of `H23.a` is `1`. -/
@[simp, grind =]
theorem a_aPart : a.aPart = 1 := rfl

/-- The `bPart` of `H23.a` is `0`. -/
@[simp, grind =]
theorem a_bPart : a.bPart = 0 := rfl

/-- The `aPart` of `H23.b` is `0`. -/
@[simp, grind =]
theorem b_aPart : b.aPart = 0 := rfl

/-- The `bPart` of `H23.b` is `1`. -/
@[simp, grind =]
theorem b_bPart : b.bPart = 1 := rfl

/-- The element $c \in H_{23}$ satisfies $c = a + b$. -/
theorem c_eq : c = a + b := by decide

/-- The element $d \in H_{23}$ satisfies $d = 2b$. -/
theorem d_eq : d = (2 : ℕ) • b := by decide

/-- The element $e \in H_{23}$ satisfies $e = a + 2b$. -/
theorem e_eq : e = a + (2 : ℕ) • b := by decide

/-- Presentation relation $2a = 0$ in $H_{23}$. -/
@[simp]
theorem two_nsmul_a : (2 : ℕ) • a = 0 := by decide

/-- Presentation relation $3b = 0$ in $H_{23}$. -/
@[simp]
theorem three_nsmul_b : (3 : ℕ) • b = 0 := by decide

/-- Presentation relation $a^2 = a$ in $H_{23}$. -/
@[simp]
theorem a_mul_a : a * a = a := by decide

/-- Presentation relation $b^2 = 0$ in $H_{23}$. -/
@[simp]
theorem b_mul_b : b * b = 0 := by decide

/-- Presentation relation $ab = 0$ in $H_{23}$. -/
@[simp]
theorem a_mul_b : a * b = 0 := by decide

/-- Presentation relation $ba = 0$ in $H_{23}$. -/
@[simp]
theorem b_mul_a : b * a = 0 := by decide

/-- The ring $H_{23}$ has order $6$. -/
theorem card : Fintype.card H23 = 6 := by decide

/-- Enumeration of the six elements of $H_{23}$ as $\{0, a, b, c, d, e\}$. -/
theorem univ_eq : (Finset.univ : Finset H23) = {0, a, b, c, d, e} := by decide

/-- $H_{23}$ has no multiplicative identity. -/
theorem not_exists_mul_identity : ¬ ∃ u : H23, ∀ x : H23, u * x = x := by decide

/-- The maximal ideal $J_a = \{x \in H_{23} \mid x_b = 0\} = \{0, a\}$ as a two-sided ideal of
$H_{23}$. -/
def Ja : TwoSidedIdeal H23 :=
  TwoSidedIdeal.mk' {x : H23 | x.bPart = 0} rfl
    (fun {x y} hx hy ↦ by
      change (x + y).bPart = 0; simp [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy])
    (fun {x} hx ↦ by change (-x).bPart = 0; simp [Set.mem_ofPred_eq.mp hx])
    (fun {_ _} _ ↦ rfl)
    (fun {_ _} _ ↦ rfl)

/-- Membership in $J_a \subseteq H_{23}$ is vanishing of `bPart`. -/
@[simp, grind =]
theorem mem_Ja {x : H23} : x ∈ Ja ↔ x.bPart = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- Membership in $J_a \subseteq H_{23}$ is decidable. -/
instance instDecidablePredMemJa (x : H23) : Decidable (x ∈ Ja) :=
  decidable_of_iff (x.bPart = 0) mem_Ja.symm

/-- As a subset of $H_{23}$, $J_a = \{0, a\}$. -/
theorem coe_Ja_eq : (Ja : Set H23) = {0, a} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- The maximal ideal $J_b = \{x \in H_{23} \mid x_a = 0\} = \{0, b, d\}$ as a two-sided ideal of
$H_{23}$. -/
def Jb : TwoSidedIdeal H23 :=
  TwoSidedIdeal.mk' {x : H23 | x.aPart = 0} rfl
    (fun {x y} hx hy ↦ by
      change (x + y).aPart = 0; simp [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy])
    (fun {x} hx ↦ by change (-x).aPart = 0; simp [Set.mem_ofPred_eq.mp hx])
    (fun {x y} hy ↦ by change (x * y).aPart = 0; simp [Set.mem_ofPred_eq.mp hy])
    (fun {x y} hx ↦ by change (x * y).aPart = 0; simp [Set.mem_ofPred_eq.mp hx])

/-- Membership in $J_b \subseteq H_{23}$ is vanishing of `aPart`. -/
@[simp, grind =]
theorem mem_Jb {x : H23} : x ∈ Jb ↔ x.aPart = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- Membership in $J_b \subseteq H_{23}$ is decidable. -/
instance instDecidablePredMemJb (x : H23) : Decidable (x ∈ Jb) :=
  decidable_of_iff (x.aPart = 0) mem_Jb.symm

/-- As a subset of $H_{23}$, $J_b = \{0, b, d\}$. -/
theorem coe_Jb_eq : (Jb : Set H23) = {0, b, d} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- The ideals $J_a$ and $J_b$ intersect trivially in the ideal lattice of $H_{23}$:
$J_a \cap J_b = \{0\}$. -/
theorem Ja_inf_Jb_eq_bot : Ja ⊓ Jb = ⊥ := by
  ext x
  rw [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_bot, mem_Ja, mem_Jb]
  exact ⟨fun ⟨hb, ha⟩ ↦ H23.ext ha hb, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- The ideals $J_a$ and $J_b$ span $H_{23}$: $J_a + J_b = H_{23}$. -/
theorem Ja_sup_Jb_eq_top : Ja ⊔ Jb = ⊤ := by
  ext x
  rw [TwoSidedIdeal.mem_sup, iff_true_intro (TwoSidedIdeal.mem_top (x := x)), iff_true]
  refine ⟨⟨x.aPart, 0⟩, mem_Ja.mpr rfl, ⟨0, x.bPart⟩, mem_Jb.mpr rfl, ?_⟩
  ext <;> simp

/-- $H_{23}$ decomposes as the internal direct sum $J_a \oplus J_b$ in its ideal lattice. -/
theorem isCompl_Ja_Jb : IsCompl Ja Jb :=
  ⟨disjoint_iff.mpr Ja_inf_Jb_eq_bot, codisjoint_iff.mpr Ja_sup_Jb_eq_top⟩

/-- The ideals $J_a$ and $J_b$ of $H_{23}$ are distinct. -/
theorem Ja_ne_Jb : Ja ≠ Jb := fun h ↦ by
  have ha : a ∈ Jb := h ▸ mem_Ja.mpr rfl
  exact absurd ha (by decide)

private theorem a_mem_of_aPart_ne_zero {I : TwoSidedIdeal H23} {x : H23}
    (hx : x ∈ I) (hxa : x.aPart ≠ 0) : a ∈ I := by
  have h3 : (3 : ℕ) • x ∈ I := I.nsmul_mem 3 hx
  have heq : (3 : ℕ) • x = a := by clear I hx h3; revert x hxa; decide
  exact heq ▸ h3

private theorem b_mem_of_bPart_ne_zero {I : TwoSidedIdeal H23} {x : H23}
    (hx : x ∈ I) (hxb : x.bPart ≠ 0) : b ∈ I := by
  have h4 : (4 : ℕ) • x ∈ I := I.nsmul_mem 4 hx
  have hcases : (4 : ℕ) • x = b ∨ (2 : ℕ) • ((4 : ℕ) • x) = b := by
    clear I hx h4; revert x hxb; decide
  exact hcases.elim (· ▸ h4) (· ▸ I.nsmul_mem 2 h4)

/-- Every two-sided ideal of $H_{23}$ is one of $\bot$, $J_a$, $J_b$, or $\top$. -/
theorem ideal_eq_cases (I : TwoSidedIdeal H23) : I = ⊥ ∨ I = Ja ∨ I = Jb ∨ I = ⊤ := by
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · right; right; right
    ext x
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hx : x = x.aPart.val • a + x.bPart.val • b := by clear I ha hb; revert x; decide
    exact hx ▸ I.add_mem (I.nsmul_mem _ ha) (I.nsmul_mem _ hb)
  · right; left
    ext x
    rw [mem_Ja]
    refine ⟨fun hx ↦ by_contra fun hxb ↦ hb (b_mem_of_bPart_ne_zero hx hxb), fun hx ↦ ?_⟩
    have hx' : x = x.aPart.val • a := by clear I ha hb; revert x hx; decide
    exact hx' ▸ I.nsmul_mem _ ha
  · right; right; left
    ext x
    rw [mem_Jb]
    refine ⟨fun hx ↦ by_contra fun hxa ↦ ha (a_mem_of_aPart_ne_zero hx hxa), fun hx ↦ ?_⟩
    have hx' : x = x.bPart.val • b := by clear I ha hb; revert x hx; decide
    exact hx' ▸ I.nsmul_mem _ hb
  · left
    ext x
    rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun hx ↦ H23.ext (by_contra fun hxa ↦ ha (a_mem_of_aPart_ne_zero hx hxa))
      (by_contra fun hxb ↦ hb (b_mem_of_bPart_ne_zero hx hxb)), fun h ↦ h ▸ I.zero_mem⟩

/-- $J_a$ is a maximal two-sided ideal (coatom) of $H_{23}$. -/
theorem isCoatom_Ja : IsCoatom Ja := by
  refine ⟨fun h ↦ absurd (h ▸ (TwoSidedIdeal.mem_top (x := b))) (by decide), fun I hI ↦ ?_⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exact absurd ((TwoSidedIdeal.mem_bot (x := a)).mp (hI.le (mem_Ja.mpr rfl))) (by decide)
  · exact absurd hI (lt_irrefl _)
  · exact absurd (hI.le (mem_Ja (x := a) |>.mpr rfl)) (by decide)
  · rfl

/-- $J_b$ is a maximal two-sided ideal (coatom) of $H_{23}$. -/
theorem isCoatom_Jb : IsCoatom Jb := by
  refine ⟨fun h ↦ absurd (h ▸ (TwoSidedIdeal.mem_top (x := a))) (by decide), fun I hI ↦ ?_⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exact absurd ((TwoSidedIdeal.mem_bot (x := b)).mp (hI.le (mem_Jb.mpr rfl))) (by decide)
  · exact absurd (hI.le (mem_Jb (x := b) |>.mpr rfl)) (by decide)
  · exact absurd hI (lt_irrefl _)
  · rfl

/-- $H_{23}$ is semi-local with exactly two maximal two-sided ideals, namely $J_a$ and $J_b$. -/
theorem isCoatom_iff {I : TwoSidedIdeal H23} : IsCoatom I ↔ I = Ja ∨ I = Jb := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h.elim (· ▸ isCoatom_Ja) (· ▸ isCoatom_Jb)⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exfalso
    have hlt : (⊥ : TwoSidedIdeal H23) < Ja :=
      lt_of_le_of_ne bot_le fun h ↦
        absurd ((TwoSidedIdeal.mem_bot (x := a)).mp (h.symm ▸ (mem_Ja.mpr rfl))) (by decide)
    exact isCoatom_Ja.1 (hI.2 Ja hlt)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hI.1

/-- Embedding $\mathbb{F}_2 = \mathrm{ZMod}\ 2 \hookrightarrow J_a \subseteq H_{23}$ sending
$s \mapsto s \cdot a = (s, 0)$. -/
def ofF2 (s : ZMod 2) : H23 := ⟨s, 0⟩

/-- Embedding $\mathbb{F}_3 = \mathrm{ZMod}\ 3 \hookrightarrow J_b \subseteq H_{23}$ sending
$t \mapsto t \cdot b = (0, t)$. -/
def ofF3 (t : ZMod 3) : H23 := ⟨0, t⟩

/-- The `aPart` of `ofF2 s` is `s`. -/
@[simp, grind =]
theorem ofF2_aPart (s : ZMod 2) : (ofF2 s).aPart = s := rfl

/-- The `bPart` of `ofF2 s` is `0`. -/
@[simp, grind =]
theorem ofF2_bPart (s : ZMod 2) : (ofF2 s).bPart = 0 := rfl

/-- The `aPart` of `ofF3 t` is `0`. -/
@[simp, grind =]
theorem ofF3_aPart (t : ZMod 3) : (ofF3 t).aPart = 0 := rfl

/-- The `bPart` of `ofF3 t` is `t`. -/
@[simp, grind =]
theorem ofF3_bPart (t : ZMod 3) : (ofF3 t).bPart = t := rfl

/-- `ofF2 0 = 0` in $H_{23}$. -/
@[simp]
theorem ofF2_zero : ofF2 0 = 0 := rfl

/-- `ofF3 0 = 0` in $H_{23}$. -/
@[simp]
theorem ofF3_zero : ofF3 0 = 0 := rfl

/-- `ofF2 1 = a` in $H_{23}$. -/
@[simp]
theorem ofF2_one : ofF2 1 = a := rfl

/-- `ofF3 1 = b` in $H_{23}$. -/
@[simp]
theorem ofF3_one : ofF3 1 = b := rfl

/-- `ofF2` preserves addition. -/
@[simp]
theorem ofF2_add (s₁ s₂ : ZMod 2) : ofF2 (s₁ + s₂) = ofF2 s₁ + ofF2 s₂ := by
  ext <;> simp

/-- `ofF3` preserves addition. -/
@[simp]
theorem ofF3_add (t₁ t₂ : ZMod 3) : ofF3 (t₁ + t₂) = ofF3 t₁ + ofF3 t₂ := by
  ext <;> simp

/-- `ofF2` preserves multiplication in $H_{23}$. -/
@[simp]
theorem ofF2_mul (s₁ s₂ : ZMod 2) : ofF2 (s₁ * s₂) = ofF2 s₁ * ofF2 s₂ := rfl

/-- The embedding `ofF2` is injective. -/
theorem ofF2_injective : Function.Injective ofF2 := fun _ _ h ↦ congrArg aPart h

/-- The embedding `ofF3` is injective. -/
theorem ofF3_injective : Function.Injective ofF3 := fun _ _ h ↦ congrArg bPart h

/-- `ofF2 s = 0` if and only if `s = 0`. -/
@[simp]
theorem ofF2_eq_zero_iff {s : ZMod 2} : ofF2 s = 0 ↔ s = 0 :=
  ⟨fun h ↦ congrArg aPart h, fun h ↦ by subst h; rfl⟩

/-- `ofF3 t = 0` if and only if `t = 0`. -/
@[simp]
theorem ofF3_eq_zero_iff {t : ZMod 3} : ofF3 t = 0 ↔ t = 0 :=
  ⟨fun h ↦ congrArg bPart h, fun h ↦ by subst h; rfl⟩

/-- Every element in the image of `ofF2` lies in $J_a$. -/
theorem ofF2_mem_Ja (s : ZMod 2) : ofF2 s ∈ Ja := mem_Ja.mpr rfl

/-- Every element in the image of `ofF3` lies in $J_b$. -/
theorem ofF3_mem_Jb (t : ZMod 3) : ofF3 t ∈ Jb := mem_Jb.mpr rfl

/-- Direct-sum decomposition $x = s a + t b$ for every $x \in H_{23}$. -/
theorem eq_ofF2_add_ofF3 (x : H23) : x = ofF2 x.aPart + ofF3 x.bPart := by
  ext <;> simp

/-- Uniqueness of the direct-sum decomposition $H_{23} = J_a \oplus J_b$. -/
theorem ofF2_add_ofF3_injective {s₁ s₂ : ZMod 2} {t₁ t₂ : ZMod 3} :
    ofF2 s₁ + ofF3 t₁ = ofF2 s₂ + ofF3 t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg aPart h, by simpa using congrArg bPart h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- $s a + t b = 0$ in $H_{23}$ if and only if $s = 0$ and $t = 0$. -/
@[simp]
theorem ofF2_add_ofF3_eq_zero_iff {s : ZMod 2} {t : ZMod 3} :
    ofF2 s + ofF3 t = 0 ↔ s = 0 ∧ t = 0 := by
  simpa using ofF2_add_ofF3_injective (s₁ := s) (s₂ := 0) (t₁ := t) (t₂ := 0)

/-- Any product in $H_{23}$ lies in $J_a$ and equals `ofF2 (x.aPart * y.aPart)`. -/
theorem mul_eq_ofF2 (x y : H23) : x * y = ofF2 (x.aPart * y.aPart) := rfl

/-- Every product in $H_{23}$ has additive order dividing $2$. -/
@[simp]
theorem two_nsmul_mul (x y : H23) : (2 : ℕ) • (x * y) = 0 := by
  revert x y
  decide

/-- The natural action of $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ on $H_{23}$ given by
$(r, s) \mapsto s.val \cdot r$ ($r 0 = 0$, $r 1 = r$). -/
def f2Act (r : H23) (s : ZMod 2) : H23 := s.val • r

/-- The natural action of $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ on $H_{23}$ given by
$(r, t) \mapsto t.val \cdot r$ ($r 0 = 0$, $r 1 = r$, $r 2 = 2r$). -/
def f3Act (r : H23) (t : ZMod 3) : H23 := t.val • r

/-- Acting by $0 \in \mathbb{F}_2$ annihilates every $r \in H_{23}$. -/
@[simp]
theorem f2Act_zero (r : H23) : f2Act r 0 = 0 := by
  change (0 : ℕ) • r = 0
  exact zero_nsmul r

/-- Acting by $1 \in \mathbb{F}_2$ fixes every $r \in H_{23}$. -/
@[simp]
theorem f2Act_one (r : H23) : f2Act r 1 = r := by
  change (1 : ℕ) • r = r
  exact one_nsmul r

/-- For $r \in J_a \subseteq H_{23}$, the $\mathbb{F}_2$-action is distributive:
$r(s \oplus t) = rs + rt$. -/
theorem f2Act_add_of_mem_Ja {r : H23} (hr : r ∈ Ja) (s t : ZMod 2) :
    f2Act r (s + t) = f2Act r s + f2Act r t := by
  revert r hr s t
  decide

/-- Acting by $0 \in \mathbb{F}_3$ annihilates every $r \in H_{23}$. -/
@[simp]
theorem f3Act_zero (r : H23) : f3Act r 0 = 0 := by
  change (0 : ℕ) • r = 0
  exact zero_nsmul r

/-- Acting by $1 \in \mathbb{F}_3$ fixes every $r \in H_{23}$. -/
@[simp]
theorem f3Act_one (r : H23) : f3Act r 1 = r := by
  change (1 : ℕ) • r = r
  exact one_nsmul r

/-- For $r \in J_b \subseteq H_{23}$, the $\mathbb{F}_3$-action is distributive:
$r(s \oplus t) = rs + rt$. -/
theorem f3Act_add_of_mem_Jb {r : H23} (hr : r ∈ Jb) (s t : ZMod 3) :
    f3Act r (s + t) = f3Act r s + f3Act r t := by
  revert r hr s t
  decide

/-- Acting on $a \in H_{23}$ by $s \in \mathbb{F}_2$ yields `ofF2 s`. -/
@[simp]
theorem f2Act_a (s : ZMod 2) : f2Act a s = ofF2 s := by
  revert s
  decide

/-- Acting on $b \in H_{23}$ by $t \in \mathbb{F}_3$ yields `ofF3 t`. -/
@[simp]
theorem f3Act_b (t : ZMod 3) : f3Act b t = ofF3 t := by
  revert t
  decide

end H23

/-! ### Section 2: The non-unital ring $H_{32}$ of order six -/

/-- The commutative non-unital ring $H_{32}$ of order $6$ with presentation
$\langle a, b \mid 2a = 0,\, 3b = 0,\, a^2 = 0,\, b^2 = b,\, ab = 0 = ba \rangle$, represented via
its direct-sum decomposition $J_a \oplus J_b \cong \mathbb{Z}_2 \oplus \mathbb{Z}_3$. -/
@[ext]
structure H32 where
  /-- The binary ($J_a$) component of an element of $H_{32}$ in `ZMod 2`. -/
  aPart : ZMod 2
  /-- The ternary ($J_b$) component of an element of $H_{32}$ in `ZMod 3`. -/
  bPart : ZMod 3
  deriving DecidableEq, Fintype

namespace H32

/-- Zero element of $H_{32}$. -/
instance instZero : Zero H32 := ⟨⟨0, 0⟩⟩

/-- Addition on $H_{32}$, defined componentwise on $J_a \oplus J_b$. -/
instance instAdd : Add H32 := ⟨fun x y ↦ ⟨x.aPart + y.aPart, x.bPart + y.bPart⟩⟩

/-- Negation on $H_{32}$, defined componentwise on $J_a \oplus J_b$. -/
instance instNeg : Neg H32 := ⟨fun x ↦ ⟨-x.aPart, -x.bPart⟩⟩

/-- Subtraction on $H_{32}$, defined componentwise on $J_a \oplus J_b$. -/
instance instSub : Sub H32 := ⟨fun x y ↦ ⟨x.aPart - y.aPart, x.bPart - y.bPart⟩⟩

/-- Natural-number scalar multiplication on $H_{32}$. -/
instance instSMulNat : SMul ℕ H32 := ⟨fun n x ↦ ⟨n • x.aPart, n • x.bPart⟩⟩

/-- Integer scalar multiplication on $H_{32}$. -/
instance instSMulInt : SMul ℤ H32 := ⟨fun n x ↦ ⟨n • x.aPart, n • x.bPart⟩⟩

/-- Multiplication on $H_{32}$, induced by $b^2 = b$ and $a^2 = ab = ba = 0$. -/
instance instMul : Mul H32 := ⟨fun x y ↦ ⟨0, x.bPart * y.bPart⟩⟩

/-- The `aPart` of `0 : H32` is `0`. -/
@[simp, grind =]
theorem zero_aPart : (0 : H32).aPart = 0 := rfl

/-- The `bPart` of `0 : H32` is `0`. -/
@[simp, grind =]
theorem zero_bPart : (0 : H32).bPart = 0 := rfl

/-- The `aPart` of a sum in $H_{32}$ is the sum of the `aPart`s. -/
@[simp, grind =]
theorem add_aPart (x y : H32) : (x + y).aPart = x.aPart + y.aPart := rfl

/-- The `bPart` of a sum in $H_{32}$ is the sum of the `bPart`s. -/
@[simp, grind =]
theorem add_bPart (x y : H32) : (x + y).bPart = x.bPart + y.bPart := rfl

/-- The `aPart` of a negation in $H_{32}$ is the negation of `aPart`. -/
@[simp, grind =]
theorem neg_aPart (x : H32) : (-x).aPart = -x.aPart := rfl

/-- The `bPart` of a negation in $H_{32}$ is the negation of `bPart`. -/
@[simp, grind =]
theorem neg_bPart (x : H32) : (-x).bPart = -x.bPart := rfl

/-- The `aPart` of a difference in $H_{32}$ is the difference of the `aPart`s. -/
@[simp, grind =]
theorem sub_aPart (x y : H32) : (x - y).aPart = x.aPart - y.aPart := rfl

/-- The `bPart` of a difference in $H_{32}$ is the difference of the `bPart`s. -/
@[simp, grind =]
theorem sub_bPart (x y : H32) : (x - y).bPart = x.bPart - y.bPart := rfl

/-- The `aPart` of `n • x` (`n : ℕ`) in $H_{32}$ is `n • x.aPart`. -/
@[simp, grind =]
theorem nsmul_aPart (n : ℕ) (x : H32) : (n • x).aPart = n • x.aPart := rfl

/-- The `bPart` of `n • x` (`n : ℕ`) in $H_{32}$ is `n • x.bPart`. -/
@[simp, grind =]
theorem nsmul_bPart (n : ℕ) (x : H32) : (n • x).bPart = n • x.bPart := rfl

/-- The `aPart` of `n • x` (`n : ℤ`) in $H_{32}$ is `n • x.aPart`. -/
@[simp, grind =]
theorem zsmul_aPart (n : ℤ) (x : H32) : (n • x).aPart = n • x.aPart := rfl

/-- The `bPart` of `n • x` (`n : ℤ`) in $H_{32}$ is `n • x.bPart`. -/
@[simp, grind =]
theorem zsmul_bPart (n : ℤ) (x : H32) : (n • x).bPart = n • x.bPart := rfl

/-- The `aPart` of any product in $H_{32}$ is `0`. -/
@[simp, grind =]
theorem mul_aPart (x y : H32) : (x * y).aPart = 0 := rfl

/-- The `bPart` of a product in $H_{32}$ is the product of the `bPart`s. -/
@[simp, grind =]
theorem mul_bPart (x y : H32) : (x * y).bPart = x.bPart * y.bPart := rfl

/-- $H_{32}$ is a commutative non-unital ring. -/
instance instNonUnitalCommRing : NonUnitalCommRing H32 where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_one_mul]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_one_mul]
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> simp [add_comm]
  left_distrib x y z := by ext <;> simp [mul_add]
  right_distrib x y z := by ext <;> simp [add_mul]
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp [mul_assoc]
  mul_comm x y := by ext <;> simp [mul_comm]

/-- The nilpotent generator $a = (1, 0) \in H_{32}$. -/
def a : H32 := ⟨1, 0⟩

/-- The idempotent generator $b = (0, 1) \in H_{32}$. -/
def b : H32 := ⟨0, 1⟩

/-- The element $c = a + b = (1, 1) \in H_{32}$. -/
def c : H32 := ⟨1, 1⟩

/-- The element $d = 2b = (0, 2) \in H_{32}$. -/
def d : H32 := ⟨0, 2⟩

/-- The element $e = a + 2b = (1, 2) \in H_{32}$. -/
def e : H32 := ⟨1, 2⟩

/-- The `aPart` of `H32.a` is `1`. -/
@[simp, grind =]
theorem a_aPart : a.aPart = 1 := rfl

/-- The `bPart` of `H32.a` is `0`. -/
@[simp, grind =]
theorem a_bPart : a.bPart = 0 := rfl

/-- The `aPart` of `H32.b` is `0`. -/
@[simp, grind =]
theorem b_aPart : b.aPart = 0 := rfl

/-- The `bPart` of `H32.b` is `1`. -/
@[simp, grind =]
theorem b_bPart : b.bPart = 1 := rfl

/-- The element $c \in H_{32}$ satisfies $c = a + b$. -/
theorem c_eq : c = a + b := by decide

/-- The element $d \in H_{32}$ satisfies $d = 2b$. -/
theorem d_eq : d = (2 : ℕ) • b := by decide

/-- The element $e \in H_{32}$ satisfies $e = a + 2b$. -/
theorem e_eq : e = a + (2 : ℕ) • b := by decide

/-- Presentation relation $2a = 0$ in $H_{32}$. -/
@[simp]
theorem two_nsmul_a : (2 : ℕ) • a = 0 := by decide

/-- Presentation relation $3b = 0$ in $H_{32}$. -/
@[simp]
theorem three_nsmul_b : (3 : ℕ) • b = 0 := by decide

/-- Presentation relation $a^2 = 0$ in $H_{32}$. -/
@[simp]
theorem a_mul_a : a * a = 0 := by decide

/-- Presentation relation $b^2 = b$ in $H_{32}$. -/
@[simp]
theorem b_mul_b : b * b = b := by decide

/-- Presentation relation $ab = 0$ in $H_{32}$. -/
@[simp]
theorem a_mul_b : a * b = 0 := by decide

/-- Presentation relation $ba = 0$ in $H_{32}$. -/
@[simp]
theorem b_mul_a : b * a = 0 := by decide

/-- The ring $H_{32}$ has order $6$. -/
theorem card : Fintype.card H32 = 6 := by decide

/-- Enumeration of the six elements of $H_{32}$ as $\{0, a, b, c, d, e\}$. -/
theorem univ_eq : (Finset.univ : Finset H32) = {0, a, b, c, d, e} := by decide

/-- $H_{32}$ has no multiplicative identity. -/
theorem not_exists_mul_identity : ¬ ∃ u : H32, ∀ x : H32, u * x = x := by decide

/-- The maximal ideal $J_a = \{x \in H_{32} \mid x_b = 0\} = \{0, a\}$ as a two-sided ideal of
$H_{32}$. -/
def Ja : TwoSidedIdeal H32 :=
  TwoSidedIdeal.mk' {x : H32 | x.bPart = 0} rfl
    (fun {x y} hx hy ↦ by
      change (x + y).bPart = 0; simp [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy])
    (fun {x} hx ↦ by change (-x).bPart = 0; simp [Set.mem_ofPred_eq.mp hx])
    (fun {x y} hy ↦ by change (x * y).bPart = 0; simp [Set.mem_ofPred_eq.mp hy])
    (fun {x y} hx ↦ by change (x * y).bPart = 0; simp [Set.mem_ofPred_eq.mp hx])

/-- Membership in $J_a \subseteq H_{32}$ is vanishing of `bPart`. -/
@[simp, grind =]
theorem mem_Ja {x : H32} : x ∈ Ja ↔ x.bPart = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- Membership in $J_a \subseteq H_{32}$ is decidable. -/
instance instDecidablePredMemJa (x : H32) : Decidable (x ∈ Ja) :=
  decidable_of_iff (x.bPart = 0) mem_Ja.symm

/-- As a subset of $H_{32}$, $J_a = \{0, a\}$. -/
theorem coe_Ja_eq : (Ja : Set H32) = {0, a} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- The maximal ideal $J_b = \{x \in H_{32} \mid x_a = 0\} = \{0, b, d\}$ as a two-sided ideal of
$H_{32}$. -/
def Jb : TwoSidedIdeal H32 :=
  TwoSidedIdeal.mk' {x : H32 | x.aPart = 0} rfl
    (fun {x y} hx hy ↦ by
      change (x + y).aPart = 0; simp [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy])
    (fun {x} hx ↦ by change (-x).aPart = 0; simp [Set.mem_ofPred_eq.mp hx])
    (fun {_ _} _ ↦ rfl)
    (fun {_ _} _ ↦ rfl)

/-- Membership in $J_b \subseteq H_{32}$ is vanishing of `aPart`. -/
@[simp, grind =]
theorem mem_Jb {x : H32} : x ∈ Jb ↔ x.aPart = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- Membership in $J_b \subseteq H_{32}$ is decidable. -/
instance instDecidablePredMemJb (x : H32) : Decidable (x ∈ Jb) :=
  decidable_of_iff (x.aPart = 0) mem_Jb.symm

/-- As a subset of $H_{32}$, $J_b = \{0, b, d\}$. -/
theorem coe_Jb_eq : (Jb : Set H32) = {0, b, d} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- The ideals $J_a$ and $J_b$ intersect trivially in the ideal lattice of $H_{32}$:
$J_a \cap J_b = \{0\}$. -/
theorem Ja_inf_Jb_eq_bot : Ja ⊓ Jb = ⊥ := by
  ext x
  rw [TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_bot, mem_Ja, mem_Jb]
  exact ⟨fun ⟨hb, ha⟩ ↦ H32.ext ha hb, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- The ideals $J_a$ and $J_b$ span $H_{32}$: $J_a + J_b = H_{32}$. -/
theorem Ja_sup_Jb_eq_top : Ja ⊔ Jb = ⊤ := by
  ext x
  rw [TwoSidedIdeal.mem_sup, iff_true_intro (TwoSidedIdeal.mem_top (x := x)), iff_true]
  refine ⟨⟨x.aPart, 0⟩, mem_Ja.mpr rfl, ⟨0, x.bPart⟩, mem_Jb.mpr rfl, ?_⟩
  ext <;> simp

/-- $H_{32}$ decomposes as the internal direct sum $J_a \oplus J_b$ in its ideal lattice. -/
theorem isCompl_Ja_Jb : IsCompl Ja Jb :=
  ⟨disjoint_iff.mpr Ja_inf_Jb_eq_bot, codisjoint_iff.mpr Ja_sup_Jb_eq_top⟩

/-- The ideals $J_a$ and $J_b$ of $H_{32}$ are distinct. -/
theorem Ja_ne_Jb : Ja ≠ Jb := fun h ↦ by
  have ha : a ∈ Jb := h ▸ mem_Ja.mpr rfl
  exact absurd ha (by decide)

private theorem a_mem_of_aPart_ne_zero {I : TwoSidedIdeal H32} {x : H32}
    (hx : x ∈ I) (hxa : x.aPart ≠ 0) : a ∈ I := by
  have h3 : (3 : ℕ) • x ∈ I := I.nsmul_mem 3 hx
  have heq : (3 : ℕ) • x = a := by clear I hx h3; revert x hxa; decide
  exact heq ▸ h3

private theorem b_mem_of_bPart_ne_zero {I : TwoSidedIdeal H32} {x : H32}
    (hx : x ∈ I) (hxb : x.bPart ≠ 0) : b ∈ I := by
  have h4 : (4 : ℕ) • x ∈ I := I.nsmul_mem 4 hx
  have hcases : (4 : ℕ) • x = b ∨ (2 : ℕ) • ((4 : ℕ) • x) = b := by
    clear I hx h4; revert x hxb; decide
  exact hcases.elim (· ▸ h4) (· ▸ I.nsmul_mem 2 h4)

/-- Every two-sided ideal of $H_{32}$ is one of $\bot$, $J_a$, $J_b$, or $\top$. -/
theorem ideal_eq_cases (I : TwoSidedIdeal H32) : I = ⊥ ∨ I = Ja ∨ I = Jb ∨ I = ⊤ := by
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · right; right; right
    ext x
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hx : x = x.aPart.val • a + x.bPart.val • b := by clear I ha hb; revert x; decide
    exact hx ▸ I.add_mem (I.nsmul_mem _ ha) (I.nsmul_mem _ hb)
  · right; left
    ext x
    rw [mem_Ja]
    refine ⟨fun hx ↦ by_contra fun hxb ↦ hb (b_mem_of_bPart_ne_zero hx hxb), fun hx ↦ ?_⟩
    have hx' : x = x.aPart.val • a := by clear I ha hb; revert x hx; decide
    exact hx' ▸ I.nsmul_mem _ ha
  · right; right; left
    ext x
    rw [mem_Jb]
    refine ⟨fun hx ↦ by_contra fun hxa ↦ ha (a_mem_of_aPart_ne_zero hx hxa), fun hx ↦ ?_⟩
    have hx' : x = x.bPart.val • b := by clear I ha hb; revert x hx; decide
    exact hx' ▸ I.nsmul_mem _ hb
  · left
    ext x
    rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun hx ↦ H32.ext (by_contra fun hxa ↦ ha (a_mem_of_aPart_ne_zero hx hxa))
      (by_contra fun hxb ↦ hb (b_mem_of_bPart_ne_zero hx hxb)), fun h ↦ h ▸ I.zero_mem⟩

/-- $J_a$ is a maximal two-sided ideal (coatom) of $H_{32}$. -/
theorem isCoatom_Ja : IsCoatom Ja := by
  refine ⟨fun h ↦ absurd (h ▸ (TwoSidedIdeal.mem_top (x := b))) (by decide), fun I hI ↦ ?_⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exact absurd ((TwoSidedIdeal.mem_bot (x := a)).mp (hI.le (mem_Ja.mpr rfl))) (by decide)
  · exact absurd hI (lt_irrefl _)
  · exact absurd (hI.le (mem_Ja (x := a) |>.mpr rfl)) (by decide)
  · rfl

/-- $J_b$ is a maximal two-sided ideal (coatom) of $H_{32}$. -/
theorem isCoatom_Jb : IsCoatom Jb := by
  refine ⟨fun h ↦ absurd (h ▸ (TwoSidedIdeal.mem_top (x := a))) (by decide), fun I hI ↦ ?_⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exact absurd ((TwoSidedIdeal.mem_bot (x := b)).mp (hI.le (mem_Jb.mpr rfl))) (by decide)
  · exact absurd (hI.le (mem_Jb (x := b) |>.mpr rfl)) (by decide)
  · exact absurd hI (lt_irrefl _)
  · rfl

/-- $H_{32}$ is semi-local with exactly two maximal two-sided ideals, namely $J_a$ and $J_b$. -/
theorem isCoatom_iff {I : TwoSidedIdeal H32} : IsCoatom I ↔ I = Ja ∨ I = Jb := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h.elim (· ▸ isCoatom_Ja) (· ▸ isCoatom_Jb)⟩
  rcases ideal_eq_cases I with rfl | rfl | rfl | rfl
  · exfalso
    have hlt : (⊥ : TwoSidedIdeal H32) < Ja :=
      lt_of_le_of_ne bot_le fun h ↦
        absurd ((TwoSidedIdeal.mem_bot (x := a)).mp (h.symm ▸ (mem_Ja.mpr rfl))) (by decide)
    exact isCoatom_Ja.1 (hI.2 Ja hlt)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hI.1

/-- Embedding $\mathbb{F}_2 = \mathrm{ZMod}\ 2 \hookrightarrow J_a \subseteq H_{32}$ sending
$s \mapsto s \cdot a = (s, 0)$. -/
def ofF2 (s : ZMod 2) : H32 := ⟨s, 0⟩

/-- Embedding $\mathbb{F}_3 = \mathrm{ZMod}\ 3 \hookrightarrow J_b \subseteq H_{32}$ sending
$t \mapsto t \cdot b = (0, t)$. -/
def ofF3 (t : ZMod 3) : H32 := ⟨0, t⟩

/-- The `aPart` of `ofF2 s` is `s`. -/
@[simp, grind =]
theorem ofF2_aPart (s : ZMod 2) : (ofF2 s).aPart = s := rfl

/-- The `bPart` of `ofF2 s` is `0`. -/
@[simp, grind =]
theorem ofF2_bPart (s : ZMod 2) : (ofF2 s).bPart = 0 := rfl

/-- The `aPart` of `ofF3 t` is `0`. -/
@[simp, grind =]
theorem ofF3_aPart (t : ZMod 3) : (ofF3 t).aPart = 0 := rfl

/-- The `bPart` of `ofF3 t` is `t`. -/
@[simp, grind =]
theorem ofF3_bPart (t : ZMod 3) : (ofF3 t).bPart = t := rfl

/-- `ofF2 0 = 0` in $H_{32}$. -/
@[simp]
theorem ofF2_zero : ofF2 0 = 0 := rfl

/-- `ofF3 0 = 0` in $H_{32}$. -/
@[simp]
theorem ofF3_zero : ofF3 0 = 0 := rfl

/-- `ofF2 1 = a` in $H_{32}$. -/
@[simp]
theorem ofF2_one : ofF2 1 = a := rfl

/-- `ofF3 1 = b` in $H_{32}$. -/
@[simp]
theorem ofF3_one : ofF3 1 = b := rfl

/-- `ofF2` preserves addition. -/
@[simp]
theorem ofF2_add (s₁ s₂ : ZMod 2) : ofF2 (s₁ + s₂) = ofF2 s₁ + ofF2 s₂ := by
  ext <;> simp

/-- `ofF3` preserves addition. -/
@[simp]
theorem ofF3_add (t₁ t₂ : ZMod 3) : ofF3 (t₁ + t₂) = ofF3 t₁ + ofF3 t₂ := by
  ext <;> simp

/-- `ofF3` preserves multiplication in $H_{32}$. -/
@[simp]
theorem ofF3_mul (t₁ t₂ : ZMod 3) : ofF3 (t₁ * t₂) = ofF3 t₁ * ofF3 t₂ := rfl

/-- The embedding `ofF2` is injective. -/
theorem ofF2_injective : Function.Injective ofF2 := fun _ _ h ↦ congrArg aPart h

/-- The embedding `ofF3` is injective. -/
theorem ofF3_injective : Function.Injective ofF3 := fun _ _ h ↦ congrArg bPart h

/-- `ofF2 s = 0` if and only if `s = 0`. -/
@[simp]
theorem ofF2_eq_zero_iff {s : ZMod 2} : ofF2 s = 0 ↔ s = 0 :=
  ⟨fun h ↦ congrArg aPart h, fun h ↦ by subst h; rfl⟩

/-- `ofF3 t = 0` if and only if `t = 0`. -/
@[simp]
theorem ofF3_eq_zero_iff {t : ZMod 3} : ofF3 t = 0 ↔ t = 0 :=
  ⟨fun h ↦ congrArg bPart h, fun h ↦ by subst h; rfl⟩

/-- Every element in the image of `ofF2` lies in $J_a$. -/
theorem ofF2_mem_Ja (s : ZMod 2) : ofF2 s ∈ Ja := mem_Ja.mpr rfl

/-- Every element in the image of `ofF3` lies in $J_b$. -/
theorem ofF3_mem_Jb (t : ZMod 3) : ofF3 t ∈ Jb := mem_Jb.mpr rfl

/-- Direct-sum decomposition $x = s a + t b$ for every $x \in H_{32}$. -/
theorem eq_ofF2_add_ofF3 (x : H32) : x = ofF2 x.aPart + ofF3 x.bPart := by
  ext <;> simp

/-- Uniqueness of the direct-sum decomposition $H_{32} = J_a \oplus J_b$. -/
theorem ofF2_add_ofF3_injective {s₁ s₂ : ZMod 2} {t₁ t₂ : ZMod 3} :
    ofF2 s₁ + ofF3 t₁ = ofF2 s₂ + ofF3 t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg aPart h, by simpa using congrArg bPart h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- $s a + t b = 0$ in $H_{32}$ if and only if $s = 0$ and $t = 0$. -/
@[simp]
theorem ofF2_add_ofF3_eq_zero_iff {s : ZMod 2} {t : ZMod 3} :
    ofF2 s + ofF3 t = 0 ↔ s = 0 ∧ t = 0 := by
  simpa using ofF2_add_ofF3_injective (s₁ := s) (s₂ := 0) (t₁ := t) (t₂ := 0)

/-- Any product in $H_{32}$ lies in $J_b$ and equals `ofF3 (x.bPart * y.bPart)`. -/
theorem mul_eq_ofF3 (x y : H32) : x * y = ofF3 (x.bPart * y.bPart) := rfl

/-- Every product in $H_{32}$ has additive order dividing $3$. -/
@[simp]
theorem three_nsmul_mul (x y : H32) : (3 : ℕ) • (x * y) = 0 := by
  revert x y
  decide

/-- The natural action of $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ on $H_{32}$ given by
$(r, s) \mapsto s.val \cdot r$ ($r 0 = 0$, $r 1 = r$). -/
def f2Act (r : H32) (s : ZMod 2) : H32 := s.val • r

/-- The natural action of $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ on $H_{32}$ given by
$(r, t) \mapsto t.val \cdot r$ ($r 0 = 0$, $r 1 = r$, $r 2 = 2r$). -/
def f3Act (r : H32) (t : ZMod 3) : H32 := t.val • r

/-- Acting by $0 \in \mathbb{F}_2$ annihilates every $r \in H_{32}$. -/
@[simp]
theorem f2Act_zero (r : H32) : f2Act r 0 = 0 := by
  change (0 : ℕ) • r = 0
  exact zero_nsmul r

/-- Acting by $1 \in \mathbb{F}_2$ fixes every $r \in H_{32}$. -/
@[simp]
theorem f2Act_one (r : H32) : f2Act r 1 = r := by
  change (1 : ℕ) • r = r
  exact one_nsmul r

/-- For $r \in J_a \subseteq H_{32}$, the $\mathbb{F}_2$-action is distributive:
$r(s \oplus t) = rs + rt$. -/
theorem f2Act_add_of_mem_Ja {r : H32} (hr : r ∈ Ja) (s t : ZMod 2) :
    f2Act r (s + t) = f2Act r s + f2Act r t := by
  revert r hr s t
  decide

/-- Acting by $0 \in \mathbb{F}_3$ annihilates every $r \in H_{32}$. -/
@[simp]
theorem f3Act_zero (r : H32) : f3Act r 0 = 0 := by
  change (0 : ℕ) • r = 0
  exact zero_nsmul r

/-- Acting by $1 \in \mathbb{F}_3$ fixes every $r \in H_{32}$. -/
@[simp]
theorem f3Act_one (r : H32) : f3Act r 1 = r := by
  change (1 : ℕ) • r = r
  exact one_nsmul r

/-- For $r \in J_b \subseteq H_{32}$, the $\mathbb{F}_3$-action is distributive:
$r(s \oplus t) = rs + rt$. -/
theorem f3Act_add_of_mem_Jb {r : H32} (hr : r ∈ Jb) (s t : ZMod 3) :
    f3Act r (s + t) = f3Act r s + f3Act r t := by
  revert r hr s t
  decide

/-- Acting on $a \in H_{32}$ by $s \in \mathbb{F}_2$ yields `ofF2 s`. -/
@[simp]
theorem f2Act_a (s : ZMod 2) : f2Act a s = ofF2 s := by
  revert s
  decide

/-- Acting on $b \in H_{32}$ by $t \in \mathbb{F}_3$ yields `ofF3 t`. -/
@[simp]
theorem f3Act_b (t : ZMod 3) : f3Act b t = ofF3 t := by
  revert t
  decide

end H32

/-! ### Section 3: Linear codes over finite fields -/

/-- A binary linear code of length $n$ is an $\mathbb{F}_2$-linear subspace of $\mathbb{F}_2^n$. -/
abbrev BinaryCode (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

/-- A ternary linear code of length $n$ is an $\mathbb{F}_3$-linear subspace of $\mathbb{F}_3^n$. -/
abbrev TernaryCode (n : ℕ) := Submodule (ZMod 3) (Fin n → ZMod 3)

/-- A linear code $\mathcal{C} \subseteq \mathbb{F}_p^n$ over a prime field $\mathbb{F}_p$ is an
$[n, k]$ linear code (or $[n, k]$-code) when its dimension over $\mathbb{F}_p$ equals $k$. -/
def IsLinearCodeOfDim {p : ℕ} [Fact (Nat.Prime p)] (n k : ℕ)
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) C = k

/-- Unfolding lemma for `IsLinearCodeOfDim`. -/
@[simp, grind =]
theorem isLinearCodeOfDim_iff {p : ℕ} [Fact (Nat.Prime p)] {n k : ℕ}
    {C : Submodule (ZMod p) (Fin n → ZMod p)} :
    IsLinearCodeOfDim n k C ↔ Module.finrank (ZMod p) C = k :=
  Iff.rfl

/-- The Euclidean dual $\mathcal{C}^\perp$ of an $[n, k]$ linear code $\mathcal{C}$ over
$\mathbb{F}_p$ is an $[n, n - k]$ linear code. -/
theorem isLinearCodeOfDim_euclideanDual {p : ℕ} [Fact (Nat.Prime p)] {n k : ℕ}
    {C : Submodule (ZMod p) (Fin n → ZMod p)} (hC : IsLinearCodeOfDim n k C) :
    IsLinearCodeOfDim n (n - k) (Submodule.euclideanDual C) := by
  rw [isLinearCodeOfDim_iff] at hC ⊢
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin, hC] at hsum
  omega

/-- Every linear code $\mathcal{C} \subseteq \mathbb{F}_p^n$ over a prime field $\mathbb{F}_p$ has
cardinality $|\mathcal{C}| = p^{\dim_{\mathbb{F}_p}(\mathcal{C})}$. -/
theorem natCard_linearCode_zmod {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    Nat.card C = p ^ Module.finrank (ZMod p) C := by
  simpa [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := C)

/-- A linear code $\mathcal{C} \subseteq \mathbb{F}_p^n$ is linear complementary dual (LCD) if and
only if $\mathcal{C} \cap \mathcal{C}^\perp = \{0\}$. -/
theorem isLCD_linearCode_zmod_iff {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    C.IsLCD ↔ C ⊓ Submodule.euclideanDual C = ⊥ :=
  Submodule.isLCD_iff_inf_eq_bot

/-- A linear code $\mathcal{C} \subseteq \mathbb{F}_p^n$ is cyclic if and only if it is closed under
the right cyclic coordinate shift $(c_0, \ldots, c_{n-1}) \mapsto (c_{n-1}, c_0, \ldots, c_{n-2})$.
-/
theorem isCyclicCode_linearCode_zmod_iff {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    TauCeti.IsCyclicCode C ↔ ∀ c ∈ C, TauCeti.cyclicShift (ZMod p) n c ∈ C :=
  TauCeti.isCyclicCode_iff

end Papers.arxiv_2502_18069
