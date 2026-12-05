module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.Rings

/-!
# Linear Codes over $H_{23}$ and $H_{32}$ and Their Direct-Sum Decompositions

This module formalizes the core definitions and structural decomposition of linear codes over the
non-unital rings $H_{23}$ and $H_{32}$ of order $6$ from Section 4 of
Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`).

For $z \in \{23, 32\}$, a linear code $\mathcal{C}$ of length $n$ over $H_z$ is an $H_z$-submodule
of $H_z^n$. Because multiplication by any element of $H_z$ is realized as a natural-number multiple
on $H_z^n$, $H_z$-submodules coincide with additive subgroups of $H_z^n$, and every linear code
decomposes uniquely as a direct sum $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$, where
$\mathcal{C}_a \subseteq \mathbb{F}_2^n$ is a binary linear code and
$\mathcal{C}_b \subseteq \mathbb{F}_3^n$ is a ternary linear code. We establish this decomposition,
componentwise lattice operations, cardinality formulas
$|\mathcal{C}| = |\mathcal{C}_a||\mathcal{C}_b| = 2^{\dim \mathcal{C}_a} 3^{\dim \mathcal{C}_b}$,
and the inner-product and Hamming-weight identities on $H_{23}^n$ and $H_{32}^n$.

## Main declarations

* `Papers.arxiv_2502_18069.two_pow_mul_three_pow_inj`,
  `Papers.arxiv_2502_18069.six_pow_eq_two_pow_mul_three_pow`: prime-factorization helpers for
  $6 = 2 \cdot 3$.
* `Papers.arxiv_2502_18069.H23.dotProduct_eq`, `Papers.arxiv_2502_18069.H32.dotProduct_eq`,
  `Papers.arxiv_2502_18069.H23.hammingNorm_ofF2`,
  `Papers.arxiv_2502_18069.H23.hammingNorm_ofF3`,
  `Papers.arxiv_2502_18069.H32.hammingNorm_ofF2`,
  `Papers.arxiv_2502_18069.H32.hammingNorm_ofF3`: inner-product and Hamming-weight reduction
  lemmas on $H_{23}^n$ and $H_{32}^n$.
* `Papers.arxiv_2502_18069.H23Code`, `Papers.arxiv_2502_18069.H32Code`: linear codes
  ($H_z$-submodules of $H_z^n$) with `SetLike`, `PartialOrder`, `AddSubgroupClass`, `Bot`, `Top`,
  `Max`, `Min`, `span`, `binaryPart` ($\mathcal{C}_a$), `ternaryPart` ($\mathcal{C}_b$),
  `fromParts` ($a \mathcal{C}_a \oplus b \mathcal{C}_b$), `equivProd`, `natCard_eq`, and
  `natCard_eq_pow_finrank`.

## Source correspondence

* Section 4 (`\label{sec:duality}`, lines 285–295): linear codes over $H_z$, direct-sum
  decomposition $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$, Hamming weight, and
  standard inner product.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2502_18069

/-! ### Prime-power factorization helpers for $6 = 2 \cdot 3$ -/

/-- Prime-power uniqueness for products of powers of $2$ and $3$:
$2^a \cdot 3^b = 2^c \cdot 3^d$ if and only if $a = c$ and $b = d$. -/
theorem two_pow_mul_three_pow_inj {a b c d : ℕ} :
    2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d ↔ a = c ∧ b = d := by
  refine ⟨?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
  induction a generalizing c with
  | zero =>
    cases c with
    | zero =>
      intro h; simp only [pow_zero, one_mul] at h
      exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 3) h⟩
    | succ c =>
      intro h; have hmod := congrArg (· % 2) h
      rw [pow_zero, one_mul, Nat.pow_mod, show 3 % 2 = 1 from rfl, one_pow,
        show 1 % 2 = 1 from rfl, pow_succ', Nat.mul_assoc, Nat.mul_mod_right] at hmod
      contradiction
  | succ a ih =>
    cases c with
    | zero =>
      intro h; have hmod := congrArg (· % 2) h
      rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc, Nat.mul_mod_right,
        Nat.pow_mod, show 3 % 2 = 1 from rfl, one_pow, show 1 % 2 = 1 from rfl] at hmod
      contradiction
    | succ c =>
      intro h; simp only [pow_succ', Nat.mul_assoc] at h
      obtain ⟨rfl, rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
      exact ⟨rfl, rfl⟩

/-- Rewrite $6^n$ as $2^n \cdot 3^n$. -/
theorem six_pow_eq_two_pow_mul_three_pow (n : ℕ) : 6 ^ n = 2 ^ n * 3 ^ n := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, Nat.mul_pow]

/-! ### Component projections, inner product, and Hamming weight on $H_{23}$ and $H_{32}$ -/

namespace H23

/-- Multiplying any $y \in H_{23}$ by $3 \in \mathbb{N}$ projects onto `ofF2 y.aPart`. -/
theorem three_nsmul_eq_ofF2 (y : H23) : (3 : ℕ) • y = ofF2 y.aPart := by revert y; decide

/-- Multiplying any $y \in H_{23}$ by $4 \in \mathbb{N}$ projects onto `ofF3 y.bPart`. -/
theorem four_nsmul_eq_ofF3 (y : H23) : (4 : ℕ) • y = ofF3 y.bPart := by revert y; decide

/-- Scalar multiplication by $r \in H_{23}$ agrees with multiplication by `r.aPart.val * 3`. -/
theorem mul_eq_nsmul (r y : H23) : r * y = (r.aPart.val * 3) • y := by revert r y; decide

/-- Every additive subgroup of $H_{23}^n$ is closed under componentwise $H_{23}$-multiplication. -/
theorem smul_mem_of_addSubgroup {n : ℕ} (A : AddSubgroup (Fin n → H23)) (r : H23)
    {x : Fin n → H23} (hx : x ∈ A) : (fun i ↦ r * x i) ∈ A :=
  (funext fun i ↦ mul_eq_nsmul r (x i)) ▸ A.nsmul_mem hx (r.aPart.val * 3)

/-- The `aPart` of a finite sum in $H_{23}$ is the sum of the `aPart`s. -/
@[simp]
theorem sum_aPart {ι : Type*} (s : Finset ι) (f : ι → H23) :
    (∑ i ∈ s, f i).aPart = ∑ i ∈ s, (f i).aPart := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The `bPart` of a finite sum in $H_{23}$ is the sum of the `bPart`s. -/
@[simp]
theorem sum_bPart {ι : Type*} (s : Finset ι) (f : ι → H23) :
    (∑ i ∈ s, f i).bPart = ∑ i ∈ s, (f i).bPart := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The standard inner product on $H_{23}^n$ reduces to the binary inner product of the $J_a$
components embedded via `H23.ofF2`. -/
theorem dotProduct_eq {n : ℕ} (u v : Fin n → H23) :
    u ⬝ᵥ v = ofF2 ((fun i ↦ (u i).aPart) ⬝ᵥ (fun i ↦ (v i).aPart)) := by
  ext <;> simp [dotProduct]

/-- Embedding a binary vector into $H_{23}^n$ via `ofF2` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_ofF2 {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm (fun i ↦ ofF2 (x i)) = hammingNorm x := by simp [hammingNorm]

/-- Embedding a ternary vector into $H_{23}^n$ via `ofF3` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_ofF3 {n : ℕ} (y : Fin n → ZMod 3) :
    hammingNorm (fun i ↦ ofF3 (y i)) = hammingNorm y := by simp [hammingNorm]

/-- Projecting a word in $H_{23}^n$ to its binary `aPart` does not increase Hamming weight. -/
theorem hammingNorm_aPart_le {n : ℕ} (u : Fin n → H23) :
    hammingNorm (fun i ↦ (u i).aPart) ≤ hammingNorm u := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (by simp [h])

/-- Projecting a word in $H_{23}^n$ to its ternary `bPart` does not increase Hamming weight. -/
theorem hammingNorm_bPart_le {n : ℕ} (u : Fin n → H23) :
    hammingNorm (fun i ↦ (u i).bPart) ≤ hammingNorm u := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (by simp [h])

end H23

namespace H32

/-- Multiplying any $y \in H_{32}$ by $3 \in \mathbb{N}$ projects onto `ofF2 y.aPart`. -/
theorem three_nsmul_eq_ofF2 (y : H32) : (3 : ℕ) • y = ofF2 y.aPart := by revert y; decide

/-- Multiplying any $y \in H_{32}$ by $4 \in \mathbb{N}$ projects onto `ofF3 y.bPart`. -/
theorem four_nsmul_eq_ofF3 (y : H32) : (4 : ℕ) • y = ofF3 y.bPart := by revert y; decide

/-- Scalar multiplication by $r \in H_{32}$ agrees with multiplication by `r.bPart.val * 4`. -/
theorem mul_eq_nsmul (r y : H32) : r * y = (r.bPart.val * 4) • y := by revert r y; decide

/-- Every additive subgroup of $H_{32}^n$ is closed under componentwise $H_{32}$-multiplication. -/
theorem smul_mem_of_addSubgroup {n : ℕ} (A : AddSubgroup (Fin n → H32)) (r : H32)
    {x : Fin n → H32} (hx : x ∈ A) : (fun i ↦ r * x i) ∈ A :=
  (funext fun i ↦ mul_eq_nsmul r (x i)) ▸ A.nsmul_mem hx (r.bPart.val * 4)

/-- The `aPart` of a finite sum in $H_{32}$ is the sum of the `aPart`s. -/
@[simp]
theorem sum_aPart {ι : Type*} (s : Finset ι) (f : ι → H32) :
    (∑ i ∈ s, f i).aPart = ∑ i ∈ s, (f i).aPart := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The `bPart` of a finite sum in $H_{32}$ is the sum of the `bPart`s. -/
@[simp]
theorem sum_bPart {ι : Type*} (s : Finset ι) (f : ι → H32) :
    (∑ i ∈ s, f i).bPart = ∑ i ∈ s, (f i).bPart := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The standard inner product on $H_{32}^n$ reduces to the ternary inner product of the $J_b$
components embedded via `H32.ofF3`. -/
theorem dotProduct_eq {n : ℕ} (u v : Fin n → H32) :
    u ⬝ᵥ v = ofF3 ((fun i ↦ (u i).bPart) ⬝ᵥ (fun i ↦ (v i).bPart)) := by
  ext <;> simp [dotProduct]

/-- Embedding a binary vector into $H_{32}^n$ via `ofF2` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_ofF2 {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm (fun i ↦ ofF2 (x i)) = hammingNorm x := by simp [hammingNorm]

/-- Embedding a ternary vector into $H_{32}^n$ via `ofF3` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_ofF3 {n : ℕ} (y : Fin n → ZMod 3) :
    hammingNorm (fun i ↦ ofF3 (y i)) = hammingNorm y := by simp [hammingNorm]

/-- Projecting a word in $H_{32}^n$ to its binary `aPart` does not increase Hamming weight. -/
theorem hammingNorm_aPart_le {n : ℕ} (u : Fin n → H32) :
    hammingNorm (fun i ↦ (u i).aPart) ≤ hammingNorm u := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (by simp [h])

/-- Projecting a word in $H_{32}^n$ to its ternary `bPart` does not increase Hamming weight. -/
theorem hammingNorm_bPart_le {n : ℕ} (u : Fin n → H32) :
    hammingNorm (fun i ↦ (u i).bPart) ≤ hammingNorm u := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (by simp [h])

end H32

/-! ### Linear codes over $H_{23}$ (`H23Code`) -/

/-- A linear code of length $n$ over the non-unital ring $H_{23}$ is an $H_{23}$-submodule of
$H_{23}^n$, i.e., an additive subgroup of `Fin n → H23` closed under componentwise scalar
multiplication by elements of $H_{23}$. -/
@[ext]
structure H23Code (n : ℕ) where
  /-- The underlying additive subgroup of codewords in $H_{23}^n$. -/
  toAddSubgroup : AddSubgroup (Fin n → H23)
  /-- Closure under scalar multiplication by elements of $H_{23}$. -/
  smul_mem' : ∀ (r : H23) {x : Fin n → H23}, x ∈ toAddSubgroup →
    (fun i ↦ r * x i) ∈ toAddSubgroup

namespace H23Code

variable {n : ℕ}

/-- `H23Code n` is a set-like collection of codewords in `Fin n → H23`. -/
instance instSetLike : SetLike (H23Code n) (Fin n → H23) where
  coe C := C.toAddSubgroup
  coe_injective C D h := by cases C; cases D; congr; exact SetLike.coe_injective h

/-- Partial order on `H23Code n` by codeword inclusion. -/
instance instPartialOrder : PartialOrder (H23Code n) :=
  PartialOrder.lift (fun C ↦ (C : Set (Fin n → H23))) SetLike.coe_injective

/-- `H23Code n` is an additive subgroup class on `Fin n → H23`. -/
instance instAddSubgroupClass : AddSubgroupClass (H23Code n) (Fin n → H23) where
  add_mem {C} := C.toAddSubgroup.add_mem
  zero_mem C := C.toAddSubgroup.zero_mem
  neg_mem {C} := C.toAddSubgroup.neg_mem

/-- Extensionality for $H_{23}$-codes by codeword membership. -/
@[ext] theorem ext_mem {C D : H23Code n} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := SetLike.ext h

/-- Membership in `C.toAddSubgroup` coincides with membership in `C`. -/
@[simp] theorem mem_toAddSubgroup {C : H23Code n} {x : Fin n → H23} :
    x ∈ C.toAddSubgroup ↔ x ∈ C := Iff.rfl

/-- The carrier set of `C.toAddSubgroup` is `(C : Set (Fin n → H23))`. -/
@[simp] theorem coe_toAddSubgroup (C : H23Code n) :
    (C.toAddSubgroup : Set (Fin n → H23)) = (C : Set (Fin n → H23)) := rfl

/-- `toAddSubgroup` is injective on `H23Code n`. -/
theorem toAddSubgroup_injective : Function.Injective (toAddSubgroup (n := n)) :=
  fun _ _ h ↦ H23Code.ext h

/-- The zero word belongs to every $H_{23}$-code. -/
theorem zero_mem (C : H23Code n) : (0 : Fin n → H23) ∈ C := C.toAddSubgroup.zero_mem

/-- An $H_{23}$-code is closed under addition. -/
theorem add_mem {C : H23Code n} {x y : Fin n → H23} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C :=
  C.toAddSubgroup.add_mem hx hy

/-- An $H_{23}$-code is closed under negation. -/
theorem neg_mem {C : H23Code n} {x : Fin n → H23} (hx : x ∈ C) : -x ∈ C :=
  C.toAddSubgroup.neg_mem hx

/-- An $H_{23}$-code is closed under subtraction. -/
theorem sub_mem {C : H23Code n} {x y : Fin n → H23} (hx : x ∈ C) (hy : y ∈ C) : x - y ∈ C :=
  C.toAddSubgroup.sub_mem hx hy

/-- An $H_{23}$-code is closed under natural-number scalar multiplication. -/
theorem nsmul_mem {C : H23Code n} {x : Fin n → H23} (hx : x ∈ C) (k : ℕ) : k • x ∈ C :=
  C.toAddSubgroup.nsmul_mem hx k

/-- An $H_{23}$-code is closed under integer scalar multiplication. -/
theorem zsmul_mem {C : H23Code n} {x : Fin n → H23} (hx : x ∈ C) (k : ℤ) : k • x ∈ C :=
  C.toAddSubgroup.zsmul_mem hx k

/-- An $H_{23}$-code is closed under componentwise scalar multiplication by $r \in H_{23}$. -/
theorem smul_mem {C : H23Code n} (r : H23) {x : Fin n → H23} (hx : x ∈ C) :
    (fun i ↦ r * x i) ∈ C := C.smul_mem' r hx

/-- Construct an `H23Code n` from any additive subgroup of `Fin n → H23`. -/
def ofAddSubgroup (A : AddSubgroup (Fin n → H23)) : H23Code n :=
  ⟨A, H23.smul_mem_of_addSubgroup A⟩

/-- Membership in `ofAddSubgroup A` is membership in `A`. -/
@[simp, grind =] theorem mem_ofAddSubgroup {A : AddSubgroup (Fin n → H23)} {x : Fin n → H23} :
    x ∈ ofAddSubgroup A ↔ x ∈ A := Iff.rfl

/-- The underlying additive subgroup of `ofAddSubgroup A` is `A`. -/
@[simp] theorem toAddSubgroup_ofAddSubgroup (A : AddSubgroup (Fin n → H23)) :
    (ofAddSubgroup A).toAddSubgroup = A := rfl

/-- The zero code $\{\mathbf{0}\} \subseteq H_{23}^n$. -/
instance instBot : Bot (H23Code n) := ⟨ofAddSubgroup ⊥⟩

/-- The full ambient space $H_{23}^n$ as an $H_{23}$-code. -/
instance instTop : Top (H23Code n) := ⟨ofAddSubgroup ⊤⟩

/-- Sum (join) of two $H_{23}$-codes. -/
instance instMax : Max (H23Code n) :=
  ⟨fun C D ↦ ofAddSubgroup (C.toAddSubgroup ⊔ D.toAddSubgroup)⟩

/-- Intersection (meet) of two $H_{23}$-codes. -/
instance instMin : Min (H23Code n) :=
  ⟨fun C D ↦ ofAddSubgroup (C.toAddSubgroup ⊓ D.toAddSubgroup)⟩

/-- Membership in the zero $H_{23}$-code is equality with `0`. -/
@[simp] theorem mem_bot {x : Fin n → H23} : x ∈ (⊥ : H23Code n) ↔ x = 0 := AddSubgroup.mem_bot

/-- Every word in $H_{23}^n$ belongs to `⊤ : H23Code n`. -/
@[simp] theorem mem_top (x : Fin n → H23) : x ∈ (⊤ : H23Code n) := trivial

/-- Membership in the intersection of two $H_{23}$-codes. -/
@[simp] theorem mem_inf {C D : H23Code n} {x : Fin n → H23} :
    x ∈ C ⊓ D ↔ x ∈ C ∧ x ∈ D := Iff.rfl

/-- Classical decidability of membership in an $H_{23}$-code. -/
noncomputable instance instDecidablePredMem (C : H23Code n) : DecidablePred (· ∈ C) :=
  Classical.decPred _

/-- Every $H_{23}$-code of length $n$ is finite. -/
noncomputable instance instFintype (C : H23Code n) : Fintype C := Fintype.ofFinite C

/-- The $H_{23}$-code generated by a set $S \subseteq H_{23}^n$ of codewords. -/
def span (S : Set (Fin n → H23)) : H23Code n := ofAddSubgroup (AddSubgroup.closure S)

/-- Membership in `H23Code.span S` coincides with membership in `AddSubgroup.closure S`. -/
theorem mem_span_iff_mem_closure {S : Set (Fin n → H23)} {x : Fin n → H23} :
    x ∈ span S ↔ x ∈ AddSubgroup.closure S := Iff.rfl

/-- Every generator in $S$ belongs to `H23Code.span S`. -/
theorem subset_span {S : Set (Fin n → H23)} : S ⊆ (span S : Set (Fin n → H23)) :=
  AddSubgroup.subset_closure

/-- `H23Code.span S` is the least $H_{23}$-code containing $S$. -/
theorem span_le {S : Set (Fin n → H23)} {C : H23Code n} :
    span S ≤ C ↔ S ⊆ (C : Set (Fin n → H23)) :=
  AddSubgroup.closure_le (K := C.toAddSubgroup)

/-- The associated binary code $\mathcal{C}_a = \{x \in \mathbb{F}_2^n \mid a x \in \mathcal{C}\}$
of an $H_{23}$-code $\mathcal{C}$. -/
def binaryPart (C : H23Code n) : BinaryCode n where
  carrier := {x : Fin n → ZMod 2 | (fun i ↦ H23.ofF2 (x i)) ∈ C}
  add_mem' {x y} hx hy := by
    change (fun i ↦ H23.ofF2 ((x + y) i)) ∈ C
    exact (funext fun i ↦ H23.ofF2_add (x i) (y i)) ▸ C.add_mem hx hy
  zero_mem' := by
    change (fun i : Fin n ↦ H23.ofF2 ((0 : Fin n → ZMod 2) i)) ∈ C
    exact (funext fun _ ↦ H23.ofF2_zero) ▸ C.zero_mem
  smul_mem' c {x} hx := by
    change (fun i ↦ H23.ofF2 ((c • x) i)) ∈ C
    have h : (fun i ↦ H23.ofF2 ((c • x) i)) = c.val • (fun i ↦ H23.ofF2 (x i)) := by
      funext i; change H23.ofF2 (c * x i) = c.val • H23.ofF2 (x i)
      generalize x i = s; revert c s; decide
    exact h ▸ C.nsmul_mem hx c.val

/-- Membership in `C.binaryPart` means that `fun i ↦ H23.ofF2 (x i)` belongs to `C`. -/
@[simp, grind =] theorem mem_binaryPart {C : H23Code n} {x : Fin n → ZMod 2} :
    x ∈ C.binaryPart ↔ (fun i ↦ H23.ofF2 (x i)) ∈ C := Iff.rfl

/-- The associated ternary code $\mathcal{C}_b = \{y \in \mathbb{F}_3^n \mid b y \in \mathcal{C}\}$
of an $H_{23}$-code $\mathcal{C}$. -/
def ternaryPart (C : H23Code n) : TernaryCode n where
  carrier := {y : Fin n → ZMod 3 | (fun i ↦ H23.ofF3 (y i)) ∈ C}
  add_mem' {x y} hx hy := by
    change (fun i ↦ H23.ofF3 ((x + y) i)) ∈ C
    exact (funext fun i ↦ H23.ofF3_add (x i) (y i)) ▸ C.add_mem hx hy
  zero_mem' := by
    change (fun i : Fin n ↦ H23.ofF3 ((0 : Fin n → ZMod 3) i)) ∈ C
    exact (funext fun _ ↦ H23.ofF3_zero) ▸ C.zero_mem
  smul_mem' c {y} hy := by
    change (fun i ↦ H23.ofF3 ((c • y) i)) ∈ C
    have h : (fun i ↦ H23.ofF3 ((c • y) i)) = c.val • (fun i ↦ H23.ofF3 (y i)) := by
      funext i; change H23.ofF3 (c * y i) = c.val • H23.ofF3 (y i)
      generalize y i = t; revert c t; decide
    exact h ▸ C.nsmul_mem hy c.val

/-- Membership in `C.ternaryPart` means that `fun i ↦ H23.ofF3 (y i)` belongs to `C`. -/
@[simp, grind =] theorem mem_ternaryPart {C : H23Code n} {y : Fin n → ZMod 3} :
    y ∈ C.ternaryPart ↔ (fun i ↦ H23.ofF3 (y i)) ∈ C := Iff.rfl

/-- The direct-sum $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ assembled
from a binary linear code $\mathcal{C}_a$ and a ternary linear code $\mathcal{C}_b$. -/
def fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) : H23Code n :=
  ofAddSubgroup
    { carrier := {u : Fin n → H23 | (fun i ↦ (u i).aPart) ∈ Ca ∧ (fun i ↦ (u i).bPart) ∈ Cb}
      add_mem' := fun ⟨hua, hub⟩ ⟨hva, hvb⟩ ↦ ⟨Ca.add_mem hua hva, Cb.add_mem hub hvb⟩
      zero_mem' := ⟨Ca.zero_mem, Cb.zero_mem⟩
      neg_mem' := fun ⟨hua, hub⟩ ↦ ⟨Ca.neg_mem hua, Cb.neg_mem hub⟩ }

/-- A word $u \in H_{23}^n$ belongs to `fromParts Ca Cb` if and only if its binary and ternary
component vectors belong to `Ca` and `Cb`, respectively. -/
@[simp, grind =]
theorem mem_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} {u : Fin n → H23} :
    u ∈ fromParts Ca Cb ↔ (fun i ↦ (u i).aPart) ∈ Ca ∧ (fun i ↦ (u i).bPart) ∈ Cb := Iff.rfl

/-- Existential direct-sum characterization of membership in `fromParts Ca Cb`:
$u \in a \mathcal{C}_a \oplus b \mathcal{C}_b$ if and only if $u = a x + b y$ for some
$x \in \mathcal{C}_a$ and $y \in \mathcal{C}_b$. -/
theorem mem_fromParts_iff_exists {Ca : BinaryCode n} {Cb : TernaryCode n} {u : Fin n → H23} :
    u ∈ fromParts Ca Cb ↔
      ∃ x ∈ Ca, ∃ y ∈ Cb, u = fun i ↦ H23.ofF2 (x i) + H23.ofF3 (y i) := by
  rw [mem_fromParts_iff]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨fun i ↦ (u i).aPart, ha, fun i ↦ (u i).bPart, hb,
    funext fun i ↦ H23.eq_ofF2_add_ofF3 (u i)⟩, ?_⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact ⟨by simp [hx], by simp [hy]⟩

/-- If $u \in \mathcal{C}$ for an $H_{23}$-code $\mathcal{C}$, then its binary component
`fun i ↦ (u i).aPart` belongs to $\mathcal{C}_a$. -/
theorem aPart_mem_binaryPart {C : H23Code n} {u : Fin n → H23} (hu : u ∈ C) :
    (fun i ↦ (u i).aPart) ∈ C.binaryPart := by
  rw [mem_binaryPart]
  have h : (fun i ↦ H23.ofF2 (u i).aPart) = (3 : ℕ) • u :=
    funext fun i ↦ (H23.three_nsmul_eq_ofF2 (u i)).symm
  exact h ▸ C.nsmul_mem hu 3

/-- If $u \in \mathcal{C}$ for an $H_{23}$-code $\mathcal{C}$, then its ternary component
`fun i ↦ (u i).bPart` belongs to $\mathcal{C}_b$. -/
theorem bPart_mem_ternaryPart {C : H23Code n} {u : Fin n → H23} (hu : u ∈ C) :
    (fun i ↦ (u i).bPart) ∈ C.ternaryPart := by
  rw [mem_ternaryPart]
  have h : (fun i ↦ H23.ofF3 (u i).bPart) = (4 : ℕ) • u :=
    funext fun i ↦ (H23.four_nsmul_eq_ofF3 (u i)).symm
  exact h ▸ C.nsmul_mem hu 4

/-- A word $u \in H_{23}^n$ belongs to $\mathcal{C}$ if and only if its `aPart` belongs to
$\mathcal{C}_a$ and its `bPart` belongs to $\mathcal{C}_b$. -/
theorem mem_iff_aPart_mem_and_bPart_mem {C : H23Code n} {u : Fin n → H23} :
    u ∈ C ↔ (fun i ↦ (u i).aPart) ∈ C.binaryPart ∧ (fun i ↦ (u i).bPart) ∈ C.ternaryPart :=
  ⟨fun hu ↦ ⟨aPart_mem_binaryPart hu, bPart_mem_ternaryPart hu⟩, fun ⟨ha, hb⟩ ↦
    (funext fun i ↦ H23.eq_ofF2_add_ofF3 (u i)) ▸ C.add_mem ha hb⟩

/-- Every $H_{23}$-code $\mathcal{C}$ decomposes as
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$. -/
@[simp] theorem fromParts_binaryPart_ternaryPart (C : H23Code n) :
    fromParts C.binaryPart C.ternaryPart = C :=
  ext_mem fun _ ↦ mem_iff_aPart_mem_and_bPart_mem.symm

/-- The binary part of `fromParts Ca Cb` is `Ca`. -/
@[simp] theorem binaryPart_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    (fromParts Ca Cb).binaryPart = Ca := by
  ext x; simp only [mem_binaryPart, mem_fromParts_iff, H23.ofF2_aPart, H23.ofF2_bPart]
  exact and_iff_left Cb.zero_mem

/-- The ternary part of `fromParts Ca Cb` is `Cb`. -/
@[simp] theorem ternaryPart_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    (fromParts Ca Cb).ternaryPart = Cb := by
  ext y; simp only [mem_ternaryPart, mem_fromParts_iff, H23.ofF3_aPart, H23.ofF3_bPart]
  exact and_iff_right Ca.zero_mem

/-- Inclusion of direct-sum $H_{23}$-codes is componentwise inclusion of their binary and ternary
parts. -/
theorem fromParts_le_fromParts_iff {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    fromParts Ca₁ Cb₁ ≤ fromParts Ca₂ Cb₂ ↔ Ca₁ ≤ Ca₂ ∧ Cb₁ ≤ Cb₂ := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hCa, hCb⟩ _ hu ↦ ⟨hCa hu.1, hCb hu.2⟩⟩
  · have hmem : (fun i ↦ H23.ofF2 (x i)) ∈ fromParts Ca₁ Cb₁ := ⟨hx, Cb₁.zero_mem⟩
    exact (mem_fromParts_iff.mp (h hmem)).1
  · have hmem : (fun i ↦ H23.ofF3 (y i)) ∈ fromParts Ca₁ Cb₁ := ⟨Ca₁.zero_mem, hy⟩
    exact (mem_fromParts_iff.mp (h hmem)).2

/-- Two direct-sum $H_{23}$-codes are equal if and only if their binary and ternary parts are
equal. -/
theorem fromParts_inj {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    fromParts Ca₁ Cb₁ = fromParts Ca₂ Cb₂ ↔ Ca₁ = Ca₂ ∧ Cb₁ = Cb₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg binaryPart h, by simpa using congrArg ternaryPart h⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

/-- The binary part of the zero $H_{23}$-code is `⊥`. -/
@[simp] theorem binaryPart_bot : (⊥ : H23Code n).binaryPart = ⊥ := by ext x; simp [funext_iff]

/-- The ternary part of the zero $H_{23}$-code is `⊥`. -/
@[simp] theorem ternaryPart_bot : (⊥ : H23Code n).ternaryPart = ⊥ := by ext y; simp [funext_iff]

/-- The binary part of the full space `⊤ : H23Code n` is `⊤`. -/
@[simp] theorem binaryPart_top : (⊤ : H23Code n).binaryPart = ⊤ := by ext x; simp

/-- The ternary part of the full space `⊤ : H23Code n` is `⊤`. -/
@[simp] theorem ternaryPart_top : (⊤ : H23Code n).ternaryPart = ⊤ := by ext y; simp

/-- The binary part of the intersection of two $H_{23}$-codes is the intersection of their binary
parts. -/
@[simp] theorem binaryPart_inf (C D : H23Code n) :
    (C ⊓ D).binaryPart = C.binaryPart ⊓ D.binaryPart := rfl

/-- The ternary part of the intersection of two $H_{23}$-codes is the intersection of their ternary
parts. -/
@[simp] theorem ternaryPart_inf (C D : H23Code n) :
    (C ⊓ D).ternaryPart = C.ternaryPart ⊓ D.ternaryPart := rfl

/-- An $H_{23}$-code equals `⊥` if and only if both its binary and ternary parts equal `⊥`. -/
theorem eq_bot_iff_parts (C : H23Code n) :
    C = ⊥ ↔ C.binaryPart = ⊥ ∧ C.ternaryPart = ⊥ := by
  nth_rw 1 [← fromParts_binaryPart_ternaryPart C,
    ← fromParts_binaryPart_ternaryPart (⊥ : H23Code n)]
  rw [fromParts_inj, binaryPart_bot, ternaryPart_bot]

/-- Canonical equivalence between an $H_{23}$-code $\mathcal{C}$ and the product
$\mathcal{C}_a \times \mathcal{C}_b$ of its associated binary and ternary codes. -/
def equivProd (C : H23Code n) : C ≃ C.binaryPart × C.ternaryPart where
  toFun u := (⟨fun i ↦ (u.1 i).aPart, aPart_mem_binaryPart u.2⟩,
    ⟨fun i ↦ (u.1 i).bPart, bPart_mem_ternaryPart u.2⟩)
  invFun p := ⟨fun i ↦ H23.ofF2 (p.1.1 i) + H23.ofF3 (p.2.1 i), by
    rw [mem_iff_aPart_mem_and_bPart_mem]; exact ⟨by simp [p.1.2], by simp [p.2.2]⟩⟩
  left_inv u := Subtype.ext <| funext fun i ↦ (H23.eq_ofF2_add_ofF3 (u.1 i)).symm
  right_inv p := by ext <;> simp

/-- The cardinality of an $H_{23}$-code is the product of the cardinalities of its binary and
ternary parts: $|\mathcal{C}| = |\mathcal{C}_a| \cdot |\mathcal{C}_b|$. -/
theorem natCard_eq (C : H23Code n) :
    Nat.card C = Nat.card C.binaryPart * Nat.card C.ternaryPart := by
  rw [Nat.card_congr C.equivProd, Nat.card_prod]

/-- The cardinality of `fromParts Ca Cb` is `Nat.card Ca * Nat.card Cb`. -/
theorem natCard_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    Nat.card (fromParts Ca Cb) = Nat.card Ca * Nat.card Cb := by
  rw [natCard_eq, binaryPart_fromParts, ternaryPart_fromParts]

/-- Dimension-power cardinality formula for an $H_{23}$-code:
$|\mathcal{C}| = 2^{\dim_{\mathbb{F}_2}(\mathcal{C}_a)} 3^{\dim_{\mathbb{F}_3}(\mathcal{C}_b)}$. -/
theorem natCard_eq_pow_finrank (C : H23Code n) :
    Nat.card C =
      2 ^ Module.finrank (ZMod 2) C.binaryPart * 3 ^ Module.finrank (ZMod 3) C.ternaryPart := by
  rw [natCard_eq, natCard_linearCode_zmod, natCard_linearCode_zmod]

end H23Code

/-! ### Linear codes over $H_{32}$ (`H32Code`) -/

/-- A linear code of length $n$ over the non-unital ring $H_{32}$ is an $H_{32}$-submodule of
$H_{32}^n$, i.e., an additive subgroup of `Fin n → H32` closed under componentwise scalar
multiplication by elements of $H_{32}$. -/
@[ext]
structure H32Code (n : ℕ) where
  /-- The underlying additive subgroup of codewords in $H_{32}^n$. -/
  toAddSubgroup : AddSubgroup (Fin n → H32)
  /-- Closure under scalar multiplication by elements of $H_{32}$. -/
  smul_mem' : ∀ (r : H32) {x : Fin n → H32}, x ∈ toAddSubgroup →
    (fun i ↦ r * x i) ∈ toAddSubgroup

namespace H32Code

variable {n : ℕ}

/-- `H32Code n` is a set-like collection of codewords in `Fin n → H32`. -/
instance instSetLike : SetLike (H32Code n) (Fin n → H32) where
  coe C := C.toAddSubgroup
  coe_injective C D h := by cases C; cases D; congr; exact SetLike.coe_injective h

/-- Partial order on `H32Code n` by codeword inclusion. -/
instance instPartialOrder : PartialOrder (H32Code n) :=
  PartialOrder.lift (fun C ↦ (C : Set (Fin n → H32))) SetLike.coe_injective

/-- `H32Code n` is an additive subgroup class on `Fin n → H32`. -/
instance instAddSubgroupClass : AddSubgroupClass (H32Code n) (Fin n → H32) where
  add_mem {C} := C.toAddSubgroup.add_mem
  zero_mem C := C.toAddSubgroup.zero_mem
  neg_mem {C} := C.toAddSubgroup.neg_mem

/-- Extensionality for $H_{32}$-codes by codeword membership. -/
@[ext] theorem ext_mem {C D : H32Code n} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := SetLike.ext h

/-- Membership in `C.toAddSubgroup` coincides with membership in `C`. -/
@[simp] theorem mem_toAddSubgroup {C : H32Code n} {x : Fin n → H32} :
    x ∈ C.toAddSubgroup ↔ x ∈ C := Iff.rfl

/-- The carrier set of `C.toAddSubgroup` is `(C : Set (Fin n → H32))`. -/
@[simp] theorem coe_toAddSubgroup (C : H32Code n) :
    (C.toAddSubgroup : Set (Fin n → H32)) = (C : Set (Fin n → H32)) := rfl

/-- `toAddSubgroup` is injective on `H32Code n`. -/
theorem toAddSubgroup_injective : Function.Injective (toAddSubgroup (n := n)) :=
  fun _ _ h ↦ H32Code.ext h

/-- The zero word belongs to every $H_{32}$-code. -/
theorem zero_mem (C : H32Code n) : (0 : Fin n → H32) ∈ C := C.toAddSubgroup.zero_mem

/-- An $H_{32}$-code is closed under addition. -/
theorem add_mem {C : H32Code n} {x y : Fin n → H32} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C :=
  C.toAddSubgroup.add_mem hx hy

/-- An $H_{32}$-code is closed under negation. -/
theorem neg_mem {C : H32Code n} {x : Fin n → H32} (hx : x ∈ C) : -x ∈ C :=
  C.toAddSubgroup.neg_mem hx

/-- An $H_{32}$-code is closed under subtraction. -/
theorem sub_mem {C : H32Code n} {x y : Fin n → H32} (hx : x ∈ C) (hy : y ∈ C) : x - y ∈ C :=
  C.toAddSubgroup.sub_mem hx hy

/-- An $H_{32}$-code is closed under natural-number scalar multiplication. -/
theorem nsmul_mem {C : H32Code n} {x : Fin n → H32} (hx : x ∈ C) (k : ℕ) : k • x ∈ C :=
  C.toAddSubgroup.nsmul_mem hx k

/-- An $H_{32}$-code is closed under integer scalar multiplication. -/
theorem zsmul_mem {C : H32Code n} {x : Fin n → H32} (hx : x ∈ C) (k : ℤ) : k • x ∈ C :=
  C.toAddSubgroup.zsmul_mem hx k

/-- An $H_{32}$-code is closed under componentwise scalar multiplication by $r \in H_{32}$. -/
theorem smul_mem {C : H32Code n} (r : H32) {x : Fin n → H32} (hx : x ∈ C) :
    (fun i ↦ r * x i) ∈ C := C.smul_mem' r hx

/-- Construct an `H32Code n` from any additive subgroup of `Fin n → H32`. -/
def ofAddSubgroup (A : AddSubgroup (Fin n → H32)) : H32Code n :=
  ⟨A, H32.smul_mem_of_addSubgroup A⟩

/-- Membership in `ofAddSubgroup A` is membership in `A`. -/
@[simp, grind =] theorem mem_ofAddSubgroup {A : AddSubgroup (Fin n → H32)} {x : Fin n → H32} :
    x ∈ ofAddSubgroup A ↔ x ∈ A := Iff.rfl

/-- The underlying additive subgroup of `ofAddSubgroup A` is `A`. -/
@[simp] theorem toAddSubgroup_ofAddSubgroup (A : AddSubgroup (Fin n → H32)) :
    (ofAddSubgroup A).toAddSubgroup = A := rfl

/-- The zero code $\{\mathbf{0}\} \subseteq H_{32}^n$. -/
instance instBot : Bot (H32Code n) := ⟨ofAddSubgroup ⊥⟩

/-- The full ambient space $H_{32}^n$ as an $H_{32}$-code. -/
instance instTop : Top (H32Code n) := ⟨ofAddSubgroup ⊤⟩

/-- Sum (join) of two $H_{32}$-codes. -/
instance instMax : Max (H32Code n) :=
  ⟨fun C D ↦ ofAddSubgroup (C.toAddSubgroup ⊔ D.toAddSubgroup)⟩

/-- Intersection (meet) of two $H_{32}$-codes. -/
instance instMin : Min (H32Code n) :=
  ⟨fun C D ↦ ofAddSubgroup (C.toAddSubgroup ⊓ D.toAddSubgroup)⟩

/-- Membership in the zero $H_{32}$-code is equality with `0`. -/
@[simp] theorem mem_bot {x : Fin n → H32} : x ∈ (⊥ : H32Code n) ↔ x = 0 := AddSubgroup.mem_bot

/-- Every word in $H_{32}^n$ belongs to `⊤ : H32Code n`. -/
@[simp] theorem mem_top (x : Fin n → H32) : x ∈ (⊤ : H32Code n) := trivial

/-- Membership in the intersection of two $H_{32}$-codes. -/
@[simp] theorem mem_inf {C D : H32Code n} {x : Fin n → H32} :
    x ∈ C ⊓ D ↔ x ∈ C ∧ x ∈ D := Iff.rfl

/-- Classical decidability of membership in an $H_{32}$-code. -/
noncomputable instance instDecidablePredMem (C : H32Code n) : DecidablePred (· ∈ C) :=
  Classical.decPred _

/-- Every $H_{32}$-code of length $n$ is finite. -/
noncomputable instance instFintype (C : H32Code n) : Fintype C := Fintype.ofFinite C

/-- The $H_{32}$-code generated by a set $S \subseteq H_{32}^n$ of codewords. -/
def span (S : Set (Fin n → H32)) : H32Code n := ofAddSubgroup (AddSubgroup.closure S)

/-- Membership in `H32Code.span S` coincides with membership in `AddSubgroup.closure S`. -/
theorem mem_span_iff_mem_closure {S : Set (Fin n → H32)} {x : Fin n → H32} :
    x ∈ span S ↔ x ∈ AddSubgroup.closure S := Iff.rfl

/-- Every generator in $S$ belongs to `H32Code.span S`. -/
theorem subset_span {S : Set (Fin n → H32)} : S ⊆ (span S : Set (Fin n → H32)) :=
  AddSubgroup.subset_closure

/-- `H32Code.span S` is the least $H_{32}$-code containing $S$. -/
theorem span_le {S : Set (Fin n → H32)} {C : H32Code n} :
    span S ≤ C ↔ S ⊆ (C : Set (Fin n → H32)) :=
  AddSubgroup.closure_le (K := C.toAddSubgroup)

/-- The associated binary code $\mathcal{C}_a = \{x \in \mathbb{F}_2^n \mid a x \in \mathcal{C}\}$
of an $H_{32}$-code $\mathcal{C}$. -/
def binaryPart (C : H32Code n) : BinaryCode n where
  carrier := {x : Fin n → ZMod 2 | (fun i ↦ H32.ofF2 (x i)) ∈ C}
  add_mem' {x y} hx hy := by
    change (fun i ↦ H32.ofF2 ((x + y) i)) ∈ C
    exact (funext fun i ↦ H32.ofF2_add (x i) (y i)) ▸ C.add_mem hx hy
  zero_mem' := by
    change (fun i : Fin n ↦ H32.ofF2 ((0 : Fin n → ZMod 2) i)) ∈ C
    exact (funext fun _ ↦ H32.ofF2_zero) ▸ C.zero_mem
  smul_mem' c {x} hx := by
    change (fun i ↦ H32.ofF2 ((c • x) i)) ∈ C
    have h : (fun i ↦ H32.ofF2 ((c • x) i)) = c.val • (fun i ↦ H32.ofF2 (x i)) := by
      funext i; change H32.ofF2 (c * x i) = c.val • H32.ofF2 (x i)
      generalize x i = s; revert c s; decide
    exact h ▸ C.nsmul_mem hx c.val

/-- Membership in `C.binaryPart` means that `fun i ↦ H32.ofF2 (x i)` belongs to `C`. -/
@[simp, grind =] theorem mem_binaryPart {C : H32Code n} {x : Fin n → ZMod 2} :
    x ∈ C.binaryPart ↔ (fun i ↦ H32.ofF2 (x i)) ∈ C := Iff.rfl

/-- The associated ternary code $\mathcal{C}_b = \{y \in \mathbb{F}_3^n \mid b y \in \mathcal{C}\}$
of an $H_{32}$-code $\mathcal{C}$. -/
def ternaryPart (C : H32Code n) : TernaryCode n where
  carrier := {y : Fin n → ZMod 3 | (fun i ↦ H32.ofF3 (y i)) ∈ C}
  add_mem' {x y} hx hy := by
    change (fun i ↦ H32.ofF3 ((x + y) i)) ∈ C
    exact (funext fun i ↦ H32.ofF3_add (x i) (y i)) ▸ C.add_mem hx hy
  zero_mem' := by
    change (fun i : Fin n ↦ H32.ofF3 ((0 : Fin n → ZMod 3) i)) ∈ C
    exact (funext fun _ ↦ H32.ofF3_zero) ▸ C.zero_mem
  smul_mem' c {y} hy := by
    change (fun i ↦ H32.ofF3 ((c • y) i)) ∈ C
    have h : (fun i ↦ H32.ofF3 ((c • y) i)) = c.val • (fun i ↦ H32.ofF3 (y i)) := by
      funext i; change H32.ofF3 (c * y i) = c.val • H32.ofF3 (y i)
      generalize y i = t; revert c t; decide
    exact h ▸ C.nsmul_mem hy c.val

/-- Membership in `C.ternaryPart` means that `fun i ↦ H32.ofF3 (y i)` belongs to `C`. -/
@[simp, grind =] theorem mem_ternaryPart {C : H32Code n} {y : Fin n → ZMod 3} :
    y ∈ C.ternaryPart ↔ (fun i ↦ H32.ofF3 (y i)) ∈ C := Iff.rfl

/-- The direct-sum $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ assembled
from a binary linear code $\mathcal{C}_a$ and a ternary linear code $\mathcal{C}_b$. -/
def fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) : H32Code n :=
  ofAddSubgroup
    { carrier := {u : Fin n → H32 | (fun i ↦ (u i).aPart) ∈ Ca ∧ (fun i ↦ (u i).bPart) ∈ Cb}
      add_mem' := fun ⟨hua, hub⟩ ⟨hva, hvb⟩ ↦ ⟨Ca.add_mem hua hva, Cb.add_mem hub hvb⟩
      zero_mem' := ⟨Ca.zero_mem, Cb.zero_mem⟩
      neg_mem' := fun ⟨hua, hub⟩ ↦ ⟨Ca.neg_mem hua, Cb.neg_mem hub⟩ }

/-- A word $u \in H_{32}^n$ belongs to `fromParts Ca Cb` if and only if its binary and ternary
component vectors belong to `Ca` and `Cb`, respectively. -/
@[simp, grind =]
theorem mem_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} {u : Fin n → H32} :
    u ∈ fromParts Ca Cb ↔ (fun i ↦ (u i).aPart) ∈ Ca ∧ (fun i ↦ (u i).bPart) ∈ Cb := Iff.rfl

/-- Existential direct-sum characterization of membership in `fromParts Ca Cb`:
$u \in a \mathcal{C}_a \oplus b \mathcal{C}_b$ if and only if $u = a x + b y$ for some
$x \in \mathcal{C}_a$ and $y \in \mathcal{C}_b$. -/
theorem mem_fromParts_iff_exists {Ca : BinaryCode n} {Cb : TernaryCode n} {u : Fin n → H32} :
    u ∈ fromParts Ca Cb ↔
      ∃ x ∈ Ca, ∃ y ∈ Cb, u = fun i ↦ H32.ofF2 (x i) + H32.ofF3 (y i) := by
  rw [mem_fromParts_iff]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨fun i ↦ (u i).aPart, ha, fun i ↦ (u i).bPart, hb,
    funext fun i ↦ H32.eq_ofF2_add_ofF3 (u i)⟩, ?_⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact ⟨by simp [hx], by simp [hy]⟩

/-- If $u \in \mathcal{C}$ for an $H_{32}$-code $\mathcal{C}$, then its binary component
`fun i ↦ (u i).aPart` belongs to $\mathcal{C}_a$. -/
theorem aPart_mem_binaryPart {C : H32Code n} {u : Fin n → H32} (hu : u ∈ C) :
    (fun i ↦ (u i).aPart) ∈ C.binaryPart := by
  rw [mem_binaryPart]
  have h : (fun i ↦ H32.ofF2 (u i).aPart) = (3 : ℕ) • u :=
    funext fun i ↦ (H32.three_nsmul_eq_ofF2 (u i)).symm
  exact h ▸ C.nsmul_mem hu 3

/-- If $u \in \mathcal{C}$ for an $H_{32}$-code $\mathcal{C}$, then its ternary component
`fun i ↦ (u i).bPart` belongs to $\mathcal{C}_b$. -/
theorem bPart_mem_ternaryPart {C : H32Code n} {u : Fin n → H32} (hu : u ∈ C) :
    (fun i ↦ (u i).bPart) ∈ C.ternaryPart := by
  rw [mem_ternaryPart]
  have h : (fun i ↦ H32.ofF3 (u i).bPart) = (4 : ℕ) • u :=
    funext fun i ↦ (H32.four_nsmul_eq_ofF3 (u i)).symm
  exact h ▸ C.nsmul_mem hu 4

/-- A word $u \in H_{32}^n$ belongs to $\mathcal{C}$ if and only if its `aPart` belongs to
$\mathcal{C}_a$ and its `bPart` belongs to $\mathcal{C}_b$. -/
theorem mem_iff_aPart_mem_and_bPart_mem {C : H32Code n} {u : Fin n → H32} :
    u ∈ C ↔ (fun i ↦ (u i).aPart) ∈ C.binaryPart ∧ (fun i ↦ (u i).bPart) ∈ C.ternaryPart :=
  ⟨fun hu ↦ ⟨aPart_mem_binaryPart hu, bPart_mem_ternaryPart hu⟩, fun ⟨ha, hb⟩ ↦
    (funext fun i ↦ H32.eq_ofF2_add_ofF3 (u i)) ▸ C.add_mem ha hb⟩

/-- Every $H_{32}$-code $\mathcal{C}$ decomposes as
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$. -/
@[simp] theorem fromParts_binaryPart_ternaryPart (C : H32Code n) :
    fromParts C.binaryPart C.ternaryPart = C :=
  ext_mem fun _ ↦ mem_iff_aPart_mem_and_bPart_mem.symm

/-- The binary part of `fromParts Ca Cb` is `Ca`. -/
@[simp] theorem binaryPart_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    (fromParts Ca Cb).binaryPart = Ca := by
  ext x; simp only [mem_binaryPart, mem_fromParts_iff, H32.ofF2_aPart, H32.ofF2_bPart]
  exact and_iff_left Cb.zero_mem

/-- The ternary part of `fromParts Ca Cb` is `Cb`. -/
@[simp] theorem ternaryPart_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    (fromParts Ca Cb).ternaryPart = Cb := by
  ext y; simp only [mem_ternaryPart, mem_fromParts_iff, H32.ofF3_aPart, H32.ofF3_bPart]
  exact and_iff_right Ca.zero_mem

/-- Inclusion of direct-sum $H_{32}$-codes is componentwise inclusion of their binary and ternary
parts. -/
theorem fromParts_le_fromParts_iff {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    fromParts Ca₁ Cb₁ ≤ fromParts Ca₂ Cb₂ ↔ Ca₁ ≤ Ca₂ ∧ Cb₁ ≤ Cb₂ := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hCa, hCb⟩ _ hu ↦ ⟨hCa hu.1, hCb hu.2⟩⟩
  · have hmem : (fun i ↦ H32.ofF2 (x i)) ∈ fromParts Ca₁ Cb₁ := ⟨hx, Cb₁.zero_mem⟩
    exact (mem_fromParts_iff.mp (h hmem)).1
  · have hmem : (fun i ↦ H32.ofF3 (y i)) ∈ fromParts Ca₁ Cb₁ := ⟨Ca₁.zero_mem, hy⟩
    exact (mem_fromParts_iff.mp (h hmem)).2

/-- Two direct-sum $H_{32}$-codes are equal if and only if their binary and ternary parts are
equal. -/
theorem fromParts_inj {Ca₁ Ca₂ : BinaryCode n} {Cb₁ Cb₂ : TernaryCode n} :
    fromParts Ca₁ Cb₁ = fromParts Ca₂ Cb₂ ↔ Ca₁ = Ca₂ ∧ Cb₁ = Cb₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg binaryPart h, by simpa using congrArg ternaryPart h⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

/-- The binary part of the zero $H_{32}$-code is `⊥`. -/
@[simp] theorem binaryPart_bot : (⊥ : H32Code n).binaryPart = ⊥ := by ext x; simp [funext_iff]

/-- The ternary part of the zero $H_{32}$-code is `⊥`. -/
@[simp] theorem ternaryPart_bot : (⊥ : H32Code n).ternaryPart = ⊥ := by ext y; simp [funext_iff]

/-- The binary part of the full space `⊤ : H32Code n` is `⊤`. -/
@[simp] theorem binaryPart_top : (⊤ : H32Code n).binaryPart = ⊤ := by ext x; simp

/-- The ternary part of the full space `⊤ : H32Code n` is `⊤`. -/
@[simp] theorem ternaryPart_top : (⊤ : H32Code n).ternaryPart = ⊤ := by ext y; simp

/-- The binary part of the intersection of two $H_{32}$-codes is the intersection of their binary
parts. -/
@[simp] theorem binaryPart_inf (C D : H32Code n) :
    (C ⊓ D).binaryPart = C.binaryPart ⊓ D.binaryPart := rfl

/-- The ternary part of the intersection of two $H_{32}$-codes is the intersection of their ternary
parts. -/
@[simp] theorem ternaryPart_inf (C D : H32Code n) :
    (C ⊓ D).ternaryPart = C.ternaryPart ⊓ D.ternaryPart := rfl

/-- An $H_{32}$-code equals `⊥` if and only if both its binary and ternary parts equal `⊥`. -/
theorem eq_bot_iff_parts (C : H32Code n) :
    C = ⊥ ↔ C.binaryPart = ⊥ ∧ C.ternaryPart = ⊥ := by
  nth_rw 1 [← fromParts_binaryPart_ternaryPart C,
    ← fromParts_binaryPart_ternaryPart (⊥ : H32Code n)]
  rw [fromParts_inj, binaryPart_bot, ternaryPart_bot]

/-- Canonical equivalence between an $H_{32}$-code $\mathcal{C}$ and the product
$\mathcal{C}_a \times \mathcal{C}_b$ of its associated binary and ternary codes. -/
def equivProd (C : H32Code n) : C ≃ C.binaryPart × C.ternaryPart where
  toFun u := (⟨fun i ↦ (u.1 i).aPart, aPart_mem_binaryPart u.2⟩,
    ⟨fun i ↦ (u.1 i).bPart, bPart_mem_ternaryPart u.2⟩)
  invFun p := ⟨fun i ↦ H32.ofF2 (p.1.1 i) + H32.ofF3 (p.2.1 i), by
    rw [mem_iff_aPart_mem_and_bPart_mem]; exact ⟨by simp [p.1.2], by simp [p.2.2]⟩⟩
  left_inv u := Subtype.ext <| funext fun i ↦ (H32.eq_ofF2_add_ofF3 (u.1 i)).symm
  right_inv p := by ext <;> simp

/-- The cardinality of an $H_{32}$-code is the product of the cardinalities of its binary and
ternary parts: $|\mathcal{C}| = |\mathcal{C}_a| \cdot |\mathcal{C}_b|$. -/
theorem natCard_eq (C : H32Code n) :
    Nat.card C = Nat.card C.binaryPart * Nat.card C.ternaryPart := by
  rw [Nat.card_congr C.equivProd, Nat.card_prod]

/-- The cardinality of `fromParts Ca Cb` is `Nat.card Ca * Nat.card Cb`. -/
theorem natCard_fromParts (Ca : BinaryCode n) (Cb : TernaryCode n) :
    Nat.card (fromParts Ca Cb) = Nat.card Ca * Nat.card Cb := by
  rw [natCard_eq, binaryPart_fromParts, ternaryPart_fromParts]

/-- Dimension-power cardinality formula for an $H_{32}$-code:
$|\mathcal{C}| = 2^{\dim_{\mathbb{F}_2}(\mathcal{C}_a)} 3^{\dim_{\mathbb{F}_3}(\mathcal{C}_b)}$. -/
theorem natCard_eq_pow_finrank (C : H32Code n) :
    Nat.card C =
      2 ^ Module.finrank (ZMod 2) C.binaryPart * 3 ^ Module.finrank (ZMod 3) C.ternaryPart := by
  rw [natCard_eq, natCard_linearCode_zmod, natCard_linearCode_zmod]

end H32Code

end Papers.arxiv_2502_18069
