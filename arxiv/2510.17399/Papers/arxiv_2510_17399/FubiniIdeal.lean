module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2510_17399.Defs
public import Papers.arxiv_2510_17399.VitaliAndEdMad

import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Family

/-!
# Fubini Powers `Fin^α` of the Fréchet Ideal and Well-Founded Branching Trees

This module constructs the Fubini sum and Fubini product of `SetIdeal`s, countable well-founded
`ℕ`-branching trees (`FubiniTree`), their associated leaf spaces (`FubiniTree.Leaf`), Fubini
ideals (`FubiniTree.ideal`), ordinal ranks (`FubiniTree.rank < ω₁`), and the canonical transfinite
hierarchy `finAlphaIdeal α` ($\mathbf{Fin}^\alpha$ for $\alpha < \omega_1$), together with:

1. A prefix-increasing binary bijection `binListEquiv : List ℕ ≃ ℕ` (`binCode [] = 0`,
   `binCode (u ++ [b]) = (2 * binCode u + 1) * 2 ^ b`) for interleaving tree-indexed choices.
2. Bridges showing `finAlphaIdeal 0 = zeroSetIdeal`, `finAlphaIdeal 1 ≅ finSetIdeal`,
   `finAlphaIdeal 2 ≅ fubiniProdIdeal finSetIdeal finSetIdeal`, and `Set.IsFreeIdeal` for every
   non-leaf `FubiniTree` (in particular every `0 < α < ω₁`).
3. Existence of Dedekind-infinite `t.ideal`-MAD and `finAlphaIdeal α`-MAD families under standard
   Lean axioms.

## Source correspondence

- `mybibtex.tex`:
  - Section 3, lines 171, 175–176 (`Fin^α` and `ℐ`-MAD families): `fubiniSumIdeal`,
    `fubiniProdIdeal`, `FubiniTree`, `FubiniTree.ideal`, `finAlphaTree`, `FinAlphaSpace`,
    `finAlphaIdeal`.
-/

public section

namespace Papers.arxiv_2510_17399

/-! ### 1. Prefix-monotone bijection `List ℕ ≃ ℕ` (`binCode`) -/

private def binCodeAux (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | b :: bs => binCodeAux ((2 * acc + 1) * 2 ^ b) bs

private lemma binCodeAux_append (acc : ℕ) (u v : List ℕ) :
    binCodeAux acc (u ++ v) = binCodeAux (binCodeAux acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons b u ih => exact ih ((2 * acc + 1) * 2 ^ b)

/-- Binary run-length encoding `List ℕ → ℕ`, sending `[]` to `0` and `u ++ [b]` to
`(2 * binCode u + 1) * 2 ^ b`. -/
def binCode (s : List ℕ) : ℕ :=
  binCodeAux 0 s

@[simp, grind =]
lemma binCode_nil : binCode [] = 0 :=
  (rfl)

@[simp, grind =]
lemma binCode_append_singleton (u : List ℕ) (b : ℕ) :
    binCode (u ++ [b]) = (2 * binCode u + 1) * 2 ^ b := by
  rw [binCode, binCodeAux_append]
  rfl

@[simp, grind =]
lemma binCode_singleton (b : ℕ) : binCode [b] = 2 ^ b := by
  simpa using binCode_append_singleton [] b

private lemma binCode_pos_of_ne_nil {s : List ℕ} (hs : s ≠ []) : 0 < binCode s := by
  obtain ⟨u, b, rfl⟩ := List.eq_nil_or_concat s |>.resolve_left hs
  rw [List.concat_eq_append, binCode_append_singleton]
  positivity

/-- Strictly increasing along proper list extensions. -/
theorem binCode_lt_append {u v : List ℕ} (hv : v ≠ []) :
    binCode u < binCode (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hv
  | append_singleton v b ih =>
    rw [← List.append_assoc, binCode_append_singleton]
    have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hle : binCode u ≤ binCode (u ++ v) := by
      by_cases hv0 : v = []
      · simp [hv0]
      · exact (ih hv0).le
    nlinarith

/-- Any strict prefix has strictly smaller `binCode`. -/
theorem binCode_lt_of_strictPrefix {u v : List ℕ} (hpref : u <+: v) (hne : u ≠ v) :
    binCode u < binCode v := by
  obtain ⟨t, rfl⟩ := hpref
  exact binCode_lt_append fun ht ↦ hne (by simp [ht])

/-- Every entry of `s : List ℕ` is strictly bounded by `binCode s`. -/
theorem lt_binCode_of_mem {a : ℕ} {s : List ℕ} (ha : a ∈ s) : a < binCode s := by
  induction s using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton u b ih =>
    rw [binCode_append_singleton]
    rcases List.mem_append.mp ha with hau | hab
    · have hlt : a < binCode u := ih hau
      have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      nlinarith
    · rw [List.mem_singleton] at hab
      subst hab
      have h1 : 1 ≤ 2 * binCode u + 1 := by omega
      have h2 : a < 2 ^ a := Nat.lt_two_pow_self
      nlinarith

private def stripTwos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if _ : (n + 1) % 2 = 0 then
      let p := stripTwos ((n + 1) / 2)
      (p.1, p.2 + 1)
    else ((n + 1) / 2, 0)

private lemma stripTwos_spec : ∀ n : ℕ, 0 < n →
    let p := stripTwos n
    p.1 < n ∧ n = (2 * p.1 + 1) * 2 ^ p.2
  | 0, h => by omega
  | n + 1, _ => by
    rw [stripTwos]
    split_ifs with hmod
    · have hhalf_pos : 0 < (n + 1) / 2 := by omega
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by decide)
      have ih := stripTwos_spec ((n + 1) / 2) hhalf_pos
      refine ⟨ih.1.trans hlt, ?_⟩
      dsimp only
      rw [pow_succ, ← mul_assoc]
      have heq : (n + 1) / 2 * 2 = n + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      nlinarith [ih.2]
    · refine ⟨Nat.div_lt_self (by omega) (by decide), ?_⟩
      simp only [pow_zero, mul_one]
      omega

private lemma stripTwos_mul_two_pow (q : ℕ) : ∀ b : ℕ,
    stripTwos ((2 * q + 1) * 2 ^ b) = (q, b)
  | 0 => by
    have hpos : 0 < 2 * q + 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    simp only [pow_zero, mul_one]
    rw [hm, stripTwos]
    have hmod : (m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceDIte]
    ext <;> [omega; rfl]
  | b + 1 => by
    have hpos : 0 < (2 * q + 1) * 2 ^ (b + 1) := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    have hval : m + 1 = 2 * ((2 * q + 1) * 2 ^ b) := by rw [← hm]; ring
    rw [hm, stripTwos]
    have hmod : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = (2 * q + 1) * 2 ^ b := by omega
    simp only [hmod, ↓reduceDIte, hdiv, stripTwos_mul_two_pow q b]

/-- Inverse of `binCode`, decoding `n : ℕ` into its binary run-length list. -/
def binDecode : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let p := stripTwos (n + 1)
    binDecode p.1 ++ [p.2]
termination_by n => n
decreasing_by
  exact (stripTwos_spec (n + 1) (Nat.succ_pos n)).1

@[simp]
lemma binDecode_zero : binDecode 0 = [] := by
  rw [binDecode]

private lemma binDecode_binCode (s : List ℕ) : binDecode (binCode s) = s := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [binCode_append_singleton]
    have hpos : 0 < (2 * binCode u + 1) * 2 ^ b := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    rw [hm, binDecode, ← hm, stripTwos_mul_two_pow]
    exact congrArg (· ++ [b]) ih

private lemma binCode_binDecode (n : ℕ) : binCode (binDecode n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [binDecode, binCode_append_singleton]
      have hspec := stripTwos_spec (n + 1) (Nat.succ_pos n)
      rw [ih _ hspec.1]
      exact hspec.2.symm

/-- Canonical equivalence `List ℕ ≃ ℕ` induced by `binCode` and `binDecode`. -/
def binListEquiv : List ℕ ≃ ℕ where
  toFun := binCode
  invFun := binDecode
  left_inv := binDecode_binCode
  right_inv := binCode_binDecode

@[simp, grind =]
lemma binListEquiv_apply (s : List ℕ) : binListEquiv s = binCode s :=
  (rfl)

@[simp, grind =]
lemma binListEquiv_symm_apply (n : ℕ) : binListEquiv.symm n = binDecode n :=
  (rfl)

theorem binCode_injective : Function.Injective binCode :=
  binListEquiv.injective

/-- For any bound `M : ℕ`, `{s : List ℕ | binCode s ≤ M}` is finite and explicitly covered by
`binDecode` on `Finset.range (M + 1)`. -/
theorem binCode_le_mem_image_range {s : List ℕ} {M : ℕ} (hs : binCode s ≤ M) :
    s ∈ (Finset.range (M + 1)).image binDecode := by
  refine Finset.mem_image.mpr ⟨binCode s, Finset.mem_range.mpr (by omega), ?_⟩
  exact binDecode_binCode s

/-! ### 2. Fubini sums, Fubini products, and `FubiniTree` -/

/-- The trivial proper ideal `{∅}` on `Unit`. -/
def zeroSetIdeal : SetIdeal Unit where
  carrier := {∅}
  empty_mem' := rfl
  subset_mem' {A B} hAB hB := by
    rw [Set.mem_singleton_iff] at hB ⊢
    exact Set.eq_empty_of_subset hAB hB
  union_mem' {A B} hA hB := by
    rw [Set.mem_singleton_iff] at hA hB ⊢
    simp [hA, hB]
  univ_notMem' := by
    rw [Set.mem_singleton_iff]
    exact Set.univ_nonempty.ne_empty

lemma zeroSetIdeal_def : zeroSetIdeal.carrier = {∅} :=
  (rfl)

@[simp, grind =]
lemma mem_zeroSetIdeal_iff {A : Set Unit} : A ∈ zeroSetIdeal ↔ A = ∅ :=
  Iff.rfl

@[grind =]
lemma notMem_zeroSetIdeal_iff {A : Set Unit} : A ∉ zeroSetIdeal ↔ () ∈ A := by
  change A ≠ ∅ ↔ () ∈ A
  rw [← Set.nonempty_iff_ne_empty]
  exact ⟨fun ⟨(), h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩

/-- Indexed **Fubini sum** `∑_{i ∈ ℐ} 𝒥 i` of ideals `𝒥 i` on `J i` along `ℐ` on `I`. -/
def fubiniSumIdeal {I : Type*} {J : I → Type*} (ℐ : SetIdeal I) (𝒥 : ∀ i : I, SetIdeal (J i)) :
    SetIdeal (Σ i : I, J i) where
  carrier := {A : Set (Σ i : I, J i) | {i : I | {x : J i | ⟨i, x⟩ ∈ A} ∉ 𝒥 i} ∈ ℐ}
  empty_mem' := by
    simp [Set.ofPred_false]
  subset_mem' {A B} hAB hB :=
    ℐ.subset_mem
      (show {i : I | {x : J i | ⟨i, x⟩ ∈ A} ∉ 𝒥 i} ⊆ {i : I | {x : J i | ⟨i, x⟩ ∈ B} ∉ 𝒥 i} from
        fun i hi hBi ↦ hi ((𝒥 i).subset_mem (fun _ hx ↦ hAB hx) hBi))
      hB
  union_mem' {A B} hA hB := by
    refine ℐ.subset_mem
      (B := {i : I | {x : J i | ⟨i, x⟩ ∈ A} ∉ 𝒥 i} ∪
        {i : I | {x : J i | ⟨i, x⟩ ∈ B} ∉ 𝒥 i}) ?_ (ℐ.union_mem hA hB)
    intro i hi
    by_cases hAi : {x : J i | ⟨i, x⟩ ∈ A} ∈ 𝒥 i
    · by_cases hBi : {x : J i | ⟨i, x⟩ ∈ B} ∈ 𝒥 i
      · exact False.elim (hi ((𝒥 i).union_mem hAi hBi))
      · exact Or.inr hBi
    · exact Or.inl hAi
  univ_notMem' := by
    have hEq : {i : I | {x : J i | ⟨i, x⟩ ∈ (Set.univ : Set (Σ i : I, J i))} ∉ 𝒥 i} = Set.univ := by
      ext i
      simp
    change _ ∉ ℐ
    rw [hEq]
    exact ℐ.univ_notMem

lemma fubiniSumIdeal_def {I : Type*} {J : I → Type*} (ℐ : SetIdeal I)
    (𝒥 : ∀ i : I, SetIdeal (J i)) :
    (fubiniSumIdeal ℐ 𝒥).carrier =
      {A : Set (Σ i : I, J i) | {i : I | {x : J i | ⟨i, x⟩ ∈ A} ∉ 𝒥 i} ∈ ℐ} :=
  (rfl)

@[simp, grind =]
lemma mem_fubiniSumIdeal_iff {I : Type*} {J : I → Type*} {ℐ : SetIdeal I}
    {𝒥 : ∀ i : I, SetIdeal (J i)} {A : Set (Σ i : I, J i)} :
    A ∈ fubiniSumIdeal ℐ 𝒥 ↔ {i : I | {x : J i | ⟨i, x⟩ ∈ A} ∉ 𝒥 i} ∈ ℐ := by
  rw [← SetIdeal.mem_carrier, fubiniSumIdeal_def, Set.mem_ofPred_eq]

/-- Cartesian **Fubini product** `ℐ ⊗ 𝒥` of ideals on `I × J`. -/
def fubiniProdIdeal {I J : Type*} (ℐ : SetIdeal I) (𝒥 : SetIdeal J) : SetIdeal (I × J) where
  carrier := {A : Set (I × J) | {i : I | {j : J | (i, j) ∈ A} ∉ 𝒥} ∈ ℐ}
  empty_mem' := by
    simp [Set.ofPred_false]
  subset_mem' {A B} hAB hB :=
    ℐ.subset_mem
      (show {i : I | {j : J | (i, j) ∈ A} ∉ 𝒥} ⊆ {i : I | {j : J | (i, j) ∈ B} ∉ 𝒥} from
        fun i hi hBi ↦ hi (𝒥.subset_mem (fun _ hx ↦ hAB hx) hBi))
      hB
  union_mem' {A B} hA hB := by
    refine ℐ.subset_mem
      (B := {i : I | {j : J | (i, j) ∈ A} ∉ 𝒥} ∪ {i : I | {j : J | (i, j) ∈ B} ∉ 𝒥})
      ?_ (ℐ.union_mem hA hB)
    intro i hi
    by_cases hAi : {j : J | (i, j) ∈ A} ∈ 𝒥
    · by_cases hBi : {j : J | (i, j) ∈ B} ∈ 𝒥
      · exact False.elim (hi (𝒥.union_mem hAi hBi))
      · exact Or.inr hBi
    · exact Or.inl hAi
  univ_notMem' := by
    have hEq : {i : I | {j : J | (i, j) ∈ (Set.univ : Set (I × J))} ∉ 𝒥} = Set.univ := by
      ext i
      simp
    change _ ∉ ℐ
    rw [hEq]
    exact ℐ.univ_notMem

lemma fubiniProdIdeal_def {I J : Type*} (ℐ : SetIdeal I) (𝒥 : SetIdeal J) :
    (fubiniProdIdeal ℐ 𝒥).carrier =
      {A : Set (I × J) | {i : I | {j : J | (i, j) ∈ A} ∉ 𝒥} ∈ ℐ} :=
  (rfl)

@[simp, grind =]
lemma mem_fubiniProdIdeal_iff {I J : Type*} {ℐ : SetIdeal I} {𝒥 : SetIdeal J}
    {A : Set (I × J)} :
    A ∈ fubiniProdIdeal ℐ 𝒥 ↔ {i : I | {j : J | (i, j) ∈ A} ∉ 𝒥} ∈ ℐ := by
  rw [← SetIdeal.mem_carrier, fubiniProdIdeal_def, Set.mem_ofPred_eq]

/-- Countable well-founded `ℕ`-branching trees indexing the iterated Fubini powers of `Fin`. -/
inductive FubiniTree : Type
  | leaf : FubiniTree
  | node : (ℕ → FubiniTree) → FubiniTree

namespace FubiniTree

/-- The leaf space (base set) of a `FubiniTree`. -/
@[expose] def Leaf : FubiniTree → Type
  | .leaf => Unit
  | .node f => Σ n : ℕ, Leaf (f n)

instance instNonemptyLeaf : ∀ t : FubiniTree, Nonempty t.Leaf
  | .leaf => ⟨()⟩
  | .node f => ⟨⟨0, (instNonemptyLeaf (f 0)).some⟩⟩

instance instCountableLeaf : ∀ t : FubiniTree, Countable t.Leaf
  | .leaf => inferInstanceAs (Countable Unit)
  | .node f => by
    have : ∀ n : ℕ, Countable (f n).Leaf := fun n ↦ instCountableLeaf (f n)
    exact inferInstanceAs (Countable (Σ n : ℕ, (f n).Leaf))

/-- Transport leaf-space equivalences along an equality of `FubiniTree`s. -/
@[expose] def leafEquivOfEq {t₁ t₂ : FubiniTree} (h : t₁ = t₂) : t₁.Leaf ≃ t₂.Leaf :=
  Equiv.cast (congrArg Leaf h)

@[simp]
lemma leafEquivOfEq_rfl (t : FubiniTree) : leafEquivOfEq (rfl : t = t) = Equiv.refl t.Leaf :=
  (rfl)

/-- The Fubini ideal `t.ideal` on `t.Leaf`, defined recursively by `zeroSetIdeal` at leaves and
`fubiniSumIdeal finSetIdeal` at internal nodes. -/
def ideal : (t : FubiniTree) → SetIdeal t.Leaf
  | .leaf => zeroSetIdeal
  | .node f => fubiniSumIdeal finSetIdeal (fun n ↦ (f n).ideal)

lemma ideal_leaf : ideal .leaf = zeroSetIdeal :=
  (rfl)

lemma ideal_node (f : ℕ → FubiniTree) :
    ideal (.node f) = fubiniSumIdeal finSetIdeal (fun n ↦ (f n).ideal) :=
  (rfl)

@[simp, grind =]
lemma mem_ideal_leaf_iff {A : Set (Leaf .leaf)} : A ∈ ideal .leaf ↔ A = ∅ := by
  rw [ideal_leaf]
  exact mem_zeroSetIdeal_iff

@[simp, grind =]
lemma mem_ideal_node_iff {f : ℕ → FubiniTree} {A : Set (Leaf (.node f))} :
    A ∈ ideal (.node f) ↔ {n : ℕ | {x : Leaf (f n) | ⟨n, x⟩ ∈ A} ∉ (f n).ideal}.Finite := by
  rw [ideal_node]
  exact (mem_fubiniSumIdeal_iff (A := A)).trans mem_finSetIdeal_iff

theorem mem_ideal_iff_of_eq {t₁ t₂ : FubiniTree} (h : t₁ = t₂) {A : Set t₁.Leaf} :
    A ∈ t₁.ideal ↔ (leafEquivOfEq h '' A) ∈ t₂.ideal := by
  subst h
  simp

/-- Any finite subset of `t.Leaf` belongs to `t.ideal` whenever `t ≠ .leaf`. -/
theorem finite_mem_ideal {t : FubiniTree} (ht : t ≠ .leaf) {F : Set t.Leaf} (hF : F.Finite) :
    F ∈ t.ideal := by
  cases t with
  | leaf => exact absurd rfl ht
  | node f =>
    rw [mem_ideal_node_iff]
    refine (hF.image Sigma.fst).subset fun n hn ↦ ?_
    by_contra hnot
    have hempty : {x : Leaf (f n) | ⟨n, x⟩ ∈ F} = ∅ := by
      ext x
      exact ⟨fun hx ↦ absurd ⟨⟨n, x⟩, hx, rfl⟩ hnot, False.elim⟩
    exact hn (hempty ▸ (f n).ideal.empty_mem)

/-- For every non-leaf `FubiniTree`, `t.ideal` is a free ideal (`Set.IsFreeIdeal`). -/
theorem isFreeIdeal {t : FubiniTree} (ht : t ≠ .leaf) :
    Set.IsFreeIdeal (t.ideal : Set (Set t.Leaf)) :=
  ⟨fun _ _ ↦ t.ideal.union_mem, fun _ _ ↦ t.ideal.subset_mem,
    fun _ hF ↦ finite_mem_ideal ht hF, t.ideal.univ_notMem⟩

/-- The path `toList x : List ℕ` from the root to a leaf `x : t.Leaf`. -/
def toList : {t : FubiniTree} → t.Leaf → List ℕ
  | .leaf, () => []
  | .node _, ⟨n, x⟩ => n :: toList x

@[simp]
lemma toList_leaf (x : Leaf .leaf) : toList x = [] := by
  cases x
  rfl

@[simp]
lemma toList_node {f : ℕ → FubiniTree} (n : ℕ) (x : Leaf (f n)) :
    toList (t := .node f) ⟨n, x⟩ = n :: toList x :=
  (rfl)

theorem toList_injective : ∀ {t : FubiniTree}, Function.Injective (toList (t := t))
  | .leaf, (), (), _ => rfl
  | .node f, ⟨n₁, x₁⟩, ⟨n₂, x₂⟩, h => by
    simp only [toList_node, List.cons.injEq] at h
    rcases h with ⟨rfl, hx⟩
    exact congrArg (Sigma.mk n₁) (toList_injective hx)

/-- Maximum coordinate occurring along the path of a leaf `x : t.Leaf`. -/
def leafMaxCoord : {t : FubiniTree} → t.Leaf → ℕ
  | .leaf, () => 0
  | .node _, ⟨n, x⟩ => max n (leafMaxCoord x)

theorem mem_toList_le_leafMaxCoord :
    ∀ {t : FubiniTree} {x : t.Leaf} {k : ℕ}, k ∈ toList x → k ≤ leafMaxCoord x
  | .leaf, _, _, hk => by simp at hk
  | .node _, ⟨n, x⟩, k, hk => by
    simp only [toList_node, List.mem_cons] at hk
    rcases hk with rfl | hx
    · exact le_max_left _ _
    · exact (mem_toList_le_leafMaxCoord hx).trans (le_max_right _ _)

/-- Helper for `FubiniTree.subtree` matching the path before the tree. -/
@[expose] def subtreeAux : List ℕ → FubiniTree → Option FubiniTree
  | [], t => some t
  | _ :: _, .leaf => none
  | n :: u, .node f => subtreeAux u (f n)

/-- The subtree of `t` reached by following the path `u : List ℕ`. -/
abbrev subtree (t : FubiniTree) (u : List ℕ) : Option FubiniTree :=
  subtreeAux u t

@[simp]
lemma subtree_nil (t : FubiniTree) : subtree t [] = some t :=
  rfl

@[simp]
lemma subtree_leaf_cons (n : ℕ) (u : List ℕ) : subtree .leaf (n :: u) = none :=
  rfl

@[simp]
lemma subtree_node_cons (f : ℕ → FubiniTree) (n : ℕ) (u : List ℕ) :
    subtree (.node f) (n :: u) = subtree (f n) u :=
  rfl

lemma subtree_append (t : FubiniTree) (u v : List ℕ) :
    subtree t (u ++ v) = (subtree t u).bind (fun t' ↦ subtree t' v) := by
  induction u generalizing t with
  | nil => rfl
  | cons n u ih =>
    cases t with
    | leaf => rfl
    | node f => exact ih (f n)

@[simp]
lemma subtree_toList : ∀ {t : FubiniTree} (x : t.Leaf), subtree t (toList x) = some .leaf
  | .leaf, () => rfl
  | .node f, ⟨n, x⟩ => by simpa [toList_node] using subtree_toList x

/-- Embed the leaf space of a subtree at path `u` into `t.Leaf`. -/
def prependPath : ∀ {t t' : FubiniTree} (u : List ℕ), subtree t u = some t' → t'.Leaf → t.Leaf
  | _, _, [], h, y => (Option.some.inj h) ▸ y
  | t, t', n :: u, h, y =>
    FubiniTree.casesOn (motive := fun x ↦ subtree x (n :: u) = some t' → x.Leaf) t
      (fun h ↦ False.elim (by cases h))
      (fun _ h ↦ ⟨n, prependPath u h y⟩) h

@[simp]
lemma prependPath_nil {t : FubiniTree} (h : subtree t [] = some t) (y : t.Leaf) :
    prependPath [] h y = y := by
  simp [prependPath]

@[simp]
lemma prependPath_cons {f : ℕ → FubiniTree} {t' : FubiniTree} {n : ℕ} {u : List ℕ}
    (h : subtree (.node f) (n :: u) = some t') (y : t'.Leaf) :
    prependPath (t := .node f) (n :: u) h y =
      ⟨n, prependPath u (by simpa only [subtree_node_cons] using h) y⟩ := by
  simp [prependPath]
  rfl

theorem prependPath_injective {t t' : FubiniTree} {u : List ℕ} (h : subtree t u = some t') :
    Function.Injective (prependPath u h) := by
  induction u generalizing t with
  | nil =>
    obtain rfl : t = t' := Option.some.inj (by simpa only [subtree_nil] using h)
    intro y₁ y₂ hy
    simpa only [prependPath_nil] using hy
  | cons n u ih =>
    cases t with
    | leaf => cases h
    | node f =>
      intro y₁ y₂ hy
      rw [prependPath_cons h y₁, prependPath_cons h y₂] at hy
      have hy' :
          prependPath u (by simpa only [subtree_node_cons] using h) y₁ =
            prependPath u (by simpa only [subtree_node_cons] using h) y₂ := by
        change (⟨n, prependPath u (by simpa only [subtree_node_cons] using h) y₁⟩ :
            Σ k, Leaf (f k)) =
          ⟨n, prependPath u (by simpa only [subtree_node_cons] using h) y₂⟩ at hy
        exact eq_of_heq (Sigma.mk.inj hy).2
      exact ih (by simpa only [subtree_node_cons] using h) hy'

theorem toList_prependPath {t t' : FubiniTree} (u : List ℕ) (h : subtree t u = some t')
    (y : t'.Leaf) : toList (prependPath u h y) = u ++ toList y := by
  induction u generalizing t with
  | nil =>
    obtain rfl : t = t' := Option.some.inj (by simpa only [subtree_nil] using h)
    simp only [prependPath_nil, List.nil_append]
  | cons n u ih =>
    cases t with
    | leaf => cases h
    | node f =>
      rw [prependPath_cons h y, toList_node, List.cons_append]
      exact congrArg (n :: ·) (ih (by simpa only [subtree_node_cons] using h))

lemma prependPath_append_singleton {t : FubiniTree} (u : List ℕ) {g : ℕ → FubiniTree}
    (h : subtree t u = some (.node g)) (i : ℕ) (y : (g i).Leaf) :
    prependPath (u ++ [i]) (by rw [subtree_append, h]; simp) y = prependPath u h ⟨i, y⟩ := by
  induction u generalizing t with
  | nil =>
    obtain rfl : t = .node g := Option.some.inj (by simpa only [subtree_nil] using h)
    have h₁ :
        prependPath (t := .node g) ([] ++ [i]) (by rw [subtree_append, h]; simp) y =
          (⟨i, prependPath (t := g i) [] (rfl : subtree (g i) [] = some (g i)) y⟩ :
            FubiniTree.Leaf (.node g)) := by
      simp only [List.nil_append, prependPath_cons]
      rfl
    have h₂ : prependPath (t := g i) [] (rfl : subtree (g i) [] = some (g i)) y = y :=
      prependPath_nil _ y
    have h₃ : prependPath (t := .node g) [] h (⟨i, y⟩ : FubiniTree.Leaf (.node g)) =
        (⟨i, y⟩ : FubiniTree.Leaf (.node g)) := prependPath_nil h _
    exact h₁.trans ((congrArg (fun z ↦ (⟨i, z⟩ : FubiniTree.Leaf (.node g))) h₂).trans h₃.symm)
  | cons n u ih =>
    cases t with
    | leaf => cases h
    | node f =>
      have hfn : subtree (f n) u = some (.node g) := by
        simpa only [subtree_node_cons] using h
      have hsub₁ : subtree (.node f) ((n :: u) ++ [i]) = some (g i) := by
        rw [subtree_append, h]; simp
      have hsub₂ : subtree (f n) (u ++ [i]) = some (g i) := by
        rw [subtree_append, hfn]; simp
      have hL : prependPath (t := .node f) ((n :: u) ++ [i]) hsub₁ y =
          (⟨n, prependPath (u ++ [i]) hsub₂ y⟩ : FubiniTree.Leaf (.node f)) := by
        simp only [List.cons_append, prependPath_cons]
        rfl
      have hR : prependPath (t := .node f) (n :: u) h (⟨i, y⟩ : FubiniTree.Leaf (.node g)) =
          (⟨n, prependPath u hfn (⟨i, y⟩ : FubiniTree.Leaf (.node g))⟩ :
            FubiniTree.Leaf (.node f)) :=
        prependPath_cons h _
      exact hL.trans
        ((congrArg (fun z ↦ (⟨n, z⟩ : FubiniTree.Leaf (.node f))) (ih hfn)).trans hR.symm)

lemma prependPath_irrel :
    ∀ {t t₁ t₂ : FubiniTree} {u : List ℕ} (h₁ : subtree t u = some t₁)
      (h₂ : subtree t u = some t₂) (ht : t₁ = t₂) (y : t₁.Leaf),
      prependPath u h₁ y = prependPath u h₂ (ht ▸ y)
  | t, t₁, t₂, u, h₁, h₂, ht, y => by subst ht; rfl

/-- The ordinal rank `t.rank : Ordinal.{0}` of a `FubiniTree`, equal to `0` at leaves and
`⨆ n, (f n).rank + 1` at internal nodes. -/
noncomputable def rank : FubiniTree → Ordinal.{0}
  | .leaf => 0
  | .node f => ⨆ n : ℕ, ((f n).rank + 1)

@[simp]
lemma rank_leaf : rank .leaf = 0 :=
  (rfl)

lemma rank_node (f : ℕ → FubiniTree) : rank (.node f) = ⨆ n : ℕ, ((f n).rank + 1) :=
  (rfl)

/-- Every `FubiniTree` has countable ordinal rank (`t.rank < ω₁`). -/
theorem rank_lt_omega1 : ∀ t : FubiniTree, t.rank < (Cardinal.aleph 1 : Cardinal.{0}).ord
  | .leaf => by
    rw [rank_leaf, Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1
  | .node f => by
    have ih : ∀ n : ℕ, (f n).rank.card ≤ Cardinal.aleph0 := fun n ↦ by
      have hlt := Cardinal.lt_ord.mp (rank_lt_omega1 (f n))
      rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
    have hsucc : ∀ n : ℕ, ((f n).rank + 1).card ≤ Cardinal.aleph0 := fun n ↦
      calc
        ((f n).rank + 1).card = (f n).rank.card + 1 := by rw [Ordinal.card_add, Ordinal.card_one]
        _ ≤ Cardinal.aleph0 + 1 := add_le_add (ih n) le_rfl
        _ = Cardinal.aleph0 := Cardinal.aleph0_add_nat 1
    have hcard : (rank (.node f)).card ≤ Cardinal.aleph0 := by
      rw [rank_node]
      exact Ordinal.card_iSup_le (by simp) hsucc
    rw [Cardinal.lt_ord, ← Cardinal.succ_aleph0, Order.lt_succ_iff]
    exact hcard

end FubiniTree

private lemma countable_Iio_of_lt_omega1 {α : Ordinal.{0}}
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) : Countable (Set.Iio α) := by
  have hle : α.card ≤ Cardinal.aleph0 := by
    have hlt := Cardinal.lt_ord.mp hα
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  have hcnt : Countable α.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact hle
  exact Ordinal.ToType.mk.toEquiv.countable_iff.mpr hcnt

private noncomputable def limitCofinalSeq (α : Ordinal.{0}) (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) : ℕ → Ordinal.{0} :=
  let _ : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  let _ : Countable (Set.Iio α) := countable_Iio_of_lt_omega1 hα
  let s : ℕ → Set.Iio α := (exists_surjective_nat (Set.Iio α)).choose
  Nat.rec (s 0).1 fun n a ↦ max (a + 1) (s (n + 1)).1

private lemma limitCofinalSeq_lt {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) (n : ℕ) :
    limitCofinalSeq α hlim hα n < α := by
  let _ : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  let _ : Countable (Set.Iio α) := countable_Iio_of_lt_omega1 hα
  let s : ℕ → Set.Iio α := (exists_surjective_nat (Set.Iio α)).choose
  induction n with
  | zero => exact (s 0).2
  | succ n ih => exact max_lt (hlim.add_one_lt ih) (s (n + 1)).2

private lemma strictMono_limitCofinalSeq {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    StrictMono (limitCofinalSeq α hlim hα) :=
  strictMono_nat_of_lt_succ fun _n ↦
    lt_of_lt_of_le (Order.lt_succ _) (le_max_left _ _)

private lemma exists_le_limitCofinalSeq {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) {β : Ordinal.{0}} (hβ : β < α) :
    ∃ n : ℕ, β ≤ limitCofinalSeq α hlim hα n := by
  let _ : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
  let _ : Countable (Set.Iio α) := countable_Iio_of_lt_omega1 hα
  have hs : Function.Surjective (exists_surjective_nat (Set.Iio α)).choose :=
    (exists_surjective_nat (Set.Iio α)).choose_spec
  obtain ⟨n, hn⟩ := hs ⟨β, hβ⟩
  refine ⟨n, ?_⟩
  cases n with
  | zero => exact le_of_eq (congrArg Subtype.val hn).symm
  | succ k =>
    have hEq : ((exists_surjective_nat (Set.Iio α)).choose (k + 1)).1 = β :=
      congrArg Subtype.val hn
    exact hEq ▸ le_max_right _ _

/-- Canonical `FubiniTree` representing $\mathbf{Fin}^\alpha$ for every countable ordinal
`α < ω₁`: `.leaf` at `0`, uniform `.node` at successors `β + 1`, and `.node` along a strictly
increasing cofinal sequence `limitCofinalSeq α` at countable limits. -/
noncomputable def finAlphaTree : Ordinal.{0} → FubiniTree := by
  classical
  exact WellFoundedLT.fix fun α rec ↦
    if h0 : α = 0 then .leaf
    else if hlim : Order.IsSuccLimit α then
      if hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord then
        .node fun n ↦ rec (limitCofinalSeq α hlim hα n) (limitCofinalSeq_lt hlim hα n)
      else .leaf
    else .node fun _ ↦ rec (Ordinal.pred α) (Ordinal.pred_lt_iff_not_isSuccPrelimit.mpr
      (fun hpre ↦ hlim (Ordinal.isSuccLimit_iff.mpr ⟨h0, hpre⟩)))

@[simp]
lemma finAlphaTree_zero : finAlphaTree 0 = .leaf := by
  rw [finAlphaTree, WellFoundedLT.fix_eq]
  simp

lemma finAlphaTree_succ_of_ne_zero {α : Ordinal.{0}} (h0 : α ≠ 0) (hlim : ¬ Order.IsSuccLimit α) :
    finAlphaTree α = .node fun _ ↦ finAlphaTree (Ordinal.pred α) := by
  rw [finAlphaTree, WellFoundedLT.fix_eq]
  simp [h0, hlim]

@[simp]
lemma finAlphaTree_add_one (β : Ordinal.{0}) :
    finAlphaTree (β + 1) = .node fun _ ↦ finAlphaTree β := by
  have h0 : β + 1 ≠ 0 := by positivity
  have hlim : ¬ Order.IsSuccLimit (β + 1) := by
    rw [← Order.succ_eq_add_one]
    exact Order.not_isSuccLimit_succ β
  simpa [Ordinal.pred_add_one] using finAlphaTree_succ_of_ne_zero h0 hlim

private lemma finAlphaTree_limit {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    finAlphaTree α = .node fun n ↦ finAlphaTree (limitCofinalSeq α hlim hα n) := by
  rw [finAlphaTree, WellFoundedLT.fix_eq]
  simp only [hlim.ne_zero, ↓reduceDIte, hlim, hα]

/-- At any countable limit ordinal `α < ω₁`, `finAlphaTree α` branches over a strictly increasing
cofinal sequence below `α`. -/
theorem finAlphaTree_node_of_isSuccLimit {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    ∃ seq : ℕ → Ordinal.{0}, StrictMono seq ∧ (∀ n, seq n < α) ∧
      (∀ β < α, ∃ n, β ≤ seq n) ∧ finAlphaTree α = .node fun n ↦ finAlphaTree (seq n) :=
  ⟨limitCofinalSeq α hlim hα, strictMono_limitCofinalSeq hlim hα,
    limitCofinalSeq_lt hlim hα, fun _ hβ ↦ exists_le_limitCofinalSeq hlim hα hβ,
    finAlphaTree_limit hlim hα⟩

/-- For every `α < ω₁`, `finAlphaTree α` has ordinal rank equal to `α`. -/
theorem rank_finAlphaTree {α : Ordinal.{0}} (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    (finAlphaTree α).rank = α := by
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    rcases eq_or_ne α 0 with rfl | h0
    · simp
    · by_cases hlim : Order.IsSuccLimit α
      · rw [finAlphaTree_limit hlim hα, FubiniTree.rank_node]
        have hseq_rank : ∀ n : ℕ, (finAlphaTree (limitCofinalSeq α hlim hα n)).rank =
            limitCofinalSeq α hlim hα n := fun n ↦
          ih _ (limitCofinalSeq_lt hlim hα n) ((limitCofinalSeq_lt hlim hα n).trans hα)
        simp_rw [hseq_rank]
        refine le_antisymm
          (Ordinal.iSup_le fun n ↦ (hlim.add_one_lt (limitCofinalSeq_lt hlim hα n)).le) ?_
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_le_limitCofinalSeq hlim hα hlt
        exact (lt_of_le_of_lt hn (Order.lt_succ _)).not_ge (Ordinal.le_iSup _ n)
      · rw [finAlphaTree_succ_of_ne_zero h0 hlim, FubiniTree.rank_node]
        have hpred_lt : Ordinal.pred α < α :=
          Ordinal.pred_lt_iff_not_isSuccPrelimit.mpr
            fun hpre ↦ hlim (Ordinal.isSuccLimit_iff.mpr ⟨h0, hpre⟩)
        have hpred_rank : (finAlphaTree (Ordinal.pred α)).rank = Ordinal.pred α :=
          ih _ hpred_lt (hpred_lt.trans hα)
        simp_rw [hpred_rank]
        have hEq : (⨆ _ : ℕ, Ordinal.pred α + 1) = Ordinal.pred α + 1 :=
          le_antisymm (Ordinal.iSup_le fun _ ↦ le_rfl) (Ordinal.le_iSup _ 0)
        rw [hEq, ← Order.succ_eq_add_one]
        exact Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.mpr
          fun hpre ↦ hlim (Ordinal.isSuccLimit_iff.mpr ⟨h0, hpre⟩)

theorem finAlphaTree_ne_leaf_of_pos {α : Ordinal.{0}} (h0 : 0 < α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) : finAlphaTree α ≠ .leaf := by
  intro hEq
  have hr := rank_finAlphaTree hα
  rw [hEq, FubiniTree.rank_leaf] at hr
  exact h0.ne hr

/-- Base countable space supporting `finAlphaIdeal α` ($\mathbf{Fin}^\alpha$). -/
abbrev FinAlphaSpace (α : Ordinal.{0}) : Type :=
  (finAlphaTree α).Leaf

/-- The **iterated Fubini ideal** $\mathbf{Fin}^\alpha$ (`finAlphaIdeal α`) on `FinAlphaSpace α`
for countable ordinals `α < ω₁`. -/
noncomputable def finAlphaIdeal (α : Ordinal.{0}) : SetIdeal (FinAlphaSpace α) :=
  (finAlphaTree α).ideal

lemma finAlphaIdeal_def (α : Ordinal.{0}) : finAlphaIdeal α = (finAlphaTree α).ideal :=
  (rfl)

/-- For every `0 < α < ω₁`, `finAlphaIdeal α` is a free ideal (`Set.IsFreeIdeal`). -/
theorem isFreeIdeal_finAlphaIdeal {α : Ordinal.{0}} (h0 : 0 < α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Set.IsFreeIdeal (finAlphaIdeal α : Set (Set (FinAlphaSpace α))) :=
  FubiniTree.isFreeIdeal (finAlphaTree_ne_leaf_of_pos h0 hα)

private lemma finAlphaTree_one_eq : finAlphaTree 1 = .node fun _ ↦ .leaf := by
  rw [show (1 : Ordinal.{0}) = 0 + 1 by simp, finAlphaTree_add_one, finAlphaTree_zero]

private lemma finAlphaTree_two_eq : finAlphaTree 2 = .node fun _ ↦ .node fun _ ↦ .leaf := by
  rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, finAlphaTree_add_one, finAlphaTree_one_eq]

/-- Canonical equivalence identifying `FinAlphaSpace 1` with `ℕ`. -/
noncomputable def finAlphaSpaceOneEquiv : FinAlphaSpace 1 ≃ ℕ :=
  (FubiniTree.leafEquivOfEq finAlphaTree_one_eq).trans
    ⟨fun p ↦ p.1, fun n ↦ ⟨n, ()⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Under `finAlphaSpaceOneEquiv`, `finAlphaIdeal 1` coincides with the Fréchet ideal
`finSetIdeal` ($\mathbf{Fin}^1 \cong \mathrm{Fin}$). -/
theorem mem_finAlphaIdeal_one_iff {A : Set (FinAlphaSpace 1)} :
    A ∈ finAlphaIdeal 1 ↔ (finAlphaSpaceOneEquiv '' A) ∈ finSetIdeal := by
  rw [finAlphaIdeal_def, FubiniTree.mem_ideal_iff_of_eq finAlphaTree_one_eq,
    FubiniTree.mem_ideal_node_iff, mem_finSetIdeal_iff]
  have hEq :
      {n : ℕ |
        {x : FubiniTree.Leaf .leaf |
          ⟨n, x⟩ ∈ FubiniTree.leafEquivOfEq finAlphaTree_one_eq '' A} ∉ FubiniTree.ideal .leaf} =
      finAlphaSpaceOneEquiv '' A := by
    ext n
    simp only [Set.mem_ofPred_eq, FubiniTree.mem_ideal_leaf_iff, ← Set.nonempty_iff_ne_empty,
      Set.mem_image, finAlphaSpaceOneEquiv, Equiv.trans_apply]
    exact ⟨fun ⟨_, a, ha, haEq⟩ ↦ ⟨a, ha, congrArg Sigma.fst haEq⟩,
      fun ⟨a, ha, haEq⟩ ↦ ⟨(), a, ha, Sigma.ext haEq (heq_of_eq (Subsingleton.elim _ ()))⟩⟩
  rw [hEq]

/-- Canonical equivalence identifying `FinAlphaSpace 2` with `ℕ × ℕ`. -/
noncomputable def finAlphaSpaceTwoEquiv : FinAlphaSpace 2 ≃ ℕ × ℕ :=
  (FubiniTree.leafEquivOfEq finAlphaTree_two_eq).trans
    ⟨fun p ↦ (p.1, p.2.1), fun q ↦ ⟨q.1, ⟨q.2, ()⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Under `finAlphaSpaceTwoEquiv`, `finAlphaIdeal 2` coincides with
`fubiniProdIdeal finSetIdeal finSetIdeal`
($\mathbf{Fin}^2 \cong \mathrm{Fin} \otimes \mathrm{Fin}$). -/
theorem mem_finAlphaIdeal_two_iff {A : Set (FinAlphaSpace 2)} :
    A ∈ finAlphaIdeal 2 ↔
      (finAlphaSpaceTwoEquiv '' A) ∈ fubiniProdIdeal finSetIdeal finSetIdeal := by
  rw [finAlphaIdeal_def, FubiniTree.mem_ideal_iff_of_eq finAlphaTree_two_eq,
    FubiniTree.mem_ideal_node_iff, mem_fubiniProdIdeal_iff]
  simp only [FubiniTree.mem_ideal_node_iff, mem_finSetIdeal_iff]
  have hEq :
      {n : ℕ |
        ¬ {m : ℕ |
          {x : FubiniTree.Leaf .leaf |
            ⟨m, x⟩ ∈ {y | ⟨n, y⟩ ∈ FubiniTree.leafEquivOfEq finAlphaTree_two_eq '' A}} ∉
            FubiniTree.ideal .leaf}.Finite} =
      {n : ℕ | ¬ {m : ℕ | (n, m) ∈ finAlphaSpaceTwoEquiv '' A}.Finite} := by
    ext n
    simp only [Set.mem_ofPred_eq, FubiniTree.mem_ideal_leaf_iff, ← Set.nonempty_iff_ne_empty,
      Set.mem_image, finAlphaSpaceTwoEquiv, Equiv.trans_apply]
    refine not_congr (iff_of_eq (congrArg Set.Finite (Set.ext fun m ↦ ?_)))
    constructor
    · rintro ⟨_, a, ha, haEq⟩
      obtain ⟨rfl, hy⟩ := Sigma.mk.inj haEq
      obtain ⟨rfl, _⟩ := Sigma.mk.inj (eq_of_heq hy)
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, haEq⟩
      obtain ⟨hn, hm⟩ := Prod.mk.inj haEq
      exact ⟨(), a, ha,
        Sigma.ext hn (heq_of_eq (Sigma.ext hm (heq_of_eq (Subsingleton.elim _ ()))))⟩
  rw [hEq]

/-! ### 3. Joint non-vacuity: existence of Dedekind-infinite `ℐ`-MAD families -/

/-- General existence criterion: if a `SetIdeal S` admits a sequence `A : ℕ → Set S` of
`ℐ`-positive sets with pairwise `ℐ`-small intersections, then there exists a Dedekind-infinite
`ℐ`-MAD family on `S`. -/
theorem exists_isIdealMadFamily_of_seq {S : Type*} (ℐ : SetIdeal S) (A : ℕ → Set S)
    (hPos : ∀ n : ℕ, A n ∉ ℐ) (hAD : Pairwise fun m n : ℕ ↦ A m ∩ A n ∈ ℐ) :
    ∃ 𝒜 : Set (S → Bool), IsDedekindInfinite 𝒜 ∧ IsIdealMadFamily ℐ 𝒜 := by
  have hIdealAD : Set.IsIdealAD (ℐ : Set (Set S)) (Set.range A) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hPos n
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      exact hAD (fun hmn ↦ hne (congrArg A hmn))
  obtain ⟨ℳ, hℳ, hsub⟩ := hIdealAD.exists_subset_isMaximalIdealAD
  have hA_inj : Function.Injective A := fun m n hEq ↦ by
    by_contra hne
    exact hPos m (by simpa [hEq] using hAD hne)
  have hℳ_inf : ℳ.Infinite := (Set.infinite_range_of_injective hA_inj).mono hsub
  let 𝒜 : Set (S → Bool) := boolToSet ⁻¹' ℳ
  have himg : boolToSet '' 𝒜 = ℳ := by
    ext T
    exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx,
      fun hT ↦ ⟨setToBool T, by simpa [𝒜] using hT, boolToSet_setToBool T⟩⟩
  have h𝒜_inf : 𝒜.Infinite := by
    rw [← Set.infinite_image_iff boolToSet_injective.injOn, himg]
    exact hℳ_inf
  have hMad : IsIdealMadFamily ℐ 𝒜 :=
    isIdealMadFamily_iff_isMaximalIdealAD.mpr ⟨h𝒜_inf, himg ▸ hℳ⟩
  exact ⟨𝒜, hMad.isDedekindInfinite, hMad⟩

/-- Every non-leaf `FubiniTree` admits a Dedekind-infinite `t.ideal`-MAD family. -/
theorem exists_isIdealMadFamily_fubiniTree {t : FubiniTree} (ht : t ≠ .leaf) :
    ∃ 𝒜 : Set (t.Leaf → Bool), IsDedekindInfinite 𝒜 ∧ IsIdealMadFamily t.ideal 𝒜 := by
  cases t with
  | leaf => exact absurd rfl ht
  | node f =>
    let A : ℕ → Set (FubiniTree.Leaf (.node f)) :=
      fun k ↦ {p | ∃ m : ℕ, p.1 = Nat.pair k m}
    refine exists_isIdealMadFamily_of_seq (FubiniTree.ideal (.node f)) A (fun k hk ↦ ?_)
      fun k₁ k₂ hne ↦ ?_
    · rw [FubiniTree.mem_ideal_node_iff] at hk
      have hinj : Function.Injective (Nat.pair k) := fun _ _ h ↦ by
        have hEq := congrArg Nat.unpair h
        simp only [Nat.unpair_pair, Prod.mk.injEq, true_and] at hEq
        exact hEq
      have hsub : Set.range (Nat.pair k) ⊆
          {n : ℕ | {x : FubiniTree.Leaf (f n) | ⟨n, x⟩ ∈ A k} ∉ (f n).ideal} := by
        rintro _ ⟨m, rfl⟩
        have hEq : {x : FubiniTree.Leaf (f (Nat.pair k m)) | ⟨Nat.pair k m, x⟩ ∈ A k} =
            Set.univ := Set.eq_univ_of_forall fun _ ↦ ⟨m, rfl⟩
        rw [Set.mem_ofPred_eq, hEq]
        exact (f _).ideal.univ_notMem
      exact (Set.infinite_range_of_injective hinj).mono hsub hk
    · have hempty : A k₁ ∩ A k₂ = ∅ := by
        ext p
        simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
        have hEq := congrArg Nat.unpair (hm₁.symm.trans hm₂)
        simp only [Nat.unpair_pair, Prod.mk.injEq] at hEq
        exact hne hEq.1
      dsimp only
      rw [hempty]
      exact (FubiniTree.ideal (.node f)).empty_mem

/-- Every `0 < α < ω₁` admits a Dedekind-infinite `finAlphaIdeal α`-MAD family. -/
theorem exists_isIdealMadFamily_finAlphaIdeal {α : Ordinal.{0}} (h0 : 0 < α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    ∃ 𝒜 : Set (FinAlphaSpace α → Bool),
      IsDedekindInfinite 𝒜 ∧ IsIdealMadFamily (finAlphaIdeal α) 𝒜 :=
  exists_isIdealMadFamily_fubiniTree (finAlphaTree_ne_leaf_of_pos h0 hα)

/-- Joint non-vacuity check: `edIdeal` admits a Dedekind-infinite `edIdeal`-MAD family. -/
theorem exists_isIdealMadFamily_edIdeal :
    ∃ 𝒜 : Set (ℕ × ℕ → Bool), IsDedekindInfinite 𝒜 ∧ IsIdealMadFamily edIdeal 𝒜 := by
  let A : ℕ → Set (ℕ × ℕ) := fun k ↦ {p | ∃ m : ℕ, p.2 = (2 * m + 1) * 2 ^ k}
  refine exists_isIdealMadFamily_of_seq edIdeal A (fun k hk ↦ ?_) fun k₁ k₂ hne ↦ ?_
  · obtain ⟨M, _, hMK⟩ := mem_edIdeal_iff.mp hk
    have hinj : Function.Injective (fun m : ℕ ↦ (2 * m + 1) * 2 ^ k) := fun m₁ m₂ h ↦ by
      have h' := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) k) h
      omega
    exact (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩) (hMK M le_rfl).1
  · have hempty : A k₁ ∩ A k₂ = ∅ := by
      ext p
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
      have hst := congrArg (Prod.snd ∘ stripTwos) (hm₁.symm.trans hm₂)
      simp only [Function.comp_apply, stripTwos_mul_two_pow] at hst
      exact hne hst
    dsimp only
    rw [hempty]
    exact edIdeal.empty_mem

/-- Joint non-vacuity check: `edFinIdeal` admits a Dedekind-infinite `edFinIdeal`-MAD family. -/
theorem exists_isIdealMadFamily_edFinIdeal :
    ∃ 𝒜 : Set (UnderDiag → Bool), IsDedekindInfinite 𝒜 ∧ IsIdealMadFamily edFinIdeal 𝒜 := by
  let A : ℕ → Set UnderDiag := fun k ↦ {p | ∃ m : ℕ, p.1.2 = (2 * m + 1) * 2 ^ k}
  refine exists_isIdealMadFamily_of_seq edFinIdeal A (fun k hk ↦ ?_) fun k₁ k₂ hne ↦ ?_
  · obtain ⟨K, hK⟩ := mem_edFinIdeal_iff.mp hk
    let i := (2 * K + 1) * 2 ^ k
    let f : Fin (K + 1) → ℕ := fun m ↦ (2 * m.1 + 1) * 2 ^ k
    have hfinj : Function.Injective f := fun m₁ m₂ h ↦ Fin.ext (by
      have h' := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) k) h
      omega)
    have hle_card : K + 1 ≤ {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ A k}.ncard := by
      rw [← Nat.card_fin (K + 1), ← Set.ncard_range_of_injective hfinj]
      refine Set.ncard_le_ncard ?_ (finite_fiber_underDiag (A k) i)
      rintro _ ⟨m, rfl⟩
      have hle : f m ≤ i := Nat.mul_le_mul_right (2 ^ k) (by have := m.isLt; omega)
      exact ⟨hle, m.1, rfl⟩
    exact absurd (hle_card.trans (hK i)) (by omega)
  · have hempty : A k₁ ∩ A k₂ = ∅ := by
      ext p
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
      have hst := congrArg (Prod.snd ∘ stripTwos) (hm₁.symm.trans hm₂)
      simp only [Function.comp_apply, stripTwos_mul_two_pow] at hst
      exact hne hst
    dsimp only
    rw [hempty]
    exact edFinIdeal.empty_mem

attribute [nolint defsWithUnderscore]
  FinAlphaSpace FubiniTree.Leaf FubiniTree.ideal FubiniTree.leafEquivOfEq FubiniTree.leafMaxCoord
  FubiniTree.prependPath FubiniTree.rank FubiniTree.subtree FubiniTree.subtreeAux FubiniTree.toList
  binCode binDecode binListEquiv finAlphaIdeal finAlphaSpaceOneEquiv finAlphaSpaceTwoEquiv
  finAlphaTree fubiniProdIdeal fubiniSumIdeal zeroSetIdeal

end Papers.arxiv_2510_17399
