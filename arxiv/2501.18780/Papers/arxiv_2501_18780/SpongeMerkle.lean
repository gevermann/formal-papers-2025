module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nojan Sheybani, Tengkai Gong, Anees Ahmed,
   Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar, "Gotta Hash 'Em All! Speeding Up Hash
   Functions for Zero-Knowledge Proof Applications", arXiv:2501.18780,
   https://arxiv.org/abs/2501.18780. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2501_18780.Permutations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Sponge Construction and Merkle Tree Integration

Formalizes the finite-field sponge framework (`Section 5.4`, `main.tex:368-377`; `Section 5.5`,
`main.tex:379-403`) and Merkle tree membership proofs (`Section 2.3`, `main.tex:146-161`) from
`arXiv:2501.18780`, directly reusing upstream `Cslib.Crypto.Sponge`
(`CslibFrontier.Crypto.Primitives.Hash.Sponge`) and `Cslib.Crypto.merkleRoot` / `merklePath` /
`merkleVerify` / `MerklePositionBinding`
(`CslibFrontier.Crypto.Computational.MerkleTree.Binding`).

## Main definitions

* `Papers.arxiv_2501_18780.stateSplitEquiv`, `Papers.arxiv_2501_18780.fieldSpongePerm`:
  splits `(Fin (r + c) → ZMod p)` into rate `Fin r → ZMod p` and capacity `Fin c → ZMod p`.
* `Papers.arxiv_2501_18780.fieldSpongeHash`: finite-field sponge hash built directly on
  `Cslib.Crypto.Sponge.hashBlocks`.
* `Papers.arxiv_2501_18780.rescuePrimeSponge`, `Papers.arxiv_2501_18780.griffinSponge`,
  `Papers.arxiv_2501_18780.rcSponge`: state-size-3 (`r = 2, c = 1`) sponge instantiations of
  the three `HashEmAll` permutations (`main.tex:381-382`).
* `Papers.arxiv_2501_18780.spongeCompress`: 2-to-1 finite-field compression function from a
  state-size-3 sponge permutation.
* `Papers.arxiv_2501_18780.fieldMerkleRoot`, `Papers.arxiv_2501_18780.fieldMerklePath`,
  `Papers.arxiv_2501_18780.fieldMerkleRootOfPath`: depth-`d` binary Merkle tree over `2 ^ d`
  leaves (`Section 2.3`, `main.tex:148-157`).

## Main results

* `Papers.arxiv_2501_18780.fieldSponge_badEvent_of_hash_eq`: collision reduction to Sponge
  bad events E1/E2/E3 via `Cslib.Crypto.Sponge.badEvent_of_out_eq`.
* `Papers.arxiv_2501_18780.fieldSponge_capacity_collision_extends`: capacity collision
  extension via `Cslib.Crypto.Sponge.absorb_eq_of_capacity_eq`.
* `Papers.arxiv_2501_18780.merklePath_length_eq_clog`,
  `Papers.arxiv_2501_18780.merkle_membership_completeness`,
  `Papers.arxiv_2501_18780.merkle_collision_of_verify`,
  `Papers.arxiv_2501_18780.merkle_position_binding_of_hashFamily`: 1:1 upstream recalls from
  `CslibFrontier.Crypto.Computational.MerkleTree.Binding`.
* `Papers.arxiv_2501_18780.fieldMerkleRootOfPath_completeness`,
  `Papers.arxiv_2501_18780.fieldMerkle_collision_of_verify`,
  `Papers.arxiv_2501_18780.fieldMerkle_sponge_badEvent_of_verify`: completeness and
  end-to-end collision reduction for depth-`d` finite-field Merkle trees instantiated with
  `HashEmAll` sponge permutations.
-/

public section

namespace Papers.arxiv_2501_18780

/-! ### Finite-Field Sponge Construction (`Section 5.4`, `main.tex:368-377`) -/

/-- Equivalence splitting a finite-field permutation state `Fin (r + c) → ZMod p` into a
rate component `Fin r → ZMod p` and a capacity component `Fin c → ZMod p`. -/
def stateSplitEquiv (p r c : ℕ) :
    (Fin (r + c) → ZMod p) ≃ (Fin r → ZMod p) × (Fin c → ZMod p) where
  toFun s := (fun i => s (Fin.castAdd c i), fun j => s (Fin.natAdd r j))
  invFun rc := Fin.addCases rc.1 rc.2
  left_inv s := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp
    · simp
  right_inv rc := by
    rcases rc with ⟨rPart, cPart⟩
    ext i <;> simp

/-- Conjugates a finite-field permutation `P : Equiv.Perm (Fin (r + c) → ZMod p)` into a
rate/capacity permutation compatible with `Cslib.Crypto.Sponge`. -/
def fieldSpongePerm {p r c : ℕ} (P : Equiv.Perm (Fin (r + c) → ZMod p)) :
    Equiv.Perm ((Fin r → ZMod p) × (Fin c → ZMod p)) :=
  ((stateSplitEquiv p r c).symm.trans P).trans (stateSplitEquiv p r c)

/-- Finite-field sponge hash instantiating `Cslib.Crypto.Sponge.hashBlocks` with rate
`Fin r → ZMod p`, capacity `Fin c → ZMod p`, and rate-projection output map `Prod.fst`
(`Section 5.4`, `main.tex:368-377`). -/
def fieldSpongeHash {p r c : ℕ} (P : Equiv.Perm (Fin (r + c) → ZMod p)) (k : ℕ)
    (ms : List (Fin r → ZMod p)) : List (Fin r → ZMod p) :=
  Cslib.Crypto.Sponge.hashBlocks (fieldSpongePerm P) Prod.fst k ms

/-- `RescuePrime` sponge hash at `HashEmAll`'s state size `m = 3` (`r = 2, c = 1`,
`main.tex:170, 381-382`). -/
noncomputable def rescuePrimeSponge {p nr : ℕ} [Fact p.Prime]
    (P : RescuePrimeParams p 3 nr) (k : ℕ) (ms : List (Fin 2 → ZMod p)) :
    List (Fin 2 → ZMod p) :=
  fieldSpongeHash (r := 2) (c := 1) (rescuePrimePerm P) k ms

/-- `Griffin` sponge hash at `HashEmAll`'s state size `m = 3` (`r = 2, c = 1`,
`main.tex:170, 381-382`). -/
noncomputable def griffinSponge {p nr : ℕ} [Fact p.Prime]
    (P : GriffinParams p 3 nr) (k : ℕ) (ms : List (Fin 2 → ZMod p)) :
    List (Fin 2 → ZMod p) :=
  fieldSpongeHash (r := 2) (c := 1) (griffinPerm P) k ms

/-- `Reinforced Concrete` sponge hash at state size `m = 3` (`r = 2, c = 1`,
`main.tex:170, 260, 381-382`). -/
noncomputable def rcSponge {p : ℕ} [Fact p.Prime]
    (P : ReinforcedConcreteParams p) (k : ℕ) (ms : List (Fin 2 → ZMod p)) :
    List (Fin 2 → ZMod p) :=
  fieldSpongeHash (r := 2) (c := 1) (rcPerm P) k ms

/-- Output length of `fieldSpongeHash`: squeezing `k` blocks produces exactly `k` rate blocks. -/
theorem fieldSpongeHash_length {p r c : ℕ} (P : Equiv.Perm (Fin (r + c) → ZMod p)) (k : ℕ)
    (ms : List (Fin r → ZMod p)) : (fieldSpongeHash P k ms).length = k :=
  Cslib.Crypto.Sponge.length_squeeze _ _ k _

/-- Prefix consistency of `fieldSpongeHash`: squeezing more output blocks preserves all earlier
blocks (`Cslib.Crypto.Sponge.take_hashBlocks`). -/
theorem fieldSpongeHash_take {p r c : ℕ} (P : Equiv.Perm (Fin (r + c) → ZMod p))
    {m n : ℕ} (h : m ≤ n) (ms : List (Fin r → ZMod p)) :
    (fieldSpongeHash P n ms).take m = fieldSpongeHash P m ms :=
  Cslib.Crypto.Sponge.take_hashBlocks (fieldSpongePerm P) Prod.fst h ms

/-- **Sponge collision reduction** (`main.tex:369`, via `Cslib.Crypto.Sponge.badEvent_of_out_eq`):
any collision between distinct nonempty message-block sequences under a finite-field sponge
triggers one of the three Sponge bad events (output collision E1, zero-capacity hit E2, or
inner capacity collision E3) among the permutation inputs evaluated during absorption. -/
theorem fieldSponge_badEvent_of_hash_eq {p r c : ℕ} (P : Equiv.Perm (Fin (r + c) → ZMod p))
    (k : ℕ) {ms ms' : List (Fin r → ZMod p)} (hms : ms ≠ []) (hms' : ms' ≠ []) (hne : ms ≠ ms')
    (h : fieldSpongeHash P (k + 1) ms = fieldSpongeHash P (k + 1) ms') :
    Cslib.Crypto.Sponge.ImageCollision (fieldSpongePerm P) Prod.fst
        (fun x => Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms x ∨
          Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms' x) ∨
      Cslib.Crypto.Sponge.ZeroCapacity (fieldSpongePerm P)
        (fun x => Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms x ∨
          Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms' x) ∨
      Cslib.Crypto.Sponge.ImageCollision (fieldSpongePerm P) Prod.snd
        (fun x => Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms x ∨
          Cslib.Crypto.Sponge.IsInput (fieldSpongePerm P) ms' x) := by
  have hout :
      (Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) ms).1 =
        (Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) ms').1 := by
    have hhead := congrArg List.head? h
    simpa [fieldSpongeHash, Cslib.Crypto.Sponge.hashBlocks_succ] using hhead
  exact Cslib.Crypto.Sponge.badEvent_of_out_eq (fieldSpongePerm P) Prod.fst hms hms' hne hout

/-- **Capacity-collision extension** (`Cslib.Crypto.Sponge.absorb_eq_of_capacity_eq`): if two
message-block prefixes reach states with equal capacity, appending any block `m` and its
rate-corrected counterpart yields identical absorbed states and equal sponge hashes. -/
theorem fieldSponge_capacity_collision_extends {p r c : ℕ}
    (P : Equiv.Perm (Fin (r + c) → ZMod p)) {a a' : List (Fin r → ZMod p)}
    (hcap : (Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) a).2 =
      (Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) a').2)
    (m : Fin r → ZMod p) (s : List (Fin r → ZMod p)) (k : ℕ) :
    fieldSpongeHash P k (a ++ m :: s) =
      fieldSpongeHash P k
        (a' ++ (-(Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) a').1 +
          ((Cslib.Crypto.Sponge.absorb (fieldSpongePerm P) a).1 + m)) :: s) := by
  unfold fieldSpongeHash Cslib.Crypto.Sponge.hashBlocks
  rw [Cslib.Crypto.Sponge.absorb_eq_of_capacity_eq (fieldSpongePerm P) hcap m s]

/-- 2-to-1 finite-field compression function built from a state-size-3 (`r = 2, c = 1`) sponge
permutation `P`: absorbs the pair `(a, b)` into the zero state and outputs the first rate
element. -/
def spongeCompress {p : ℕ} (P : Equiv.Perm (Fin 3 → ZMod p)) (a b : ZMod p) : ZMod p :=
  (Cslib.Crypto.Sponge.absorb (fieldSpongePerm (r := 2) (c := 1) P) [![a, b]]).1 0

/-- Direct single-permutation evaluation formula for `spongeCompress`:
`spongeCompress P a b = P ![a, b, 0] 0` (`main.tex:430`). -/
theorem spongeCompress_eq {p : ℕ} (P : Equiv.Perm (Fin 3 → ZMod p)) (a b : ZMod p) :
    spongeCompress P a b = P ![a, b, 0] 0 := by
  unfold spongeCompress Cslib.Crypto.Sponge.absorb Cslib.Crypto.Sponge.absorbStep
    fieldSpongePerm stateSplitEquiv
  simp only [List.foldl_cons, List.foldl_nil, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk, Prod.fst_zero, Prod.snd_zero, zero_add]
  have hvec :
      Fin.addCases (m := 2) (n := 1) (motive := fun _ => ZMod p)
        (![a, b] : Fin 2 → ZMod p) (0 : Fin 1 → ZMod p) = ![a, b, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]
  rfl

/-- Any collision in `spongeCompress P` yields an explicit Sponge `ImageCollision` on
`fieldSpongePerm P` with output projection `fun s => s.1 0`. -/
theorem spongeCompress_collision_imageCollision {p : ℕ} (P : Equiv.Perm (Fin 3 → ZMod p))
    {a₁ b₁ a₂ b₂ : ZMod p} (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hcol : spongeCompress P a₁ b₁ = spongeCompress P a₂ b₂) :
    Cslib.Crypto.Sponge.ImageCollision (fieldSpongePerm (r := 2) (c := 1) P)
      (fun s => s.1 0)
      (fun x => Cslib.Crypto.Sponge.IsInput (fieldSpongePerm (r := 2) (c := 1) P) [![a₁, b₁]] x ∨
        Cslib.Crypto.Sponge.IsInput (fieldSpongePerm (r := 2) (c := 1) P) [![a₂, b₂]] x) := by
  refine ⟨(![a₁, b₁], 0), (![a₂, b₂], 0), ?_, ?_, ?_, ?_⟩
  · left
    exact ⟨[], ![a₁, b₁], [], rfl, by simp [Cslib.Crypto.Sponge.absorb]⟩
  · right
    exact ⟨[], ![a₂, b₂], [], rfl, by simp [Cslib.Crypto.Sponge.absorb]⟩
  · intro heq
    have hfst := congrArg Prod.fst heq
    exact hne (Prod.ext (congrFun hfst 0) (congrFun hfst 1))
  · simpa [spongeCompress, Cslib.Crypto.Sponge.absorb, Cslib.Crypto.Sponge.absorbStep] using hcol

/-! ### Upstream Merkle Tree Guarantees (`Section 2.3`, `main.tex:146-161`) -/

/-- Exact logarithmic Merkle membership-proof length (`main.tex:156`, 1:1 recall of
`Cslib.Crypto.length_merklePath`). -/
theorem merklePath_length_eq_clog (H : List Bool → List Bool → List Bool) (k : List Bool)
    (leaves : List (List Bool)) (i : ℕ) :
    (Cslib.Crypto.merklePath H k leaves i).length = Nat.clog 2 leaves.length :=
  Cslib.Crypto.length_merklePath (H := H) (k := k) leaves i

/-- Completeness of Merkle tree membership proofs (`main.tex:156`, 1:1 recall of
`Cslib.Crypto.merkleVerify_merklePath`). -/
theorem merkle_membership_completeness (H : List Bool → List Bool → List Bool) (k : List Bool)
    {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ) (leaves : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    Cslib.Crypto.merkleVerify H k (Nat.clog 2 leaves.length)
      (Cslib.Crypto.merkleRoot H k leaves) i (leaves.getD i [])
      (Cslib.Crypto.merklePath H k leaves i) = true :=
  Cslib.Crypto.merkleVerify_merklePath (H := H) (k := k) hlen leaves hi

/-- Collision extraction from conflicting Merkle membership proofs (`main.tex:156`, 1:1 recall
of `Cslib.Crypto.isCollision_of_merkleVerify`). -/
theorem merkle_collision_of_verify (H : List Bool → List Bool → List Bool) (k : List Bool)
    {d : ℕ} {root : List Bool} {i : ℕ} {leaf₁ leaf₂ : List Bool}
    {path₁ path₂ : List (List Bool)}
    (h₁ : Cslib.Crypto.merkleVerify H k d root i leaf₁ path₁ = true)
    (h₂ : Cslib.Crypto.merkleVerify H k d root i leaf₂ path₂ = true)
    (hne : leaf₁ ≠ leaf₂) (n : ℕ) :
    Cslib.Crypto.isCollision H (fun _ _ => true) n k
      (Cslib.Crypto.extractMerkleCollision H k leaf₁ leaf₂ i path₁ path₂).1
      (Cslib.Crypto.extractMerkleCollision H k leaf₁ leaf₂ i path₁ path₂).2 = true :=
  Cslib.Crypto.isCollision_of_merkleVerify (H := H) (k := k) h₁ h₂ hne n

/-- Computational position binding of Merkle trees from any collision-resistant hash family
(`main.tex:156`, 1:1 recall of `Cslib.Crypto.merklePositionBinding_of_hashFamily`). -/
theorem merkle_position_binding_of_hashFamily {H : List Bool → List Bool → List Bool}
    (hH : Cslib.Crypto.HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    Cslib.Crypto.MerklePositionBinding H leafSpace :=
  Cslib.Crypto.merklePositionBinding_of_hashFamily hH leafSpace

/-! ### Finite-Field Binary Merkle Tree over `HashEmAll` Sponge Hashes (`main.tex:148-157`) -/

/-- Root hash of a full binary Merkle tree of depth `d` (`2 ^ d` leaves indexed by
`Fin d → Bool`) using a 2-to-1 compression function `H : α → α → α`. -/
def fieldMerkleRoot {α : Type*} (H : α → α → α) :
    {d : ℕ} → ((Fin d → Bool) → α) → α
  | 0, leaves => leaves Fin.elim0
  | _ + 1, leaves =>
    H (fieldMerkleRoot H (fun p => leaves (Fin.cons false p)))
      (fieldMerkleRoot H (fun p => leaves (Fin.cons true p)))

/-- Sibling authentication path of length `d` for leaf index `idx : Fin d → Bool` in a full
binary Merkle tree of depth `d` (`main.tex:151, 156`). -/
def fieldMerklePath {α : Type*} (H : α → α → α) :
    {d : ℕ} → ((Fin d → Bool) → α) → (Fin d → Bool) → (Fin d → α)
  | 0, _, _ => Fin.elim0
  | _ + 1, leaves, idx =>
    Fin.cons
      (if idx 0 then fieldMerkleRoot H (fun p => leaves (Fin.cons false p))
       else fieldMerkleRoot H (fun p => leaves (Fin.cons true p)))
      (fieldMerklePath H (fun p => leaves (Fin.cons (idx 0) p)) (Fin.tail idx))

/-- Recomputes the Merkle root from a target leaf `leaf`, its bit-index `idx : Fin d → Bool`,
and its `d` sibling hashes `path : Fin d → α` (requiring exactly `d` invocations of `H`,
`main.tex:156`). -/
def fieldMerkleRootOfPath {α : Type*} (H : α → α → α) :
    {d : ℕ} → α → (Fin d → Bool) → (Fin d → α) → α
  | 0, leaf, _, _ => leaf
  | _ + 1, leaf, idx, path =>
    let sub := fieldMerkleRootOfPath H leaf (Fin.tail idx) (Fin.tail path)
    if idx 0 then H (path 0) sub else H sub (path 0)

/-- Number of leaves in a depth-`d` finite-field Merkle tree is `2 ^ d`, so the tree depth and
membership-proof sibling count equal `Nat.log 2 (2 ^ d) = d` (`main.tex:156`). -/
theorem fieldMerkle_leaf_count_and_depth (d : ℕ) :
    Fintype.card (Fin d → Bool) = 2 ^ d ∧ Nat.log 2 (Fintype.card (Fin d → Bool)) = d := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by
    simp [Fintype.card_pi, Fintype.card_bool]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  exact Nat.log_pow (by decide) d

/-- **Completeness of finite-field Merkle membership proofs** (`main.tex:151, 156`): for any
depth `d`, leaf dataset `leaves`, and index `idx`, recomputing the root from `leaves idx` and
`fieldMerklePath H leaves idx` recovers `fieldMerkleRoot H leaves`. -/
theorem fieldMerkleRootOfPath_completeness {α : Type*} (H : α → α → α) :
    ∀ {d : ℕ} (leaves : (Fin d → Bool) → α) (idx : Fin d → Bool),
      fieldMerkleRootOfPath H (leaves idx) idx (fieldMerklePath H leaves idx) =
        fieldMerkleRoot H leaves
  | 0, leaves, idx => by
    simp only [fieldMerkleRootOfPath, fieldMerkleRoot]
    congr 1
    ext i
    exact Fin.elim0 i
  | d + 1, leaves, idx => by
    simp only [fieldMerkleRootOfPath, fieldMerklePath, Fin.cons_zero, Fin.tail_cons,
      fieldMerkleRoot]
    have hleaf : leaves idx = (fun p => leaves (Fin.cons (idx 0) p)) (Fin.tail idx) := by
      congr 1
      exact (Fin.cons_self_tail idx).symm
    rw [hleaf, fieldMerkleRootOfPath_completeness H (fun p => leaves (Fin.cons (idx 0) p))
      (Fin.tail idx)]
    cases h0 : idx 0 <;> simp

/-- **Soundness / deterministic collision extraction** (`main.tex:156`): if two distinct leaves
`leaf₁ ≠ leaf₂` verify against the same Merkle root at the same index `idx`, then an explicit
collision `(a₁, b₁) ≠ (a₂, b₂)` with `H a₁ b₁ = H a₂ b₂` occurs in the compression function `H`.
-/
theorem fieldMerkle_collision_of_verify {α : Type*} (H : α → α → α) :
    ∀ {d : ℕ} {leaf₁ leaf₂ : α} {idx : Fin d → Bool} {path₁ path₂ : Fin d → α},
      leaf₁ ≠ leaf₂ →
      fieldMerkleRootOfPath H leaf₁ idx path₁ = fieldMerkleRootOfPath H leaf₂ idx path₂ →
      ∃ a₁ b₁ a₂ b₂ : α, (a₁, b₁) ≠ (a₂, b₂) ∧ H a₁ b₁ = H a₂ b₂
  | 0, leaf₁, leaf₂, _, _, _, hne, heq => by
    simp only [fieldMerkleRootOfPath] at heq
    exact absurd heq hne
  | d + 1, leaf₁, leaf₂, idx, path₁, path₂, hne, heq => by
    simp only [fieldMerkleRootOfPath] at heq
    set sub₁ := fieldMerkleRootOfPath H leaf₁ (Fin.tail idx) (Fin.tail path₁)
    set sub₂ := fieldMerkleRootOfPath H leaf₂ (Fin.tail idx) (Fin.tail path₂)
    by_cases hsub : sub₁ = sub₂
    · exact fieldMerkle_collision_of_verify H hne hsub
    · cases h0 : idx 0 with
      | false =>
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
        exact ⟨sub₁, path₁ 0, sub₂, path₂ 0, fun h => hsub (congrArg Prod.fst h), heq⟩
      | true =>
        simp only [h0, ↓reduceIte] at heq
        exact ⟨path₁ 0, sub₁, path₂ 0, sub₂, fun h => hsub (congrArg Prod.snd h), heq⟩

/-- **End-to-end Merkle + Sponge collision reduction**: if a depth-`d` finite-field Merkle tree
instantiated with `spongeCompress P` (e.g. `RescuePrime`, `Griffin`, or `RC`) admits two
distinct leaves opening to the same root at the same index, then an explicit Sponge
`ImageCollision` occurs on `fieldSpongePerm P`. -/
theorem fieldMerkle_sponge_badEvent_of_verify {p d : ℕ} (P : Equiv.Perm (Fin 3 → ZMod p))
    {leaf₁ leaf₂ : ZMod p} {idx : Fin d → Bool} {path₁ path₂ : Fin d → ZMod p}
    (hne : leaf₁ ≠ leaf₂)
    (heq : fieldMerkleRootOfPath (spongeCompress P) leaf₁ idx path₁ =
      fieldMerkleRootOfPath (spongeCompress P) leaf₂ idx path₂) :
    ∃ a₁ b₁ a₂ b₂ : ZMod p,
      Cslib.Crypto.Sponge.ImageCollision (fieldSpongePerm (r := 2) (c := 1) P)
        (fun s => s.1 0)
        (fun x =>
          Cslib.Crypto.Sponge.IsInput (fieldSpongePerm (r := 2) (c := 1) P) [![a₁, b₁]] x ∨
          Cslib.Crypto.Sponge.IsInput (fieldSpongePerm (r := 2) (c := 1) P) [![a₂, b₂]] x) := by
  obtain ⟨a₁, b₁, a₂, b₂, hpair, hcol⟩ := fieldMerkle_collision_of_verify (spongeCompress P) hne heq
  exact ⟨a₁, b₁, a₂, b₂, spongeCompress_collision_imageCollision P hpair hcol⟩

/-- End-to-end non-degenerate witness matching Figure 1 (`main.tex:151`): a depth-2 (4-leaf)
finite-field Merkle tree instantiated with `RescuePrime`, `Griffin`, and `RC` sponge
compression functions over `ZMod 11`, verifying membership of leaf `d₂` (`idx = ![true, false]`).
-/
theorem hashEmAll_merkle_depth2_witness :
    ∃ (hp : Fact (Nat.Prime 11))
      (P_rp : @RescuePrimeParams 11 3 14 hp)
      (P_gr : @GriffinParams 11 3 14 hp)
      (P_rc : @ReinforcedConcreteParams 11 hp),
      let leaves : (Fin 2 → Bool) → ZMod 11 := fun idx =>
        match idx 0, idx 1 with
        | false, false => 1
        | false, true => 2
        | true, false => 3
        | true, true => 4
      let idx : Fin 2 → Bool := ![true, false]
      fieldMerkleRootOfPath (spongeCompress (rescuePrimePerm P_rp)) (leaves idx) idx
          (fieldMerklePath (spongeCompress (rescuePrimePerm P_rp)) leaves idx) =
        fieldMerkleRoot (spongeCompress (rescuePrimePerm P_rp)) leaves ∧
      fieldMerkleRootOfPath (spongeCompress (griffinPerm P_gr)) (leaves idx) idx
          (fieldMerklePath (spongeCompress (griffinPerm P_gr)) leaves idx) =
        fieldMerkleRoot (spongeCompress (griffinPerm P_gr)) leaves ∧
      fieldMerkleRootOfPath (spongeCompress (rcPerm P_rc)) (leaves idx) idx
          (fieldMerklePath (spongeCompress (rcPerm P_rc)) leaves idx) =
        fieldMerkleRoot (spongeCompress (rcPerm P_rc)) leaves := by
  obtain ⟨hp, P_rp, _, _⟩ := rescuePrime_witness
  obtain ⟨hp', P_gr, _, _⟩ := griffin_witness
  obtain ⟨hp'', P_rc, _, _, _⟩ := rc_witness
  have h1 : hp' = hp := Subsingleton.elim _ _
  have h2 : hp'' = hp := Subsingleton.elim _ _
  cases h1
  cases h2
  refine ⟨hp, P_rp, P_gr, P_rc, ?_, ?_, ?_⟩
  · exact fieldMerkleRootOfPath_completeness (spongeCompress (@rescuePrimePerm 11 3 14 hp P_rp))
      _ ![true, false]
  · exact fieldMerkleRootOfPath_completeness (spongeCompress (@griffinPerm 11 3 14 hp P_gr))
      _ ![true, false]
  · exact fieldMerkleRootOfPath_completeness (spongeCompress (@rcPerm 11 hp P_rc))
      _ ![true, false]

end Papers.arxiv_2501_18780
