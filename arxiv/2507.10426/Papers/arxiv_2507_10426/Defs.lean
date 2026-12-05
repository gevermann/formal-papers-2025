module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Communication.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

/-!
# Definitions and Reduction Gadgets for *Communication Complexity is NP-hard* (`arXiv:2507.10426`)

Core definitions from Shuichi Hirahara, Rahul Ilango, and Bruno Loff,
*"Communication Complexity is NP-hard"* (`arXiv:2507.10426`), formalized on canonical
`Cslib.Communication`, `Cslib.Complexity`, and `Mathlib` carriers under standard Lean axioms:

* `communicationComplexity`: deterministic two-way communication complexity `CC(f)` (`main.tex:40`),
  backed by `Cslib.Communication.Protocol.ecomplexityFun`.
* `onePartitionNumber`: the `1`-partition number `χ₁(f)` (`main.tex:43`), backed by
  `Cslib.Communication.Nondeterministic.partitionCoverNumberFun true f Set.univ Set.univ`, together
  with `IsDisjointOnePartition` verifying exact equivalence with pairwise disjoint `1`-monochromatic
  rectangles covering `f⁻¹(true)`.
* `MultiaryProtocol` and `MultiaryProtocol.binaryDepth`: non-binary protocol trees and their binary
  depth (`main.tex:113-114`), with binary compilation `MultiaryProtocol.toProtocol`
  (`main.tex:142`).
* `GraphRow`, `GraphCol`, `graphMatrix`: the Jiang–Ravikumar communication matrix `f_G` for a finite
  simple graph `G : SimpleGraph (Fin n)` (`main.tex:65-74` and `f_G.pdf`).
* `nfcvSet`: the "Not First Cover Vertex" column subset `NFCV` (`main.tex:120-122`).
* `directSum`, `identityMatrix`, `paddedGraphMatrix`: the padded block-diagonal communication matrix
  `f_G' = diag(f_G, Id_d)` (`main.tex:144-154`).
* `CommMatrixInstance`, `encCommMatrixInstance`, `CommComplexity`, `OnePartitionProblem`: the
  encoded decision problems for `CC(f) ≤ k` (`main.tex:35`) and `χ₁(f) ≤ k` (`main.tex:37, 58`).
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication Cslib.Complexity Turing.MultiTapeTM

/-! ### Communication complexity, rectangles, and the `1`-partition number (`main.tex:40-44`) -/

/-- Deterministic two-way communication complexity `CC(f)` (`main.tex:40`): the smallest depth of a
binary protocol tree computing `f : X → Y → Bool`, valued in `ℕ∞` via upstream
`Cslib.Communication.Protocol.ecomplexityFun`. -/
public noncomputable abbrev communicationComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  Protocol.ecomplexityFun f

/-- A product set `A ×ˢ B ⊆ X × Y` is a `1`-monochromatic rectangle of `f : X → Y → Bool`
(`main.tex:42-43`). -/
public def IsOneMonochromaticRectangle {X Y : Type*} (f : X → Y → Bool) (R : Set X × Set Y) :
    Prop :=
  ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = true

/-- Unfolding characterization of `IsOneMonochromaticRectangle`. -/
public theorem isOneMonochromaticRectangle_iff {X Y : Type*} {f : X → Y → Bool}
    {R : Set X × Set Y} :
    IsOneMonochromaticRectangle f R ↔ ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = true := by
  rfl

/-- An indexed family `C : κ → Set X × Set Y` is a pairwise disjoint `1`-partition of `f⁻¹(1)`
(`main.tex:43`): every rectangle `C w` is `1`-monochromatic, the rectangles `C w` are pairwise
disjoint on `X × Y`, and their union covers all `(x, y)` with `f x y = true`. -/
public def IsDisjointOnePartition {X Y : Type*} (f : X → Y → Bool) {κ : Type*}
    (C : κ → Set X × Set Y) : Prop :=
  (∀ w, IsOneMonochromaticRectangle f (C w)) ∧
    (∀ w₁ w₂ x y, x ∈ (C w₁).1 → y ∈ (C w₁).2 → x ∈ (C w₂).1 → y ∈ (C w₂).2 → w₁ = w₂) ∧
    (∀ x y, f x y = true → ∃ w, x ∈ (C w).1 ∧ y ∈ (C w).2)

/-- Unfolding characterization of `IsDisjointOnePartition`. -/
public theorem isDisjointOnePartition_iff {X Y : Type*} {f : X → Y → Bool} {κ : Type*}
    {C : κ → Set X × Set Y} :
    IsDisjointOnePartition f C ↔
      (∀ w, ∀ x ∈ (C w).1, ∀ y ∈ (C w).2, f x y = true) ∧
      (∀ w₁ w₂ x y, x ∈ (C w₁).1 → y ∈ (C w₁).2 → x ∈ (C w₂).1 → y ∈ (C w₂).2 → w₁ = w₂) ∧
      (∀ x y, f x y = true → ∃ w, x ∈ (C w).1 ∧ y ∈ (C w).2) := by
  rfl

/-- Equivalence between `IsDisjointOnePartition` (`main.tex:43`) and upstream
`Cslib.Communication.Nondeterministic.IsPartitionCover` on `Set.univ × Set.univ`. -/
public theorem isDisjointOnePartition_iff_isPartitionCover {X Y κ : Type*} (f : X → Y → Bool)
    (C : κ → Set X × Set Y) :
    IsDisjointOnePartition f C ↔
      Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b) Set.univ Set.univ C := by
  constructor
  · rintro ⟨hmono, hdisj, hcov⟩
    refine ⟨fun w x _ hx y _ hy ↦ hmono w x hx y hy, fun x _ y _ hnf ↦ ?_⟩
    have hf : f x y = true := by cases h : f x y <;> simp_all
    obtain ⟨w, hx, hy⟩ := hcov x y hf
    exact ⟨w, ⟨hx, hy⟩, fun w' ⟨hx', hy'⟩ ↦ hdisj w' w x y hx' hy' hx hy⟩
  · rintro ⟨hmono, huniq⟩
    refine ⟨fun w x hx y hy ↦ hmono w x trivial hx y trivial hy,
      fun w₁ w₂ x y hx₁ hy₁ hx₂ hy₂ ↦ ?_, fun x y hf ↦ ?_⟩
    · have hf : ¬(f x y = !true) := by simp [hmono w₁ x trivial hx₁ y trivial hy₁]
      obtain ⟨w, _, hw⟩ := huniq x trivial y trivial hf
      exact (hw w₁ ⟨hx₁, hy₁⟩).trans (hw w₂ ⟨hx₂, hy₂⟩).symm
    · exact (huniq x trivial y trivial (by simp [hf])).exists

/-- The `1`-partition number `χ₁(f)` (`main.tex:43`): the smallest number of pairwise disjoint
`1`-monochromatic rectangles needed to cover `f⁻¹(1)`, valued in `ℕ∞` via upstream
`Cslib.Communication.Nondeterministic.partitionCoverNumberFun`. -/
public noncomputable abbrev onePartitionNumber {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  Nondeterministic.partitionCoverNumberFun true f Set.univ Set.univ

/-- Characterization of `χ₁(f) ≤ r` via pairwise disjoint `1`-monochromatic rectangle families of
size `r` (`main.tex:43`). -/
public theorem onePartitionNumber_le_iff {X Y : Type*} {f : X → Y → Bool} {r : ℕ} :
    onePartitionNumber f ≤ r ↔ ∃ C : Fin r → Set X × Set Y, IsDisjointOnePartition f C := by
  rw [onePartitionNumber, Nondeterministic.partitionCoverNumberFun,
    Nondeterministic.partitionCoverNumber_le_iff]
  exact exists_congr fun C ↦ (isDisjointOnePartition_iff_isPartitionCover f C).symm

/-- A Boolean communication matrix `f : X → Y → Bool` is non-constant (`main.tex:162`): it attains
both `true` and `false`. -/
public def IsNonConstantMatrix {X Y : Type*} (f : X → Y → Bool) : Prop :=
  (∃ x y, f x y = true) ∧ (∃ x y, f x y = false)

/-- Unfolding characterization of `IsNonConstantMatrix`. -/
public theorem isNonConstantMatrix_iff {X Y : Type*} {f : X → Y → Bool} :
    IsNonConstantMatrix f ↔ (∃ x y, f x y = true) ∧ (∃ x y, f x y = false) := by
  rfl

/-! ### Direct sum and identity communication matrices (`main.tex:147-155`) -/

/-- Block-diagonal direct sum `diag(f₁, f₂)` of two Boolean communication matrices (`main.tex:149`),
evaluating to `f₁` on the upper-left block, `f₂` on the lower-right block, and `false` off the
block diagonal. -/
@[expose] public def directSum {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) : X₁ ⊕ X₂ → Y₁ ⊕ Y₂ → Bool
  | .inl x₁, .inl y₁ => f₁ x₁ y₁
  | .inr x₂, .inr y₂ => f₂ x₂ y₂
  | .inl _, .inr _ => false
  | .inr _, .inl _ => false

@[simp]
public theorem directSum_inl_inl {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) (x₁ : X₁) (y₁ : Y₁) :
    directSum f₁ f₂ (.inl x₁) (.inl y₁) = f₁ x₁ y₁ := rfl

@[simp]
public theorem directSum_inr_inr {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) (x₂ : X₂) (y₂ : Y₂) :
    directSum f₁ f₂ (.inr x₂) (.inr y₂) = f₂ x₂ y₂ := rfl

@[simp]
public theorem directSum_inl_inr {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) (x₁ : X₁) (y₂ : Y₂) :
    directSum f₁ f₂ (.inl x₁) (.inr y₂) = false := rfl

@[simp]
public theorem directSum_inr_inl {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) (x₂ : X₂) (y₁ : Y₁) :
    directSum f₁ f₂ (.inr x₂) (.inl y₁) = false := rfl

/-- The `d × d` identity communication matrix `Id_d` (`main.tex:152, 155`). -/
@[expose] public def identityMatrix (d : ℕ) : Fin d → Fin d → Bool :=
  fun i j ↦ decide (i = j)

@[simp]
public theorem identityMatrix_self {d : ℕ} (i : Fin d) : identityMatrix d i i = true := by
  simp [identityMatrix]

@[simp]
public theorem identityMatrix_eq_true_iff {d : ℕ} {i j : Fin d} :
    identityMatrix d i j = true ↔ i = j := by
  simp [identityMatrix]

@[simp]
public theorem identityMatrix_eq_false_iff {d : ℕ} {i j : Fin d} :
    identityMatrix d i j = false ↔ i ≠ j := by
  simp [identityMatrix]

public theorem identityMatrix_eq_decide {d : ℕ} (i j : Fin d) :
    identityMatrix d i j = decide (i = j) := rfl

/-! ### Non-binary protocol trees and binary depth (`main.tex:113-116, 142`) -/

/-- A deterministic multi-ary (non-binary) communication protocol tree (`main.tex:113`), where each
internal node branches over `Fin k` for some positive arity `k`. -/
public inductive MultiaryProtocol (X Y Z : Type*) where
  /-- Leaf outputting `z`. -/
  | output (z : Z)
  /-- Alice sends a message in `Fin k` (`k` children). -/
  | alice (k : ℕ) (hk : 0 < k) (send : X → Fin k) (children : Fin k → MultiaryProtocol X Y Z)
  /-- Bob sends a message in `Fin k` (`k` children). -/
  | bob (k : ℕ) (hk : 0 < k) (send : Y → Fin k) (children : Fin k → MultiaryProtocol X Y Z)

namespace MultiaryProtocol

variable {X Y Z : Type*}

/-- Output computed by a non-binary protocol tree on `(x, y)` (`main.tex:113`). -/
@[expose] public def run : MultiaryProtocol X Y Z → X → Y → Z
  | output z, _, _ => z
  | alice _ _ send children, x, y => (children (send x)).run x y
  | bob _ _ send children, x, y => (children (send y)).run x y

@[simp]
public theorem run_output (z : Z) (x : X) (y : Y) :
    (output z : MultiaryProtocol X Y Z).run x y = z := rfl

@[simp]
public theorem run_alice (k : ℕ) (hk : 0 < k) (send : X → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) (x : X) (y : Y) :
    (alice k hk send children).run x y = (children (send x)).run x y := rfl

@[simp]
public theorem run_bob (k : ℕ) (hk : 0 < k) (send : Y → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) (x : X) (y : Y) :
    (bob k hk send children).run x y = (children (send y)).run x y := rfl

/-- Number of leaves of a non-binary protocol tree (`main.tex:125, 136`). -/
@[expose] public def leafCount : MultiaryProtocol X Y Z → ℕ
  | output _ => 1
  | alice k _ _ children => ∑ i : Fin k, (children i).leafCount
  | bob k _ _ children => ∑ i : Fin k, (children i).leafCount

@[simp]
public theorem leafCount_output (z : Z) :
    (output z : MultiaryProtocol X Y Z).leafCount = 1 := rfl

@[simp]
public theorem leafCount_alice (k : ℕ) (hk : 0 < k) (send : X → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) :
    (alice k hk send children).leafCount = ∑ i : Fin k, (children i).leafCount := rfl

@[simp]
public theorem leafCount_bob (k : ℕ) (hk : 0 < k) (send : Y → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) :
    (bob k hk send children).leafCount = ∑ i : Fin k, (children i).leafCount := rfl

/-- Maximum `f i` over `i : Fin k` when `0 < k`. -/
@[expose] public def finMax : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => Finset.sup Finset.univ f

@[simp]
public theorem le_finMax {k : ℕ} (f : Fin k → ℕ) (i : Fin k) : f i ≤ finMax k f := by
  cases k with
  | zero => exact i.elim0
  | succ _ => exact Finset.le_sup (Finset.mem_univ i)

public theorem finMax_le {k : ℕ} {f : Fin k → ℕ} {b : ℕ} (h : ∀ i, f i ≤ b) :
    finMax k f ≤ b := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ _ => exact Finset.sup_le fun i _ ↦ h i

/-- Binary depth of a non-binary protocol tree (`main.tex:113-114`): the maximum over all
root-to-leaf paths of the sum of `⌈log₂ k⌉` over internal nodes on the path. -/
@[expose] public def binaryDepth : MultiaryProtocol X Y Z → ℕ
  | output _ => 0
  | alice k _ _ children => Nat.clog 2 k + finMax k fun i ↦ (children i).binaryDepth
  | bob k _ _ children => Nat.clog 2 k + finMax k fun i ↦ (children i).binaryDepth

@[simp]
public theorem binaryDepth_output (z : Z) :
    (output z : MultiaryProtocol X Y Z).binaryDepth = 0 := rfl

@[simp]
public theorem binaryDepth_alice (k : ℕ) (hk : 0 < k) (send : X → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) :
    (alice k hk send children).binaryDepth =
      Nat.clog 2 k + finMax k fun i ↦ (children i).binaryDepth := rfl

@[simp]
public theorem binaryDepth_bob (k : ℕ) (hk : 0 < k) (send : Y → Fin k)
    (children : Fin k → MultiaryProtocol X Y Z) :
    (bob k hk send children).binaryDepth =
      Nat.clog 2 k + finMax k fun i ↦ (children i).binaryDepth := rfl

/-- Encode `Fin k` (`0 < k`) into `BitString (Nat.clog 2 k)` for binary protocol compilation
(`main.tex:142`). -/
public def encodeFin {k : ℕ} (i : Fin k) : BitString (Nat.clog 2 k) :=
  (BitString.equivFin (Nat.clog 2 k)).symm
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog Nat.one_lt_two k)⟩

/-- Decode `BitString (Nat.clog 2 k)` back into `Fin k` (`0 < k`), mapping unused dangling bit
strings to `⟨0, hk⟩` (`main.tex:142`). -/
public def decodeFin {k : ℕ} (hk : 0 < k) (m : BitString (Nat.clog 2 k)) : Fin k :=
  let v := (BitString.equivFin (Nat.clog 2 k) m).val
  if h : v < k then ⟨v, h⟩ else ⟨0, hk⟩

@[simp]
public theorem decodeFin_encodeFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    decodeFin hk (encodeFin i) = i := by
  simp [decodeFin, encodeFin, i.isLt]

/-- Convert a non-binary protocol into a binary `Protocol` by encoding each `k`-ary message in
`⌈log₂ k⌉` bits (`main.tex:142`), routing unreachable dangling bit strings to a single leaf. -/
public def toProtocol (defaultOut : Z) : MultiaryProtocol X Y Z → Protocol X Y Z
  | output z => .output z
  | alice k _ send children =>
    Protocol.aliceSend (Nat.clog 2 k) (fun x ↦ encodeFin (send x)) fun m ↦
      let v := (BitString.equivFin (Nat.clog 2 k) m).val
      if h : v < k then (children ⟨v, h⟩).toProtocol defaultOut else .output defaultOut
  | bob k _ send children =>
    Protocol.bobSend (Nat.clog 2 k) (fun y ↦ encodeFin (send y)) fun m ↦
      let v := (BitString.equivFin (Nat.clog 2 k) m).val
      if h : v < k then (children ⟨v, h⟩).toProtocol defaultOut else .output defaultOut

/-- Binary compilation preserves the computed function on all inputs (`main.tex:142`). -/
@[simp]
public theorem run_toProtocol (defaultOut : Z) (π : MultiaryProtocol X Y Z) (x : X) (y : Y) :
    (π.toProtocol defaultOut).run x y = π.run x y := by
  induction π with
  | output z => rfl
  | alice _ _ send children ih =>
    simp only [toProtocol, Protocol.run_aliceSend, encodeFin, Equiv.apply_symm_apply,
      (send x).isLt, dite_true, Fin.eta, ih, run]
  | bob _ _ send children ih =>
    simp only [toProtocol, Protocol.run_bobSend, encodeFin, Equiv.apply_symm_apply,
      (send y).isLt, dite_true, Fin.eta, ih, run]

/-- Binary compilation yields a binary protocol of depth at most `π.binaryDepth`
(`main.tex:142`). -/
public theorem depth_toProtocol_le (defaultOut : Z) (π : MultiaryProtocol X Y Z) :
    (π.toProtocol defaultOut).depth ≤ π.binaryDepth := by
  induction π with
  | output _ => simp [toProtocol, binaryDepth]
  | alice k _ _ children ih =>
    simp only [toProtocol, binaryDepth]
    refine Protocol.depth_aliceSend_le fun m ↦ ?_
    split_ifs with h
    · exact (ih ⟨_, h⟩).trans (le_finMax (fun i ↦ (children i).binaryDepth) ⟨_, h⟩)
    · simp
  | bob k _ _ children ih =>
    simp only [toProtocol, binaryDepth]
    refine Protocol.depth_bobSend_le fun m ↦ ?_
    split_ifs with h
    · exact (ih ⟨_, h⟩).trans (le_finMax (fun i ↦ (children i).binaryDepth) ⟨_, h⟩)
    · simp

/-- Any multi-ary protocol computing `f` bounds `CC(f)` by its `binaryDepth`
(`main.tex:113-116`). -/
public theorem communicationComplexity_le_binaryDepth {f : X → Y → Bool}
    (π : MultiaryProtocol X Y Bool) (hπ : π.run = f) :
    communicationComplexity f ≤ π.binaryDepth := by
  refine Protocol.ecomplexityFun_le_iff.mpr ⟨π.toProtocol false, ?_, depth_toProtocol_le false π⟩
  funext x y
  rw [run_toProtocol, hπ]

end MultiaryProtocol

/-! ### Finite undirected graphs on `Fin n` and the Jiang–Ravikumar matrix `f_G` -/

/-- An undirected edge of `G : SimpleGraph (Fin n)` represented canonically as an ordered pair
`u < v` with `G.Adj u v` (`main.tex:59`). -/
@[ext]
public structure OrderedEdge {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Smaller endpoint `i` of the edge `{i, j}`. -/
  fst : Fin n
  /-- Larger endpoint `j` of the edge `{i, j}`. -/
  snd : Fin n
  /-- Strict ordering `i < j`. -/
  lt : fst < snd
  /-- Adjacency in `G`. -/
  adj : G.Adj fst snd
  deriving DecidableEq

namespace OrderedEdge

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- `Fintype` instance on `OrderedEdge G`. -/
public instance instFintype : Fintype (OrderedEdge G) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}
    { toFun := fun ⟨⟨u, v⟩, hlt, hadj⟩ ↦ ⟨u, v, hlt, hadj⟩
      invFun := fun e ↦ ⟨(e.fst, e.snd), e.lt, e.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalence between `OrderedEdge G` and `G.edgeFinset` (`E ⊆ ([n] choose 2)`, `main.tex:59`). -/
public noncomputable def equivEdgeFinset : OrderedEdge G ≃ G.edgeFinset :=
  Equiv.ofBijective (fun e ↦ ⟨s(e.fst, e.snd), G.mem_edgeFinset.mpr e.adj⟩)
    ⟨fun e₁ e₂ h ↦ by
      have heq := Sym2.eq_iff.mp (Subtype.ext_iff.mp h)
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · ext <;> simp [h1, h2]
      · exfalso
        have hlt1 := e₁.lt
        have hlt2 := e₂.lt
        omega,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact ⟨⟨u, v, hlt, hadj⟩, rfl⟩
        · exact absurd rfl hadj.ne
        · exact ⟨⟨v, u, hgt, hadj.symm⟩, Subtype.ext Sym2.eq_swap⟩⟩

/-- The number of `OrderedEdge G` elements equals `#G.edgeFinset` (`|E|`). -/
public theorem card_eq_card_edgeFinset : Fintype.card (OrderedEdge G) = G.edgeFinset.card :=
  (Fintype.card_congr (equivEdgeFinset (G := G))).trans (Fintype.card_coe G.edgeFinset)

end OrderedEdge

/-- Minimum vertex cover size `κ(G)` of a finite graph `G : SimpleGraph (Fin n)` (`main.tex:59`),
defined directly from Mathlib's `SimpleGraph.vertexCoverNum`. -/
public noncomputable def minVertexCoverSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.vertexCoverNum.toNat

/-- Characterization of `minVertexCoverSize G` via `G.vertexCoverNum.toNat`. -/
public theorem minVertexCoverSize_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    minVertexCoverSize G = G.vertexCoverNum.toNat := by
  rfl

/-- Every finite simple graph `G : SimpleGraph (Fin n)` admits a vertex cover `C : Finset (Fin n)`
attaining `C.card = minVertexCoverSize G`. -/
public theorem exists_minVertexCover_finset {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ C : Finset (Fin n), G.IsVertexCover (C : Set (Fin n)) ∧ C.card = minVertexCoverSize G := by
  obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
  classical
  refine ⟨s.toFinset, by simpa using hs_vc, ?_⟩
  rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
  rw [minVertexCoverSize_eq]
  simpa using congrArg ENat.toNat hs_card

/-- `C : Finset (Fin n)` is a vertex cover of `G` (`|e ∩ C| ≥ 1` for all `e ∈ E`, `main.tex:59`). -/
public theorem isVertexCover_coe_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} :
    G.IsVertexCover (C : Set (Fin n)) ↔ ∀ e : OrderedEdge G, e.fst ∈ C ∨ e.snd ∈ C := by
  constructor
  · intro hC e
    exact hC e.adj
  · intro h u v hadj
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact h ⟨u, v, hlt, hadj⟩
    · exact absurd rfl hadj.ne
    · exact (h ⟨v, u, hgt, hadj.symm⟩).symm

/-- Row index type `([n] × {0, 1}) ∪ (E × [4])` of `f_G` (`main.tex:66`). -/
public abbrev GraphRow {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  (Fin n × Fin 2) ⊕ (OrderedEdge G × Fin 4)

/-- Column index type `[n] ∪ (E × [5])` of `f_G` (`main.tex:66`). -/
public abbrev GraphCol {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  Fin n ⊕ (OrderedEdge G × Fin 5)

/-- The `4 × 5` bottom submatrix of an edge gadget in `f_G` (`f_G.pdf`, rows `1..4` = `0..3` and
columns `1..5` = `0..4`):
* row `0` (`1`): columns `{0, 2, 4}` (`{1, 3, 5}`)
* row `1` (`2`): columns `{0, 3, 4}` (`{1, 4, 5}`)
* row `2` (`3`): columns `{1, 2, 4}` (`{2, 3, 5}`)
* row `3` (`4`): columns `{1, 3, 4}` (`{2, 4, 5}`). -/
@[expose] public def edgeBottomEntry (r : Fin 4) (c : Fin 5) : Bool :=
  match r.val, c.val with
  | 0, 0 | 0, 2 | 0, 4 => true
  | 1, 0 | 1, 3 | 1, 4 => true
  | 2, 1 | 2, 2 | 2, 4 => true
  | 3, 1 | 3, 3 | 3, 4 => true
  | _, _ => false

/-- Boolean characterization of `edgeBottomEntry` by row and column coordinates. -/
public theorem edgeBottomEntry_eq_bool (r : Fin 4) (c : Fin 5) :
    edgeBottomEntry r c =
      ((decide (r.val = 0) && (decide (c.val = 0) || decide (c.val = 2) || decide (c.val = 4))) ||
       (decide (r.val = 1) && (decide (c.val = 0) || decide (c.val = 3) || decide (c.val = 4))) ||
       (decide (r.val = 2) && (decide (c.val = 1) || decide (c.val = 2) || decide (c.val = 4))) ||
       (decide (r.val = 3) && (decide (c.val = 1) || decide (c.val = 3) || decide (c.val =
         4)))) := by
  fin_cases r <;> fin_cases c <;> rfl

/-- The Jiang–Ravikumar communication matrix `f_G : GraphRow G → GraphCol G → Bool`
(`main.tex:65-74` and `f_G.pdf`). For each edge `e = (i < j)`:
* vertex rows `(i, 0)` and `(i, 1)` have `1` in edge columns `(e, 0)` and `(e, 1)` (cols `1, 2`);
* vertex rows `(j, 0)` and `(j, 1)` have `1` in edge columns `(e, 2)` and `(e, 3)` (cols `3, 4`,
  incorporating the row-order convention noted at `main.tex:13`, `78`, `90`);
* edge rows `(e, 0..3)` have `edgeBottomEntry` in columns `(e, 0..4)`. -/
@[expose] public def graphMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    GraphRow G → GraphCol G → Bool
  | .inl (v, _), .inl w => decide (v = w)
  | .inl (v, b), .inr (e, c) =>
    (decide (v = e.fst) &&
        ((decide (b.val = 0) && decide (c.val = 0)) ||
          (decide (b.val = 1) && decide (c.val = 1)))) ||
      (decide (v = e.snd) &&
        ((decide (b.val = 0) && decide (c.val = 2)) ||
          (decide (b.val = 1) && decide (c.val = 3))))
  | .inr _, .inl _ => false
  | .inr (e₁, r), .inr (e₂, c) => decide (e₁ = e₂) && edgeBottomEntry r c

@[simp]
public theorem graphMatrix_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (b : Fin 2)
    (w : Fin n) :
    graphMatrix G (.inl (v, b)) (.inl w) = decide (v = w) := rfl

@[simp]
public theorem graphMatrix_inl_inr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (b : Fin 2)
    (e : OrderedEdge G) (c : Fin 5) :
    graphMatrix G (.inl (v, b)) (.inr (e, c)) =
      ((decide (v = e.fst) &&
          ((decide (b.val = 0) && decide (c.val = 0)) ||
            (decide (b.val = 1) && decide (c.val = 1)))) ||
        (decide (v = e.snd) &&
          ((decide (b.val = 0) && decide (c.val = 2)) ||
            (decide (b.val = 1) && decide (c.val = 3))))) := rfl

@[simp]
public theorem graphMatrix_inr_inl {n : ℕ} (G : SimpleGraph (Fin n)) (e : OrderedEdge G)
    (r : Fin 4) (w : Fin n) :
    graphMatrix G (.inr (e, r)) (.inl w) = false := rfl

@[simp]
public theorem graphMatrix_inr_inr {n : ℕ} (G : SimpleGraph (Fin n)) (e₁ : OrderedEdge G)
    (r : Fin 4) (e₂ : OrderedEdge G) (c : Fin 5) :
    graphMatrix G (.inr (e₁, r)) (.inr (e₂, c)) = (decide (e₁ = e₂) && edgeBottomEntry r c) := rfl

/-- The "Not First Cover Vertex" column predicate `NFCV` (`main.tex:120-122`), given a vertex set
`C : Finset (Fin n)`: edge columns `(e, c)` (`e = {i < j}`) with `(i ∈ C ∧ c ∈ {3, 4})` (0-indexed
`{2, 3}`) or `(i ∉ C ∧ c ∈ {1, 2})` (0-indexed `{0, 1}`). -/
@[expose] public def isNfcvCol {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n)) :
    GraphCol G → Bool
  | .inl _ => false
  | .inr (e, c) =>
    if e.fst ∈ C then decide (c.val = 2 ∨ c.val = 3)
    else decide (c.val = 0 ∨ c.val = 1)

@[simp]
public theorem isNfcvCol_inl {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n)) (w : Fin n) :
    isNfcvCol (G := G) C (.inl w) = false := rfl

@[simp]
public theorem isNfcvCol_inr {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (c : Fin 5) :
    isNfcvCol C (.inr (e, c)) =
      if e.fst ∈ C then decide (c.val = 2 ∨ c.val = 3)
      else decide (c.val = 0 ∨ c.val = 1) := rfl

/-! ### Padding parameters `ℓ, d₀, d₁, d` and padded matrix `f_G'` (`main.tex:144-154`) -/

/-- Parameter `ℓ = ⌈log₂(n + 2|E| + k)⌉` satisfying `2^(ℓ-1) < n + 2|E| + k ≤ 2^ℓ` when
`2 ≤ n + 2|E| + k` (`main.tex:144`). -/
@[expose] public def padExp (n numEdges k : ℕ) : ℕ :=
  Nat.clog 2 (n + 2 * numEdges + k)

/-- Left-subtree leaf deficit `d₀ = 2^ℓ - n - 2|E| - k` (`main.tex:144`). -/
@[expose] public def padLeft (n numEdges k : ℕ) : ℕ :=
  2 ^ padExp n numEdges k - (n + 2 * numEdges + k)

/-- Right-subtree leaf deficit `d₁ = 2^ℓ - 2|E|` (`main.tex:144`). -/
@[expose] public def padRight (n numEdges k : ℕ) : ℕ :=
  2 ^ padExp n numEdges k - 2 * numEdges

/-- Total identity-padding dimension `d = d₀ + d₁` (`main.tex:144`). -/
@[expose] public def padDim (n numEdges k : ℕ) : ℕ :=
  padLeft n numEdges k + padRight n numEdges k

public theorem padDim_eq_add (n numEdges k : ℕ) :
    padDim n numEdges k = padLeft n numEdges k + padRight n numEdges k := rfl

public theorem add_padLeft_eq_two_pow (n numEdges k : ℕ) :
    (n + 2 * numEdges + k) + padLeft n numEdges k = 2 ^ padExp n numEdges k :=
  Nat.add_sub_of_le (Nat.le_pow_clog Nat.one_lt_two _)

public theorem two_mul_add_padRight_eq_two_pow (n numEdges k : ℕ) :
    2 * numEdges + padRight n numEdges k = 2 ^ padExp n numEdges k :=
  Nat.add_sub_of_le
    ((by omega : 2 * numEdges ≤ n + 2 * numEdges + k).trans (Nat.le_pow_clog Nat.one_lt_two _))

public theorem padRight_pos_of_pos {n numEdges k : ℕ} (hn : 1 ≤ n) :
    0 < padRight n numEdges k := by
  have : n + 2 * numEdges + k ≤ 2 ^ padExp n numEdges k :=
    Nat.le_pow_clog Nat.one_lt_two (n + 2 * numEdges + k)
  rw [padRight]
  omega

/-- The padded communication matrix `f_G' = diag(f_G, Id_d)` (`main.tex:147-154`). -/
@[expose] public def paddedGraphMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    (GraphRow G ⊕ Fin (padDim n (Fintype.card (OrderedEdge G)) k)) →
      (GraphCol G ⊕ Fin (padDim n (Fintype.card (OrderedEdge G)) k)) → Bool :=
  directSum (graphMatrix G) (identityMatrix (padDim n (Fintype.card (OrderedEdge G)) k))

public theorem paddedGraphMatrix_eq_directSum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    paddedGraphMatrix G k =
      directSum (graphMatrix G) (identityMatrix (padDim n (Fintype.card (OrderedEdge G)) k)) := rfl

@[simp]
public theorem paddedGraphMatrix_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (x : GraphRow G) (y : GraphCol G) :
    paddedGraphMatrix G k (.inl x) (.inl y) = graphMatrix G x y := rfl

@[simp]
public theorem paddedGraphMatrix_inr_inr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (i j : Fin (padDim n (Fintype.card (OrderedEdge G)) k)) :
    paddedGraphMatrix G k (.inr i) (.inr j) =
      identityMatrix (padDim n (Fintype.card (OrderedEdge G)) k) i j := rfl

@[simp]
public theorem paddedGraphMatrix_inl_inr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (x : GraphRow G) (j : Fin (padDim n (Fintype.card (OrderedEdge G)) k)) :
    paddedGraphMatrix G k (.inl x) (.inr j) = false := rfl

@[simp]
public theorem paddedGraphMatrix_inr_inl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (i : Fin (padDim n (Fintype.card (OrderedEdge G)) k)) (y : GraphCol G) :
    paddedGraphMatrix G k (.inr i) (.inl y) = false := rfl

/-! ### Encoded Communication Complexity & `1`-Partition Decision Problems (`main.tex:35, 37,
  58`) -/

/-- Canonical bit-table encoding of a `rows × cols` Boolean matrix `Fin rows → Fin cols → Bool` as a
framed list of `rows` raw bit strings of length `cols`. -/
@[expose] public def encBoolMatrix (rows cols : ℕ) :
    (Fin rows → Fin cols → Bool) ↪ List Bool where
  toFun M := encList encBits ((List.ofFn M).map List.ofFn)
  inj' _ _ h :=
    List.ofFn_injective
      (List.map_injective_iff.mpr List.ofFn_injective ((encList encBits).injective h))

public theorem encBoolMatrix_eq_encList (rows cols : ℕ) (M : Fin rows → Fin cols → Bool) :
    encBoolMatrix rows cols M = encList encBits ((List.ofFn M).map List.ofFn) := rfl

/-- An instance `(f, k)` of the communication matrix complexity decision problems (`main.tex:35`),
comprising dimensions `rows`, `cols`, the Boolean matrix `matrix : Fin rows → Fin cols → Bool`, and
the target bound `k`. -/
@[ext]
public structure CommMatrixInstance where
  /-- Number of rows `|X|`. -/
  rows : ℕ
  /-- Number of columns `|Y|`. -/
  cols : ℕ
  /-- The communication matrix `f : Fin rows → Fin cols → Bool`. -/
  matrix : Fin rows → Fin cols → Bool
  /-- Target upper bound `k` (encoded in binary). -/
  k : ℕ
  deriving DecidableEq

/-- Encoding of `CommMatrixInstance`: unary row and column dimensions, framed row-major Boolean
matrix table, and binary threshold `k`. -/
enc_structure encCommMatrixInstance : CommMatrixInstance where
  rows : encUnary,
  cols : encUnary,
  matrix : (encBoolMatrix rows cols) using ((encBoolMatrix rows cols).injective),
  k : encNat

/-- The decision problem **Communication Complexity** (`main.tex:35`): given a communication matrix
`f` and a number `k`, decide whether `CC(f) ≤ k`. -/
@[expose] public def CommComplexity : Set CommMatrixInstance :=
  {x | communicationComplexity x.matrix ≤ x.k}

@[simp]
public theorem mem_CommComplexity_iff {x : CommMatrixInstance} :
    x ∈ CommComplexity ↔ communicationComplexity x.matrix ≤ x.k := Iff.rfl

/-- The decision problem **`1`-Partition Number** (`main.tex:37, 58`): given a communication matrix
`f` and a number `k`, decide whether `χ₁(f) ≤ k`. -/
@[expose] public def OnePartitionProblem : Set CommMatrixInstance :=
  {x | onePartitionNumber x.matrix ≤ x.k}

@[simp]
public theorem mem_OnePartitionProblem_iff {x : CommMatrixInstance} :
    x ∈ OnePartitionProblem ↔ onePartitionNumber x.matrix ≤ x.k := Iff.rfl

end Papers.arxiv_2507_10426
