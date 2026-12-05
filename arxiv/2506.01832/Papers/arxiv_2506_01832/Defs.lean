module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core definitions for pseudorandom bits for non-commutative programs

This module defines the computational models, pseudorandomness notions, and group-theoretic
predicates studied in Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for non-commutative
programs* (`arXiv:2506.01832`):

* `GroupProgram`: length-`n` group programs (products) over a group `G`, together with any-order
  evaluation along a permutation of `[n]` and conversion to `Cslib.BranchingPrograms.MonoidProgram`.
* `BlockProduct`: `(ℓ, w, q)`-block products with spill over a group `G`, supporting both the
  Boolean-exponent form `∏ᵢ gᵢ^{bᵢ(x_{Iᵢ})}` and the general interleaved `G`-valued factor form
  used throughout Sections 5–8 of the paper.
* `MatrixBlockProduct`: matrix-valued `(ℓ, w, 0)`-block products over `Matrix (Fin d) (Fin d) ℂ`.
* `UnitarySeparated` (`𝒰_θ(d)`), `IsMixing`, `IsThetaMixing`, and `IsDedekindGroup`: the spectral
  separation and mixing conditions on finite groups and their unitary irreducible representations.
* `FoolsFn`, `FoolsGroupPrograms`, `FoolsAnyOrderGroupPrograms`, `FoolsBlockProducts`, and
  `FoolsMatrix`: statistical-distance and operator-norm fooling notions for distributions and
  bit-string generators.
* `bitXor`, `bitAnd`, `restrictAssign`, and `biasedNoise` (`N_p`): Boolean operations, random
  restrictions, and biased noise distributions on `BitString n`.
* Concrete non-commutative finite `p`-group witnesses (`QuaternionGroup 2`, `DihedralGroup (2 ^ t)`,
  and 3×3 Heisenberg / unitriangular matrices over `ZMod p`).
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Bitstring operations and distributions -/

/-- Coordinatewise XOR (addition mod 2) on `BitString n`. -/
@[expose] def bitXor {n : ℕ} (x y : BitString n) : BitString n :=
  fun i => xor (x i) (y i)

/-- Coordinatewise AND on `BitString n`. -/
@[expose] def bitAnd {n : ℕ} (x y : BitString n) : BitString n :=
  fun i => (x i) && (y i)

/-- Random restriction assignment `D ⊕ (T ∧ U)`: bits where `T i = false` are fixed to `D i`,
and bits where `T i = true` are set to `D i ⊕ U i`. -/
@[expose] def restrictAssign {n : ℕ} (d t u : BitString n) : BitString n :=
  bitXor d (bitAnd t u)

/-- Uniform distribution on `BitString n`. -/
@[expose] noncomputable def uniformBits (n : ℕ) : PMF (BitString n) :=
  PMF.uniformOfFintype (BitString n)

/-- Distribution of a bit-string generator `g : BitString s → BitString n` on a uniform seed. -/
@[expose] noncomputable def genDist {s n : ℕ} (g : BitString s → BitString n) :
    PMF (BitString n) :=
  (uniformBits s).map g

/-- Independent XOR of two distributions on `BitString n`. -/
@[expose] noncomputable def pmfXor {n : ℕ} (X Y : PMF (BitString n)) : PMF (BitString n) :=
  X.bind fun x => Y.map fun y => bitXor x y

/-- Composition `D ⊕ (T ∧ U)` for independent distributions `D, T, U` on `BitString n`. -/
@[expose] noncomputable def pmfRestrict {n : ℕ} (D T U : PMF (BitString n)) : PMF (BitString n) :=
  D.bind fun d => T.bind fun t => U.map fun u => restrictAssign d t u

/-- Product distribution on `BitString n` with independent coordinates, each equal to `true` with
probability `q ∈ [0, 1]` (clamped to `[0, 1]`). -/
noncomputable def bernoulliBits (n : ℕ) (q : ℝ) : PMF (BitString n) := by
  classical
  let p : NNReal := ⟨min 1 (max 0 q), le_min zero_le_one (le_max_left 0 q)⟩
  have hp : p ≤ 1 := min_le_left _ _
  refine PMF.ofFintype (fun x : BitString n =>
    ∏ i : Fin n, if x i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) ?_
  have hsum :
      ∑ x : BitString n,
        ∏ i : Fin n, (if x i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) =
      ∏ _i : Fin n, ((p : ENNReal) + ((1 - p : NNReal) : ENNReal)) := by
    have hps := (Fintype.prod_sum fun (_ : Fin n) (b : Bool) =>
      if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)).symm
    refine hps.trans ?_
    refine Finset.prod_congr rfl fun _ _ => ?_
    simp
  rw [hsum]
  have h1 : (p : ENNReal) + ((1 - p : NNReal) : ENNReal) = 1 := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
  simp only [h1, Finset.prod_const_one]

/-- Point mass of `bernoulliBits n q` at `x : BitString n`. -/
theorem bernoulliBits_apply (n : ℕ) (q : ℝ) (x : BitString n) :
    let p : NNReal := ⟨min 1 (max 0 q), le_min zero_le_one (le_max_left 0 q)⟩
    bernoulliBits n q x =
      ∏ i : Fin n, if x i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal) := by
  rfl

/-- The `p`-biased noise distribution `N_p` on `BitString n` from Section 2: each coordinate is
independently `true` with probability `1 / p` and `false` with probability `1 - 1 / p`. -/
@[expose] noncomputable def biasedNoise (n p : ℕ) : PMF (BitString n) :=
  bernoulliBits n ((p : ℝ)⁻¹)

/-- Coordinate evaluation of `bitXor`. -/
theorem bitXor_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    bitXor x y i = xor (x i) (y i) := rfl

/-- Coordinate evaluation of `bitAnd`. -/
theorem bitAnd_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    bitAnd x y i = (x i && y i) := rfl

/-- Coordinate evaluation of `restrictAssign`. -/
theorem restrictAssign_apply {n : ℕ} (d t u : BitString n) (i : Fin n) :
    restrictAssign d t u i = xor (d i) (t i && u i) := rfl

/-- Expansion of `restrictAssign` in terms of `bitXor` and `bitAnd`. -/
theorem restrictAssign_eq_bitXor_bitAnd {n : ℕ} (d t u : BitString n) :
    restrictAssign d t u = bitXor d (bitAnd t u) := rfl

/-- Characterization of `uniformBits n` as `PMF.uniformOfFintype (BitString n)`. -/
theorem uniformBits_eq_uniformOfFintype (n : ℕ) :
    uniformBits n = PMF.uniformOfFintype (BitString n) := rfl

/-- Point mass of `uniformBits n`. -/
theorem uniformBits_apply (n : ℕ) (x : BitString n) :
    uniformBits n x = (Fintype.card (BitString n) : ENNReal)⁻¹ := by
  rw [uniformBits_eq_uniformOfFintype, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Characterization of `genDist g` as `(uniformBits s).map g`. -/
theorem genDist_eq_map {s n : ℕ} (g : BitString s → BitString n) :
    genDist g = (uniformBits s).map g := rfl

/-- Characterization of `pmfXor X Y` via `PMF.bind` and `PMF.map`. -/
theorem pmfXor_eq_bind {n : ℕ} (X Y : PMF (BitString n)) :
    pmfXor X Y = X.bind fun x => Y.map fun y => bitXor x y := rfl

/-- Characterization of `pmfRestrict D T U` via `PMF.bind` and `PMF.map`. -/
theorem pmfRestrict_eq_bind {n : ℕ} (D T U : PMF (BitString n)) :
    pmfRestrict D T U = D.bind fun d => T.bind fun t => U.map fun u => restrictAssign d t u := rfl

/-- Characterization of `biasedNoise n p` via `bernoulliBits`. -/
theorem biasedNoise_eq_bernoulliBits (n p : ℕ) :
    biasedNoise n p = bernoulliBits n ((p : ℝ)⁻¹) := rfl

/-- Coordinatewise XOR is commutative. -/
theorem bitXor_comm {n : ℕ} (x y : BitString n) : bitXor x y = bitXor y x := by
  funext i; simp [bitXor, Bool.xor_comm]

/-- Coordinatewise XOR is associative. -/
theorem bitXor_assoc {n : ℕ} (x y z : BitString n) :
    bitXor (bitXor x y) z = bitXor x (bitXor y z) := by
  funext i; simp [bitXor]

/-- Coordinatewise XOR is self-inverse. -/
theorem bitXor_self {n : ℕ} (x : BitString n) : bitXor x x = fun _ => false := by
  funext i; simp [bitXor]

/-- XORing any distribution with `uniformBits n` yields `uniformBits n`. -/
theorem pmfXor_uniformBits_right {n : ℕ} (X : PMF (BitString n)) :
    pmfXor X (uniformBits n) = uniformBits n := by
  ext z
  simp only [pmfXor, uniformBits, PMF.bind_apply, PMF.map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hinner : ∀ x : BitString n,
      (∑' y : BitString n, if z = bitXor x y then (Fintype.card (BitString n) : ENNReal)⁻¹
        else 0) = (Fintype.card (BitString n) : ENNReal)⁻¹ := by
    intro x
    rw [tsum_eq_single (bitXor x z)]
    · have hxz : bitXor x (bitXor x z) = z := by
        funext i; simp [bitXor]
      simp [hxz]
    · intro y hy
      have hne : z ≠ bitXor x y := by
        intro hz
        apply hy
        subst hz
        funext i
        simp [bitXor]
      simp [hne]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, X.tsum_coe, one_mul]

/-- XORing `uniformBits n` on the left yields `uniformBits n`. -/
theorem pmfXor_uniformBits_left {n : ℕ} (Y : PMF (BitString n)) :
    pmfXor (uniformBits n) Y = uniformBits n := by
  have hcomm : pmfXor (uniformBits n) Y = pmfXor Y (uniformBits n) := by
    ext z
    simp only [pmfXor, PMF.bind_apply, PMF.map_apply]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun y => tsum_congr fun x => ?_
    rw [bitXor_comm x y]
    split_ifs <;> simp [mul_comm]
  rw [hcomm, pmfXor_uniformBits_right]

/-- The uniform distribution on `BitString n` is `bernoulliBits n (1 / 2)`. -/
theorem bernoulliBits_half (n : ℕ) : bernoulliBits n (1 / 2) = uniformBits n := by
  ext x
  simp only [bernoulliBits, uniformBits, PMF.ofFintype_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hp : (⟨min 1 (max 0 (1 / 2 : ℝ)), le_min zero_le_one (le_max_left 0 _)⟩ : NNReal) =
      (2 : NNReal)⁻¹ := by
    ext; norm_num
  have h1p : (1 - (2 : NNReal)⁻¹ : NNReal) = (2 : NNReal)⁻¹ := by
    ext; norm_num
  have hterm : ∀ i : Fin n,
      (if x i then (((2 : NNReal)⁻¹ : NNReal) : ENNReal)
        else ((1 - (2 : NNReal)⁻¹ : NNReal) : ENNReal)) = (2 : ENNReal)⁻¹ := by
    intro i
    rw [h1p]
    cases x i <;> simp
  simp only [hp]
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  simp [ENNReal.inv_pow]

/-! ### Group programs and block-products with spill -/

/-- A length-`n` group program (product) over a group `G`: a tuple `g : Fin n → G` computing
`x ↦ ∏ i, g i ^ x i` (in standard order or any permutation order). -/
structure GroupProgram (n : ℕ) (G : Type*) [Group G] where
  /-- The group element multiplied when bit `i` is `true`. -/
  elems : Fin n → G

namespace GroupProgram

variable {n : ℕ} {G : Type*} [Group G]

/-- Evaluate a group program in the order specified by a permutation `σ` of `Fin n`:
`x ↦ ∏_{j=0}^{n-1} g_{σ(j)}^{x_{σ(j)}}`. -/
@[expose] def evalOrder (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) (x : BitString n) : G :=
  ((List.finRange n).map fun j => if x (σ j) then P.elems (σ j) else 1).prod

/-- Evaluate a group program in standard order `0, 1, …, n - 1`. -/
@[expose] def eval (P : GroupProgram n G) (x : BitString n) : G :=
  P.evalOrder (Equiv.refl (Fin n)) x

/-- Embed a group program (in order `σ`) as a `Cslib.BranchingPrograms.MonoidProgram`. -/
@[expose] def toMonoidProgram (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) :
    Cslib.BranchingPrograms.MonoidProgram (Fin n) Bool G :=
  FreeMonoid.ofList <| (List.finRange n).map fun j =>
    Cslib.BranchingPrograms.Instruction.cond (σ j) (P.elems (σ j)) 1

/-- Evaluation of `toMonoidProgram` agrees with `evalOrder`. -/
theorem eval_toMonoidProgram (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) (x : BitString n) :
    (P.toMonoidProgram σ).eval x = P.evalOrder σ x := by
  rw [toMonoidProgram, evalOrder, Cslib.BranchingPrograms.MonoidProgram.eval,
    FreeMonoid.lift_apply, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, Cslib.BranchingPrograms.Instruction.eval_cond]
  cases x (σ j) <;> rfl

/-- Product expansion of `GroupProgram.evalOrder`. -/
theorem evalOrder_eq_prod (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) (x : BitString n) :
    P.evalOrder σ x =
      ((List.finRange n).map fun j => if x (σ j) then P.elems (σ j) else 1).prod := rfl

end GroupProgram

/-- An `(ℓ, w, q)`-block product with spill over a group `G` on `n` input bits.
There are `ℓ + 1` pairwise disjoint index sets `spill = I₀` (size `≤ q`) and
`blocks i = Iᵢ` for `i : Fin ℓ` (each of size `≤ w`). Evaluating on `x : BitString n` computes
`spillPrefix(x_{I₀}) * ∏_{i=0}^{ℓ-1} (blockFn i (x_{Iᵢ}) * spillAfter i (x_{I₀}))`.
This encompasses both the Boolean-exponent form `∏ᵢ gᵢ^{bᵢ(x_{Iᵢ})}` of Definition 1.2 and the
interleaved `G`-valued block products with spill used throughout Sections 5–8. -/
structure BlockProduct (n ℓ w q : ℕ) (G : Type*) [Group G] where
  /-- The spill index set `I₀ ⊆ Fin n`. -/
  spill : Finset (Fin n)
  /-- The `ℓ` block index sets `I₁, …, I_ℓ ⊆ Fin n`. -/
  blocks : Fin ℓ → Finset (Fin n)
  /-- The spill has size at most `q`. -/
  card_spill : spill.card ≤ q
  /-- Each block has size at most `w`. -/
  card_blocks : ∀ i, (blocks i).card ≤ w
  /-- The spill is disjoint from every block. -/
  disjoint_spill : ∀ i, Disjoint spill (blocks i)
  /-- Distinct blocks are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (blocks i) (blocks j)
  /-- Leading spill factor depending only on `x_{I₀}`. -/
  spillPrefix : (spill → Bool) → G
  /-- The `i`-th block factor depending only on `x_{Iᵢ}`. -/
  blockFn : ∀ i : Fin ℓ, (blocks i → Bool) → G
  /-- Interleaved spill factor after block `i`, depending only on `x_{I₀}`. -/
  spillAfter : Fin ℓ → (spill → Bool) → G

namespace BlockProduct

variable {n ℓ w q : ℕ} {G : Type*} [Group G]

/-- Evaluate a block product on `x : BitString n`. -/
@[expose] def eval (B : BlockProduct n ℓ w q G) (x : BitString n) : G :=
  B.spillPrefix (B.spill.restrict x) *
    ((List.finRange ℓ).map fun i =>
      B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i (B.spill.restrict x)).prod

/-- Product expansion of `BlockProduct.eval`. -/
theorem eval_eq_prod (B : BlockProduct n ℓ w q G) (x : BitString n) :
    B.eval x = B.spillPrefix (B.spill.restrict x) *
      ((List.finRange ℓ).map fun i =>
        B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i (B.spill.restrict x)).prod := rfl

/-- Construct a spill-free `(ℓ, w, 0)`-block product from Boolean-exponent factors
`x ↦ ∏_{i=0}^{ℓ-1} gᵢ^{bᵢ(x_{Iᵢ})}` as in Definition 1.2. -/
@[expose] def ofBoolExponents {n ℓ w : ℕ} (blocks : Fin ℓ → Finset (Fin n))
    (card_blocks : ∀ i, (blocks i).card ≤ w)
    (pairwise_disjoint : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (g : Fin ℓ → G) (b : ∀ i : Fin ℓ, (blocks i → Bool) → Bool) :
    BlockProduct n ℓ w 0 G where
  spill := ∅
  blocks := blocks
  card_spill := by simp
  card_blocks := card_blocks
  disjoint_spill := fun _ => disjoint_empty_left _
  pairwise_disjoint := pairwise_disjoint
  spillPrefix := fun _ => 1
  blockFn := fun i u => if b i u then g i else 1
  spillAfter := fun _ _ => 1

/-- Construct a spill-free `(n, 1, 0)`-block product from an arbitrary-order group program. -/
@[expose] def ofGroupProgram {n : ℕ} (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) :
    BlockProduct n n 1 0 G :=
  ofBoolExponents (fun i => {σ i}) (fun _ => by simp)
    (fun i j hij => Finset.disjoint_singleton.mpr (σ.injective.ne hij))
    (fun i => P.elems (σ i))
    (fun i u => u ⟨σ i, Finset.mem_singleton_self _⟩)

/-- `ofGroupProgram` computes the exact same function as `GroupProgram.evalOrder`. -/
theorem eval_ofGroupProgram {n : ℕ} (P : GroupProgram n G) (σ : Equiv.Perm (Fin n))
    (x : BitString n) :
    (ofGroupProgram P σ).eval x = P.evalOrder σ x := by
  simp only [ofGroupProgram, ofBoolExponents, eval, GroupProgram.evalOrder, one_mul, mul_one]
  congr 1

/-- Conditioning a block product on a fixed spill assignment `a : B.spill → Bool` yields a
spill-free `(ℓ, w, 0)`-block product whose evaluation agrees whenever `B.spill.restrict x = a`
(provided `ℓ ≥ 1`; for `ℓ = 0`, `B.eval x = B.spillPrefix a`). -/
@[expose] def fixSpill (B : BlockProduct n ℓ w q G) (_hℓ : 0 < ℓ) (a : B.spill → Bool) :
    BlockProduct n ℓ w 0 G where
  spill := ∅
  blocks := B.blocks
  card_spill := by simp
  card_blocks := B.card_blocks
  disjoint_spill := fun _ => disjoint_empty_left _
  pairwise_disjoint := B.pairwise_disjoint
  spillPrefix := fun _ => 1
  blockFn := fun i u =>
    (if i.val = 0 then B.spillPrefix a else 1) * B.blockFn i u * B.spillAfter i a
  spillAfter := fun _ _ => 1

/-- The blocks of `B.fixSpill hℓ a` coincide with `B.blocks`. -/
theorem fixSpill_blocks (B : BlockProduct n ℓ w q G) (hℓ : 0 < ℓ) (a : B.spill → Bool) :
    (B.fixSpill hℓ a).blocks = B.blocks := rfl

/-- The `i`-th block function of `B.fixSpill hℓ a`. -/
theorem fixSpill_blockFn (B : BlockProduct n ℓ w q G) (hℓ : 0 < ℓ) (a : B.spill → Bool)
    (i : Fin ℓ) (u : B.blocks i → Bool) :
    (B.fixSpill hℓ a).blockFn i u =
      (if i.val = 0 then B.spillPrefix a else 1) * B.blockFn i u * B.spillAfter i a := rfl

/-- Evaluation of `fixSpill` agrees with `B.eval` on every input matching the spill assignment `a`.
-/
theorem eval_fixSpill (B : BlockProduct n ℓ w q G) (hℓ : 0 < ℓ) (a : B.spill → Bool)
    (x : BitString n) (hx : B.spill.restrict x = a) :
    (B.fixSpill hℓ a).eval x = B.eval x := by
  simp only [fixSpill, eval, one_mul, mul_one, hx]
  cases ℓ with
  | zero => exact absurd hℓ (Nat.lt_irrefl 0)
  | succ m =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    simp only [Fin.val_zero, ↓reduceIte, mul_assoc]
    congr 2
    rw [List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp [Function.comp]

/-- Relaxing the width and spill upper bounds preserves evaluation. -/
@[expose] def weaken {w' q' : ℕ} (B : BlockProduct n ℓ w q G) (hw : w ≤ w') (hq : q ≤ q') :
    BlockProduct n ℓ w' q' G where
  spill := B.spill
  blocks := B.blocks
  card_spill := B.card_spill.trans hq
  card_blocks := fun i => (B.card_blocks i).trans hw
  disjoint_spill := B.disjoint_spill
  pairwise_disjoint := B.pairwise_disjoint
  spillPrefix := B.spillPrefix
  blockFn := B.blockFn
  spillAfter := B.spillAfter

/-- `weaken` leaves evaluation unchanged. -/
theorem eval_weaken {w' q' : ℕ} (B : BlockProduct n ℓ w q G) (hw : w ≤ w') (hq : q ≤ q')
    (x : BitString n) :
    (B.weaken hw hq).eval x = B.eval x := by
  unfold weaken eval
  rfl

end BlockProduct

/-- A spill-free matrix-valued `(ℓ, w, 0)`-block product over `Matrix (Fin d) (Fin d) ℂ`. -/
structure MatrixBlockProduct (n ℓ w d : ℕ) where
  /-- The `ℓ` block index sets `I₁, …, I_ℓ ⊆ Fin n`. -/
  blocks : Fin ℓ → Finset (Fin n)
  /-- Each block has size at most `w`. -/
  card_blocks : ∀ i, (blocks i).card ≤ w
  /-- Distinct blocks are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (blocks i) (blocks j)
  /-- The `i`-th matrix-valued block factor. -/
  blockFn : ∀ i : Fin ℓ, (blocks i → Bool) → Matrix (Fin d) (Fin d) ℂ

namespace MatrixBlockProduct

/-- Evaluate a matrix block product on `x : BitString n`. -/
@[expose] def eval {n ℓ w d : ℕ} (M : MatrixBlockProduct n ℓ w d) (x : BitString n) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((List.finRange ℓ).map fun i => M.blockFn i ((M.blocks i).restrict x)).prod

/-- Map a spill-free group block product through a matrix representation `ρ : G →* M_d(ℂ)`. -/
@[expose] def ofGroupBlockProduct {n ℓ w d : ℕ} {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (B : BlockProduct n ℓ w 0 G)
    (_hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) :
    MatrixBlockProduct n ℓ w d where
  blocks := B.blocks
  card_blocks := B.card_blocks
  pairwise_disjoint := B.pairwise_disjoint
  blockFn := fun i u => ρ (B.blockFn i u)

/-- Evaluation of `ofGroupBlockProduct` is `ρ (B.eval x)`. -/
theorem eval_ofGroupBlockProduct {n ℓ w d : ℕ} {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (B : BlockProduct n ℓ w 0 G)
    (hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) (x : BitString n) :
    (ofGroupBlockProduct ρ B hconst).eval x = ρ (B.eval x) := by
  have hsp := hconst (B.spill.restrict x)
  simp only [ofGroupBlockProduct, eval, BlockProduct.eval, hsp.1, one_mul]
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Function.comp, hsp.2 i]

end MatrixBlockProduct

/-! ### Fooling notions for distributions and generators -/

/-- A distribution `D` on `BitString n` `ε`-fools a function `f : BitString n → α` if `f(D)` and
`f(U_n)` are within statistical (total variation) distance `ε`. -/
@[expose] def FoolsFn {n : ℕ} {α : Type*} [Fintype α]
    (D : PMF (BitString n)) (ε : ℝ) (f : BitString n → α) : Prop :=
  dist (D.map f) ((uniformBits n).map f) ≤ ε

/-- Characterization of `FoolsFn` in terms of statistical distance. -/
theorem foolsFn_iff {n : ℕ} {α : Type*} [Fintype α]
    {D : PMF (BitString n)} {ε : ℝ} {f : BitString n → α} :
    FoolsFn D ε f ↔ dist (D.map f) ((uniformBits n).map f) ≤ ε := Iff.rfl

/-- A distribution `D` `ε`-fools all length-`n` group programs over `G` (in standard order). -/
@[expose] def FoolsGroupPrograms {n : ℕ} (G : Type*) [Group G] [Fintype G]
    (D : PMF (BitString n)) (ε : ℝ) : Prop :=
  ∀ P : GroupProgram n G, FoolsFn D ε P.eval

/-- A distribution `D` `ε`-fools all length-`n` group programs over `G` in any order. -/
@[expose] def FoolsAnyOrderGroupPrograms {n : ℕ} (G : Type*) [Group G] [Fintype G]
    (D : PMF (BitString n)) (ε : ℝ) : Prop :=
  ∀ (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)), FoolsFn D ε (P.evalOrder σ)

/-- A distribution `D` `ε`-fools all `(ℓ, w, q)`-block products over `G`. -/
@[expose] def FoolsBlockProducts {n : ℕ} (ℓ w q : ℕ) (G : Type*) [Group G] [Fintype G]
    (D : PMF (BitString n)) (ε : ℝ) : Prop :=
  ∀ B : BlockProduct n ℓ w q G, FoolsFn D ε B.eval

/-- The matrix expectation `𝔼_{x ~ D}[M(x)]`. -/
@[expose] noncomputable def matrixExpect {n d : ℕ} (D : PMF (BitString n))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ x : BitString n, (D x).toReal • M x

/-- Sum expansion of `matrixExpect`. -/
theorem matrixExpect_eq_sum {n d : ℕ} (D : PMF (BitString n))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    matrixExpect D M = ∑ x : BitString n, (D x).toReal • M x := rfl

/-- A distribution `D` `ε`-fools a matrix-valued function `M` in Euclidean operator norm. -/
@[expose] def FoolsMatrix {n d : ℕ} (D : PMF (BitString n)) (ε : ℝ)
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ‖matrixExpect D M - matrixExpect (uniformBits n) M‖ ≤ ε

/-- Monotonicity of `FoolsFn` in `ε`. -/
theorem FoolsFn.mono {n : ℕ} {α : Type*} [Fintype α]
    {D : PMF (BitString n)} {ε₁ ε₂ : ℝ} {f : BitString n → α}
    (h : FoolsFn D ε₁ f) (hε : ε₁ ≤ ε₂) : FoolsFn D ε₂ f :=
  h.trans hε

/-- Post-processing preserves statistical-distance fooling. -/
theorem FoolsFn.comp {n : ℕ} {α β : Type*} [Fintype α]
    [Fintype β] {D : PMF (BitString n)} {ε : ℝ}
    {f : BitString n → α} (h : FoolsFn D ε f) (g : α → β) :
    FoolsFn D ε (g ∘ f) := by
  unfold FoolsFn at h ⊢
  rw [← PMF.map_comp, ← PMF.map_comp]
  exact (Cslib.Probability.PMF.dist_map_le (D.map f) ((uniformBits n).map f) g).trans h

/-! ### Unitary spectral separation, mixing groups, and Dedekind groups -/

/-- The set `𝒰_θ(d)` of `d × d` unitary matrices whose eigenvalues `λ` all satisfy
`λ = exp(2πi φ)` for some `φ ∈ [-1/2, 1/2]` with `|φ| ≥ θ` (equivalently, no eigenvalue lies
within angular distance `< 2πθ` of `1`). -/
@[expose] def UnitarySeparated (θ : ℝ) (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  M ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    ∀ (lam : ℂ) (v : Fin d → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      ∃ phi : ℝ, |phi| ≤ 1 / 2 ∧ θ ≤ |phi| ∧ lam = Complex.exp (2 * Real.pi * Complex.I * phi)

/-- Convert a `TauCeti.IrrepModel ℂ G` to a matrix homomorphism
`G →* Matrix (Fin m.dim) (Fin m.dim) ℂ` in its canonical orthonormal basis. -/
@[expose] noncomputable def irrepMatrix {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) : G →* Matrix (Fin m.dim) (Fin m.dim) ℂ where
  toFun g := LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.rep g).toLinearMap
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul]

/-- Matrix representation formula for `irrepMatrix`. -/
theorem irrepMatrix_apply {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) (g : G) :
    irrepMatrix m g = LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.rep g).toLinearMap :=
  rfl

/-- A finite group `G` is **mixing** if for every unitary irreducible representation `ρ` (in
standard matrix form) and every `g : G`, whenever `ρ(g) ≠ 1`, the matrix `ρ(g)` does not have `1`
as an eigenvalue. (This is the intended condition of Section 3/4/9; see `DedekindMixing.lean` for
a counterexample showing why the literal wording in Definition `def:mixing` requiring `g ≠ 1`
instead of `ρ(g) ≠ 1` fails on the Dedekind group `ZMod 2 × ZMod 2`.) -/
@[expose] def IsMixing (G : Type*) [Group G] : Prop :=
  let _ : TopologicalSpace G := ⊥
  ∀ (c : TauCeti.IrrepClass ℂ G) (g : G),
    irrepMatrix c.model g ≠ 1 →
      ∀ v : Fin c.model.dim → ℂ, irrepMatrix c.model g *ᵥ v = v → v = 0

/-- A finite group `G` is **`θ`-mixing** (Definition in Section 5) if for every unitary irreducible
representation `ρ` in the canonical skeleton and every `g : G`, whenever `ρ(g) ≠ 1` we have
`ρ(g) ∈ 𝒰_θ(d_ρ)`. -/
@[expose] def IsThetaMixing (θ : ℝ) (G : Type*) [Group G] : Prop :=
  let _ : TopologicalSpace G := ⊥
  ∀ (c : TauCeti.IrrepClass ℂ G) (g : G),
    irrepMatrix c.model g ≠ 1 → UnitarySeparated θ c.model.dim (irrepMatrix c.model g)

/-- A group `G` is a **Dedekind group** if every subgroup of `G` is normal. -/
@[expose] def IsDedekindGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.Normal

/-- A finite group `G` is a **Hamiltonian group** if it is a non-commutative Dedekind group. -/
@[expose] def IsHamiltonianGroup (G : Type*) [Group G] : Prop :=
  IsDedekindGroup G ∧ ¬ ∀ a b : G, a * b = b * a

/-! ### Non-commutative finite `p`-group examples from Section 1.1 -/

/-- The quaternion group `ℚ₈ = QuaternionGroup 2` is a non-commutative `2`-group of order `8`. -/
theorem isPGroup_quaternionGroup_two : IsPGroup 2 (QuaternionGroup 2) := by
  rw [IsPGroup.iff_card]
  exact ⟨3, by simp [QuaternionGroup.card]⟩

/-- The quaternion group `ℚ₈` is non-commutative. -/
theorem not_comm_quaternionGroup_two :
    ∃ a b : QuaternionGroup 2, a * b ≠ b * a := by
  refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, ?_⟩
  decide

/-- The dihedral group `𝔻_{2^t}` is a `2`-group of order `2^(t + 1)`. -/
theorem isPGroup_dihedralGroup_two_pow (t : ℕ) : IsPGroup 2 (DihedralGroup (2 ^ t)) := by
  rw [IsPGroup.iff_card]
  refine ⟨t + 1, ?_⟩
  rw [Nat.card_eq_fintype_card, DihedralGroup.card, pow_succ']

/-- The dihedral group `𝔻₄` (`t = 2`, order `8`) is non-commutative. -/
theorem not_comm_dihedralGroup_four :
    ∃ a b : DihedralGroup (2 ^ 2), a * b ≠ b * a := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  decide

/-- The 3×3 Heisenberg (unitriangular) group over `ZMod p`, represented by triples
`(a, b, c) ∈ (ZMod p)³` corresponding to `[[1, a, c], [0, 1, b], [0, 0, 1]]`. -/
@[ext]
structure Unitriangular3 (p : ℕ) where
  /-- Superdiagonal entry `(1, 2)`. -/
  a : ZMod p
  /-- Superdiagonal entry `(2, 3)`. -/
  b : ZMod p
  /-- Corner entry `(1, 3)`. -/
  c : ZMod p
deriving DecidableEq

instance (p : ℕ) [NeZero p] : Fintype (Unitriangular3 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p × ZMod p)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun u => (u.a, u.b, u.c)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance (p : ℕ) : Group (Unitriangular3 p) where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply Unitriangular3.ext
    · change x.a + y.a + z.a = x.a + (y.a + z.a); ring
    · change x.b + y.b + z.b = x.b + (y.b + z.b); ring
    · change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul x := by
    apply Unitriangular3.ext
    · change (0 : ZMod p) + x.a = x.a; ring
    · change (0 : ZMod p) + x.b = x.b; ring
    · change (0 : ZMod p) + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    apply Unitriangular3.ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    apply Unitriangular3.ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change -x.c + x.a * x.b + x.c + (-x.a) * x.b = 0; ring

/-- For any prime `p`, the 3×3 unitriangular group over `ZMod p` is a non-commutative `p`-group
of order `p ^ 3`. -/
theorem isPGroup_unitriangular3 {p : ℕ} [Fact p.Prime] :
    IsPGroup p (Unitriangular3 p) := by
  rw [IsPGroup.iff_card]
  refine ⟨3, ?_⟩
  have hcard : Fintype.card (Unitriangular3 p) = p ^ 3 := by
    have heq : Fintype.card (Unitriangular3 p) = Fintype.card (ZMod p × ZMod p × ZMod p) :=
      Fintype.card_congr
        { toFun := fun u => (u.a, u.b, u.c)
          invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [heq]
    simp [ZMod.card, pow_succ]
    ring
  rw [Nat.card_eq_fintype_card, hcard]

/-- For any prime `p`, `Unitriangular3 p` is non-commutative. -/
theorem not_comm_unitriangular3 {p : ℕ} [Fact p.Prime] :
    ∃ x y : Unitriangular3 p, x * y ≠ y * x := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
  intro h
  have hc : ((⟨1, 0, 0⟩ : Unitriangular3 p) * ⟨0, 1, 0⟩).c =
      ((⟨0, 1, 0⟩ : Unitriangular3 p) * ⟨1, 0, 0⟩).c := congrArg Unitriangular3.c h
  change (0 : ZMod p) + 0 + 1 * 1 = 0 + 0 + 0 * 0 at hc
  simp at hc

end Papers.arxiv_2506_01832
