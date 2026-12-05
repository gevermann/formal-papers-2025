module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.RealAlgebraic.Controlled
import CslibFrontier.Computability.Complexity.RealAlgebraic.ControlledFeasibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Polynomial Systems (`QPS⁰`) and the Complexity Class `∃ℝ`

This module formalizes Definition 1 (`definition:qps-und-existr`) of Meer and Wurm
(`arXiv:2502.00680`), introducing rational quadratic polynomial systems `QPS⁰` and the complexity
class `∃ℝ` as the downward closure of `QPS⁰` under polynomial-time many-one reductions.

## Main definitions

* `Papers.arxiv_2502_00680.QuadPoly`: a rational polynomial of degree at most `2` given by a
  constant term, linear terms, and quadratic terms.
* `Papers.arxiv_2502_00680.QPSInstance`: an instance of `QPS⁰` specifying the variable count and
  a finite list of rational quadratic polynomials.
* `Papers.arxiv_2502_00680.QPS0`: the binary decision language of real-solvable `QPS⁰` instances.
* `Papers.arxiv_2502_00680.ExistsR`: the complexity class `∃ℝ` of languages polynomial-time
  many-one reducible to `QPS0`.
* `Papers.arxiv_2502_00680.ExistsRComplete`: completeness for `∃ℝ` under polynomial-time
  many-one reductions.

## Main results

* `Papers.arxiv_2502_00680.QuadPoly.totalDegree_toMvPolynomial_le`: every `QuadPoly` represents
  a rational multivariate polynomial of total degree at most `2`.
* `Papers.arxiv_2502_00680.QPS0_mem_PSPACE`: `QPS0 ∈ PSPACE` (Canny's upper bound), proved
  unconditionally under standard Lean axioms via controlled real-algebraic feasibility.
* `Papers.arxiv_2502_00680.ExistsR_subset_PSPACE`: `∃ℝ ⊆ PSPACE`.
* `Papers.arxiv_2502_00680.QPS0_isDecidable`: `QPS0` is Turing-decidable.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity Cslib.Complexity.RealAlgebraic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open MvPolynomial

/-! ### Rational quadratic polynomials and `QPS⁰` instances -/

/-- A rational multivariate polynomial of degree at most `2`, specified by a rational constant term,
a list of linear terms `(i, c)` representing `c * x_i`, and a list of quadratic terms `((i, j), c)`
representing `c * x_i * x_j`. -/
@[ext]
structure QuadPoly where
  /-- Constant coefficient. -/
  const : ℚ
  /-- Linear terms `(i, c)` representing `c * x_i`. -/
  lin : List (ℕ × ℚ)
  /-- Quadratic terms `((i, j), c)` representing `c * x_i * x_j`. -/
  quad : List ((ℕ × ℕ) × ℚ)
  deriving DecidableEq, Repr

/-- An instance of the decision problem `QPS⁰` (Definition 1(a)): a number of real variables `m`
and a finite list of rational quadratic polynomials `f_1, ..., f_n ∈ ℚ[x_1, ..., x_m]`. -/
@[ext]
structure QPSInstance where
  /-- Number of real variables `m`. -/
  numVars : ℕ
  /-- System of quadratic polynomials `f_1, ..., f_n`. -/
  polys : List QuadPoly
  deriving DecidableEq, Repr

/-- Real evaluation of a `QuadPoly` at `x : Fin m → ℝ`. Terms referencing indices `≥ m` contribute
zero. -/
@[expose] def QuadPoly.eval {m : ℕ} (x : Fin m → ℝ) (p : QuadPoly) : ℝ :=
  (p.const : ℝ) +
    (p.lin.map fun t => if h : t.1 < m then (t.2 : ℝ) * x ⟨t.1, h⟩ else 0).sum +
    (p.quad.map fun t =>
      if h : t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * x ⟨t.1.1, h.1⟩ * x ⟨t.1.2, h.2⟩ else 0).sum

/-- Evaluation of a `QuadPoly` in terms of its `const`, `lin`, and `quad` components. -/
theorem QuadPoly.eval_mk {m : ℕ} (x : Fin m → ℝ) (c : ℚ) (lin : List (ℕ × ℚ))
    (quad : List ((ℕ × ℕ) × ℚ)) :
    (QuadPoly.mk c lin quad).eval x =
      (c : ℝ) +
        (lin.map fun t => if h : t.1 < m then (t.2 : ℝ) * x ⟨t.1, h⟩ else 0).sum +
        (quad.map fun t =>
          if h : t.1.1 < m ∧ t.1.2 < m then (t.2 : ℝ) * x ⟨t.1.1, h.1⟩ * x ⟨t.1.2, h.2⟩
          else 0).sum := rfl

/-- The rational multivariate polynomial `MvPolynomial (Fin m) ℚ` represented by `p : QuadPoly`. -/
noncomputable def QuadPoly.toMvPolynomial (m : ℕ) (p : QuadPoly) : MvPolynomial (Fin m) ℚ :=
  C p.const +
    (p.lin.map fun t => if h : t.1 < m then C t.2 * X ⟨t.1, h⟩ else 0).sum +
    (p.quad.map fun t =>
      if h : t.1.1 < m ∧ t.1.2 < m then C t.2 * X ⟨t.1.1, h.1⟩ * X ⟨t.1.2, h.2⟩ else 0).sum

private theorem totalDegree_list_sum_le {σ R : Type*} [CommSemiring R] {d : ℕ}
    {l : List (MvPolynomial σ R)} (hl : ∀ q ∈ l, q.totalDegree ≤ d) :
    l.sum.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.sum_cons]
    exact (totalDegree_add q qs.sum).trans
      (max_le (hl q (by simp)) (ih fun r hr => hl r (by simp [hr])))

/-- Every `QuadPoly` represents a rational multivariate polynomial of total degree at most `2`. -/
theorem QuadPoly.totalDegree_toMvPolynomial_le (m : ℕ) (p : QuadPoly) :
    (p.toMvPolynomial m).totalDegree ≤ 2 := by
  unfold QuadPoly.toMvPolynomial
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans (Nat.zero_le 2)
  · refine totalDegree_list_sum_le fun q hq => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    split_ifs with h
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; omega)
    · simp
  · refine totalDegree_list_sum_le fun q hq => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    split_ifs with h
    · have h1 : (C t.2 * X ⟨t.1.1, h.1⟩ : MvPolynomial (Fin m) ℚ).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
      have h2 : (X ⟨t.1.2, h.2⟩ : MvPolynomial (Fin m) ℚ).totalDegree ≤ 1 := by
        rw [totalDegree_X]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)
    · simp

private theorem eval₂_list_sum {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (l : List (MvPolynomial σ R)) :
    eval₂ f x l.sum = (l.map (eval₂ f x)).sum := by
  induction l with
  | nil => simp
  | cons q qs ih => simp [ih]

/-- Evaluating `p.toMvPolynomial m` at `x : Fin m → ℝ` agrees with `p.eval x`. -/
theorem QuadPoly.eval₂_toMvPolynomial {m : ℕ} (x : Fin m → ℝ) (p : QuadPoly) :
    eval₂ (Rat.castHom ℝ) x (p.toMvPolynomial m) = p.eval x := by
  unfold QuadPoly.toMvPolynomial QuadPoly.eval
  rw [eval₂_add, eval₂_add, eval₂_C, eval₂_list_sum, eval₂_list_sum, List.map_map, List.map_map]
  simp only [Rat.coe_castHom, Function.comp_def]
  congr 1
  · congr 1
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    split_ifs <;> simp
  · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    split_ifs <;> simp

/-- A `QPSInstance` is solvable iff there exists a common real root `x ∈ ℝ^m` of all polynomials
in the system. -/
@[expose] def QPSInstance.IsSolvable (inst : QPSInstance) : Prop :=
  ∃ x : Fin inst.numVars → ℝ, ∀ p ∈ inst.polys, p.eval x = 0

/-- Characterization of `QPSInstance.IsSolvable`. -/
theorem QPSInstance.isSolvable_iff (inst : QPSInstance) :
    inst.IsSolvable ↔ ∃ x : Fin inst.numVars → ℝ, ∀ p ∈ inst.polys, p.eval x = 0 :=
  Iff.rfl

/-! ### Canonical binary encoding and polynomial-time decoding -/

/-- Tuple representation of `QuadPoly` for binary encoding. -/
private abbrev QuadPolyTuple := ℚ × (List (ℕ × ℚ) × List ((ℕ × ℕ) × ℚ))

private def quadPolyEquiv : QuadPoly ≃ QuadPolyTuple where
  toFun p := (p.const, (p.lin, p.quad))
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev encQuadPolyTuple : QuadPolyTuple ↪ List Bool :=
  encPair encRat
    (encPair (encList (encPair encUnary encRat))
      (encList (encPair (encPair encUnary encUnary) encRat)))

/-- Binary encoding of a rational quadratic polynomial. Variable indices are encoded in unary and
rational coefficients in binary via `encRat`. -/
def encQuadPoly : QuadPoly ↪ List Bool :=
  quadPolyEquiv.toEmbedding.trans encQuadPolyTuple

/-- Explicit pair-encoding formula for `encQuadPoly`. -/
theorem encQuadPoly_apply (p : QuadPoly) :
    encQuadPoly p =
      encPair encRat
        (encPair (encList (encPair encUnary encRat))
          (encList (encPair (encPair encUnary encUnary) encRat)))
        (p.const, (p.lin, p.quad)) := by
  rfl

private def qpsEquiv : QPSInstance ≃ ℕ × List QuadPoly where
  toFun inst := (inst.numVars, inst.polys)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of a `QPS⁰` instance over `{0, 1}*`. -/
def encQPS : QPSInstance ↪ List Bool :=
  qpsEquiv.toEmbedding.trans (encPair encUnary (encList encQuadPoly))

/-- Explicit pair-encoding formula for `encQPS`. -/
theorem encQPS_apply (inst : QPSInstance) :
    encQPS inst = encPair encUnary (encList encQuadPoly) (inst.numVars, inst.polys) := by
  rfl

private def decodeIntBin (w : List Bool) : ℤ :=
  match w with
  | [] => 0
  | false :: rest => (ofBits rest : ℤ)
  | true :: rest => -((ofBits rest : ℤ))

private theorem decodeIntBin_encIntBin (z : ℤ) : decodeIntBin (encIntBin z) = z := by
  rw [encIntBin_apply]
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, not_lt.mpr, decide_false, decodeIntBin,
      Int.natAbs_natCast]
    exact congrArg Nat.cast (Nat.foldr_bit_bits n)
  | negSucc n =>
    simp only [Int.negSucc_lt_zero, decide_true, decodeIntBin, Int.natAbs_negSucc, ofBits]
    rw [Nat.foldr_bit_bits (n + 1)]
    omega

private theorem computableInPolyTime_decodeIntBin :
    ComputableInPolyTime decodeIntBin encBits encIntBin := by
  have h : ComputableInPolyTime
      (fun w : List Bool =>
        if w.isEmpty then (0 : ℤ)
        else if w.headD false then -((ofBits w.tail : ℕ) : ℤ)
        else ((ofBits w.tail : ℕ) : ℤ))
      encBits encIntBin := by
    fun_prop
  refine h.of_enc_eq fun w => congrArg encIntBin ?_
  rcases w with _ | ⟨_ | _, rest⟩ <;> rfl

/-- Total polynomial-time decoder for `encIntBin`. -/
def intBinDecoder : Decoder encIntBin where
  decode := decodeIntBin
  decode_enc := decodeIntBin_encIntBin
  computable := computableInPolyTime_decodeIntBin.exists_degree

/-- Total polynomial-time decoder for `encRat`. -/
def ratDecoder : Decoder encRat where
  decode w :=
    let p := (Decoder.pair intBinDecoder Decoder.nat).decode w
    Rat.divInt p.1 (p.2 : ℤ)
  decode_enc q := by
    dsimp only
    rw [encRat_apply, Decoder.decode_enc]
    exact Rat.num_divInt_den q
  computable := by
    have h : ComputableInPolyTime
        (fun w : List Bool =>
          Rat.divInt ((Decoder.pair intBinDecoder Decoder.nat).decode w).1
            (((Decoder.pair intBinDecoder Decoder.nat).decode w).2 : ℤ))
        encBits encRat := by
      have hp := (Decoder.pair intBinDecoder Decoder.nat).computableInPolyTime
      have h1 : ComputableInPolyTime
          (fun w : List Bool => ((Decoder.pair intBinDecoder Decoder.nat).decode w).1)
          encBits encIntBin := (ComputableInPolyTime.fst encIntBin encNat).comp hp
      have h2 : ComputableInPolyTime
          (fun w : List Bool => (((Decoder.pair intBinDecoder Decoder.nat).decode w).2 : ℤ))
          encBits encIntBin :=
        intBin_natCast.comp ((ComputableInPolyTime.snd encIntBin encNat).comp hp)
      exact rat_divInt' h1 h2
    exact h.exists_degree

/-- Total polynomial-time decoder for `encQuadPoly`. -/
def quadPolyDecoder : Decoder encQuadPoly :=
  (Decoder.pair ratDecoder
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.unary ratDecoder))
      (Decoder.list (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) ratDecoder)))).map
    quadPolyEquiv.symm quadPolyEquiv
    (fun _ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `encQPS`. -/
def qpsDecoder : Decoder encQPS :=
  (Decoder.pair Decoder.unary (Decoder.list quadPolyDecoder)).map
    qpsEquiv.symm qpsEquiv
    (fun _ => rfl) (fun _ => rfl)

/-- Polynomial-time check whether a bit string is a canonical `encQPS` encoding. -/
def isValidQPS (w : List Bool) : Bool :=
  decide (encQPS (qpsDecoder.decode w) = w)

/-- `isValidQPS w = true` iff `w` is the canonical encoding of some `QPSInstance`. -/
theorem isValidQPS_eq_true_iff (w : List Bool) :
    isValidQPS w = true ↔ ∃ inst : QPSInstance, encQPS inst = w := by
  simp only [isValidQPS, decide_eq_true_eq]
  exact ⟨fun h => ⟨qpsDecoder.decode w, h⟩, fun ⟨inst, h⟩ => by rw [← h, qpsDecoder.decode_enc]⟩

/-- Recognizing valid `QPS⁰` encodings is computable in polynomial time. -/
theorem computableInPolyTime_isValidQPS :
    ComputableInPolyTime isValidQPS encBits encBool := by
  have henc : ComputableInPolyTime (fun inst : QPSInstance => encQPS inst) encQPS encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hre : ComputableInPolyTime (fun w : List Bool => encQPS (qpsDecoder.decode w))
      encBits encBits :=
    henc.comp qpsDecoder.computableInPolyTime
  have heq : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool := by
    fun_prop
  exact heq.comp (hre.prod ComputableInPolyTime.id')

/-! ### `QPS⁰`, `∃ℝ`, and `∃ℝ`-completeness (Definition 1) -/

/-- The decision problem `QPS⁰` (Definition 1(a)): binary encodings of real-solvable systems of
rational quadratic polynomial equations. -/
def QPS0 : Set (List Bool) :=
  {w | ∃ inst : QPSInstance, encQPS inst = w ∧ inst.IsSolvable}

/-- An encoded `QPSInstance` belongs to `QPS0` iff it is solvable over `ℝ`. -/
theorem encQPS_mem_QPS0_iff (inst : QPSInstance) :
    encQPS inst ∈ QPS0 ↔ inst.IsSolvable := by
  constructor
  · rintro ⟨inst', h, hs⟩
    exact encQPS.injective h ▸ hs
  · intro hs
    exact ⟨inst, rfl, hs⟩

/-- Membership in `QPS0` via `isValidQPS` and `qpsDecoder`. -/
theorem mem_QPS0_iff (w : List Bool) :
    w ∈ QPS0 ↔ isValidQPS w = true ∧ (qpsDecoder.decode w).IsSolvable := by
  constructor
  · rintro ⟨inst, rfl, hs⟩
    exact ⟨(isValidQPS_eq_true_iff _).mpr ⟨inst, rfl⟩, by rwa [qpsDecoder.decode_enc]⟩
  · rintro ⟨hv, hs⟩
    exact ⟨qpsDecoder.decode w, of_decide_eq_true hv, hs⟩

/-- The complexity class `∃ℝ` (Definition 1(b)): all decision problems `L ⊆ {0, 1}*`
polynomial-time many-one reducible to `QPS0`. -/
def ExistsR : Set (Set (List Bool)) :=
  {L | PolyTimeReducible encBits encBits L QPS0}

/-- Membership characterization for `ExistsR`. -/
theorem mem_ExistsR_iff {L : Set (List Bool)} :
    L ∈ ExistsR ↔ PolyTimeReducible encBits encBits L QPS0 :=
  Iff.rfl

/-- `QPS0` belongs to `∃ℝ`. -/
theorem QPS0_mem_ExistsR : QPS0 ∈ ExistsR :=
  PolyTimeReducible.refl encBits QPS0

/-- `∃ℝ` is closed downward under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ExistsR {A B : Set (List Bool)}
    (hAB : PolyTimeReducible encBits encBits A B) (hB : B ∈ ExistsR) : A ∈ ExistsR :=
  hAB.trans hB

/-- A language `L ⊆ {0, 1}*` is `∃ℝ`-complete iff `L ∈ ∃ℝ` and every language in `∃ℝ` reduces to
`L` in polynomial time. -/
def ExistsRComplete (L : Set (List Bool)) : Prop :=
  L ∈ ExistsR ∧ ∀ A ∈ ExistsR, PolyTimeReducible encBits encBits A L

/-- `L` is `∃ℝ`-complete iff `L ∈ ∃ℝ` and `QPS0 ≤ₘᵖ L`. -/
theorem existsRComplete_iff {L : Set (List Bool)} :
    ExistsRComplete L ↔ L ∈ ExistsR ∧ PolyTimeReducible encBits encBits QPS0 L :=
  ⟨fun ⟨hL, hH⟩ => ⟨hL, hH QPS0 QPS0_mem_ExistsR⟩,
   fun ⟨hL, hQ⟩ => ⟨hL, fun _ hA => hA.trans hQ⟩⟩

/-- `QPS0` is `∃ℝ`-complete. -/
theorem QPS0_existsRComplete : ExistsRComplete QPS0 :=
  existsRComplete_iff.mpr ⟨QPS0_mem_ExistsR, PolyTimeReducible.refl encBits QPS0⟩

/-! ### Clearing denominators and controlled polynomial family for `QPS⁰` -/

/-- Product of all coefficient denominators occurring in `p : QuadPoly`. -/
def QuadPoly.commonDen (p : QuadPoly) : ℕ :=
  let d1 := p.lin.foldl (fun acc t => acc * t.2.den) p.const.den
  p.quad.foldl (fun acc t => acc * t.2.den) d1

private theorem foldl_mul_pos {α : Type*} (f : α → ℕ) (hf : ∀ a, 0 < f a)
    (l : List α) (init : ℕ) (hinit : 0 < init) :
    0 < l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih => exact ih (init * f a) (Nat.mul_pos hinit (hf a))

/-- `QuadPoly.commonDen p` is always strictly positive. -/
theorem QuadPoly.commonDen_pos (p : QuadPoly) : 0 < p.commonDen := by
  unfold QuadPoly.commonDen
  exact foldl_mul_pos (fun t : (ℕ × ℕ) × ℚ => t.2.den) (fun t => t.2.pos) p.quad _
    (foldl_mul_pos (fun t : ℕ × ℚ => t.2.den) (fun t => t.2.pos) p.lin p.const.den p.const.pos)

private theorem dvd_foldl_mul_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ∣ l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => exact dvd_refl init
  | cons a l ih => exact dvd_trans (dvd_mul_right init (f a)) (ih (init * f a))

private theorem dvd_foldl_mul_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ)
    {x : α} (hx : x ∈ l) : f x ∣ l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dvd_trans (dvd_mul_left (f x) init) (dvd_foldl_mul_init f l (init * f x))
    · exact ih (init * f a) hx

private theorem QuadPoly.const_den_dvd_commonDen (p : QuadPoly) :
    p.const.den ∣ p.commonDen := by
  unfold QuadPoly.commonDen
  exact dvd_trans (dvd_foldl_mul_init _ p.lin p.const.den) (dvd_foldl_mul_init _ p.quad _)

private theorem QuadPoly.lin_den_dvd_commonDen (p : QuadPoly) {t : ℕ × ℚ} (ht : t ∈ p.lin) :
    t.2.den ∣ p.commonDen := by
  unfold QuadPoly.commonDen
  exact dvd_trans (dvd_foldl_mul_mem _ p.lin p.const.den ht) (dvd_foldl_mul_init _ p.quad _)

private theorem QuadPoly.quad_den_dvd_commonDen (p : QuadPoly) {t : (ℕ × ℕ) × ℚ}
    (ht : t ∈ p.quad) : t.2.den ∣ p.commonDen := by
  unfold QuadPoly.commonDen
  exact dvd_foldl_mul_mem _ p.quad _ ht

/-- Integer coefficient obtained by multiplying `q : ℚ` by a common multiple `D` of `q.den`. -/
def clearedCoeff (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private theorem clearedCoeff_cast_real {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((clearedCoeff D q : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  unfold clearedCoeff
  have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hrat : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
  push_cast
  rw [hrat, ← mul_div_assoc]
  refine (eq_div_iff hqden).mpr ?_
  calc
    (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
        = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
    _ = (q.num : ℝ) * (D : ℝ) := by rw [hmul]
    _ = (D : ℝ) * (q.num : ℝ) := by ring

private theorem list_mul_sum_real (c : ℝ) (l : List ℝ) :
    c * l.sum = (l.map fun x => c * x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

/-- Integer multivariate polynomial obtained by clearing denominators of `p : QuadPoly`. -/
noncomputable def QuadPoly.toIntMvPolynomial (m : ℕ) (p : QuadPoly) : MvPolynomial (Fin m) ℤ :=
  let D := p.commonDen
  C (clearedCoeff D p.const) +
    (p.lin.map fun t => if h : t.1 < m then C (clearedCoeff D t.2) * X ⟨t.1, h⟩ else 0).sum +
    (p.quad.map fun t =>
      if h : t.1.1 < m ∧ t.1.2 < m then
        C (clearedCoeff D t.2) * X ⟨t.1.1, h.1⟩ * X ⟨t.1.2, h.2⟩
      else 0).sum

private theorem QuadPoly.totalDegree_toIntMvPolynomial_le (m : ℕ) (p : QuadPoly) :
    (p.toIntMvPolynomial m).totalDegree ≤ 2 := by
  unfold QuadPoly.toIntMvPolynomial
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans (Nat.zero_le 2)
  · refine totalDegree_list_sum_le fun q hq => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    split_ifs with h
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; omega)
    · simp
  · refine totalDegree_list_sum_le fun q hq => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    split_ifs with h
    · have h1 : (C (clearedCoeff p.commonDen t.2) * X ⟨t.1.1, h.1⟩ :
          MvPolynomial (Fin m) ℤ).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
      have h2 : (X ⟨t.1.2, h.2⟩ : MvPolynomial (Fin m) ℤ).totalDegree ≤ 1 := by
        rw [totalDegree_X]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)
    · simp

private theorem QuadPoly.eval_toIntMvPolynomial {m : ℕ} (x : Fin m → ℝ) (p : QuadPoly) :
    MvPolynomial.eval x ((p.toIntMvPolynomial m).map (Int.castRingHom ℝ)) =
      (p.commonDen : ℝ) * p.eval x := by
  rw [MvPolynomial.eval_map]
  unfold QuadPoly.toIntMvPolynomial QuadPoly.eval
  rw [eval₂_add, eval₂_add, eval₂_C, eval₂_list_sum, eval₂_list_sum, List.map_map, List.map_map]
  simp only [Int.coe_castRingHom, Function.comp_def]
  rw [clearedCoeff_cast_real p.const_den_dvd_commonDen]
  have hlin : (p.lin.map fun t => eval₂ (Int.castRingHom ℝ) x
      (if h : t.1 < m then C (clearedCoeff p.commonDen t.2) * X ⟨t.1, h⟩ else 0)).sum =
      (p.commonDen : ℝ) *
        (p.lin.map fun t => if h : t.1 < m then (t.2 : ℝ) * x ⟨t.1, h⟩ else 0).sum := by
    rw [list_mul_sum_real, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_def]
    split_ifs with h
    · simp only [eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
      rw [clearedCoeff_cast_real (p.lin_den_dvd_commonDen ht)]
      ring
    · simp
  have hquad : (p.quad.map fun t => eval₂ (Int.castRingHom ℝ) x
      (if h : t.1.1 < m ∧ t.1.2 < m then
        C (clearedCoeff p.commonDen t.2) * X ⟨t.1.1, h.1⟩ * X ⟨t.1.2, h.2⟩ else 0)).sum =
      (p.commonDen : ℝ) *
        (p.quad.map fun t =>
          if h : t.1.1 < m ∧ t.1.2 < m then
            (t.2 : ℝ) * x ⟨t.1.1, h.1⟩ * x ⟨t.1.2, h.2⟩
          else 0).sum := by
    rw [list_mul_sum_real, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_def]
    split_ifs with h
    · simp only [eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
      rw [clearedCoeff_cast_real (p.quad_den_dvd_commonDen ht)]
      ring
    · simp
  rw [hlin, hquad]
  ring

private theorem QuadPoly.eval_toIntMvPolynomial_eq_zero_iff {m : ℕ} (x : Fin m → ℝ)
    (p : QuadPoly) :
    MvPolynomial.eval x ((p.toIntMvPolynomial m).map (Int.castRingHom ℝ)) = 0 ↔ p.eval x = 0 := by
  rw [QuadPoly.eval_toIntMvPolynomial]
  have hpos : (p.commonDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.commonDen_pos)
  exact mul_eq_zero.trans (by simp [hpos])

/-- Aggregate sum-of-squares integer polynomial for a raw word `w : List Bool`.
On valid `QPS⁰` encodings, it is `∑ p ∈ inst.polys, (p.toIntMvPolynomial inst.numVars) ^ 2`;
on malformed words, it is the constant polynomial `1` (which has no real roots). -/
noncomputable def qpsAggregatePoly (w : List Bool) :
    MvPolynomial (Fin (if isValidQPS w then (qpsDecoder.decode w).numVars else 0)) ℤ :=
  if h : isValidQPS w then
    let inst := qpsDecoder.decode w
    cast (by simp [h]) ((inst.polys.map fun p => (p.toIntMvPolynomial inst.numVars) ^ 2).sum)
  else
    C 1

private theorem list_sum_sq_eq_zero_iff {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun a => (f a) ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ (f a) ^ 2 := sq_nonneg (f a)
    have h2 : 0 ≤ (l.map fun b => (f b) ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        exact sq_nonneg (f b)
    constructor
    · intro h
      have ha : (f a) ^ 2 = 0 := by linarith
      have hl : (l.map fun b => (f b) ^ 2).sum = 0 := by linarith
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact sq_eq_zero_iff.mp ha
      · exact ih.mp hl b hb
    · intro h
      have ha : f a = 0 := h a (by simp)
      have hl : (l.map fun b => (f b) ^ 2).sum = 0 := ih.mpr fun b hb => h b (by simp [hb])
      simp [ha, hl]

private theorem cast_mvPoly_eq {m n : ℕ} {α : Type*} (h : m = n)
    (f : ∀ k, MvPolynomial (Fin k) ℤ → α) (p : MvPolynomial (Fin m) ℤ) :
    f n (cast (by rw [h]) p) = f m p := by
  subst h
  rfl

private theorem exists_zero_qpsAggregatePoly_iff (w : List Bool) :
    (∃ x : Fin (if isValidQPS w then (qpsDecoder.decode w).numVars else 0) → ℝ,
      MvPolynomial.eval x ((qpsAggregatePoly w).map (Int.castRingHom ℝ)) = 0) ↔ w ∈ QPS0 := by
  rw [mem_QPS0_iff]
  by_cases h : isValidQPS w = true
  · have hcast_iff :
        (∃ x : Fin (if isValidQPS w = true then (qpsDecoder.decode w).numVars else 0) → ℝ,
          MvPolynomial.eval x ((qpsAggregatePoly w).map (Int.castRingHom ℝ)) = 0) ↔
        ∃ x : Fin (qpsDecoder.decode w).numVars → ℝ,
          MvPolynomial.eval x
            ((((qpsDecoder.decode w).polys.map fun p : QuadPoly =>
              (QuadPoly.toIntMvPolynomial (qpsDecoder.decode w).numVars p) ^ 2).sum).map
              (Int.castRingHom ℝ)) = 0 := by
      simp only [qpsAggregatePoly, h, ↓reduceDIte]
      exact iff_of_eq (cast_mvPoly_eq (by simp [h])
        (fun k P => ∃ x : Fin k → ℝ, MvPolynomial.eval x (P.map (Int.castRingHom ℝ)) = 0) _)
    rw [hcast_iff]
    simp only [h, true_and, QPSInstance.IsSolvable]
    refine exists_congr fun x => ?_
    rw [MvPolynomial.eval_map, eval₂_list_sum, List.map_map]
    have hmap : ((qpsDecoder.decode w).polys.map
        (eval₂ (Int.castRingHom ℝ) x ∘ fun p : QuadPoly =>
          (QuadPoly.toIntMvPolynomial (qpsDecoder.decode w).numVars p) ^ 2)) =
        ((qpsDecoder.decode w).polys.map fun p : QuadPoly =>
          (MvPolynomial.eval x ((QuadPoly.toIntMvPolynomial (qpsDecoder.decode w).numVars p).map
            (Int.castRingHom ℝ))) ^ 2) := by
      refine List.map_congr_left fun p _ => ?_
      simp [MvPolynomial.eval_map]
    rw [hmap, list_sum_sq_eq_zero_iff]
    exact forall₂_congr (fun _ _ => Iff.rfl) |>.trans <| by
      simp only [QuadPoly.eval_toIntMvPolynomial_eq_zero_iff]
  · have hf : isValidQPS w = false := Bool.eq_false_iff.mpr h
    simp [qpsAggregatePoly, hf]

/-! ### Bit-size bounds and polynomial-time modular evaluation -/

private theorem size_foldl_mul_le {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    (l.foldl (fun acc a => acc * f a) init).size ≤ init.size + (l.map fun a => (f a).size).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (init * f a)
    have h2 := Nat.size_mul_le init (f a)
    omega

private theorem sum_size_le_length_encList {α : Type*} {enc : α ↪ List Bool}
    (g : α → ℕ) (hg : ∀ a, g a ≤ (enc a).length) (l : List α) :
    (l.map g).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    have := hg a
    omega

private theorem length_encQuadPoly (p : QuadPoly) :
    (encQuadPoly p).length =
      2 * (encRat p.const).length + 1 +
        (2 * (encList (encPair encUnary encRat) p.lin).length + 1 +
          (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length) := by
  change (encPair encRat
    (encPair (encList (encPair encUnary encRat))
      (encList (encPair (encPair encUnary encUnary) encRat)))
    (p.const, (p.lin, p.quad))).length = _
  rw [length_encPair, length_encPair]

private theorem QuadPoly.size_commonDen_le (p : QuadPoly) :
    p.commonDen.size ≤ (encQuadPoly p).length := by
  have h1 := size_foldl_mul_le (fun t : (ℕ × ℕ) × ℚ => t.2.den) p.quad
    (p.lin.foldl (fun acc t => acc * t.2.den) p.const.den)
  have h2 := size_foldl_mul_le (fun t : ℕ × ℚ => t.2.den) p.lin p.const.den
  have hc : p.const.den.size ≤ (encRat p.const).length := by rw [length_encRat]; omega
  have hlin : (p.lin.map fun t : ℕ × ℚ => t.2.den.size).sum ≤
      (encList (encPair encUnary encRat) p.lin).length :=
    sum_size_le_length_encList (fun t : ℕ × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right encUnary encRat t; rw [length_encRat] at this; omega) p.lin
  have hquad : (p.quad.map fun t : (ℕ × ℕ) × ℚ => t.2.den.size).sum ≤
      (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length :=
    sum_size_le_length_encList (fun t : (ℕ × ℕ) × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right (encPair encUnary encUnary) encRat t
      rw [length_encRat] at this; omega) p.quad
  have henc := length_encQuadPoly p
  change (p.quad.foldl (fun acc t => acc * t.2.den)
    (p.lin.foldl (fun acc t => acc * t.2.den) p.const.den)).size ≤ (encQuadPoly p).length
  omega

private theorem size_take_foldl_mul_le {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (i : ℕ) :
    ((l.take i).foldl (fun acc a => acc * f a) init).size ≤
      init.size + (l.map fun a => (f a).size).sum := by
  refine (size_foldl_mul_le f (l.take i) init).trans (Nat.add_le_add_left ?_ _)
  conv_rhs => rw [← List.take_append_drop i l, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private theorem computableInPolyTime_quadPolyEquiv :
    ComputableInPolyTime quadPolyEquiv encQuadPoly encQuadPolyTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_quadPoly_const :
    ComputableInPolyTime QuadPoly.const encQuadPoly encRat :=
  ComputableInPolyTime.fst' computableInPolyTime_quadPolyEquiv

private theorem computableInPolyTime_quadPoly_lin :
    ComputableInPolyTime QuadPoly.lin encQuadPoly (encList (encPair encUnary encRat)) :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.snd' computableInPolyTime_quadPolyEquiv)

private theorem computableInPolyTime_quadPoly_quad :
    ComputableInPolyTime QuadPoly.quad encQuadPoly
      (encList (encPair (encPair encUnary encUnary) encRat)) :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.snd' computableInPolyTime_quadPolyEquiv)

private theorem computableInPolyTime_qpsEquiv :
    ComputableInPolyTime qpsEquiv encQPS (encPair encUnary (encList encQuadPoly)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_qps_numVars :
    ComputableInPolyTime QPSInstance.numVars encQPS encUnary :=
  ComputableInPolyTime.fst' computableInPolyTime_qpsEquiv

private theorem computableInPolyTime_qps_polys :
    ComputableInPolyTime QPSInstance.polys encQPS (encList encQuadPoly) :=
  ComputableInPolyTime.snd' computableInPolyTime_qpsEquiv

private theorem computableInPolyTime_commonDen :
    ComputableInPolyTime QuadPoly.commonDen encQuadPoly encNat := by
  have hd1 : ComputableInPolyTime
      (fun p : QuadPoly => p.lin.foldl (fun acc t => acc * t.2.den) p.const.den)
      encQuadPoly encNat := by
    refine ComputableInPolyTime.foldl'
      (encA := encPair encUnary encRat) (encB := encNat)
      (encL := encList (encPair encUnary encRat))
      computableInPolyTime_quadPoly_lin
      (rat_den.comp computableInPolyTime_quadPoly_const)
      (by fun_prop)
      (B := fun p => (encQuadPoly p).length) PolyBounded.self (fun p i _ => ?_)
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine (size_take_foldl_mul_le (fun t : ℕ × ℚ => t.2.den) p.lin p.const.den i).trans ?_
    have hc : p.const.den.size ≤ (encRat p.const).length := by rw [length_encRat]; omega
    have hlin : (p.lin.map fun t : ℕ × ℚ => t.2.den.size).sum ≤
        (encList (encPair encUnary encRat) p.lin).length :=
      sum_size_le_length_encList (fun t : ℕ × ℚ => t.2.den.size) (fun t => by
        have := length_le_encPair_right encUnary encRat t; rw [length_encRat] at this; omega) p.lin
    have henc := length_encQuadPoly p
    omega
  refine ComputableInPolyTime.foldl'
    (encA := encPair (encPair encUnary encUnary) encRat) (encB := encNat)
    (encL := encList (encPair (encPair encUnary encUnary) encRat))
    computableInPolyTime_quadPoly_quad hd1
    (by fun_prop)
    (B := fun p => (encQuadPoly p).length) PolyBounded.self (fun p i _ => ?_)
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine (size_take_foldl_mul_le (fun t : (ℕ × ℕ) × ℚ => t.2.den) p.quad _ i).trans ?_
  have h2 := size_foldl_mul_le (fun t : ℕ × ℚ => t.2.den) p.lin p.const.den
  have hc : p.const.den.size ≤ (encRat p.const).length := by rw [length_encRat]; omega
  have hlin : (p.lin.map fun t : ℕ × ℚ => t.2.den.size).sum ≤
      (encList (encPair encUnary encRat) p.lin).length :=
    sum_size_le_length_encList (fun t : ℕ × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right encUnary encRat t; rw [length_encRat] at this; omega) p.lin
  have hquad : (p.quad.map fun t : (ℕ × ℕ) × ℚ => t.2.den.size).sum ≤
      (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length :=
    sum_size_le_length_encList (fun t : (ℕ × ℕ) × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right (encPair encUnary encUnary) encRat t
      rw [length_encRat] at this; omega) p.quad
  have henc := length_encQuadPoly p
  omega

/-- Modular evaluation of `p.toIntMvPolynomial m` modulo `modulus` at coordinates `z`. -/
private def evalQuadPolyMod (m modulus : ℕ) (z : List ℕ) (p : QuadPoly) : ℕ :=
  if modulus = 0 then 0
  else
    let D := p.commonDen
    let c0 := (clearedCoeff D p.const % (modulus : ℤ)).toNat
    let s1 := p.lin.foldl (fun acc t =>
      if t.1 < m then
        let coeff := (clearedCoeff D t.2 % (modulus : ℤ)).toNat
        let xv := z[t.1]?.getD 0 % modulus
        (acc + coeff * xv) % modulus
      else acc) c0
    p.quad.foldl (fun acc t =>
      if t.1.1 < m ∧ t.1.2 < m then
        let coeff := (clearedCoeff D t.2 % (modulus : ℤ)).toNat
        let xv := z[t.1.1]?.getD 0 % modulus
        let yv := z[t.1.2]?.getD 0 % modulus
        (acc + coeff * xv * yv) % modulus
      else acc) s1

private theorem foldl_mod_lt {α : Type*} (modulus : ℕ)
    (step : ℕ → α → ℕ) (hstep : ∀ acc a, acc < modulus → step acc a < modulus)
    (l : List α) (init : ℕ) (hinit : init < modulus) :
    l.foldl step init < modulus := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih => exact ih (step init a) (hstep init a hinit)

private theorem toNat_emod_lt (z : ℤ) {m : ℕ} (hm : 0 < m) : (z % (m : ℤ)).toNat < m := by
  have hm' : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hm')
  have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm'
  omega

private theorem toNat_emod_zmod (z : ℤ) {p : ℕ} [NeZero p] :
    (((z % (p : ℤ)).toNat : ℕ) : ZMod p) = (z : ZMod p) := by
  have h1 := ZMod.val_intCast (n := p) z
  have h2 : (z % (p : ℤ)).toNat = (z : ZMod p).val := by
    have := congrArg Int.toNat h1
    simpa only [Int.toNat_natCast] using this.symm
  rw [h2, ZMod.natCast_zmod_val]

private theorem evalQuadPolyMod_eq {m p : ℕ} (hp : p.Prime) (z : List ℕ) (q : QuadPoly) :
    evalQuadPolyMod m p z q = evaluation (q.toIntMvPolynomial m) p z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < p := hp.pos
  have hne : p ≠ 0 := hp.ne_zero
  have hlin_fold (l : List (ℕ × ℚ)) (init : ℕ) (hinit : init < p) :
      ((l.foldl (fun acc t =>
        if t.1 < m then
          let coeff := (clearedCoeff q.commonDen t.2 % (p : ℤ)).toNat
          let xv := z[t.1]?.getD 0 % p
          (acc + coeff * xv) % p
        else acc) init : ℕ) : ZMod p) =
      (init : ZMod p) +
        eval₂ (Int.castRingHom (ZMod p)) (fun i : Fin m => (z[i.val]?.getD 0 : ZMod p))
          (l.map fun t => if h : t.1 < m then C (clearedCoeff q.commonDen t.2) * X ⟨t.1, h⟩
            else 0).sum := by
    induction l generalizing init with
    | nil => simp
    | cons t l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, eval₂_add]
      by_cases ht : t.1 < m
      · simp only [ht, ↓reduceIte, ↓reduceDIte]
        rw [ih _ (Nat.mod_lt _ hpos)]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, toNat_emod_zmod,
          eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
        ring
      · simp only [ht, ↓reduceIte, ↓reduceDIte, eval₂_zero, zero_add]
        exact ih init hinit
  have hquad_fold (l : List ((ℕ × ℕ) × ℚ)) (init : ℕ) (hinit : init < p) :
      ((l.foldl (fun acc t =>
        if t.1.1 < m ∧ t.1.2 < m then
          let coeff := (clearedCoeff q.commonDen t.2 % (p : ℤ)).toNat
          let xv := z[t.1.1]?.getD 0 % p
          let yv := z[t.1.2]?.getD 0 % p
          (acc + coeff * xv * yv) % p
        else acc) init : ℕ) : ZMod p) =
      (init : ZMod p) +
        eval₂ (Int.castRingHom (ZMod p)) (fun i : Fin m => (z[i.val]?.getD 0 : ZMod p))
          (l.map fun t =>
            if h : t.1.1 < m ∧ t.1.2 < m then
              C (clearedCoeff q.commonDen t.2) * X ⟨t.1.1, h.1⟩ * X ⟨t.1.2, h.2⟩
            else 0).sum := by
    induction l generalizing init with
    | nil => simp
    | cons t l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, eval₂_add]
      by_cases ht : t.1.1 < m ∧ t.1.2 < m
      · simp only [ht, and_self, ↓reduceIte, ↓reduceDIte]
        rw [ih _ (Nat.mod_lt _ hpos)]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, toNat_emod_zmod,
          eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
        ring
      · simp only [ht, ↓reduceIte, ↓reduceDIte, eval₂_zero, zero_add]
        exact ih init hinit
  have hc0 : (clearedCoeff q.commonDen q.const % (p : ℤ)).toNat < p := toNat_emod_lt _ hpos
  have hs1 : (q.lin.foldl (fun acc t =>
      if t.1 < m then
        let coeff := (clearedCoeff q.commonDen t.2 % (p : ℤ)).toNat
        let xv := z[t.1]?.getD 0 % p
        (acc + coeff * xv) % p
      else acc) (clearedCoeff q.commonDen q.const % (p : ℤ)).toNat) < p :=
    foldl_mod_lt p _ (fun _ _ ha => by split_ifs; exacts [Nat.mod_lt _ hpos, ha]) q.lin _ hc0
  have hlt : evalQuadPolyMod m p z q < p := by
    simp only [evalQuadPolyMod, hne, ↓reduceIte]
    exact foldl_mod_lt p _ (fun _ _ ha => by split_ifs; exacts [Nat.mod_lt _ hpos, ha]) q.quad _ hs1
  have hcast : (evalQuadPolyMod m p z q : ZMod p) =
      eval₂ (Int.castRingHom (ZMod p)) (fun i : Fin m => (z[i.val]?.getD 0 : ZMod p))
        (q.toIntMvPolynomial m) := by
    simp only [evalQuadPolyMod, hne, ↓reduceIte]
    unfold QuadPoly.toIntMvPolynomial
    rw [hquad_fold q.quad _ hs1, hlin_fold q.lin _ hc0, eval₂_add, eval₂_add, eval₂_C,
      Int.coe_castRingHom, toNat_emod_zmod]
  rw [evaluation, ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Modular evaluation of `qpsAggregatePoly w` modulo `modulus` at coordinates `z`. -/
private def evalQPSMod (q : List Bool × (ℕ × List ℕ)) : ℕ :=
  let w := q.1
  let modulus := q.2.1
  let z := q.2.2
  if modulus = 0 then 0
  else if isValidQPS w then
    let inst := qpsDecoder.decode w
    inst.polys.foldl (fun acc p =>
      let v := evalQuadPolyMod inst.numVars modulus z p
      (acc + v * v) % modulus) 0
  else
    1 % modulus

private theorem evalQPSMod_eq (w : List Bool) {p : ℕ} (hp : p.Prime) (z : List ℕ) :
    evalQPSMod (w, p, z) = evaluation (qpsAggregatePoly w) p z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p := hp.pos
  have hne : p ≠ 0 := hp.ne_zero
  by_cases hv : isValidQPS w = true
  · simp only [evalQPSMod, hne, hv, ↓reduceIte, qpsAggregatePoly, ↓reduceDIte]
    set inst := qpsDecoder.decode w
    have hfold (l : List QuadPoly) (init : ℕ) (hinit : init < p) :
        ((l.foldl (fun acc q =>
          let v := evalQuadPolyMod inst.numVars p z q
          (acc + v * v) % p) init : ℕ) : ZMod p) =
        (init : ZMod p) +
          eval₂ (Int.castRingHom (ZMod p))
            (fun i : Fin inst.numVars => (z[i.val]?.getD 0 : ZMod p))
            (l.map fun q => (q.toIntMvPolynomial inst.numVars) ^ 2).sum := by
      induction l generalizing init with
      | nil => simp
      | cons q l ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, eval₂_add]
        rw [ih _ (Nat.mod_lt _ hpos), evalQuadPolyMod_eq hp z q, eval₂_pow]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, evaluation,
          ZMod.natCast_zmod_val, sq]
        ring
    have hlt : inst.polys.foldl (fun acc q =>
        let v := evalQuadPolyMod inst.numVars p z q
        (acc + v * v) % p) 0 < p :=
      foldl_mod_lt p _ (fun _ _ _ => Nat.mod_lt _ hpos) inst.polys 0 hpos
    have hcast : ((inst.polys.foldl (fun acc q =>
        let v := evalQuadPolyMod inst.numVars p z q
        (acc + v * v) % p) 0 : ℕ) : ZMod p) =
        eval₂ (Int.castRingHom (ZMod p))
          (fun i : Fin inst.numVars => (z[i.val]?.getD 0 : ZMod p))
          (inst.polys.map fun q => (q.toIntMvPolynomial inst.numVars) ^ 2).sum := by
      rw [hfold inst.polys 0 hpos]; simp
    have hcast' :
        (eval₂ (Int.castRingHom (ZMod p))
            (fun i : Fin (if isValidQPS w = true then inst.numVars else 0) =>
              (z[i.val]?.getD 0 : ZMod p))
            (cast (by simp [hv])
              ((inst.polys.map fun q => (q.toIntMvPolynomial inst.numVars) ^ 2).sum))).val =
        (eval₂ (Int.castRingHom (ZMod p))
            (fun i : Fin inst.numVars => (z[i.val]?.getD 0 : ZMod p))
            (inst.polys.map fun q => (q.toIntMvPolynomial inst.numVars) ^ 2).sum).val :=
      cast_mvPoly_eq (by simp [hv])
        (fun k P => (eval₂ (Int.castRingHom (ZMod p))
          (fun i : Fin k => (z[i.val]?.getD 0 : ZMod p)) P).val) _
    rw [evaluation, hcast', ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · have hf : isValidQPS w = false := Bool.eq_false_iff.mpr hv
    simp only [evalQPSMod, hne, hf, Bool.false_eq_true, ↓reduceIte, qpsAggregatePoly, ↓reduceDIte,
      evaluation, map_one, eval₂_one, ZMod.val_one]
    rw [Nat.mod_eq_of_lt hp.one_lt]

private theorem computableInPolyTime_evalQuadPolyMod :
    ComputableInPolyTime
      (fun q : ((ℕ × (ℕ × List ℕ)) × QuadPoly) => evalQuadPolyMod q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encNat (encList encNat))) encQuadPoly) encNat := by
  let EIn := encPair (encPair encUnary (encPair encNat (encList encNat))) encQuadPoly
  let EPar := encPair (encPair encUnary (encPair encNat (encList encNat))) encNat
  let stepLin (par : (ℕ × (ℕ × List ℕ)) × ℕ) (acc : ℕ) (t : ℕ × ℚ) : ℕ :=
    if t.1 < par.1.1 then
      let coeff := (clearedCoeff par.2 t.2 % (par.1.2.1 : ℤ)).toNat
      let xv := par.1.2.2[t.1]?.getD 0 % par.1.2.1
      (acc + coeff * xv) % par.1.2.1
    else acc
  let stepQuad (par : (ℕ × (ℕ × List ℕ)) × ℕ) (acc : ℕ) (t : (ℕ × ℕ) × ℚ) : ℕ :=
    if t.1.1 < par.1.1 ∧ t.1.2 < par.1.1 then
      let coeff := (clearedCoeff par.2 t.2 % (par.1.2.1 : ℤ)).toNat
      let xv := par.1.2.2[t.1.1]?.getD 0 % par.1.2.1
      let yv := par.1.2.2[t.1.2]?.getD 0 % par.1.2.1
      (acc + coeff * xv * yv) % par.1.2.1
    else acc
  have hmod_in : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => q.1.2.1) EIn encNat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' .id'))
  have hmod0_in : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => decide (q.1.2.1 = 0)) EIn encBool :=
    (binary_le' hmod_in (.const 0)).of_enc_eq fun q => by
      congr 1; exact Bool.eq_iff_iff.mpr (by simp)
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => (q.1, q.2.commonDen)) EIn EPar :=
    (ComputableInPolyTime.fst _ _).prod
      (computableInPolyTime_commonDen.comp (ComputableInPolyTime.snd _ _))
  have hc0 : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly =>
        if q.1.2.1 = 0 then 0 else (clearedCoeff q.2.commonDen q.2.const % (q.1.2.1 : ℤ)).toNat)
      EIn encNat := by
    have hD : ComputableInPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => q.2.commonDen)
        EIn encNat := computableInPolyTime_commonDen.comp (ComputableInPolyTime.snd _ _)
    have hq : ComputableInPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => q.2.const)
        EIn encRat := computableInPolyTime_quadPoly_const.comp (ComputableInPolyTime.snd _ _)
    have hcl : ComputableInPolyTime
        (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly => clearedCoeff q.2.commonDen q.2.const)
        EIn encIntBin := by unfold clearedCoeff; fun_prop
    exact (ComputableInPolyTime.ite' hmod0_in (.const 0)
      (intBin_emodNat' hcl hmod_in)).of_enc_eq fun q => by simp
  have hstep1 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) => stepLin p.1.1 p.1.2 p.2)
      (encPair (encPair EPar encNat) (encPair encUnary encRat)) encNat := by
    let ES := encPair (encPair EPar encNat) (encPair encUnary encRat)
    have hacc : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) => p.1.2) ES encNat :=
      (ComputableInPolyTime.snd EPar encNat).comp (ComputableInPolyTime.fst _ _)
    have hcl : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          clearedCoeff p.1.1.2 p.2.2) ES encIntBin := by unfold clearedCoeff; fun_prop
    have hcoeff : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          (clearedCoeff p.1.1.2 p.2.2 % (p.1.1.1.2.1 : ℤ)).toNat) ES encNat :=
      intBin_emodNat' hcl (by fun_prop)
    have hget : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          p.1.1.1.2.2[p.2.1]?.getD 0) ES encNat :=
      (ComputableInPolyTime.optionGetD encNat).comp
        ((ComputableInPolyTime.getElem? (encA := encNat) (by fun_prop) (by fun_prop)).prod
          (ComputableInPolyTime.const 0))
    have hxv : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          p.1.1.1.2.2[p.2.1]?.getD 0 % p.1.1.1.2.1) ES encNat :=
      binary_mod' hget (by fun_prop)
    have hupd : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          (p.1.2 + (clearedCoeff p.1.1.2 p.2.2 % (p.1.1.1.2.1 : ℤ)).toNat *
            (p.1.1.1.2.2[p.2.1]?.getD 0 % p.1.1.1.2.1)) % p.1.1.1.2.1) ES encNat :=
      binary_mod' (binary_add' hacc (binary_mul' hcoeff hxv)) (by fun_prop)
    have hlt : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
          decide (p.2.1 < p.1.1.1.1)) ES encBool := by fun_prop
    exact (ComputableInPolyTime.ite' hlt hupd hacc).of_enc_eq fun p => by simp [stepLin]
  have hstep1' : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) =>
        if p.1.1.1.2.1 = 0 then 0 else stepLin p.1.1 p.1.2 p.2)
      (encPair (encPair EPar encNat) (encPair encUnary encRat)) encNat := by
    let ES := encPair (encPair EPar encNat) (encPair encUnary encRat)
    have hmod_es : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) => p.1.1.1.2.1) ES encNat :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' .id'))))
    have hm0 : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℚ) => decide (p.1.1.1.2.1 = 0))
        ES encBool :=
      (binary_le' hmod_es (.const 0)).of_enc_eq fun p => by
        congr 1; exact Bool.eq_iff_iff.mpr (by simp)
    exact (ComputableInPolyTime.ite' hm0 (.const 0) hstep1).of_enc_eq fun p => by simp
  have hsz_mod (q : (ℕ × (ℕ × List ℕ)) × QuadPoly) : q.1.2.1.size ≤ (EIn q).length := by
    have h1 := length_le_encPair_left (encPair encUnary (encPair encNat (encList encNat)))
      encQuadPoly q
    have h2 := length_le_encPair_right encUnary (encPair encNat (encList encNat)) q.1
    have h3 := length_le_encPair_left encNat (encList encNat) q.1.2
    rw [encNat_apply, Nat.size_eq_bits_len] at h3
    dsimp only [EIn]
    omega
  have hs1 : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly =>
        q.2.lin.foldl (fun acc t => if q.1.2.1 = 0 then 0 else stepLin (q.1, q.2.commonDen) acc t)
          (if q.1.2.1 = 0 then 0
           else (clearedCoeff q.2.commonDen q.2.const % (q.1.2.1 : ℤ)).toNat))
      EIn encNat := by
    refine ComputableInPolyTime.foldlWith
      (encIn := EIn) (encA := encPair encUnary encRat) (encB := encNat)
      (encL := encList (encPair encUnary encRat)) (encP := EPar)
      (step := fun par acc t => if par.1.2.1 = 0 then 0 else stepLin par acc t)
      hpar (computableInPolyTime_quadPoly_lin.comp (ComputableInPolyTime.snd _ _))
      hc0 hstep1'
      (B := fun q => (EIn q).length) PolyBounded.self (fun q i _ => ?_)
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine (Nat.size_le_size ?_).trans (hsz_mod q)
    by_cases hm : q.1.2.1 = 0
    · simp only [hm, ↓reduceIte]
      have hz : ∀ l : List (ℕ × ℚ), l.foldl (fun _ _ => 0) 0 = 0 := fun l => by
        induction l with | nil => rfl | cons _ l ih => exact ih
      rw [hz]
    · simp only [hm, ↓reduceIte]
      have hpos := Nat.pos_of_ne_zero hm
      exact (foldl_mod_lt q.1.2.1 (stepLin (q.1, q.2.commonDen))
        (fun _ _ ha => by unfold stepLin; split_ifs; exacts [Nat.mod_lt _ hpos, ha])
        (q.2.lin.take i) _ (toNat_emod_lt _ hpos)).le
  have hstep2 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
        if p.1.1.1.2.1 = 0 then 0 else stepQuad p.1.1 p.1.2 p.2)
      (encPair (encPair EPar encNat) (encPair (encPair encUnary encUnary) encRat)) encNat := by
    let ES := encPair (encPair EPar encNat) (encPair (encPair encUnary encUnary) encRat)
    have hacc : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) => p.1.2) ES encNat :=
      (ComputableInPolyTime.snd EPar encNat).comp (ComputableInPolyTime.fst _ _)
    have hcl : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          clearedCoeff p.1.1.2 p.2.2) ES encIntBin := by unfold clearedCoeff; fun_prop
    have hcoeff : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          (clearedCoeff p.1.1.2 p.2.2 % (p.1.1.1.2.1 : ℤ)).toNat) ES encNat :=
      intBin_emodNat' hcl (by fun_prop)
    have hget1 : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          p.1.1.1.2.2[p.2.1.1]?.getD 0) ES encNat :=
      (ComputableInPolyTime.optionGetD encNat).comp
        ((ComputableInPolyTime.getElem? (encA := encNat) (by fun_prop) (by fun_prop)).prod
          (ComputableInPolyTime.const 0))
    have hget2 : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          p.1.1.1.2.2[p.2.1.2]?.getD 0) ES encNat :=
      (ComputableInPolyTime.optionGetD encNat).comp
        ((ComputableInPolyTime.getElem? (encA := encNat) (by fun_prop) (by fun_prop)).prod
          (ComputableInPolyTime.const 0))
    have hxv : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          p.1.1.1.2.2[p.2.1.1]?.getD 0 % p.1.1.1.2.1) ES encNat :=
      binary_mod' hget1 (by fun_prop)
    have hyv : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          p.1.1.1.2.2[p.2.1.2]?.getD 0 % p.1.1.1.2.1) ES encNat :=
      binary_mod' hget2 (by fun_prop)
    have hupd : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          (p.1.2 + (clearedCoeff p.1.1.2 p.2.2 % (p.1.1.1.2.1 : ℤ)).toNat *
            (p.1.1.1.2.2[p.2.1.1]?.getD 0 % p.1.1.1.2.1) *
            (p.1.1.1.2.2[p.2.1.2]?.getD 0 % p.1.1.1.2.1)) % p.1.1.1.2.1) ES encNat :=
      binary_mod' (binary_add' hacc (binary_mul' (binary_mul' hcoeff hxv) hyv)) (by fun_prop)
    have hcond : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) =>
          decide (p.2.1.1 < p.1.1.1.1) && decide (p.2.1.2 < p.1.1.1.1)) ES encBool := by
      fun_prop
    have hbody : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) => stepQuad p.1.1 p.1.2 p.2)
        ES encNat :=
      (ComputableInPolyTime.ite' hcond hupd hacc).of_enc_eq fun p => by
        simp [stepQuad, Bool.and_eq_true]
    have hmod_es : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) => p.1.1.1.2.1) ES encNat :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' .id'))))
    have hm0 : ComputableInPolyTime
        (fun p : (((ℕ × (ℕ × List ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℚ) => decide (p.1.1.1.2.1 = 0))
        ES encBool :=
      (binary_le' hmod_es (.const 0)).of_enc_eq fun p => by
        congr 1; exact Bool.eq_iff_iff.mpr (by simp)
    exact (ComputableInPolyTime.ite' hm0 (.const 0) hbody).of_enc_eq fun p => by simp
  have hmain : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List ℕ)) × QuadPoly =>
        q.2.quad.foldl (fun acc t => if q.1.2.1 = 0 then 0 else stepQuad (q.1, q.2.commonDen) acc t)
          (q.2.lin.foldl
            (fun acc t => if q.1.2.1 = 0 then 0 else stepLin (q.1, q.2.commonDen) acc t)
            (if q.1.2.1 = 0 then 0
             else (clearedCoeff q.2.commonDen q.2.const % (q.1.2.1 : ℤ)).toNat)))
      EIn encNat := by
    refine ComputableInPolyTime.foldlWith
      (encIn := EIn) (encA := encPair (encPair encUnary encUnary) encRat) (encB := encNat)
      (encL := encList (encPair (encPair encUnary encUnary) encRat)) (encP := EPar)
      (step := fun par acc t => if par.1.2.1 = 0 then 0 else stepQuad par acc t)
      hpar (computableInPolyTime_quadPoly_quad.comp (ComputableInPolyTime.snd _ _))
      hs1 hstep2
      (B := fun q => (EIn q).length) PolyBounded.self (fun q i _ => ?_)
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine (Nat.size_le_size ?_).trans (hsz_mod q)
    by_cases hm : q.1.2.1 = 0
    · simp only [hm, ↓reduceIte]
      have hz {α : Type} : ∀ l : List α, l.foldl (fun _ _ => 0) 0 = 0 := fun l => by
        induction l with | nil => rfl | cons _ l ih => exact ih
      rw [hz (α := ℕ × ℚ), hz (α := (ℕ × ℕ) × ℚ)]
    · simp only [hm, ↓reduceIte]
      have hpos := Nat.pos_of_ne_zero hm
      have hs1_lt := foldl_mod_lt q.1.2.1 (stepLin (q.1, q.2.commonDen))
        (fun _ _ ha => by unfold stepLin; split_ifs; exacts [Nat.mod_lt _ hpos, ha])
        q.2.lin (clearedCoeff q.2.commonDen q.2.const % (q.1.2.1 : ℤ)).toNat
        (toNat_emod_lt (clearedCoeff q.2.commonDen q.2.const) hpos)
      exact (foldl_mod_lt q.1.2.1 (stepQuad (q.1, q.2.commonDen))
        (fun _ _ ha => by unfold stepQuad; split_ifs; exacts [Nat.mod_lt _ hpos, ha])
        (q.2.quad.take i) _ hs1_lt).le
  refine hmain.of_enc_eq fun q => congrArg encNat ?_
  by_cases hm : q.1.2.1 = 0
  · simp only [evalQuadPolyMod, hm, ↓reduceIte]
    have hz {α : Type} : ∀ l : List α, l.foldl (fun _ _ => 0) 0 = 0 := fun l => by
      induction l with | nil => rfl | cons _ l ih => exact ih
    rw [hz (α := ℕ × ℚ), hz (α := (ℕ × ℕ) × ℚ)]
  · simp only [evalQuadPolyMod, hm, ↓reduceIte, stepLin, stepQuad]

private theorem computableInPolyTime_evalQPSMod :
    ComputableInPolyTime evalQPSMod (encEvaluation encBits) encNat := by
  let E := encEvaluation encBits
  let EPar := encPair encUnary (encPair encNat (encList encNat))
  let stepPoly (par : ℕ × (ℕ × List ℕ)) (acc : ℕ) (p : QuadPoly) : ℕ :=
    let v := evalQuadPolyMod par.1 par.2.1 par.2.2 p
    (acc + v * v) % par.2.1
  have hmod_E : ComputableInPolyTime (fun q : List Bool × (ℕ × List ℕ) => q.2.1) E encNat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' .id')
  have hm0_E : ComputableInPolyTime
      (fun q : List Bool × (ℕ × List ℕ) => decide (q.2.1 = 0)) E encBool :=
    (binary_le' hmod_E (.const 0)).of_enc_eq fun q => by
      congr 1; exact Bool.eq_iff_iff.mpr (by simp)
  have hpar : ComputableInPolyTime
      (fun q : List Bool × (ℕ × List ℕ) => ((qpsDecoder.decode q.1).numVars, q.2)) E EPar :=
    (computableInPolyTime_qps_numVars.comp
      (qpsDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.snd _ _)
  have hlist : ComputableInPolyTime
      (fun q : List Bool × (ℕ × List ℕ) => (qpsDecoder.decode q.1).polys)
      E (encList encQuadPoly) :=
    computableInPolyTime_qps_polys.comp
      (qpsDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst _ _))
  have hstep : ComputableInPolyTime
      (fun s : ((ℕ × (ℕ × List ℕ)) × ℕ) × QuadPoly => stepPoly s.1.1 s.1.2 s.2)
      (encPair (encPair EPar encNat) encQuadPoly) encNat := by
    let ES := encPair (encPair EPar encNat) encQuadPoly
    have hacc : ComputableInPolyTime
        (fun s : ((ℕ × (ℕ × List ℕ)) × ℕ) × QuadPoly => s.1.2) ES encNat :=
      (ComputableInPolyTime.snd EPar encNat).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime
        (fun s : ((ℕ × (ℕ × List ℕ)) × ℕ) × QuadPoly =>
          evalQuadPolyMod s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2) ES encNat :=
      computableInPolyTime_evalQuadPolyMod.comp
        (((ComputableInPolyTime.fst EPar encNat).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    exact binary_mod' (binary_add' hacc (binary_mul' hv hv)) (by fun_prop)
  have hfold : ComputableInPolyTime
      (fun q : List Bool × (ℕ × List ℕ) =>
        (qpsDecoder.decode q.1).polys.foldl
          (stepPoly ((qpsDecoder.decode q.1).numVars, q.2)) 0) E encNat := by
    refine ComputableInPolyTime.foldlWith
      (encIn := E) (encA := encQuadPoly) (encB := encNat) (encL := encList encQuadPoly)
      (encP := EPar) (step := stepPoly) hpar hlist (.const 0) hstep
      (B := fun q => (E q).length) PolyBounded.self (fun q i _ => ?_)
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hle : (((qpsDecoder.decode q.1).polys.take i).foldl
        (stepPoly ((qpsDecoder.decode q.1).numVars, q.2)) 0) ≤ q.2.1 := by
      by_cases hm : q.2.1 = 0
      · have hz : ∀ l : List QuadPoly,
            l.foldl (stepPoly ((qpsDecoder.decode q.1).numVars, (0, q.2.2))) 0 = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons _ l _ => simp [stepPoly, evalQuadPolyMod]
        have hq2 : q.2 = (0, q.2.2) := Prod.ext hm rfl
        rw [hq2, hz ((qpsDecoder.decode q.1).polys.take i)]
      · have hpos := Nat.pos_of_ne_zero hm
        exact (foldl_mod_lt q.2.1 _ (fun _ _ _ => Nat.mod_lt _ hpos) _ 0 hpos).le
    have hsz : q.2.1.size ≤ (E q).length := by
      have h1 := length_le_encPair_right encBits (encPair encNat (encList encNat)) q
      have h2 := length_le_encPair_left encNat (encList encNat) q.2
      rw [encNat_apply, Nat.size_eq_bits_len] at h2
      dsimp only [E, encEvaluation]
      omega
    exact (Nat.size_le_size hle).trans hsz
  exact (ComputableInPolyTime.ite' hm0_E (.const 0)
    (ComputableInPolyTime.ite'
      (computableInPolyTime_isValidQPS.comp (ComputableInPolyTime.fst _ _))
      hfold (binary_mod' (.const 1) hmod_E))).of_enc_eq fun q => by simp [evalQPSMod, stepPoly]

/-! ### Coefficient-norm bound and `QPS⁰ ∈ PSPACE` -/

private theorem coeffNorm1_list_sum_le {σ : Type*} (l : List (MvPolynomial σ ℤ)) :
    l.sum.coeffNorm1 ≤ (l.map MvPolynomial.coeffNorm1).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (MvPolynomial.coeffNorm1_add_le q qs.sum).trans (Nat.add_le_add_left ih _)

private theorem list_map_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
    have h1 := hf a (by simp)
    have h2 := ih fun b hb => hf b (by simp [hb])
    omega

private theorem coeffNorm1_C_mul_X {σ : Type*} (a : ℤ) (i : σ) :
    (C a * X i : MvPolynomial σ ℤ).coeffNorm1 ≤ a.natAbs := by
  have h1 := MvPolynomial.coeffNorm1_mul_le (C a : MvPolynomial σ ℤ) (X i)
  rwa [MvPolynomial.coeffNorm1_C, MvPolynomial.coeffNorm1_X, mul_one] at h1

private theorem coeffNorm1_C_mul_X_mul_X {σ : Type*} (a : ℤ) (i j : σ) :
    (C a * X i * X j : MvPolynomial σ ℤ).coeffNorm1 ≤ a.natAbs := by
  have h1 := MvPolynomial.coeffNorm1_mul_le (C a * X i : MvPolynomial σ ℤ) (X j)
  rw [MvPolynomial.coeffNorm1_X, mul_one] at h1
  exact h1.trans (coeffNorm1_C_mul_X a i)

private theorem natAbs_clearedCoeff_le (D : ℕ) (q : ℚ) :
    (clearedCoeff D q).natAbs ≤ q.num.natAbs * D := by
  unfold clearedCoeff
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.div_le_self D q.den)

private theorem length_le_encList_mem {α : Type*} (enc : α ↪ List Bool) {a : α} {l : List α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha; omega

private theorem QuadPoly.coeffNorm1_toIntMvPolynomial_le (m : ℕ) (p : QuadPoly) :
    (p.toIntMvPolynomial m).coeffNorm1 ≤ 2 ^ (3 * (encQuadPoly p).length) := by
  set N := (encQuadPoly p).length
  have hD_lt : p.commonDen < 2 ^ N :=
    (Nat.lt_size_self p.commonDen).trans_le (Nat.pow_le_pow_right (by decide) p.size_commonDen_le)
  have hterm (q : ℚ) (hq : (encRat q).length ≤ N) :
      (clearedCoeff p.commonDen q).natAbs ≤ 2 ^ (2 * N) := by
    have hnum : q.num.natAbs < 2 ^ N :=
      (natAbs_num_lt_two_pow_length_encRat q).trans_le (Nat.pow_le_pow_right (by decide) hq)
    calc (clearedCoeff p.commonDen q).natAbs ≤ q.num.natAbs * p.commonDen :=
          natAbs_clearedCoeff_le _ _
      _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hnum.le hD_lt.le
      _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
  have henc : N = 2 * (encRat p.const).length + 1 +
      (2 * (encList (encPair encUnary encRat) p.lin).length + 1 +
        (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length) :=
    length_encQuadPoly p
  have henc_const : (encRat p.const).length ≤ N := by omega
  have henc_lin : (encList (encPair encUnary encRat) p.lin).length ≤ N := by omega
  have henc_quad : (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length ≤ N := by
    omega
  have hlin_cnt : p.lin.length ≤ (encList (encPair encUnary encRat) p.lin).length := by
    simpa using sum_size_le_length_encList (enc := encPair encUnary encRat)
      (fun _ => 1) (fun t => by rw [length_encPair]; omega) p.lin
  have hquad_cnt : p.quad.length ≤
      (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length := by
    simpa using sum_size_le_length_encList (enc := encPair (encPair encUnary encUnary) encRat)
      (fun _ => 1) (fun t => by rw [length_encPair]; omega) p.quad
  let pConst : MvPolynomial (Fin m) ℤ := C (clearedCoeff p.commonDen p.const)
  let pLin : MvPolynomial (Fin m) ℤ := (p.lin.map fun t : ℕ × ℚ =>
    if h : t.1 < m then (C (clearedCoeff p.commonDen t.2) * X ⟨t.1, h⟩ : MvPolynomial (Fin m) ℤ)
    else 0).sum
  let pQuad : MvPolynomial (Fin m) ℤ := (p.quad.map fun t : (ℕ × ℕ) × ℚ =>
    if h : t.1.1 < m ∧ t.1.2 < m then
      (C (clearedCoeff p.commonDen t.2) * X ⟨t.1.1, h.1⟩ * X ⟨t.1.2, h.2⟩ :
        MvPolynomial (Fin m) ℤ)
    else 0).sum
  have hlin_sum : pLin.coeffNorm1 ≤ p.lin.length * 2 ^ (2 * N) := by
    refine (coeffNorm1_list_sum_le _).trans ?_
    rw [List.map_map]
    refine list_map_sum_le_length_mul p.lin _ _ fun t ht => ?_
    dsimp only [Function.comp_def]
    split_ifs with h
    · exact (coeffNorm1_C_mul_X _ _).trans (hterm t.2 ((length_le_encPair_right _ _ t).trans
        ((length_le_encList_mem _ ht).trans henc_lin)))
    · simp
  have hquad_sum : pQuad.coeffNorm1 ≤ p.quad.length * 2 ^ (2 * N) := by
    refine (coeffNorm1_list_sum_le _).trans ?_
    rw [List.map_map]
    refine list_map_sum_le_length_mul p.quad _ _ fun t ht => ?_
    dsimp only [Function.comp_def]
    split_ifs with h
    · exact (coeffNorm1_C_mul_X_mul_X _ _ _).trans (hterm t.2 ((length_le_encPair_right _ _ t).trans
        ((length_le_encList_mem _ ht).trans henc_quad)))
    · simp
  have htot : 1 + p.lin.length + p.quad.length ≤ 2 ^ N := by
    have h4 := four_le_length_encRat p.const
    exact (by omega : 1 + p.lin.length + p.quad.length ≤ N).trans Nat.lt_two_pow_self.le
  have hdef : p.toIntMvPolynomial m = pConst + pLin + pQuad := rfl
  rw [hdef]
  calc (pConst + pLin + pQuad).coeffNorm1
      ≤ pConst.coeffNorm1 + pLin.coeffNorm1 + pQuad.coeffNorm1 :=
        (MvPolynomial.coeffNorm1_add_le _ _).trans
          (Nat.add_le_add_right (MvPolynomial.coeffNorm1_add_le _ _) _)
    _ ≤ 1 * 2 ^ (2 * N) + p.lin.length * 2 ^ (2 * N) + p.quad.length * 2 ^ (2 * N) := by
        dsimp only [pConst]
        rw [MvPolynomial.coeffNorm1_C, one_mul]
        exact Nat.add_le_add (Nat.add_le_add (hterm p.const henc_const) hlin_sum) hquad_sum
    _ = (1 + p.lin.length + p.quad.length) * 2 ^ (2 * N) := by ring
    _ ≤ 2 ^ N * 2 ^ (2 * N) := Nat.mul_le_mul_right _ htot
    _ = 2 ^ (3 * N) := by rw [← pow_add, show N + 2 * N = 3 * N by omega]

private theorem qpsAggregatePoly_mass_le (w : List Bool) :
    (qpsAggregatePoly w).coeffNorm1 ≤ 2 ^ (7 * w.length + 1) := by
  by_cases hv : isValidQPS w = true
  · simp only [qpsAggregatePoly, hv, ↓reduceDIte]
    set inst := qpsDecoder.decode w
    have hw : encQPS inst = w := of_decide_eq_true hv
    rw [cast_mvPoly_eq (by simp [hv]) (fun _ P => P.coeffNorm1)]
    have hlist_le : (encList encQuadPoly inst.polys).length ≤ w.length := by
      rw [← hw]; exact length_le_encPair_right encUnary (encList encQuadPoly) (qpsEquiv inst)
    have hcnt : inst.polys.length ≤ w.length := by
      have h1 := sum_size_le_length_encList (enc := encQuadPoly) (fun _ => 1) (fun p => by
        have := four_le_length_encRat p.const
        have := length_encQuadPoly p
        omega) inst.polys
      simpa using h1.trans hlist_le
    have hsum : ((inst.polys.map fun p : QuadPoly =>
        (QuadPoly.toIntMvPolynomial inst.numVars p) ^ 2).sum).coeffNorm1 ≤
        inst.polys.length * 2 ^ (6 * w.length) := by
      refine (coeffNorm1_list_sum_le _).trans ?_
      rw [List.map_map]
      refine list_map_sum_le_length_mul inst.polys _ _ fun p hp => ?_
      dsimp only [Function.comp_def]
      have hplen : (encQuadPoly p).length ≤ w.length :=
        (length_le_encList_mem encQuadPoly hp).trans hlist_le
      calc ((QuadPoly.toIntMvPolynomial inst.numVars p) ^ 2).coeffNorm1
          ≤ (QuadPoly.toIntMvPolynomial inst.numVars p).coeffNorm1 ^ 2 :=
            MvPolynomial.coeffNorm1_pow_le _ 2
        _ ≤ (2 ^ (3 * (encQuadPoly p).length)) ^ 2 :=
            Nat.pow_le_pow_left (p.coeffNorm1_toIntMvPolynomial_le _) 2
        _ = 2 ^ (6 * (encQuadPoly p).length) := by
            rw [← pow_mul,
              show 3 * (encQuadPoly p).length * 2 = 6 * (encQuadPoly p).length by omega]
        _ ≤ 2 ^ (6 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
    calc ((inst.polys.map fun p : QuadPoly =>
            (QuadPoly.toIntMvPolynomial inst.numVars p) ^ 2).sum).coeffNorm1
        ≤ inst.polys.length * 2 ^ (6 * w.length) := hsum
      _ ≤ 2 ^ w.length * 2 ^ (6 * w.length) :=
          Nat.mul_le_mul_right _ (hcnt.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (7 * w.length) := by
          rw [← pow_add, show w.length + 6 * w.length = 7 * w.length by omega]
      _ ≤ 2 ^ (7 * w.length + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · have hf : isValidQPS w = false := Bool.eq_false_iff.mpr hv
    simp only [qpsAggregatePoly, hf, Bool.false_eq_true, ↓reduceDIte, MvPolynomial.coeffNorm1_C,
      Int.natAbs_one]
    exact Nat.one_le_two_pow

private noncomputable def qpsControlled :
    Controlled qpsAggregatePoly encBits 0 where
  arity_computable :=
    ComputableInPolyTime.ite' computableInPolyTime_isValidQPS
      (computableInPolyTime_qps_numVars.comp qpsDecoder.computableInPolyTime) (.const 0)
  degreeBound _ := 4
  degree_computable := .const 4
  degree_le w := by
    by_cases hv : isValidQPS w = true
    · simp only [qpsAggregatePoly, hv, ↓reduceDIte]
      rw [cast_mvPoly_eq (by simp [hv]) (fun _ P => P.totalDegree)]
      refine totalDegree_list_sum_le fun q hq => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact (totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 (p.totalDegree_toIntMvPolynomial_le _))
    · have hf : isValidQPS w = false := Bool.eq_false_iff.mpr hv
      simp [qpsAggregatePoly, hf]
  massExponent w := 7 * w.length + 1
  mass_computable :=
    binary_add' (binary_mul' (.const 7) (unary_to_binary.comp (by fun_prop))) (.const 1)
  mass_le := qpsAggregatePoly_mass_le
  cutoff _ := 0
  cutoff_computable := .const 0
  evaluate := evalQPSMod
  evaluate_mem := CountingFunction.of_polyTime computableInPolyTime_evalQPSMod
  evaluate_eq w p z hp _ := evalQPSMod_eq w hp z

/-- **Canny's upper bound for `QPS⁰`**: `QPS0` belongs to `PSPACE`, proved unconditionally under
standard Lean axioms via controlled real-algebraic feasibility in the counting hierarchy. -/
theorem QPS0_mem_PSPACE : QPS0 ∈ PSPACE encBits := by
  have hfeas := qpsControlled.feasibility_mem Decoder.bits
  have hpspace := CountingLevel_subset_PSPACE 26 hfeas
  have heq : {w | ∃ x : Fin (if isValidQPS w then (qpsDecoder.decode w).numVars else 0) → ℝ,
      eval x ((qpsAggregatePoly w).map (Int.castRingHom ℝ)) = 0} = QPS0 :=
    Set.ext exists_zero_qpsAggregatePoly_iff
  rwa [heq] at hpspace

/-- Every problem in `∃ℝ` lies in `PSPACE`. -/
theorem ExistsR_subset_PSPACE : ExistsR ⊆ PSPACE encBits :=
  fun _ hL => hL.mem_PSPACE QPS0_mem_PSPACE

/-- `QPS0` lies in `EXP`. -/
theorem QPS0_mem_EXP : QPS0 ∈ EXP encBits :=
  PSPACE_subset_EXP QPS0_mem_PSPACE

/-- `QPS0` is Turing-decidable. -/
theorem QPS0_isDecidable : IsDecidable QPS0 encBits :=
  isDecidable_of_mem_EXP QPS0_mem_EXP

/-- A fixed unsolvable `QPS⁰` instance (`1 = 0` in `0` variables). -/
def unsolvableQPS : QPSInstance :=
  ⟨0, [⟨1, [], []⟩]⟩

/-- `encQPS unsolvableQPS` does not belong to `QPS0`. -/
theorem encQPS_unsolvableQPS_notMem : encQPS unsolvableQPS ∉ QPS0 := by
  rw [encQPS_mem_QPS0_iff]
  rintro ⟨x, hx⟩
  have h := hx ⟨1, [], []⟩ (by simp [unsolvableQPS])
  simp [QuadPoly.eval] at h

/-- A fixed solvable `QPS⁰` instance (`0 = 0` in `0` variables). -/
def solvableQPS : QPSInstance :=
  ⟨0, [⟨0, [], []⟩]⟩

/-- `encQPS solvableQPS` belongs to `QPS0`. -/
theorem encQPS_solvableQPS_mem : encQPS solvableQPS ∈ QPS0 := by
  rw [encQPS_mem_QPS0_iff]
  exact ⟨Fin.elim0, fun p hp => by
    simp only [solvableQPS, List.mem_singleton] at hp
    subst hp
    simp [QuadPoly.eval]⟩

/-- A nontrivial solvable `QPS⁰` instance (`x₀² - 2 = 0` has real root `√2`). -/
theorem QPS0_nontrivial_witness :
    encQPS ⟨1, [⟨-2, [], [((0, 0), 1)]⟩]⟩ ∈ QPS0 := by
  rw [encQPS_mem_QPS0_iff]
  refine ⟨fun _ => Real.sqrt 2, fun p hp => ?_⟩
  simp only [List.mem_singleton] at hp
  subst hp
  simp [QuadPoly.eval, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Papers.arxiv_2502_00680
