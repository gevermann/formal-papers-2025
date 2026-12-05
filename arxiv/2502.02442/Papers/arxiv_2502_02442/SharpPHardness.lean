module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import Papers.arxiv_2502_02442.ThreeSATIndicator
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Theorem 1 (#P-Hardness)

Formalizes the `#P`-hardness part of Theorem 1 (`thm:vnp_hard`, `boolean_sum.tex:304, 1047-1056`):
if a rational polynomial family `f` satisfies polynomial-time effective versions of Properties
(1)–(3) for a fixed `k`, then evaluating `f` is `#P`-hard under metric reductions
(`Cslib.Complexity.SharpPMetricHard`).

## Main definitions

* `Papers.arxiv_2502_02442.SubstCode`, `Papers.arxiv_2502_02442.VarSetsCode`,
  `Papers.arxiv_2502_02442.PolyEvalInput`: list-encoded substitutions, variable-subset lists, and
  polynomial-evaluation inputs.
* `Papers.arxiv_2502_02442.evalPolyFamily`: evaluation of a rational polynomial family.
* `Papers.arxiv_2502_02442.PolyTimeThreeProperties`: polynomial-time effective counterparts of
  Properties (1)–(3) of Theorem 1 over `ℚ`.

## Main results

* `Papers.arxiv_2502_02442.sharpPMetricHard_of_polyTime_three_properties`: Theorem 1
  (`#P`-hardness part).
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Complexity Cslib.Logic.PL
open MvPolynomial Turing.MultiTapeTM

/-! ### Encodings and decoding of substitutions, variable sets, and value vectors -/

section SubstAndSets

/-- List-encoded projection substitution assigning each variable slot either an input variable index
or a rational constant. -/
abbrev SubstCode := List (ℕ ⊕ ℚ)

/-- List-encoded sequence of Boolean-sum variable subsets. -/
abbrev VarSetsCode := List (List ℕ)

/-- Input `(i, x)` for evaluating a rational polynomial family `f` at `f.poly i` on vector `x`. -/
abbrev PolyEvalInput := ℕ × List ℚ

/-- Binary encoding of `SubstCode`. -/
@[expose] def encSubst : SubstCode ↪ List Bool :=
  encList (encSum encUnary encRat)

/-- Binary encoding of `VarSetsCode`. -/
@[expose] def encVarSets : VarSetsCode ↪ List Bool :=
  encList (encList encUnary)

theorem encVarSets_cons (S : List ℕ) (Ss : VarSetsCode) :
    encVarSets (S :: Ss) = frame (encList encUnary S) ++ encVarSets Ss :=
  encList_cons S Ss

/-- Binary encoding of `PolyEvalInput`. -/
@[expose] def encPolyEval : PolyEvalInput ↪ List Bool :=
  encPair encUnary (encList encRat)

/-- Evaluation of a rational polynomial family `f` at `(i, x)`: evaluates `f.poly i` with variable
`j` assigned `x.getD j 0`. -/
@[expose] noncomputable def evalPolyFamily (f : PolynomialFamily ℚ) (p : PolyEvalInput) : ℚ :=
  MvPolynomial.eval (fun j : Fin (f.vars p.1) => p.2.getD j.1 0) (f.poly p.1)

/-- Decode a list-encoded substitution `ρ : SubstCode` to a map `Fin m → Fin n ⊕ ℚ`. -/
@[expose] def substOfList {m n : ℕ} (ρ : SubstCode) (j : Fin m) : Fin n ⊕ ℚ :=
  match ρ.getD j.1 (.inr 0) with
  | .inl v => if h : v < n then .inl ⟨v, h⟩ else .inr 0
  | .inr q => .inr q

theorem substOfList_apply {m n : ℕ} (ρ : SubstCode) (j : Fin m) :
    substOfList (n := n) ρ j =
      match ρ.getD j.1 (.inr 0) with
      | .inl v => if h : v < n then .inl ⟨v, h⟩ else .inr 0
      | .inr q => .inr q :=
  rfl

/-- Well-formedness of a list-encoded substitution from `n` variables into `m` slots. -/
@[expose] def ValidSubst (m n : ℕ) (ρ : SubstCode) : Prop :=
  ρ.length ≤ m ∧ ∀ v, Sum.inl v ∈ ρ → v < n

/-- Decode a list of indices into a `Finset (Fin m)`. -/
@[expose] def finsetOfList (m : ℕ) (L : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j.1 ∈ L

/-- Well-formedness of a list of pairwise-disjoint duplicate-free variable sets in `Fin m`. -/
@[expose] def ValidVarSets (m : ℕ) (Ss : VarSetsCode) : Prop :=
  (∀ S ∈ Ss, S.Nodup ∧ ∀ v ∈ S, v < m) ∧
  Ss.Pairwise (fun A B => ∀ v, v ∈ A → v ∉ B)

/-- Apply a list-encoded substitution `ρ` to an evaluation vector `val : List ℚ`. -/
@[expose] def composeVal (val : List ℚ) (ρ : SubstCode) : List ℚ :=
  ρ.map (Sum.elim (fun v => val.getD v 0) id)

/-- List-level preimage of a variable set `U` under a list-encoded substitution `ρ`. -/
@[expose] def preimageList (ρ : SubstCode) (U : List ℕ) : List ℕ :=
  (List.range ρ.length).filter fun j =>
    (ρ.getD j (.inr 0)).elim (fun v => U.any (fun u => u == v)) (fun _ => false)

theorem mem_finsetOfList {m : ℕ} {L : List ℕ} {j : Fin m} :
    j ∈ finsetOfList m L ↔ j.1 ∈ L := by
  simp [finsetOfList]

private theorem card_finsetOfList {m : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < m) :
    (finsetOfList m L).card = L.length := by
  have himg : (finsetOfList m L).image Fin.val = L.toFinset := by
    ext v
    simp only [Finset.mem_image, mem_finsetOfList, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hv; exact ⟨⟨v, hlt v hv⟩, hv, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, List.toFinset_card_of_nodup hnd]

private theorem pairwise_disjoint_finsetOfList {m : ℕ} {Ss : VarSetsCode}
    (h : ValidVarSets m Ss) : (Ss.map (finsetOfList m)).Pairwise Disjoint := by
  rw [List.pairwise_map]
  exact h.2.imp fun {A B} hAB => Finset.disjoint_left.2 fun j hjA hjB =>
    hAB j.1 (mem_finsetOfList.1 hjA) (mem_finsetOfList.1 hjB)

private theorem finsetOfList_preimageList {m' m : ℕ} {ρ : SubstCode} (hρ : ValidSubst m' m ρ)
    (U : List ℕ) :
    finsetOfList m' (preimageList ρ U) =
      preimageVarSet (substOfList (m := m') (n := m) ρ) (finsetOfList m U) := by
  ext j
  rw [mem_finsetOfList, mem_preimageVarSet]
  unfold preimageList substOfList
  simp only [List.mem_filter, List.mem_range]
  cases hget : ρ.getD j.1 (.inr 0) with
  | inr q => simp
  | inl v =>
    have hjlt : j.1 < ρ.length := by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
      simp at hget
    have hvmem : Sum.inl v ∈ ρ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] at hget
      simp only [Option.getD_some] at hget
      exact hget ▸ List.getElem_mem hjlt
    have hvlt : v < m := hρ.2 v hvmem
    simp only [hjlt, true_and, Sum.elim_inl, hvlt, ↓reduceDIte, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hvlt⟩, mem_finsetOfList.2 hu, rfl⟩
    · rintro ⟨x, hx, hx_eq⟩
      have hvx : x.1 = v := by
        have := congrArg Fin.val (Sum.inl.inj hx_eq)
        simpa using this.symm
      exact ⟨v, hvx ▸ mem_finsetOfList.1 hx, rfl⟩

private theorem validVarSets_map_preimageList {m' m : ℕ} {ρ : SubstCode} (hρ : ValidSubst m' m ρ)
    {Ss : VarSetsCode} (hSs : ValidVarSets m Ss) :
    ValidVarSets m' (Ss.map (preimageList ρ)) := by
  refine ⟨fun T hT => ?_, ?_⟩
  · obtain ⟨U, -, rfl⟩ := List.mem_map.1 hT
    refine ⟨(List.nodup_range (n := ρ.length)).filter _, fun j hj => ?_⟩
    have hj' := (List.mem_filter.1 hj).1
    exact (List.mem_range.1 hj').trans_le hρ.1
  · rw [List.pairwise_map]
    refine hSs.2.imp fun {A B} hAB j hjA hjB => ?_
    have hA := (List.mem_filter.1 hjA).2
    have hB := (List.mem_filter.1 hjB).2
    cases hget : ρ.getD j (.inr 0) with
    | inr q =>
      rw [hget] at hA
      simp at hA
    | inl v =>
      rw [hget] at hA hB
      simp only [Sum.elim_inl, List.any_eq_true, beq_iff_eq] at hA hB
      obtain ⟨a, ha, rfl⟩ := hA
      obtain ⟨b, hb, hba⟩ := hB
      exact hAB a ha (hba ▸ hb)

private theorem length_preimageList_le_of_simple {m' m : ℕ} {ρ : SubstCode}
    (hρ : ValidSubst m' m ρ) (hsimp : IsSimpleMap (substOfList (m := m') (n := m) ρ))
    {U : List ℕ} (hnd : U.Nodup) (hlt : ∀ v ∈ U, v < m) :
    (preimageList ρ U).length ≤ U.length := by
  have hnd' : (preimageList ρ U).Nodup := (List.nodup_range (n := ρ.length)).filter _
  have hlt' : ∀ j ∈ preimageList ρ U, j < m' := fun j hj =>
    (List.mem_range.1 (List.mem_filter.1 hj).1).trans_le hρ.1
  rw [← card_finsetOfList hnd' hlt', ← card_finsetOfList hnd hlt, finsetOfList_preimageList hρ]
  exact card_preimageVarSet_le hsimp _

private theorem eval_projection_eq' {σ τ : Type*} (a : σ → ℚ) (ρ : τ → σ ⊕ ℚ)
    (P : MvPolynomial τ ℚ) :
    MvPolynomial.eval a (projection ρ P) = MvPolynomial.eval (fun j => (ρ j).elim a id) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, projection_X, eval_X, hp]
    cases ρ j <;> simp

private theorem eval_projection_substOfList {m' m : ℕ} {ρ : SubstCode} (hρ : ValidSubst m' m ρ)
    (val : List ℚ) (P : MvPolynomial (Fin m') ℚ) :
    MvPolynomial.eval (fun i : Fin m => val.getD i.1 0)
      (projection (substOfList (m := m') (n := m) ρ) P) =
    MvPolynomial.eval (fun j : Fin m' => (composeVal val ρ).getD j.1 0) P := by
  rw [eval_projection_eq']
  congr 2
  funext j
  unfold substOfList composeVal
  by_cases hj : j.1 < ρ.length
  · have hget : ρ.getD j.1 (.inr 0) = ρ[j.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hmap : (ρ.map (Sum.elim (fun v => val.getD v 0) id)).getD j.1 0 =
        Sum.elim (fun v => val.getD v 0) id ρ[j.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    rw [hget, hmap]
    cases hval : ρ[j.1] with
    | inl v =>
      have hvlt : v < m := hρ.2 v (hval ▸ List.getElem_mem hj)
      simp [hvlt]
    | inr q => simp
  · have hget : ρ.getD j.1 (.inr 0) = .inr 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hmap : (ρ.map (Sum.elim (fun v => val.getD v 0) id)).getD j.1 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl
    rw [hget, hmap]
    simp

private theorem boolSumOn_iterBoolSum_comm' {σ : Type*} (S : Finset σ)
    (Ss : List (Finset σ)) (hdisj : ∀ T ∈ Ss, Disjoint S T) (P : MvPolynomial σ ℚ) :
    boolSumOn S (iterBoolSum Ss P) = iterBoolSum Ss (boolSumOn S P) := by
  induction Ss with
  | nil => simp
  | cons T Ts ih =>
    rw [iterBoolSum_cons, iterBoolSum_cons,
      boolSumOn_comm (hdisj T (List.mem_cons_self ..)),
      ih fun U hU => hdisj U (List.mem_cons_of_mem T hU)]

end SubstAndSets

/-! ### Polynomial-time effective three properties and Theorem 1 (#P-Hardness) -/

section Theorem1SharpP

/-- Polynomial-time effective version of the three properties of Theorem 1
(`boolean_sum.tex:295-305`) for a rational polynomial family `f` and fixed constant `k`:
* `hvars`: `f.vars` is polynomially bounded (standing assumption, `boolean_sum.tex:331`).
* Property (1) (`simFormula`): polynomial-time scaled projection from RPN arithmetic formulas to
  `f`.
* Property (2) (`reduceSum`): polynomial-time reduction of disjoint Boolean sums over `f` to
  disjoint Boolean sums of size `≤ k`.
* Property (3) (`cost`, `elimStep`): polynomial-time simple scaled projection eliminating one
  Boolean sum of size `≤ k` at additive index cost `cost`. -/
structure PolyTimeThreeProperties (f : PolynomialFamily ℚ) (k : ℕ) where
  /-- Standing assumption: the number of variables of `f.poly i` is polynomial in `i`. -/
  hvars : PolynomiallyBounded f.vars
  /-- Polynomial-time formula simulation projection (Property 1). -/
  simFormula : ArithFormulaCode → ℕ × ℚ × SubstCode
  /-- Polynomial-time certificate for `simFormula`. -/
  hsim_poly : ComputableInPolyTime simFormula encArithFormulaCode
    (encPair encUnary (encPair encRat encSubst))
  /-- Correctness of `simFormula` on every arithmetic formula over `ℚ`. -/
  hsim_spec : ∀ {N : ℕ} (F : Formula (arithSignature ℚ) N),
    let res := simFormula (formulaToRPN F)
    res.2.1 ≠ 0 ∧ ValidSubst (f.vars res.1) N res.2.2 ∧
      fPoly F = C res.2.1 * projection (substOfList res.2.2) (f.poly res.1)
  /-- Polynomial-time reduction from arbitrary disjoint Boolean sums to size-`≤ k` (Property 2). -/
  reduceSum : ℕ × VarSetsCode → ℕ × ℚ × SubstCode × VarSetsCode
  /-- Polynomial-time certificate for `reduceSum`. -/
  hred_poly : ComputableInPolyTime reduceSum (encPair encUnary encVarSets)
    (encPair encUnary (encPair encRat (encPair encSubst encVarSets)))
  /-- Correctness of `reduceSum` on valid disjoint variable sets. -/
  hred_spec : ∀ (i : ℕ) (Ss : VarSetsCode), ValidVarSets (f.vars i) Ss →
    let res := reduceSum (i, Ss)
    res.2.1 ≠ 0 ∧ ValidSubst (f.vars res.1) (f.vars i) res.2.2.1 ∧
      ValidVarSets (f.vars res.1) res.2.2.2 ∧ (∀ T ∈ res.2.2.2, T.length ≤ k) ∧
      iterBoolSum (Ss.map (finsetOfList (f.vars i))) (f.poly i) =
        C res.2.1 * projection (substOfList res.2.2.1)
          (iterBoolSum (res.2.2.2.map (finsetOfList (f.vars res.1))) (f.poly res.1))
  /-- Additive index cost `α_f(k) ≤ cost` for eliminating one size-`≤ k` Boolean sum
  (Property 3). -/
  cost : ℕ
  /-- Polynomial-time simple scaled projection eliminating one size-`≤ k` Boolean sum. -/
  elimStep : ℕ × List ℕ → ℚ × SubstCode
  /-- Polynomial-time certificate for `elimStep`. -/
  helim_poly : ComputableInPolyTime elimStep (encPair encUnary (encList encUnary))
    (encPair encRat encSubst)
  /-- Correctness and simplicity of `elimStep`. -/
  helim_spec : ∀ (n : ℕ) (S : List ℕ), S.Nodup → (∀ v ∈ S, v < f.vars n) → S.length ≤ k →
    let res := elimStep (n, S)
    res.1 ≠ 0 ∧ ValidSubst (f.vars (n + cost)) (f.vars n) res.2 ∧
      IsSimpleMap (substOfList (m := f.vars (n + cost)) (n := f.vars n) res.2) ∧
      boolSumOn (finsetOfList (f.vars n) S) (f.poly n) =
        C res.1 * projection (substOfList res.2) (f.poly (n + cost))

private theorem length_le_length_encList_local {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have hframe : 1 ≤ (frame (enc a)).length := by simp
    omega

private theorem mem_length_le_encList {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [encList_cons, List.length_append]
    rcases List.mem_cons.1 ha with rfl | hmem
    · have : (enc a).length ≤ (frame (enc a)).length := by simp; omega
      omega
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem computableInPolyTime_composeVal :
    ComputableInPolyTime (fun p : List ℚ × SubstCode => composeVal p.1 p.2)
      (encPair (encList encRat) encSubst) (encList encRat) := by
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
  refine ComputableInPolyTime.sumElimWithInput (ComputableInPolyTime.snd _ _) ?_ ?_
  · exact ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _) 0
  · exact ComputableInPolyTime.snd _ _

private theorem computableInPolyTime_preimageList :
    ComputableInPolyTime (fun p : SubstCode × List ℕ => preimageList p.1 p.2)
      (encPair encSubst (encList encUnary)) (encList encUnary) := by
  let eP := encPair encSubst (encList encUnary)
  have hrange : ComputableInPolyTime (fun p : SubstCode × List ℕ => List.range p.1.length)
      eP (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.filterWithInput hrange ?_
  have hget : ComputableInPolyTime
      (fun q : (SubstCode × List ℕ) × ℕ => q.1.1.getD q.2 (Sum.inr (0 : ℚ)))
      (encPair eP encUnary) (encSum encUnary encRat) :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) (Sum.inr (0 : ℚ))
  refine ComputableInPolyTime.sumElimWithInput hget ?_ (ComputableInPolyTime.const false)
  refine ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
  exact ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

/-- **Theorem 1 (`#P`-hardness part, `thm:vnp_hard`, `boolean_sum.tex:304, 1047-1056`)**:
if a rational polynomial family `f` satisfies polynomial-time effective versions of Properties
(1)–(3) for a fixed `k`, then evaluating `f` is `#P`-hard under metric reductions. -/
theorem sharpPMetricHard_of_polyTime_three_properties {f : PolynomialFamily ℚ} {k : ℕ}
    (H : PolyTimeThreeProperties f k) :
    SharpPMetricHard encPolyEval encRat (evalPolyFamily f) := by
  let simRes (φ : CNF ℕ) : ℕ × ℚ × SubstCode :=
    H.simFormula (formulaToRPN (threeSATIndicatorFormula ℚ φ.numVars))
  let val0 (φ : CNF ℕ) : List ℚ :=
    let bits := encodeThreeCNFBits φ
    (simRes φ).2.2.map (Sum.elim (fun v => if bits.getD v false then (1 : ℚ) else 0) id)
  let Ss0 (φ : CNF ℕ) : VarSetsCode :=
    let n := φ.numVars
    let m := threeSATClauseCount n
    let ρ0 := (simRes φ).2.2
    (List.range n).map fun u =>
      (List.range ρ0.length).filter fun j =>
        (ρ0.getD j (.inr 0)).elim (fun v => v == m + u) (fun _ => false)
  let redRes (φ : CNF ℕ) : ℕ × ℚ × SubstCode × VarSetsCode :=
    H.reduceSum ((simRes φ).1, Ss0 φ)
  let val1 (φ : CNF ℕ) : List ℚ := composeVal (val0 φ) (redRes φ).2.2.1
  let State := ℕ × ℚ × List ℚ × VarSetsCode
  let encState : State ↪ List Bool :=
    encPair encUnary (encPair encRat (encPair (encList encRat) encVarSets))
  let initState (φ : CNF ℕ) : State :=
    ((redRes φ).1, (simRes φ).2.1 * (redRes φ).2.1, val1 φ, (redRes φ).2.2.2)
  let loopCount (φ : CNF ℕ) : ℕ := (redRes φ).2.2.2.length
  let stepState (st : State) : State :=
    let m := st.1
    let c := st.2.1
    let val := st.2.2.1
    let rem := st.2.2.2
    if rem.isEmpty then st
    else
      let res := H.elimStep (m, rem.headD [])
      (m + H.cost, c * res.1, composeVal val res.2, rem.tail.map (preimageList res.2))
  -- Poly-time certificates for Steps 0–3
  have hnum : ComputableInPolyTime (CNF.numVars (V := ℕ)) encCNF encUnary :=
    SAT.computableInPolyTime_numVars
  have hsimRes : ComputableInPolyTime simRes encCNF
      (encPair encUnary (encPair encRat encSubst)) :=
    H.hsim_poly.comp (computableInPolyTime_threeSATIndicatorFormula_toRPN.comp hnum)
  have hd0 : ComputableInPolyTime (fun φ => (simRes φ).1) encCNF encUnary := hsimRes.fst'
  have hc0 : ComputableInPolyTime (fun φ => (simRes φ).2.1) encCNF encRat := hsimRes.snd'.fst'
  have hρ0 : ComputableInPolyTime (fun φ => (simRes φ).2.2) encCNF encSubst := hsimRes.snd'.snd'
  have hval0 : ComputableInPolyTime val0 encCNF (encList encRat) := by
    refine ComputableInPolyTime.mapWithInput hρ0 ?_
    refine ComputableInPolyTime.sumElimWithInput (ComputableInPolyTime.snd _ _) ?_
      (ComputableInPolyTime.snd _ _)
    have hbit : ComputableInPolyTime
        (fun p : (CNF ℕ × (ℕ ⊕ ℚ)) × ℕ => (encodeThreeCNFBits p.1.1).getD p.2 false)
        (encPair (encPair encCNF (encSum encUnary encRat)) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (computableInPolyTime_encodeThreeCNFBits.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) false
    exact ComputableInPolyTime.ite' hbit
      (ComputableInPolyTime.const (1 : ℚ)) (ComputableInPolyTime.const (0 : ℚ))
  have hSs0 : ComputableInPolyTime Ss0 encCNF encVarSets := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hnum) ?_
    have hρlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range (simRes p.1).2.2.length)
        (encPair encCNF encUnary) (encList encUnary) :=
      ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length_list _).comp (hρ0.comp (ComputableInPolyTime.fst _ _)))
    refine ComputableInPolyTime.filterWithInput hρlen ?_
    let eQ := encPair (encPair encCNF encUnary) encUnary
    have hget : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ => (simRes q.1.1).2.2.getD q.2 (.inr 0))
        eQ (encSum encUnary encRat) :=
      ComputableInPolyTime.listGetDWithInput
        (hρ0.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) (.inr 0)
    refine ComputableInPolyTime.sumElimWithInput hget ?_ (ComputableInPolyTime.const false)
    have hmc : ComputableInPolyTime
        (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => threeSATClauseCount r.1.1.1.numVars)
        (encPair eQ encUnary) encUnary := by
      have hn' : ComputableInPolyTime
          (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => r.1.1.1.numVars)
          (encPair eQ encUnary) encUnary :=
        hnum.comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have h2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn'
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        ((ComputableInPolyTime.unary_pow 3).comp h2)
    have hu' : ComputableInPolyTime (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => r.1.1.2)
        (encPair eQ encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.unary_add' hmc hu')
  have hredRes : ComputableInPolyTime redRes encCNF
      (encPair encUnary (encPair encRat (encPair encSubst encVarSets))) :=
    H.hred_poly.comp (hd0.prod hSs0)
  have hd1 : ComputableInPolyTime (fun φ => (redRes φ).1) encCNF encUnary := hredRes.fst'
  have hc1 : ComputableInPolyTime (fun φ => (redRes φ).2.1) encCNF encRat := hredRes.snd'.fst'
  have hρ1 : ComputableInPolyTime (fun φ => (redRes φ).2.2.1) encCNF encSubst :=
    hredRes.snd'.snd'.fst'
  have hTs1 : ComputableInPolyTime (fun φ => (redRes φ).2.2.2) encCNF encVarSets :=
    hredRes.snd'.snd'.snd'
  have hval1 : ComputableInPolyTime val1 encCNF (encList encRat) :=
    computableInPolyTime_composeVal.comp (hval0.prod hρ1)
  have hinit : ComputableInPolyTime initState encCNF encState :=
    hd1.prod ((ComputableInPolyTime.rat_mul' hc0 hc1).prod (hval1.prod hTs1))
  have hcount : ComputableInPolyTime loopCount encCNF encUnary :=
    (ComputableInPolyTime.length_list _).comp hTs1
  have hstep : ComputableInPolyTime stepState encState encState := by
    have hm : ComputableInPolyTime (fun st : State => st.1) encState encUnary :=
      ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun st : State => st.2.1) encState encRat :=
      (ComputableInPolyTime.snd _ _).fst'
    have hval : ComputableInPolyTime (fun st : State => st.2.2.1) encState (encList encRat) :=
      (ComputableInPolyTime.snd _ _).snd'.fst'
    have hrem : ComputableInPolyTime (fun st : State => st.2.2.2) encState encVarSets :=
      (ComputableInPolyTime.snd _ _).snd'.snd'
    have hemp : ComputableInPolyTime (fun st : State => st.2.2.2.isEmpty) encState encBool :=
      (ComputableInPolyTime.listIsEmpty' _).comp hrem
    have hhead : ComputableInPolyTime (fun st : State => st.2.2.2.headD [])
        encState (encList encUnary) :=
      (ComputableInPolyTime.headD (encA := encList encUnary) (encL := encList (encList encUnary))
        []).comp hrem
    have htail : ComputableInPolyTime (fun st : State => st.2.2.2.tail) encState encVarSets :=
      (ComputableInPolyTime.listTail _).comp hrem
    have helim : ComputableInPolyTime (fun st : State => H.elimStep (st.1, st.2.2.2.headD []))
        encState (encPair encRat encSubst) :=
      H.helim_poly.comp (hm.prod hhead)
    have hnext_m : ComputableInPolyTime (fun st : State => st.1 + H.cost) encState encUnary :=
      ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const H.cost)
    have hnext_c : ComputableInPolyTime
        (fun st : State => st.2.1 * (H.elimStep (st.1, st.2.2.2.headD [])).1) encState encRat :=
      ComputableInPolyTime.rat_mul' hc helim.fst'
    have hnext_val : ComputableInPolyTime
        (fun st : State => composeVal st.2.2.1 (H.elimStep (st.1, st.2.2.2.headD [])).2)
        encState (encList encRat) :=
      computableInPolyTime_composeVal.comp (hval.prod helim.snd')
    have hnext_rem : ComputableInPolyTime
        (fun st : State =>
          st.2.2.2.tail.map (preimageList (H.elimStep (st.1, st.2.2.2.headD [])).2))
        encState encVarSets :=
      ComputableInPolyTime.mapWithInput htail
        (computableInPolyTime_preimageList.comp
          ((helim.snd'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.ite' hemp ComputableInPolyTime.id'
      (hnext_m.prod (hnext_c.prod (hnext_val.prod hnext_rem)))
  -- Polynomial size bounds for the elimination loop invariant
  obtain ⟨cv, dv, hvars_le⟩ := polynomiallyBounded_iff_le.1 H.hvars
  obtain ⟨ce, de, helim_le⟩ := H.helim_poly.polyBounded_length.exists_le
  let Mmax (φ : CNF ℕ) : ℕ := (redRes φ).1 + loopCount φ * H.cost
  let Vmax (φ : CNF ℕ) : ℕ := cv * (Mmax φ + 1) ^ dv
  let Bin (φ : CNF ℕ) : ℕ := 2 * Mmax φ + 1 + k * (2 * Vmax φ + 1)
  let Bout (φ : CNF ℕ) : ℕ := ce * (Bin φ + 1) ^ de
  have hMmax_poly : PolyBounded (fun φ => (encCNF φ).length) Mmax :=
    hd1.polyBounded.add (hcount.polyBounded.mul (PolyBounded.const H.cost))
  have hVmax_poly : PolyBounded (fun φ => (encCNF φ).length) Vmax :=
    (PolyBounded.const cv).mul ((hMmax_poly.add (PolyBounded.const 1)).pow dv)
  have hBin_poly : PolyBounded (fun φ => (encCNF φ).length) Bin :=
    (((PolyBounded.const 2).mul hMmax_poly).add (PolyBounded.const 1)).add
      ((PolyBounded.const k).mul (((PolyBounded.const 2).mul hVmax_poly).add (PolyBounded.const 1)))
  have hBout_poly : PolyBounded (fun φ => (encCNF φ).length) Bout :=
    (PolyBounded.const ce).mul ((hBin_poly.add (PolyBounded.const 1)).pow de)
  let c01Len (φ : CNF ℕ) : ℕ := (encRat ((simRes φ).2.1 * (redRes φ).2.1)).length
  have hc01Len_poly : PolyBounded (fun φ => (encCNF φ).length) c01Len :=
    (ComputableInPolyTime.rat_mul' hc0 hc1).polyBounded_length
  let v1EncLen (φ : CNF ℕ) : ℕ := (encList encRat (val1 φ)).length
  have hv1EncLen_poly : PolyBounded (fun φ => (encCNF φ).length) v1EncLen :=
    hval1.polyBounded_length
  let maxValLen (φ : CNF ℕ) : ℕ := v1EncLen φ + Bout φ
  let maxRatLen (φ : CNF ℕ) : ℕ := (encRat 0).length + v1EncLen φ + Bout φ
  let sizeBound (φ : CNF ℕ) : ℕ :=
    2 * Mmax φ + 1 +
      (2 * (c01Len φ + loopCount φ * Bout φ) + 1 +
        (2 * (maxValLen φ * (2 * maxRatLen φ + 1)) + 1 +
          loopCount φ * (2 * (k * (2 * Vmax φ + 1)) + 1)))
  have hsizeBound_poly : PolyBounded (fun φ => (encCNF φ).length) sizeBound := by
    have hmv : PolyBounded (fun φ => (encCNF φ).length) maxValLen :=
      hv1EncLen_poly.add hBout_poly
    have hmr : PolyBounded (fun φ => (encCNF φ).length) maxRatLen :=
      ((PolyBounded.const (encRat 0).length).add hv1EncLen_poly).add hBout_poly
    have hc_b : PolyBounded (fun φ => (encCNF φ).length)
        (fun φ => c01Len φ + loopCount φ * Bout φ) :=
      hc01Len_poly.add (hcount.polyBounded.mul hBout_poly)
    have hval_b : PolyBounded (fun φ => (encCNF φ).length)
        (fun φ => maxValLen φ * (2 * maxRatLen φ + 1)) :=
      hmv.mul (((PolyBounded.const 2).mul hmr).add (PolyBounded.const 1))
    have hrem_b : PolyBounded (fun φ => (encCNF φ).length)
        (fun φ => loopCount φ * (2 * (k * (2 * Vmax φ + 1)) + 1)) :=
      hcount.polyBounded.mul
        (((PolyBounded.const 2).mul
          ((PolyBounded.const k).mul
            (((PolyBounded.const 2).mul hVmax_poly).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1))
    exact (((PolyBounded.const 2).mul hMmax_poly).add (PolyBounded.const 1)).add
      ((((PolyBounded.const 2).mul hc_b).add (PolyBounded.const 1)).add
        ((((PolyBounded.const 2).mul hval_b).add (PolyBounded.const 1)).add hrem_b))
  -- Loop invariant
  let Inv (φ : CNF ℕ) (i : ℕ) (st : State) : Prop :=
    st.1 = (redRes φ).1 + i * H.cost ∧
    st.2.2.2.length = loopCount φ - i ∧
    ValidVarSets (f.vars st.1) st.2.2.2 ∧
    (∀ T ∈ st.2.2.2, T.length ≤ k) ∧
    (encRat st.2.1).length ≤ c01Len φ + i * Bout φ ∧
    st.2.2.1.length ≤ maxValLen φ ∧
    (∀ q ∈ st.2.2.1, (encRat q).length ≤ maxRatLen φ) ∧
    (SharpThreeSAT φ : ℚ) =
      st.2.1 * MvPolynomial.eval (fun j : Fin (f.vars st.1) => st.2.2.1.getD j.1 0)
        (iterBoolSum (st.2.2.2.map (finsetOfList (f.vars st.1))) (f.poly st.1))
  -- Base case of the invariant (Observation 12 + Step 1 + Step 2)
  have hbase (φ : CNF ℕ) : Inv φ 0 (initState φ) := by
    let n := φ.numVars
    let m := threeSATClauseCount n
    obtain ⟨hc0_ne, hρ0_val, hsim_eq⟩ := H.hsim_spec (threeSATIndicatorFormula ℚ n)
    have hSs0_valid : ValidVarSets (f.vars (simRes φ).1) (Ss0 φ) := by
      refine ⟨fun S hS => ?_, ?_⟩
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hS
        refine ⟨(List.nodup_range (n := (simRes φ).2.2.length)).filter _, fun j hj => ?_⟩
        exact (List.mem_range.1 (List.mem_filter.1 hj).1).trans_le hρ0_val.1
      · rw [List.pairwise_map]
        refine (List.pairwise_lt_range (n := n)).imp fun {u1 u2} hlt j hj1 hj2 => ?_
        have h1 := (List.mem_filter.1 hj1).2
        have h2 := (List.mem_filter.1 hj2).2
        cases hget : (simRes φ).2.2.getD j (.inr 0) with
        | inr _ =>
          rw [hget] at h1
          simp at h1
        | inl v =>
          rw [hget] at h1 h2
          simp only [Sum.elim_inl, beq_iff_eq] at h1 h2
          omega
    obtain ⟨hc1_ne, hρ1_val, hTs1_val, hTs1_len, hred_eq⟩ :=
      H.hred_spec (simRes φ).1 (Ss0 φ) hSs0_valid
    have hstep1_alg :
        (SharpThreeSAT φ : ℚ) =
          (simRes φ).2.1 * MvPolynomial.eval
            (fun j : Fin (f.vars (simRes φ).1) => (val0 φ).getD j.1 0)
            (iterBoolSum ((Ss0 φ).map (finsetOfList (f.vars (simRes φ).1)))
              (f.poly (simRes φ).1)) := by
      rw [← eval_booleanSum_threeSATIndicatorFormula ℚ φ]
      let bits := encodeThreeCNFBits φ
      let yFull : Fin (m + n) → ℚ := fun idx => if bits.getD idx.1 false then 1 else 0
      have hLHS :
          MvPolynomial.eval (fun i : Fin m => if bits.getD i.1 false then (1 : ℚ) else 0)
            (booleanSum n (fPoly (threeSATIndicatorFormula ℚ n))) =
          MvPolynomial.eval yFull
            (rename (Fin.castAdd n) (booleanSum n (fPoly (threeSATIndicatorFormula ℚ n)))) := by
        rw [eval_rename]
        rfl
      rw [hLHS, rename_castAdd_booleanSum_eq_iterBoolSum, hsim_eq, iterBoolSum_C_mul,
        iterBoolSum_projection]
      have hmap_eq :
          (List.ofFn fun u : Fin n => ({Fin.natAdd m u} : Finset (Fin (m + n)))).map
            (preimageVarSet (substOfList (m := f.vars (simRes φ).1) (n := m + n)
              (simRes φ).2.2)) =
          (Ss0 φ).map (finsetOfList (f.vars (simRes φ).1)) := by
        refine List.ext_getElem (by simp [Ss0, n]) fun u hu1 hu2 => ?_
        have hun : u < n := by simpa using hu1
        simp only [List.getElem_map, List.getElem_ofFn, Ss0, List.getElem_range]
        ext j
        rw [mem_preimageVarSet, mem_finsetOfList]
        simp only [Finset.mem_singleton, List.mem_filter, List.mem_range]
        unfold substOfList
        cases hget : (simRes φ).2.2.getD j.1 (.inr 0) with
        | inr q => simp
        | inl v =>
          have hjlt : j.1 < (simRes φ).2.2.length := by
            by_contra hge
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
            simp at hget
          have hvlt : v < m + n := hρ0_val.2 v (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] at hget
            exact (Option.getD_some .. ▸ hget) ▸ List.getElem_mem hjlt)
          simp only [hvlt, ↓reduceDIte, hjlt, true_and, Sum.elim_inl, beq_iff_eq]
          constructor
          · rintro ⟨x, rfl, hx⟩
            have hval := congrArg Fin.val (Sum.inl.inj hx)
            simpa [m, n] using hval
          · intro hv
            refine ⟨Fin.natAdd m ⟨u, hun⟩, rfl, ?_⟩
            congr 1
            exact Fin.ext (by simp [m, n, hv])
      rw [hmap_eq, map_mul, eval_C]
      congr 1
      rw [eval_projection_eq']
      congr 2
      funext j
      unfold substOfList val0
      by_cases hj : j.1 < (simRes φ).2.2.length
      · have hget : (simRes φ).2.2.getD j.1 (.inr 0) = (simRes φ).2.2[j.1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hmap : ((simRes φ).2.2.map
            (Sum.elim (fun v => if bits.getD v false then (1 : ℚ) else 0) id)).getD j.1 0 =
            Sum.elim (fun v => if bits.getD v false then (1 : ℚ) else 0) id
              (simRes φ).2.2[j.1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
        rw [hget, hmap]
        cases hval : (simRes φ).2.2[j.1] with
        | inl v =>
          have hvlt : v < threeSATClauseCount n + n := hρ0_val.2 v (hval ▸ List.getElem_mem hj)
          simp [hvlt, yFull]
        | inr q => simp
      · have hget : (simRes φ).2.2.getD j.1 (.inr 0) = .inr 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have hmap : ((simRes φ).2.2.map
            (Sum.elim (fun v => if bits.getD v false then (1 : ℚ) else 0) id)).getD j.1 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none (by omega)]; rfl
        rw [hget, hmap]
        simp
    have hstep2_alg :
        (SharpThreeSAT φ : ℚ) =
          ((simRes φ).2.1 * (redRes φ).2.1) *
            MvPolynomial.eval (fun j : Fin (f.vars (redRes φ).1) => (val1 φ).getD j.1 0)
              (iterBoolSum ((redRes φ).2.2.2.map (finsetOfList (f.vars (redRes φ).1)))
                (f.poly (redRes φ).1)) := by
      rw [hstep1_alg, hred_eq, map_mul, eval_C, eval_projection_substOfList hρ1_val, mul_assoc]
    refine ⟨by simp [initState], by simp [initState, loopCount], hTs1_val, hTs1_len,
      by simp [initState, c01Len], ?_, ?_, hstep2_alg⟩
    · exact (length_le_length_encList_local encRat (val1 φ)).trans (Nat.le_add_right _ _)
    · intro q hq
      have hq' : (encRat q).length ≤ v1EncLen φ := mem_length_le_encList encRat hq
      dsimp only [maxRatLen]
      omega
  -- Invariant preservation
  have hpreserve (φ : CNF ℕ) (i : ℕ) (st : State) (hi : i < loopCount φ)
      (hinv : Inv φ i st) : Inv φ (i + 1) (stepState st) := by
    rcases st with ⟨m, c, val, rem⟩
    rcases hinv with ⟨hm_eq, hrem_len, hrem_val, hrem_k, hc_len, hval_len, hval_rat, halg⟩
    dsimp only at hm_eq hrem_len hrem_val hrem_k hc_len hval_len hval_rat halg
    cases rem with
    | nil => simp at hrem_len; omega
    | cons T rest =>
      have hstep_eq : stepState (m, c, val, T :: rest) =
          (m + H.cost, c * (H.elimStep (m, T)).1, composeVal val (H.elimStep (m, T)).2,
            rest.map (preimageList (H.elimStep (m, T)).2)) := by
        simp [stepState]
      rw [hstep_eq]
      have hT_info := hrem_val.1 T (List.mem_cons_self ..)
      have hT_k : T.length ≤ k := hrem_k T (List.mem_cons_self ..)
      obtain ⟨ha_ne, hρ_val, hρ_simp, helim_eq⟩ := H.helim_spec m T hT_info.1 hT_info.2 hT_k
      have hm_le : m ≤ Mmax φ := by
        dsimp only [Mmax]
        rw [hm_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right H.cost (Nat.le_of_lt hi)) _
      have hfvars_le : f.vars m ≤ Vmax φ :=
        (hvars_le m).trans (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega) dv))
      have hT_enc_le : (encList encUnary T).length ≤ k * (2 * Vmax φ + 1) := by
        refine (length_encList_le encUnary T (b := Vmax φ) fun v hv => ?_).trans
          (Nat.mul_le_mul_right _ hT_k)
        have := (hT_info.2 v hv).trans_le hfvars_le
        simpa [encUnary_apply] using Nat.le_of_lt this
      have hin_le : (encPair encUnary (encList encUnary) (m, T)).length ≤ Bin φ := by
        rw [length_encPair]
        simp only [encUnary_apply, List.length_replicate, Bin]
        omega
      have hout_le : (encPair encRat encSubst (H.elimStep (m, T))).length ≤ Bout φ :=
        (helim_le (m, T)).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))
      have ha_len : (encRat (H.elimStep (m, T)).1).length ≤ Bout φ :=
        (length_le_encPair_left encRat encSubst _).trans hout_le
      have hρ_enc_le : (encSubst (H.elimStep (m, T)).2).length ≤ Bout φ :=
        (length_le_encPair_right encRat encSubst _).trans hout_le
      have hrest_val : ValidVarSets (f.vars m) rest :=
        ⟨fun U hU => hrem_val.1 U (List.mem_cons_of_mem T hU), (List.pairwise_cons.1 hrem_val.2).2⟩
      refine ⟨?_, ?_, validVarSets_map_preimageList hρ_val hrest_val, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hm_eq, Nat.add_mul, Nat.add_assoc]
      · simp only [List.length_map, List.length_cons] at hrem_len ⊢; omega
      · intro U hU
        obtain ⟨U', hU', rfl⟩ := List.mem_map.1 hU
        have hU'_info := hrest_val.1 U' hU'
        exact (length_preimageList_le_of_simple hρ_val hρ_simp hU'_info.1 hU'_info.2).trans
          (hrem_k U' (List.mem_cons_of_mem T hU'))
      · calc (encRat (c * (H.elimStep (m, T)).1)).length
            ≤ (encRat c).length + (encRat (H.elimStep (m, T)).1).length :=
              length_encRat_mul_le _ _
          _ ≤ (c01Len φ + i * Bout φ) + Bout φ := Nat.add_le_add hc_len ha_len
          _ = c01Len φ + (i + 1) * Bout φ := by ring
      · simp only [composeVal, List.length_map]
        exact (length_le_length_encList_local _ _).trans
          (hρ_enc_le.trans (Nat.le_add_left _ _))
      · intro q hq
        obtain ⟨tok, htok, rfl⟩ := List.mem_map.1 hq
        cases tok with
        | inl v =>
          by_cases hv : v < val.length
          · have hmem : val.getD v 0 ∈ val := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
              exact List.getElem_mem hv
            exact hval_rat _ hmem
          · have h0 : val.getD v 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            simp only [Sum.elim_inl]
            rw [h0]
            dsimp only [maxRatLen]; omega
        | inr r =>
          have hr_le : (encRat r).length ≤ (encSum encUnary encRat (.inr r)).length := by
            rw [length_encSum]; simp
          have hr_bout : (encRat r).length ≤ Bout φ :=
            hr_le.trans ((mem_length_le_encList _ htok).trans hρ_enc_le)
          simp only [Sum.elim_inr, id_eq]
          dsimp only [maxRatLen]; omega
      · have hpair := List.pairwise_cons.1 (pairwise_disjoint_finsetOfList hrem_val)
        simp only [List.map_cons, iterBoolSum_cons] at halg
        rw [halg, boolSumOn_iterBoolSum_comm' _ _ hpair.1, helim_eq, iterBoolSum_C_mul,
          iterBoolSum_projection, map_mul, eval_C, eval_projection_substOfList hρ_val, mul_assoc]
        dsimp only
        congr 2
        rw [List.map_map, List.map_map]
        congr 1
        refine congrArg (fun L => iterBoolSum L (f.poly (m + H.cost))) ?_
        refine List.map_congr_left fun U _ => ?_
        exact (finsetOfList_preimageList hρ_val U).symm
  -- Size bound from invariant
  have hbound (φ : CNF ℕ) (i : ℕ) (st : State) (hi : i ≤ loopCount φ) (hinv : Inv φ i st) :
      (encState st).length ≤ sizeBound φ := by
    rcases st with ⟨m, c, val, rem⟩
    rcases hinv with ⟨hm_eq, hrem_len, hrem_val, hrem_k, hc_len, hval_len, hval_rat, -⟩
    dsimp only at hm_eq hrem_len hrem_val hrem_k hc_len hval_len hval_rat
    have hm_le : m ≤ Mmax φ := by
      rw [hm_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right H.cost hi) _
    have hfvars_le : f.vars m ≤ Vmax φ :=
      (hvars_le m).trans (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega) dv))
    have hc_le : (encRat c).length ≤ c01Len φ + loopCount φ * Bout φ :=
      hc_len.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
    have hval_enc : (encList encRat val).length ≤ maxValLen φ * (2 * maxRatLen φ + 1) :=
      (length_encList_le encRat val hval_rat).trans (Nat.mul_le_mul_right _ hval_len)
    have hrem_enc :
        (encVarSets rem).length ≤ loopCount φ * (2 * (k * (2 * Vmax φ + 1)) + 1) := by
      refine (length_encList_le (encList encUnary) rem (b := k * (2 * Vmax φ + 1))
        fun T hT => ?_).trans (Nat.mul_le_mul_right _ (by omega))
      refine (length_encList_le encUnary T (b := Vmax φ) fun v hv => ?_).trans
        (Nat.mul_le_mul_right _ (hrem_k T hT))
      have := ((hrem_val.1 T hT).2 v hv).trans_le hfvars_le
      simpa [encUnary_apply] using Nat.le_of_lt this
    have hlen_st : (encState (m, c, val, rem)).length =
        2 * m + 1 +
          (2 * (encRat c).length + 1 +
            (2 * (encList encRat val).length + 1 + (encVarSets rem).length)) := by
      dsimp only [encState]
      rw [length_encPair, length_encPair, length_encPair]
      simp [encUnary_apply]
    rw [hlen_st]
    dsimp only [sizeBound]
    omega
  -- Run iterate_spec for both the poly-time certificate and the final algebraic postcondition
  obtain ⟨hfinal_poly, hfinal_inv⟩ :=
    ComputableInPolyTime.iterate_spec hcount hinit hstep Inv hbase hpreserve hsizeBound_poly hbound
  let finalState (φ : CNF ℕ) : State := stepState^[loopCount φ] (initState φ)
  let query (φ : CNF ℕ) : PolyEvalInput := ((finalState φ).1, (finalState φ).2.2.1)
  let post (p : CNF ℕ × ℚ) : ℕ := ((finalState p.1).2.1 * p.2).num.toNat
  have hquery : ComputableInPolyTime query encCNF encPolyEval :=
    hfinal_poly.fst'.prod hfinal_poly.snd'.snd'.fst'
  have hpost : ComputableInPolyTime post (encPair encCNF encRat) encNat :=
    ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.rat_num.comp
        (ComputableInPolyTime.rat_mul'
          (hfinal_poly.snd'.fst'.comp (ComputableInPolyTime.fst encCNF encRat))
          (ComputableInPolyTime.snd encCNF encRat)))
  have hcorr (φ : CNF ℕ) : SharpThreeSAT φ = post (φ, evalPolyFamily f (query φ)) := by
    have hinv := hfinal_inv φ
    have hlen0 : (finalState φ).2.2.2.length = 0 := by
      have := hinv.2.1
      dsimp only [finalState] at this ⊢
      omega
    have hnil : (finalState φ).2.2.2 = [] := List.eq_nil_of_length_eq_zero hlen0
    have heq := hinv.2.2.2.2.2.2.2
    change (SharpThreeSAT φ : ℚ) =
      (finalState φ).2.1 *
        MvPolynomial.eval (fun j : Fin (f.vars (finalState φ).1) => (finalState φ).2.2.1.getD j.1 0)
          (iterBoolSum ((finalState φ).2.2.2.map (finsetOfList (f.vars (finalState φ).1)))
            (f.poly (finalState φ).1)) at heq
    rw [hnil] at heq
    simp only [List.map_nil, iterBoolSum_nil] at heq
    dsimp only [post, query, evalPolyFamily]
    rw [← heq]
    simp
  exact SharpThreeSAT_sharpPComplete.2.sharpPMetricHard.trans
    ⟨query, post, hquery, hpost, hcorr⟩

end Theorem1SharpP

end Papers.arxiv_2502_02442
