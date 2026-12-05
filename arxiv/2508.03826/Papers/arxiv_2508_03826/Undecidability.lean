module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2508_03826.Automata
public import Papers.arxiv_2508_03826.Defs
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators

/-!
# Undecidability of Validity and Positivity for Cost Register Automata

Formalization of the two undecidability results from Section 4 of
*Identity Testing for Stochastic Languages* (`arXiv:2508.03826`):

## Main definitions

* `encBits`: injective bijective-base-3 encoding `List Bool → ℕ`.
* `EqTestCRA`: primitive-codable representation of finite cost register automata with integer
  affine register updates and equality-test finalization, embedding into `CostRegisterAutomaton`.
* `IntLinearCRA`: primitive-codable representation of finite linear cost register automata with
  integer weights, embedding into `LinearCRA`.

## Main results

* `cra_totalWeight_eq_one_undecidable` and `cra_isStochastic_undecidable`
  (`lem:cra-undecidability`, `main.tex:310-318`): given a CRA `A`, it is undecidable whether
  `∑_{w ∈ Σ⁺} ⟦A⟧(w) = 1` (and whether `A` induces a stochastic language), proved by a
  primitive-recursive reduction from `Cslib.PostCorrespondence.Solvable`.
* `linearCRA_nonneg_undecidable` (`thm:lin-cra-undecidability`, `main.tex:360-362`): given a
  linear CRA `A`, it is undecidable whether `⟦A⟧(w) ≥ 0` for all `w ∈ Σ⁺`, proved by a
  primitive-recursive 1-state, 6-register reduction from `Cslib.PostCorrespondence.Solvable`
  computing `(F(w) - G(w))² - 1`.
-/

public section

namespace Papers.arxiv_2508_03826

open scoped BigOperators Matrix

section BijectiveBase3

/-- Bijective base-3 digit of a bit: `false ↦ 1`, `true ↦ 2`. -/
def bitDigit (b : Bool) : ℕ :=
  if b then 2 else 1

/-- Bijective base-3 encoding `encBits : List Bool → ℕ`, satisfying
`encBits (u ++ v) = encBits u * 3 ^ v.length + encBits v` and injectivity. -/
def encBits (l : List Bool) : ℕ :=
  l.foldl (fun acc b ↦ 3 * acc + bitDigit b) 0

@[simp]
theorem encBits_nil : encBits [] = 0 := by rfl

theorem encBits_append_singleton (u : List Bool) (b : Bool) :
    encBits (u ++ [b]) = 3 * encBits u + bitDigit b := by
  simp [encBits, List.foldl_append]

/-- Multiplicative-additive concatenation law for `encBits`. -/
theorem encBits_append (u v : List Bool) :
    encBits (u ++ v) = encBits u * 3 ^ v.length + encBits v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [← List.append_assoc, encBits_append_singleton, encBits_append_singleton, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

/-- `encBits` is injective on `List Bool`. -/
theorem encBits_injective : Function.Injective encBits := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b =>
      rw [encBits_nil, encBits_append_singleton] at hv
      unfold bitDigit at hv
      cases b <;> simp at hv
  | append_singleton u b₁ ih =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil =>
      rw [encBits_nil, encBits_append_singleton] at hv
      unfold bitDigit at hv
      cases b₁ <;> simp at hv
    | append_singleton v b₂ =>
      rw [encBits_append_singleton, encBits_append_singleton] at hv
      have hmod : (3 * encBits u + bitDigit b₁) % 3 = (3 * encBits v + bitDigit b₂) % 3 :=
        congrArg (· % 3) hv
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp [bitDigit] at hmod ⊢
      subst hb
      have hu : encBits u = encBits v := by omega
      rw [ih hu]

/-- `bitDigit` is primitive recursive. -/
theorem primrec_bitDigit : Primrec bitDigit :=
  Primrec.dom_bool bitDigit

/-- `encBits` is primitive recursive. -/
theorem primrec_encBits : Primrec encBits := by
  have h : Primrec (fun l : List Bool ↦ l.foldl (fun acc b ↦ 3 * acc + bitDigit b) 0) := by
    refine Primrec.list_foldl (f := fun l : List Bool ↦ l) (g := fun _ ↦ 0)
      (h := fun _ p ↦ 3 * p.1 + bitDigit p.2) Primrec.id (Primrec.const 0) ?_
    have hmul : Primrec (fun p : List Bool × (ℕ × Bool) ↦ 3 * p.2.1) :=
      Primrec.nat_mul.comp (Primrec.const 3) (Primrec.fst.comp Primrec.snd)
    have hdig : Primrec (fun p : List Bool × (ℕ × Bool) ↦ bitDigit p.2.2) :=
      primrec_bitDigit.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_add.comp hmul hdig
  exact h

end BijectiveBase3

section UndecidabilityHelpers

private lemma primrec_pow3 : Primrec (fun n : ℕ ↦ 3 ^ n) := by
  rw [Primrec.nat_iff]
  exact (Nat.Primrec.pow.comp (Nat.Primrec.pair (Nat.Primrec.const 3) Nat.Primrec.id)).of_eq
    fun n ↦ by simp [Nat.unpaired]

private lemma primrec_int_ofNat : Primrec (fun n : ℕ ↦ (n : ℤ)) := by
  refine Primrec.encode_iff.mp ?_
  refine Primrec.nat_double.of_eq fun n ↦ ?_
  change 2 * n = Equiv.intEquivNat (Int.ofNat n)
  rfl

private lemma not_computablePred_of_primrec_neg_pcp {α : Type*} [Primcodable α]
    {P : α → Prop} (f : List (Cslib.PostCorrespondence.Domino Bool) → α)
    (hf : Primrec f)
    (hiff : ∀ I, P (f I) ↔ ¬ Cslib.PostCorrespondence.Solvable I) :
    ¬ ComputablePred P := fun hP ↦
  Cslib.PostCorrespondence.not_computablePred_solvable_bool
    (((ComputablePred.computable_of_manyOneReducible
        ⟨f, hf.to_comp, fun I ↦ (hiff I).symm⟩ hP).not).of_eq fun _ ↦ not_not)

end UndecidabilityHelpers

section GeneralCRAUndecidability

/-- Finite effective encoding of a CRA with integer affine register updates and equality-test
finalization (`fig:cra-undecidability`, `lem:cra-undecidability`, `main.tex:310-318`). -/
@[ext]
structure EqTestCRA where
  /-- Alphabet size `|Σ|`. -/
  numAlpha : ℕ
  /-- Number of states minus `1` (so state set is `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Number of registers `|X|`. -/
  numRegs : ℕ
  /-- Initial state index (taken modulo `numStates + 1`). -/
  q₀ : ℕ
  /-- Initial register integer values. -/
  x₀ : List ℤ
  /-- Transition table `δ[q][a]`. -/
  δ : List (List ℕ)
  /-- Update matrix entries `updMat[q][a][i][j]`. -/
  updMat : List (List (List (List ℤ)))
  /-- Update bias entries `updBias[q][a][i]`. -/
  updBias : List (List (List ℤ))
  /-- Accepting states where finalization checks register equality. -/
  acceptStates : List Bool
  /-- First register index compared in finalization. -/
  cmpReg₁ : ℕ
  /-- Second register index compared in finalization. -/
  cmpReg₂ : ℕ

/-- Tuple equivalence establishing `Primcodable EqTestCRA`. -/
def EqTestCRA.equivTuple :
    EqTestCRA ≃
      ((((((ℕ × ℕ) × (ℕ × ℕ)) × (List ℤ × List (List ℕ))) ×
        (List (List (List (List ℤ))) × List (List (List ℤ)))) ×
        List Bool) × (ℕ × ℕ)) where
  toFun E :=
    ((((((E.numAlpha, E.numStates), (E.numRegs, E.q₀)), (E.x₀, E.δ)),
      (E.updMat, E.updBias)), E.acceptStates), (E.cmpReg₁, E.cmpReg₂))
  invFun t :=
    ⟨t.1.1.1.1.1.1, t.1.1.1.1.1.2, t.1.1.1.1.2.1, t.1.1.1.1.2.2,
      t.1.1.1.2.1, t.1.1.1.2.2, t.1.1.2.1, t.1.1.2.2, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable EqTestCRA :=
  Primcodable.ofEquiv _ EqTestCRA.equivTuple

/-- Interpret an `EqTestCRA` as a genuine `CostRegisterAutomaton` over `ℝ`. -/
noncomputable def EqTestCRA.toCRA (E : EqTestCRA) :
    CostRegisterAutomaton (Fin E.numAlpha) (Fin (E.numStates + 1)) (Fin E.numRegs) where
  q₀ := ⟨E.q₀ % (E.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  x₀ i := (E.x₀.getD i.1 0 : ℝ)
  δ q a := ⟨((E.δ.getD q.1 []).getD a.1 0) % (E.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  ρ q a x i :=
    (∑ j : Fin E.numRegs, ((((E.updMat.getD q.1 []).getD a.1 []).getD i.1 []).getD j.1 0 : ℝ) *
      x j) + (((E.updBias.getD q.1 []).getD a.1 []).getD i.1 0 : ℝ)
  μ q x := by
    classical
    exact if E.acceptStates.getD q.1 false ∧
        (if h₁ : E.cmpReg₁ < E.numRegs then x ⟨E.cmpReg₁, h₁⟩ else 0) =
        (if h₂ : E.cmpReg₂ < E.numRegs then x ⟨E.cmpReg₂, h₂⟩ else 0)
      then 1 else 0

/-- Reduction from a binary PCP instance `P` to an `EqTestCRA` whose sum over `Σ⁺` equals `1`
if and only if `P` has no solution (`lem:cra-undecidability`, `main.tex:310-318`). -/
@[expose] def pcpToEqTestCRA (P : List (Cslib.PostCorrespondence.Domino Bool)) : EqTestCRA where
  numAlpha := P.length + 1
  numStates := 3
  numRegs := 2
  q₀ := 0
  x₀ := [0, 0]
  δ :=
    [ List.replicate P.length 2 ++ [1],
      List.replicate (P.length + 1) 3,
      List.replicate P.length 2 ++ [3],
      List.replicate (P.length + 1) 3 ]
  updMat :=
    let tileMats : List (List (List ℤ)) :=
      P.map fun d ↦
        [ [((3 ^ d.top.length : ℕ) : ℤ), 0],
          [0, ((3 ^ d.bottom.length : ℕ) : ℤ)] ]
    let row : List (List (List ℤ)) := tileMats ++ [[[1, 0], [0, 1]]]
    [row, row, row, row]
  updBias :=
    let tileBiases : List (List ℤ) :=
      P.map fun d ↦ [(encBits d.top : ℤ), (encBits d.bottom : ℤ)]
    let row : List (List ℤ) := tileBiases ++ [[0, 0]]
    [row, row, row, row]
  acceptStates := [false, true, true, false]
  cmpReg₁ := 0
  cmpReg₂ := 1

private lemma primrec_list_replicate {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ List.replicate (f a) (g a)) := by
  have heq : ∀ n c : ℕ, List.replicate n c = (List.range n).map (fun _ ↦ c) := by
    intro n c
    simp
  have h : Primrec (fun a ↦ (List.range (f a)).map (fun _ ↦ g a)) :=
    Primrec.list_map (Primrec.list_range.comp hf) (hg.comp Primrec.fst)
  exact h.of_eq fun a ↦ (heq (f a) (g a)).symm

private lemma primrec_pcpToEqTestCRA : Primrec pcpToEqTestCRA := by
  have hlen : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦ P.length) :=
    Primrec.list_length
  have hlen1 : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦ P.length + 1) :=
    Primrec.succ.comp hlen
  have hδ : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
      (pcpToEqTestCRA P).δ) := by
    have hr0 : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
        List.replicate P.length 2 ++ [1]) :=
      Primrec.list_append.comp (primrec_list_replicate hlen (Primrec.const 2)) (Primrec.const [1])
    have hr1 : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
        List.replicate (P.length + 1) 3) :=
      primrec_list_replicate hlen1 (Primrec.const 3)
    have hr2 : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
        List.replicate P.length 2 ++ [3]) :=
      Primrec.list_append.comp (primrec_list_replicate hlen (Primrec.const 2)) (Primrec.const [3])
    exact Primrec.list_cons.comp hr0
      (Primrec.list_cons.comp hr1
        (Primrec.list_cons.comp hr2
          (Primrec.list_cons.comp hr1 (Primrec.const []))))
  have hpow3 : Primrec (fun n : ℕ ↦ ((3 ^ n : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp primrec_pow3
  have hmat : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
      (pcpToEqTestCRA P).updMat) := by
    have htile : Primrec₂ (fun (_ : List (Cslib.PostCorrespondence.Domino Bool))
        (d : Cslib.PostCorrespondence.Domino Bool) ↦
        [ [((3 ^ d.top.length : ℕ) : ℤ), 0],
          [0, ((3 ^ d.bottom.length : ℕ) : ℤ)] ]) := by
      have ha : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ ((3 ^ p.2.top.length : ℕ) : ℤ)) :=
        hpow3.comp (Primrec.list_length.comp
          (Cslib.PostCorrespondence.Domino.primrec_top.comp Primrec.snd))
      have hb : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ ((3 ^ p.2.bottom.length : ℕ) : ℤ)) :=
        hpow3.comp (Primrec.list_length.comp
          (Cslib.PostCorrespondence.Domino.primrec_bottom.comp Primrec.snd))
      have r1 : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ [((3 ^ p.2.top.length : ℕ) : ℤ), 0]) :=
        Primrec.list_cons.comp ha (Primrec.const [0])
      have r2 : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ [0, ((3 ^ p.2.bottom.length : ℕ) : ℤ)]) :=
        Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp hb (Primrec.const []))
      exact Primrec.list_cons.comp r1 (Primrec.list_cons.comp r2 (Primrec.const []))
    have hrow : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
        (P.map fun d ↦
          [[((3 ^ d.top.length : ℕ) : ℤ), 0], [0, ((3 ^ d.bottom.length : ℕ) : ℤ)]]) ++
          [[[1, 0], [0, 1]]]) :=
      Primrec.list_append.comp (Primrec.list_map Primrec.id htile)
        (Primrec.const [[[1, 0], [0, 1]]])
    exact Primrec.list_cons.comp hrow
      (Primrec.list_cons.comp hrow
        (Primrec.list_cons.comp hrow
          (Primrec.list_cons.comp hrow (Primrec.const []))))
  have hbias : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
      (pcpToEqTestCRA P).updBias) := by
    have htile : Primrec₂ (fun (_ : List (Cslib.PostCorrespondence.Domino Bool))
        (d : Cslib.PostCorrespondence.Domino Bool) ↦
        [(encBits d.top : ℤ), (encBits d.bottom : ℤ)]) := by
      have ha : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ (encBits p.2.top : ℤ)) :=
        primrec_int_ofNat.comp (primrec_encBits.comp
          (Cslib.PostCorrespondence.Domino.primrec_top.comp Primrec.snd))
      have hb : Primrec (fun p : List (Cslib.PostCorrespondence.Domino Bool) ×
          Cslib.PostCorrespondence.Domino Bool ↦ (encBits p.2.bottom : ℤ)) :=
        primrec_int_ofNat.comp (primrec_encBits.comp
          (Cslib.PostCorrespondence.Domino.primrec_bottom.comp Primrec.snd))
      exact Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.const []))
    have hrow : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
        (P.map fun d ↦ [(encBits d.top : ℤ), (encBits d.bottom : ℤ)]) ++ [[0, 0]]) :=
      Primrec.list_append.comp (Primrec.list_map Primrec.id htile) (Primrec.const [[0, 0]])
    exact Primrec.list_cons.comp hrow
      (Primrec.list_cons.comp hrow
        (Primrec.list_cons.comp hrow
          (Primrec.list_cons.comp hrow (Primrec.const []))))
  refine (Primrec.of_equiv_iff (e := EqTestCRA.equivTuple)).mp ?_
  have h1 := Primrec.pair hlen1 (Primrec.const 3)
  have h2 : Primrec (fun _ : List (Cslib.PostCorrespondence.Domino Bool) ↦ (2, 0)) :=
    Primrec.const (2, 0)
  have h3 := Primrec.pair (Primrec.const ([0, 0] : List ℤ)) hδ
  have h4 := Primrec.pair hmat hbias
  exact Primrec.pair
    (Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.pair h1 h2) h3) h4)
      (Primrec.const [false, true, true, false]))
    (Primrec.const (0, 1))

private noncomputable def pcpEqCRA (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    CostRegisterAutomaton (Fin (P.length + 1)) (Fin 4) (Fin 2) :=
  (pcpToEqTestCRA P).toCRA

private lemma eqTestCRA_step_tile (P : List (Cslib.PostCorrespondence.Domino Bool))
    (q : Fin 4) (i : Fin P.length) (u v : List Bool) :
    (pcpEqCRA P).ρ q ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      ![(encBits u : ℝ), (encBits v : ℝ)] =
      ![(encBits (u ++ (P.get i).top) : ℝ), (encBits (v ++ (P.get i).bottom) : ℝ)] := by
  have hmat_get : ∀ r : Fin 4,
      ((((pcpToEqTestCRA P).updMat.getD r.1 []).getD i.1 [])) =
        [[((3 ^ (P.get i).top.length : ℕ) : ℤ), 0],
         [0, ((3 ^ (P.get i).bottom.length : ℕ) : ℤ)]] := by
    intro r
    have hrow : (pcpToEqTestCRA P).updMat.getD r.1 [] =
        (P.map fun d ↦ [[((3 ^ d.top.length : ℕ) : ℤ), 0], [0, ((3 ^ d.bottom.length : ℕ) : ℤ)]]) ++
          [[[1, 0], [0, 1]]] := by
      fin_cases r <;> rfl
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.2]),
      List.getElem?_map, List.getElem?_eq_getElem i.2]
    rfl
  have hbias_get : ∀ r : Fin 4,
      (((pcpToEqTestCRA P).updBias.getD r.1 []).getD i.1 []) =
        [(encBits (P.get i).top : ℤ), (encBits (P.get i).bottom : ℤ)] := by
    intro r
    have hrow : (pcpToEqTestCRA P).updBias.getD r.1 [] =
        (P.map fun d ↦ [(encBits d.top : ℤ), (encBits d.bottom : ℤ)]) ++ [[0, 0]] := by
      fin_cases r <;> rfl
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.2]),
      List.getElem?_map, List.getElem?_eq_getElem i.2]
    rfl
  ext idx
  fin_cases idx
  · change (∑ j : Fin 2,
        (((((pcpToEqTestCRA P).updMat.getD q.1 []).getD i.1 []).getD 0 []).getD j.1 0 : ℝ) *
          (![(encBits u : ℝ), (encBits v : ℝ)] j)) +
      ((((pcpToEqTestCRA P).updBias.getD q.1 []).getD i.1 []).getD 0 0 : ℝ) =
      (encBits (u ++ (P.get i).top) : ℝ)
    rw [hmat_get q, hbias_get q, Fin.sum_univ_two, encBits_append]
    simp only [Fin.val_zero, Fin.val_one, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    push_cast
    ring
  · change (∑ j : Fin 2,
        (((((pcpToEqTestCRA P).updMat.getD q.1 []).getD i.1 []).getD 1 []).getD j.1 0 : ℝ) *
          (![(encBits u : ℝ), (encBits v : ℝ)] j)) +
      ((((pcpToEqTestCRA P).updBias.getD q.1 []).getD i.1 []).getD 1 0 : ℝ) =
      (encBits (v ++ (P.get i).bottom) : ℝ)
    rw [hmat_get q, hbias_get q, Fin.sum_univ_two, encBits_append]
    simp only [Fin.val_zero, Fin.val_one, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, zero_add]
    push_cast
    ring

private lemma eqTestCRA_run_tiles (P : List (Cslib.PostCorrespondence.Domino Bool))
    (is : List (Fin P.length)) (u v : List Bool) :
    (pcpEqCRA P).runList 2 ![(encBits u : ℝ), (encBits v : ℝ)]
      (is.map fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
      (2, ![(encBits (u ++ Cslib.PostCorrespondence.tops (is.map P.get)) : ℝ),
            (encBits (v ++ Cslib.PostCorrespondence.bottoms (is.map P.get)) : ℝ)]) := by
  induction is generalizing u v with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, CostRegisterAutomaton.runList_cons,
      Cslib.PostCorrespondence.tops_cons, Cslib.PostCorrespondence.bottoms_cons]
    have hδ2 : (pcpEqCRA P).δ 2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = 2 := by
      ext
      change ((List.replicate P.length 2 ++ [3]).getD i.1 0) % 4 = 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.2]),
        List.getElem?_replicate]
      simp [i.2]
    rw [hδ2, eqTestCRA_step_tile P 2 i u v, ih]
    simp [List.append_assoc]

private lemma eqTestCRA_semantics_marker (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    (pcpEqCRA P).semantics
      (NonemptyWord.singleton ⟨P.length, Nat.lt_succ_self _⟩) = 1 := by
  classical
  rw [CostRegisterAutomaton.semantics_eq]
  have hδ0 : (pcpEqCRA P).δ 0 ⟨P.length, Nat.lt_succ_self _⟩ = 1 := by
    ext
    change ((List.replicate P.length 2 ++ [1]).getD P.length 0) % 4 = 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  have hx0 : (pcpEqCRA P).x₀ = ![(0 : ℝ), 0] := by
    ext j; fin_cases j <;> simp [pcpEqCRA, EqTestCRA.toCRA, pcpToEqTestCRA, List.getD]
  have hρ0 : (pcpEqCRA P).ρ 0 ⟨P.length, Nat.lt_succ_self _⟩ ![(0 : ℝ), 0] =
      ![(0 : ℝ), 0] := by
    have hmat_m : (((pcpToEqTestCRA P).updMat.getD 0 []).getD P.length []) = [[1, 0], [0, 1]] := by
      have hrow : (pcpToEqTestCRA P).updMat.getD 0 [] =
          (P.map fun d ↦
            [[((3 ^ d.top.length : ℕ) : ℤ), 0], [0, ((3 ^ d.bottom.length : ℕ) : ℤ)]]) ++
            [[[1, 0], [0, 1]]] := rfl
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    have hbias_m : (((pcpToEqTestCRA P).updBias.getD 0 []).getD P.length []) = [0, 0] := by
      have hrow : (pcpToEqTestCRA P).updBias.getD 0 [] =
          (P.map fun d ↦ [(encBits d.top : ℤ), (encBits d.bottom : ℤ)]) ++ [[0, 0]] := rfl
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    ext idx
    fin_cases idx
    · change (∑ j : Fin 2,
          (((((pcpToEqTestCRA P).updMat.getD 0 []).getD P.length []).getD 0 []).getD j.1 0 : ℝ) *
            (![(0 : ℝ), 0] j)) +
        ((((pcpToEqTestCRA P).updBias.getD 0 []).getD P.length []).getD 0 0 : ℝ) = 0
      rw [hmat_m, hbias_m, Fin.sum_univ_two]
      simp [List.getD]
    · change (∑ j : Fin 2,
          (((((pcpToEqTestCRA P).updMat.getD 0 []).getD P.length []).getD 1 []).getD j.1 0 : ℝ) *
            (![(0 : ℝ), 0] j)) +
        ((((pcpToEqTestCRA P).updBias.getD 0 []).getD P.length []).getD 1 0 : ℝ) = 0
      rw [hmat_m, hbias_m, Fin.sum_univ_two]
      simp [List.getD]
  have hq0 : (pcpEqCRA P).q₀ = 0 := rfl
  simp only [NonemptyWord.toList_singleton, hq0, hx0, CostRegisterAutomaton.runList_cons,
    CostRegisterAutomaton.runList_nil, hδ0, hρ0]
  have hμ : (pcpEqCRA P).μ 1 ![(0 : ℝ), 0] = 1 := by
    simp [pcpEqCRA, EqTestCRA.toCRA, pcpToEqTestCRA, List.getD]
  exact hμ

private lemma eqTestCRA_semantics_tiles (P : List (Cslib.PostCorrespondence.Domino Bool))
    (is : List (Fin P.length)) (hne : is ≠ []) :
    let w : NonemptyWord (Fin (P.length + 1)) :=
      ⟨is.map fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [hne]⟩
    (pcpEqCRA P).semantics w =
      if Cslib.PostCorrespondence.tops (is.map P.get) =
          Cslib.PostCorrespondence.bottoms (is.map P.get) then 1 else 0 := by
  intro w
  rcases List.exists_cons_of_ne_nil hne with ⟨i₀, rest, rfl⟩
  rw [CostRegisterAutomaton.semantics_eq]
  have hq0 : (pcpEqCRA P).q₀ = 0 := rfl
  have hx0 : (pcpEqCRA P).x₀ = ![(encBits [] : ℝ), (encBits [] : ℝ)] := by
    ext j; fin_cases j <;> simp [pcpEqCRA, EqTestCRA.toCRA, pcpToEqTestCRA, List.getD]
  have hδ0 : (pcpEqCRA P).δ 0 ⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩ = 2 := by
    ext
    change ((List.replicate P.length 2 ++ [1]).getD i₀.1 0) % 4 = 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i₀.2]),
      List.getElem?_replicate]
    simp [i₀.2]
  have hrun : (pcpEqCRA P).runList (pcpEqCRA P).q₀ (pcpEqCRA P).x₀ w.toList =
      (2, ![(encBits (Cslib.PostCorrespondence.tops ((i₀ :: rest).map P.get)) : ℝ),
            (encBits (Cslib.PostCorrespondence.bottoms ((i₀ :: rest).map P.get)) : ℝ)]) := by
    rw [hq0, hx0]
    change (pcpEqCRA P).runList 0 ![(encBits [] : ℝ), (encBits [] : ℝ)]
      (⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩ :: rest.map fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = _
    rw [CostRegisterAutomaton.runList_cons, hδ0, eqTestCRA_step_tile P 0 i₀ [] [],
      eqTestCRA_run_tiles P rest]
    simp [Cslib.PostCorrespondence.tops_cons, Cslib.PostCorrespondence.bottoms_cons]
  rw [hrun]
  have hμ2 : ∀ a b : ℝ, (pcpEqCRA P).μ 2 ![a, b] = if a = b then 1 else 0 := by
    intro a b
    simp [pcpEqCRA, EqTestCRA.toCRA, pcpToEqTestCRA, List.getD]
  rw [hμ2]
  have hiff : (encBits (Cslib.PostCorrespondence.tops ((i₀ :: rest).map P.get)) : ℝ) =
      (encBits (Cslib.PostCorrespondence.bottoms ((i₀ :: rest).map P.get)) : ℝ) ↔
      Cslib.PostCorrespondence.tops ((i₀ :: rest).map P.get) =
        Cslib.PostCorrespondence.bottoms ((i₀ :: rest).map P.get) := by
    rw [Nat.cast_inj]
    exact encBits_injective.eq_iff
  exact if_congr hiff rfl rfl

private lemma eqTestCRA_dead_stays (P : List (Cslib.PostCorrespondence.Domino Bool))
    (x : Fin 2 → ℝ) (l : List (Fin (P.length + 1))) :
    ((pcpEqCRA P).runList 3 x l).1 = 3 := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    have hδ3 : (pcpEqCRA P).δ 3 a = 3 := by
      ext
      change ((List.replicate (P.length + 1) 3).getD a.1 0) % 4 = 3
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [a.2]
    rw [CostRegisterAutomaton.runList_cons, hδ3]
    exact ih _

private lemma eqTestCRA_semantics_nonneg (E : EqTestCRA) (w : NonemptyWord (Fin E.numAlpha)) :
    0 ≤ E.toCRA.semantics w := by
  classical
  rw [CostRegisterAutomaton.semantics_eq]
  simp only [EqTestCRA.toCRA]
  split_ifs <;> norm_num

private lemma eqTestCRA_semantics_zero_of_mixed (P : List (Cslib.PostCorrespondence.Domino Bool))
    (w : NonemptyWord (Fin (P.length + 1)))
    (h1 : w ≠ NonemptyWord.singleton ⟨P.length, Nat.lt_succ_self _⟩)
    (h2 : ∃ a ∈ w.toList, a.1 = P.length) :
    (pcpEqCRA P).semantics w = 0 := by
  have hdead : ((pcpEqCRA P).runList (pcpEqCRA P).q₀ (pcpEqCRA P).x₀ w.toList).1 = 3 := by
    rcases List.exists_cons_of_ne_nil w.nonempty with ⟨a₀, rest, hw⟩
    rw [hw]
    change ((pcpEqCRA P).runList 0 _ (a₀ :: rest)).1 = 3
    by_cases ha0 : a₀.1 = P.length
    · have ha0_eq : a₀ = ⟨P.length, Nat.lt_succ_self _⟩ := Fin.ext ha0
      have hrest : rest ≠ [] := by
        intro hnil
        apply h1
        ext
        simp [hw, ha0_eq, hnil]
      rcases List.exists_cons_of_ne_nil hrest with ⟨a₁, rest', rfl⟩
      have hδ0 : (pcpEqCRA P).δ 0 a₀ = 1 := by
        rw [ha0_eq]
        ext
        change ((List.replicate P.length 2 ++ [1]).getD P.length 0) % 4 = 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      have hδ1 : (pcpEqCRA P).δ 1 a₁ = 3 := by
        ext
        change ((List.replicate (P.length + 1) 3).getD a₁.1 0) % 4 = 3
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [a₁.2]
      rw [CostRegisterAutomaton.runList_cons, hδ0, CostRegisterAutomaton.runList_cons, hδ1]
      exact eqTestCRA_dead_stays P _ rest'
    · have ha0_lt : a₀.1 < P.length := by have := a₀.2; omega
      have hδ0 : (pcpEqCRA P).δ 0 a₀ = 2 := by
        ext
        change ((List.replicate P.length 2 ++ [1]).getD a₀.1 0) % 4 = 2
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ha0_lt]),
          List.getElem?_replicate]
        simp [ha0_lt]
      rw [CostRegisterAutomaton.runList_cons, hδ0]
      have hmem : ∃ a ∈ rest, a.1 = P.length := by
        rcases h2 with ⟨a, ha, haeq⟩
        rw [hw, List.mem_cons] at ha
        rcases ha with rfl | hrest
        · exact absurd haeq ha0
        · exact ⟨a, hrest, haeq⟩
      have hrun2 : ∀ (x : Fin 2 → ℝ) (l : List (Fin (P.length + 1))),
          (∃ a ∈ l, a.1 = P.length) → ((pcpEqCRA P).runList 2 x l).1 = 3 := by
        intro x l
        induction l generalizing x with
        | nil => rintro ⟨_, h, _⟩; exact absurd h (List.not_mem_nil)
        | cons a l ih =>
          intro hmem'
          by_cases ha : a.1 = P.length
          · have hδ2 : (pcpEqCRA P).δ 2 a = 3 := by
              ext
              change ((List.replicate P.length 2 ++ [3]).getD a.1 0) % 4 = 3
              rw [ha, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
              simp
            rw [CostRegisterAutomaton.runList_cons, hδ2]
            exact eqTestCRA_dead_stays P _ l
          · have halt : a.1 < P.length := by have := a.2; omega
            have hδ2 : (pcpEqCRA P).δ 2 a = 2 := by
              ext
              change ((List.replicate P.length 2 ++ [3]).getD a.1 0) % 4 = 2
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [halt]),
                List.getElem?_replicate]
              simp [halt]
            rw [CostRegisterAutomaton.runList_cons, hδ2]
            refine ih _ ?_
            rcases hmem' with ⟨b, hb, hbeq⟩
            rw [List.mem_cons] at hb
            rcases hb with rfl | hbl
            · exact absurd hbeq ha
            · exact ⟨b, hbl, hbeq⟩
      exact hrun2 _ rest hmem
  rw [CostRegisterAutomaton.semantics_eq]
  dsimp only
  rw [hdead]
  have hμ3 : ∀ x : Fin 2 → ℝ, (pcpEqCRA P).μ 3 x = 0 := by
    intro x
    simp [pcpEqCRA, EqTestCRA.toCRA, pcpToEqTestCRA, List.getD]
  exact hμ3 _

/-- Correctness of the PCP-to-CRA reduction (`lem:cra-undecidability`). -/
theorem pcpToEqTestCRA_hasSum_one_iff (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    HasSum (pcpToEqTestCRA P).toCRA.semantics 1 ↔ ¬ Cslib.PostCorrespondence.Solvable P := by
  change HasSum (pcpEqCRA P).semantics 1 ↔ _
  let marker : NonemptyWord (Fin (P.length + 1)) :=
    NonemptyWord.singleton ⟨P.length, Nat.lt_succ_self _⟩
  constructor
  · intro hsum hsol
    rw [Cslib.PostCorrespondence.solvable_iff_exists_indices] at hsol
    rcases hsol with ⟨is, hne, hmatch⟩
    let w : NonemptyWord (Fin (P.length + 1)) :=
      ⟨is.map fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [hne]⟩
    have hne_mw : marker ≠ w := by
      intro heq
      have hl : marker.toList = w.toList := congrArg NonemptyWord.toList heq
      have hmem : (⟨P.length, Nat.lt_succ_self _⟩ : Fin (P.length + 1)) ∈ w.toList := by
        rw [← hl]; simp [marker]
      simp only [w, List.mem_map] at hmem
      rcases hmem with ⟨i, _, hi⟩
      have := congrArg Fin.val hi
      dsimp at this
      omega
    have hm1 : (pcpEqCRA P).semantics marker = 1 := eqTestCRA_semantics_marker P
    have hw1 : (pcpEqCRA P).semantics w = 1 := by
      have h := eqTestCRA_semantics_tiles P is hne
      simpa [w, hmatch] using h
    have hle : ∑ u ∈ ({marker, w} : Finset (NonemptyWord (Fin (P.length + 1)))),
        (pcpEqCRA P).semantics u ≤ 1 :=
      sum_le_hasSum {marker, w} (fun u _ ↦ eqTestCRA_semantics_nonneg (pcpToEqTestCRA P) u) hsum
    rw [Finset.sum_pair hne_mw, hm1, hw1] at hle
    norm_num at hle
  · intro hnosol
    have hdirac : (pcpEqCRA P).semantics = fun w ↦ if w = marker then 1 else 0 := by
      ext w
      by_cases hwm : w = marker
      · subst hwm
        simpa [marker] using eqTestCRA_semantics_marker P
      · simp only [hwm, ↓reduceIte]
        by_cases hhas : ∃ a ∈ w.toList, a.1 = P.length
        · exact eqTestCRA_semantics_zero_of_mixed P w hwm hhas
        · push Not at hhas
          have hall : ∀ a ∈ w.toList, a.1 < P.length := fun a ha ↦ by
            have := a.2; have := hhas a ha; omega
          let is : List (Fin P.length) := w.toList.pmap (fun a ha ↦ ⟨a.1, ha⟩) hall
          have his_ne : is ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [is, List.length_pmap, List.length_nil] at this
            exact w.nonempty (List.length_eq_zero_iff.mp this)
          have hw_eq : w = ⟨is.map fun i ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [his_ne]⟩ := by
            ext
            simp [is, List.map_pmap]
          rw [hw_eq, eqTestCRA_semantics_tiles P is his_ne]
          have hne_tb : Cslib.PostCorrespondence.tops (is.map P.get) ≠
              Cslib.PostCorrespondence.bottoms (is.map P.get) := by
            intro hmatch
            apply hnosol
            rw [Cslib.PostCorrespondence.solvable_iff_exists_indices]
            exact ⟨is, his_ne, hmatch⟩
          simp [hne_tb]
    rw [hdirac]
    simpa [eq_comm] using hasSum_ite_eq marker (1 : ℝ)

/-- **Lemma (`lem:cra-undecidability`, `main.tex:310-318`)**: given a CRA `A`, it is undecidable
whether `∑_{w ∈ Σ⁺} ⟦A⟧(w) = 1`. -/
theorem cra_totalWeight_eq_one_undecidable :
    ¬ ComputablePred (fun E : EqTestCRA ↦ HasSum E.toCRA.semantics 1) :=
  not_computablePred_of_primrec_neg_pcp pcpToEqTestCRA primrec_pcpToEqTestCRA
    pcpToEqTestCRA_hasSum_one_iff

/-- Corollary: given a CRA `A`, it is undecidable whether `A` induces a stochastic language
(`main.tex:282, 310-318`). -/
theorem cra_isStochastic_undecidable :
    ¬ ComputablePred (fun E : EqTestCRA ↦ IsStochasticLanguage E.toCRA.semantics) := by
  refine not_computablePred_of_primrec_neg_pcp pcpToEqTestCRA primrec_pcpToEqTestCRA fun P ↦ ?_
  rw [isStochasticLanguage_iff]
  constructor
  · intro h
    exact (pcpToEqTestCRA_hasSum_one_iff P).mp h.2
  · intro h
    exact ⟨eqTestCRA_semantics_nonneg _, (pcpToEqTestCRA_hasSum_one_iff P).mpr h⟩

end GeneralCRAUndecidability

section LinearCRAUndecidability

/-- Finite effective encoding of a linear CRA with integer entries (`thm:lin-cra-undecidability`,
`main.tex:360-362`). -/
@[ext]
structure IntLinearCRA where
  /-- Alphabet size `|Σ|`. -/
  numAlpha : ℕ
  /-- Number of states minus `1` (state set `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Number of registers `|X|`. -/
  numRegs : ℕ
  /-- Initial state index. -/
  q₀ : ℕ
  /-- Initial register integer vector. -/
  x₀ : List ℤ
  /-- State transition table `δ[q][a]`. -/
  δ : List (List ℕ)
  /-- Update matrices `updMat[q][a][i][j]`. -/
  updMat : List (List (List (List ℤ)))
  /-- Finalization vectors `finVec[q][i]`. -/
  finVec : List (List ℤ)

/-- Tuple equivalence establishing `Primcodable IntLinearCRA`. -/
def IntLinearCRA.equivTuple :
    IntLinearCRA ≃
      ((((ℕ × ℕ) × (ℕ × ℕ)) × (List ℤ × List (List ℕ))) ×
        (List (List (List (List ℤ))) × List (List ℤ))) where
  toFun E :=
    ((((E.numAlpha, E.numStates), (E.numRegs, E.q₀)), (E.x₀, E.δ)), (E.updMat, E.finVec))
  invFun t :=
    ⟨t.1.1.1.1, t.1.1.1.2, t.1.1.2.1, t.1.1.2.2, t.1.2.1, t.1.2.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable IntLinearCRA :=
  Primcodable.ofEquiv _ IntLinearCRA.equivTuple

/-- Interpret an `IntLinearCRA` as a genuine `LinearCRA` over `ℝ`. -/
def IntLinearCRA.toLinearCRA (E : IntLinearCRA) :
    LinearCRA (Fin E.numAlpha) (Fin (E.numStates + 1)) (Fin E.numRegs) where
  q₀ := ⟨E.q₀ % (E.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  x₀ i := (E.x₀.getD i.1 0 : ℝ)
  δ q a := ⟨((E.δ.getD q.1 []).getD a.1 0) % (E.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  updMat q a := Matrix.of fun i j ↦
    ((((E.updMat.getD q.1 []).getD a.1 []).getD i.1 []).getD j.1 0 : ℝ)
  finVec q i := ((E.finVec.getD q.1 []).getD i.1 0 : ℝ)

/-- Build the `6 × 6` integer update matrix for a domino `(top, bottom)` tracking
`(F², F·G, G², F, G, 1)`. -/
def dominoLinearMatrix (d : Cslib.PostCorrespondence.Domino Bool) : List (List ℤ) :=
  let a : ℕ := 3 ^ d.top.length
  let b : ℕ := encBits d.top
  let c : ℕ := 3 ^ d.bottom.length
  let e : ℕ := encBits d.bottom
  [ [((a * a : ℕ) : ℤ), 0, 0, ((2 * a * b : ℕ) : ℤ), 0, ((b * b : ℕ) : ℤ)],
    [0, ((a * c : ℕ) : ℤ), 0, ((a * e : ℕ) : ℤ), ((b * c : ℕ) : ℤ), ((b * e : ℕ) : ℤ)],
    [0, 0, ((c * c : ℕ) : ℤ), 0, ((2 * c * e : ℕ) : ℤ), ((e * e : ℕ) : ℤ)],
    [0, 0, 0, (a : ℤ), 0, (b : ℤ)],
    [0, 0, 0, 0, (c : ℤ), (e : ℤ)],
    [0, 0, 0, 0, 0, 1] ]

/-- Reduction from a binary PCP instance `P` to a 1-state, 6-register `IntLinearCRA` computing
`(encBits (tops w) - encBits (bottoms w))² - 1` (`thm:lin-cra-undecidability`). -/
@[expose] def pcpToIntLinearCRA (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    IntLinearCRA where
  numAlpha := P.length
  numStates := 0
  numRegs := 6
  q₀ := 0
  x₀ := [0, 0, 0, 0, 0, 1]
  δ := [List.replicate P.length 0]
  updMat := [P.map dominoLinearMatrix]
  finVec := [[1, -2, 1, 0, 0, -1]]

private lemma primrec_dominoLinearMatrix : Primrec dominoLinearMatrix := by
  have ha : Primrec (fun d : Cslib.PostCorrespondence.Domino Bool ↦ 3 ^ d.top.length) :=
    primrec_pow3.comp
      (Primrec.list_length.comp Cslib.PostCorrespondence.Domino.primrec_top)
  have hb : Primrec (fun d : Cslib.PostCorrespondence.Domino Bool ↦ encBits d.top) :=
    primrec_encBits.comp Cslib.PostCorrespondence.Domino.primrec_top
  have hc : Primrec (fun d : Cslib.PostCorrespondence.Domino Bool ↦ 3 ^ d.bottom.length) :=
    primrec_pow3.comp
      (Primrec.list_length.comp Cslib.PostCorrespondence.Domino.primrec_bottom)
  have he : Primrec (fun d : Cslib.PostCorrespondence.Domino Bool ↦ encBits d.bottom) :=
    primrec_encBits.comp Cslib.PostCorrespondence.Domino.primrec_bottom
  have mk6 : ∀ {f₀ f₁ f₂ f₃ f₄ f₅ : Cslib.PostCorrespondence.Domino Bool → ℤ},
      Primrec f₀ → Primrec f₁ → Primrec f₂ → Primrec f₃ → Primrec f₄ → Primrec f₅ →
      Primrec (fun d ↦ [f₀ d, f₁ d, f₂ d, f₃ d, f₄ d, f₅ d]) := fun h0 h1 h2 h3 h4 h5 ↦
    Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2
      (Primrec.list_cons.comp h3 (Primrec.list_cons.comp h4
        (Primrec.list_cons.comp h5 (Primrec.const []))))))
  have hr0 := mk6
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp ha ha))
    (Primrec.const 0) (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) ha) hb))
    (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp hb hb))
  have hr1 := mk6 (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp ha hc)) (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp ha he))
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp hb hc))
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp hb he))
  have hr2 := mk6 (Primrec.const 0) (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp hc hc)) (Primrec.const 0)
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hc) he))
    (primrec_int_ofNat.comp (Primrec.nat_mul.comp he he))
  have hr3 := mk6 (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
    (primrec_int_ofNat.comp ha) (Primrec.const 0) (primrec_int_ofNat.comp hb)
  have hr4 := mk6 (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
    (Primrec.const 0) (primrec_int_ofNat.comp hc) (primrec_int_ofNat.comp he)
  have hr5 :
      Primrec (fun _ : Cslib.PostCorrespondence.Domino Bool ↦ ([0, 0, 0, 0, 0, 1] : List ℤ)) :=
    Primrec.const _
  exact Primrec.list_cons.comp hr0 (Primrec.list_cons.comp hr1 (Primrec.list_cons.comp hr2
    (Primrec.list_cons.comp hr3 (Primrec.list_cons.comp hr4
      (Primrec.list_cons.comp hr5 (Primrec.const []))))))

private lemma primrec_pcpToIntLinearCRA : Primrec pcpToIntLinearCRA := by
  have hlen : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦ P.length) :=
    Primrec.list_length
  have hδ : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
      (pcpToIntLinearCRA P).δ) :=
    Primrec.list_cons.comp (primrec_list_replicate hlen (Primrec.const 0)) (Primrec.const [])
  have hmat : Primrec (fun P : List (Cslib.PostCorrespondence.Domino Bool) ↦
      (pcpToIntLinearCRA P).updMat) :=
    Primrec.list_cons.comp
      (Primrec.list_map Primrec.id (primrec_dominoLinearMatrix.comp Primrec.snd))
      (Primrec.const [])
  refine (Primrec.of_equiv_iff (e := IntLinearCRA.equivTuple)).mp ?_
  exact Primrec.pair
    (Primrec.pair
      (Primrec.pair (Primrec.pair hlen (Primrec.const 0)) (Primrec.const (6, 0)))
      (Primrec.pair (Primrec.const [0, 0, 0, 0, 0, 1]) hδ))
    (Primrec.pair hmat (Primrec.const [[1, -2, 1, 0, 0, -1]]))

private noncomputable def pcpLinCRA (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    LinearCRA (Fin P.length) (Fin 1) (Fin 6) :=
  (pcpToIntLinearCRA P).toLinearCRA

private lemma pcpToIntLinearCRA_runVec (P : List (Cslib.PostCorrespondence.Domino Bool))
    (is : List (Fin P.length)) (u v : List Bool) :
    let F : ℝ := (encBits u : ℝ)
    let G : ℝ := (encBits v : ℝ)
    let F' : ℝ := (encBits (u ++ Cslib.PostCorrespondence.tops (is.map P.get)) : ℝ)
    let G' : ℝ := (encBits (v ++ Cslib.PostCorrespondence.bottoms (is.map P.get)) : ℝ)
    (pcpLinCRA P).runVec 0 ![F ^ 2, F * G, G ^ 2, F, G, 1] is =
      ![F' ^ 2, F' * G', G' ^ 2, F', G', 1] := by
  induction is generalizing u v with
  | nil => simp
  | cons i is ih =>
    simp only [LinearCRA.runVec_cons, List.map_cons,
      Cslib.PostCorrespondence.tops_cons, Cslib.PostCorrespondence.bottoms_cons]
    have hq : (pcpLinCRA P).δ 0 i = 0 := Subsingleton.elim _ _
    rw [hq]
    have hmat_i : (((pcpToIntLinearCRA P).updMat.getD 0 []).getD i.1 []) =
        dominoLinearMatrix (P.get i) := by
      change ((P.map dominoLinearMatrix).getD i.1 []) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.2]
      rfl
    have hstep : (pcpLinCRA P).updMat 0 i *ᵥ
        ![(encBits u : ℝ) ^ 2, (encBits u : ℝ) * (encBits v : ℝ), (encBits v : ℝ) ^ 2,
          (encBits u : ℝ), (encBits v : ℝ), 1] =
        ![(encBits (u ++ (P.get i).top) : ℝ) ^ 2,
          (encBits (u ++ (P.get i).top) : ℝ) * (encBits (v ++ (P.get i).bottom) : ℝ),
          (encBits (v ++ (P.get i).bottom) : ℝ) ^ 2,
          (encBits (u ++ (P.get i).top) : ℝ),
          (encBits (v ++ (P.get i).bottom) : ℝ), 1] := by
      ext idx
      change (∑ j : Fin 6,
          (((((pcpToIntLinearCRA P).updMat.getD 0 []).getD i.1 []).getD idx.1 []).getD j.1 0 : ℝ) *
            (![(encBits u : ℝ) ^ 2, (encBits u : ℝ) * (encBits v : ℝ), (encBits v : ℝ) ^ 2,
              (encBits u : ℝ), (encBits v : ℝ), 1] j)) = _
      rw [hmat_i, encBits_append, encBits_append]
      fin_cases idx <;> simp [dominoLinearMatrix, Fin.sum_univ_six, List.getD] <;> ring
    rw [hstep, ih]
    simp [List.append_assoc]

/-- Semantics of `pcpToIntLinearCRA P` on every non-empty tile word `w`. -/
theorem pcpToIntLinearCRA_semantics (P : List (Cslib.PostCorrespondence.Domino Bool))
    (w : NonemptyWord (Fin P.length)) :
    (pcpToIntLinearCRA P).toLinearCRA.semantics w =
      ((encBits (Cslib.PostCorrespondence.tops (w.toList.map P.get)) : ℝ) -
        (encBits (Cslib.PostCorrespondence.bottoms (w.toList.map P.get)) : ℝ)) ^ 2 - 1 := by
  change (pcpLinCRA P).semantics w = _
  rw [LinearCRA.semantics_eq]
  have hq0 : (pcpLinCRA P).q₀ = 0 := rfl
  have hqrun : (pcpLinCRA P).runState 0 w.toList = 0 := Subsingleton.elim _ _
  have hx0 : (pcpLinCRA P).x₀ =
      ![(encBits [] : ℝ) ^ 2, (encBits [] : ℝ) * (encBits [] : ℝ), (encBits [] : ℝ) ^ 2,
        (encBits [] : ℝ), (encBits [] : ℝ), 1] := by
    ext j; fin_cases j <;> simp [pcpLinCRA, IntLinearCRA.toLinearCRA, pcpToIntLinearCRA, List.getD]
  have hfin : (pcpLinCRA P).finVec 0 = ![(1 : ℝ), -2, 1, 0, 0, -1] := by
    ext j; fin_cases j <;> simp [pcpLinCRA, IntLinearCRA.toLinearCRA, pcpToIntLinearCRA, List.getD]
  rw [hq0, hqrun, hx0, hfin, pcpToIntLinearCRA_runVec P w.toList [] []]
  simp only [List.nil_append, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Correctness of the PCP-to-linear-CRA positivity reduction (`thm:lin-cra-undecidability`). -/
theorem pcpToIntLinearCRA_nonneg_iff (P : List (Cslib.PostCorrespondence.Domino Bool)) :
    (∀ w, 0 ≤ (pcpToIntLinearCRA P).toLinearCRA.semantics w) ↔
      ¬ Cslib.PostCorrespondence.Solvable P := by
  change (∀ w : NonemptyWord (Fin P.length), 0 ≤ (pcpToIntLinearCRA P).toLinearCRA.semantics w) ↔ _
  rw [Cslib.PostCorrespondence.solvable_iff_exists_indices]
  constructor
  · rintro hall ⟨is, hne, hmatch⟩
    have h := hall ⟨is, hne⟩
    rw [pcpToIntLinearCRA_semantics, hmatch, sub_self, zero_pow two_ne_zero, zero_sub] at h
    norm_num at h
  · intro hnosol w
    rw [pcpToIntLinearCRA_semantics]
    have hne : Cslib.PostCorrespondence.tops (w.toList.map P.get) ≠
        Cslib.PostCorrespondence.bottoms (w.toList.map P.get) :=
      fun h ↦ hnosol ⟨w.toList, w.nonempty, h⟩
    have henc : encBits (Cslib.PostCorrespondence.tops (w.toList.map P.get)) ≠
        encBits (Cslib.PostCorrespondence.bottoms (w.toList.map P.get)) :=
      fun h ↦ hne (encBits_injective h)
    set a : ℕ := encBits (Cslib.PostCorrespondence.tops (w.toList.map P.get))
    set b : ℕ := encBits (Cslib.PostCorrespondence.bottoms (w.toList.map P.get))
    have hdiff : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      rcases lt_or_gt_of_ne henc with hlt | hgt
      · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hsq : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
      nlinarith [sq_abs ((a : ℝ) - (b : ℝ))]
    linarith

/-- **Lemma (`thm:lin-cra-undecidability`, `main.tex:360-362`)**: given a CRA `A` with linear
updates, it is undecidable whether `⟦A⟧(w) ≥ 0` for every word `w ∈ Σ⁺`. -/
theorem linearCRA_nonneg_undecidable :
    ¬ ComputablePred (fun E : IntLinearCRA ↦ ∀ w, 0 ≤ E.toLinearCRA.semantics w) :=
  not_computablePred_of_primrec_neg_pcp pcpToIntLinearCRA primrec_pcpToIntLinearCRA
    pcpToIntLinearCRA_nonneg_iff

end LinearCRAUndecidability

end Papers.arxiv_2508_03826
