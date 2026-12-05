module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.LPEmitters
public import Papers.arxiv_2507_11509.AFCEHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared LP Row Infrastructure and `NP`-Completeness for AFCE / AFCCE

Implements the shared base LP rows (`baseRows`), support guards, and real-valuation helpers
used by all five correlated-equilibrium LP emitters, together with the zero-DP-variable integer
LP emitters for **AFCE** and **AFCCE**.

## Main results

* `AFCEThreshold_mem_NP`, `AFCCEThreshold_mem_NP`
* `AFCEThreshold_npComplete`, `AFCCEThreshold_npComplete` (AFCE/AFCCE parts of Theorem 2)
* `AFCEThresholdTwoPlayerNoChance_npComplete`, `AFCCEThresholdTwoPlayerNoChance_npComplete`
  (mixed half of Proposition 2 / `prop:AFCE`, complementing the pure half in `PureAFCEUpper`)
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Shared Support Guard, Witness Polynomial, and LP Valuation Helpers -/

/-- Polynomial-time guard checking instance validity, support length bound, and validity of every
raw profile in `S`. -/
@[expose] def rawSupportGuard (p : EFGInstance × List RawProfile) : Bool :=
  p.1.validBool &&
  decide (p.2.length ≤ p.1.game.nodes.length * (p.1.game.nodes.length + 1) + 1) &&
  p.2.all (rawProfileValid p.1.game)

/-- Two-player no-chance variant of `rawSupportGuard`. -/
@[expose] def rawSupportGuardTwoPlayerNoChance (p : EFGInstance × List RawProfile) : Bool :=
  rawSupportGuard p && p.1.game.isTwoPlayerNoChanceBool

/-- Uniform polynomial witness-size bound covering all five support-list LP witnesses. -/
@[expose] noncomputable def supportWitnessPoly : Polynomial ℕ :=
  (Polynomial.X * (Polynomial.X + 1) + 1) *
    (2 * (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) + 1)

theorem length_encList_pureProfileToRaw_le_poly {inst : EFGInstance} (hG : inst.game.Valid)
    (S : List inst.game.PureProfile) {B : ℕ}
    (hB : S.length ≤ B)
    (hBM : B ≤ (encEFGInstance inst).length * ((encEFGInstance inst).length + 1) + 1) :
    (encList encRawProfile (S.map (pureProfileToRaw inst.game))).length ≤
      supportWitnessPoly.eval (encEFGInstance inst).length := by
  have h1 := length_encList_pureProfileToRaw_le hG S hB
  refine h1.trans ?_
  set M := (encEFGInstance inst).length
  have heval : supportWitnessPoly.eval M =
      (M * (M + 1) + 1) * (2 * (M * (2 * (M * (2 * M + 1)) + 1)) + 1) := by
    simp [supportWitnessPoly]
  rw [heval]
  exact Nat.mul_le_mul_right _ hBM

/-- Polymorphic helper avoiding `whnf` blowup on nested `(l a |>.map (f a)).flatten` loops. -/
theorem flatMap_map_polyTime {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {l : α → List β} {f : α → β → List γ}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) (encList encC)) :
    ComputableInPolyTime (fun a => ((l a).map (f a)).flatten) encA (encList encC) :=
  (flatten encC).comp (mapWithInput hl hf)

/-- Polymorphic helper avoiding `whnf` blowup on `f a ++ g a`. -/
theorem listAppend_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β} (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a => f a ++ g a) encA (encList encB) :=
  (listAppend encB).comp (hf.prod hg)

/-- Polymorphic helper avoiding `whnf` blowup on `f a :: g a`. -/
theorem listCons_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : α → List β} (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a => f a :: g a) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod hg)

/-- Extensionality for `ComputableInPolyTime` via equality of values (avoids unfolding `encB`). -/
theorem polyTime_of_eq {α β : Type} {f g : α → β} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun x => congrArg encB (h x).symm

/-- Proof-irrelevance congruence for `rawToPureProfile`. -/
theorem rawToPureProfile_congr {G : EFG} (hG : G.Valid) {r₁ r₂ : RawProfile}
    (h₁ : rawProfileValid G r₁ = true) (h₂ : rawProfileValid G r₂ = true) (hr : r₁ = r₂) :
    rawToPureProfile hG r₁ h₁ = rawToPureProfile hG r₂ h₂ := by
  subst hr; rfl

/-- Indexing into the attached `rawToPureProfile` map equals `rawToPureProfile` at `S[k]`. -/
theorem attach_map_rawToPureProfile_getElem {G : EFG} (hG : G.Valid) {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid G S[r.1] = true)
    (k : ℕ) (hk : k < S.length) :
    (S.attach.map fun ⟨raw, hraw⟩ =>
      rawToPureProfile hG raw (by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hraw
        exact hS ⟨j, hj⟩))[k]'(by simp [hk]) =
    rawToPureProfile hG S[k] (hS ⟨k, hk⟩) := by
  simp only [List.getElem_map]
  exact rawToPureProfile_congr hG _ _ (by simp)

/-- Real satisfaction of a single integer `LinearInequality` by `x : ℕ → ℝ`. -/
@[expose] def linIneqSat (x : ℕ → ℝ) (c : LinearInequality) : Prop :=
  ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)

theorem linIneqSat_sum_map_list {α : Type*} (L : List α) (f : α → ℤ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (L.map f).length, ((L.map f).getD j 0 : ℝ) * x j =
      ∑ r : Fin L.length, (f L[r.1] : ℝ) * x r.1 := by
  rw [List.length_map, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [r.2]),
    Option.getD_some, List.getElem_map]

theorem linIneqSat_sum_append (a b : List ℤ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (a ++ b).length, ((a ++ b).getD j 0 : ℝ) * x j =
      (∑ j ∈ Finset.range a.length, (a.getD j 0 : ℝ) * x j) +
      (∑ k ∈ Finset.range b.length, (b.getD k 0 : ℝ) * x (a.length + k)) := by
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < a.length := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < b.length := Finset.mem_range.mp hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem linIneqSat_sum_map_list_shifted {α : Type*} (L : List α) (f : α → ℤ) (off : ℕ)
    (x : ℕ → ℝ) :
    ∑ k ∈ Finset.range (L.map f).length, ((L.map f).getD k 0 : ℝ) * x (off + k) =
      ∑ k : Fin L.length, (f L[k.1] : ℝ) * x (off + k.1) := by
  rw [List.length_map, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [k.2]),
    Option.getD_some, List.getElem_map]

/-- One-hot integer vector of length `n` with value `v` at index `j`. -/
@[expose] def oneHotCoeffs (n j : ℕ) (v : ℤ) : List ℤ :=
  (List.range n).map fun k => if k = j then v else 0

/-- Shared base LP rows enforcing `x r ≥ 0`, `∑ x r = 1`, and `obj ≥ threshold`. -/
@[expose] def baseRows (inst : EFGInstance) (S : List RawProfile) : List LinearInequality :=
  ((List.range S.length).map fun r => ⟨oneHotCoeffs S.length r (-1), 0⟩) ++
  [⟨List.replicate S.length 1, 1⟩,
   ⟨List.replicate S.length (-1), -1⟩,
   ⟨S.map fun raw => -inst.scaledPureObj raw, -inst.scaledObjThresh⟩]

/-- Exact characterization of satisfying all rows in `baseRows inst S`. -/
theorem baseRows_sat_iff {inst : EFGInstance} (hG : inst.game.Valid) {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true) (x : ℕ → ℝ) :
    (∀ c ∈ baseRows inst S, linIneqSat x c) ↔
      (∀ r : Fin S.length, 0 ≤ x r.1) ∧
      (∑ r : Fin S.length, x r.1 = 1) ∧
      (inst.threshold : ℝ) ≤
        ∑ r : Fin S.length, x r.1 * inst.pureObjValue (rawToPureProfile hG S[r.1] (hS r)) := by
  have hnonneg : (∀ r : Fin S.length,
      linIneqSat x ⟨oneHotCoeffs S.length r.1 (-1), 0⟩) ↔ ∀ r : Fin S.length, 0 ≤ x r.1 := by
    refine forall_congr' fun r => ?_
    unfold linIneqSat oneHotCoeffs
    rw [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
    have hsum : (∑ k : Fin S.length,
        (((List.range S.length).map fun j => if j = r.1 then (-1 : ℤ) else 0).getD k.1 0 : ℝ) *
          x k.1) = -x r.1 := by
      rw [Finset.sum_eq_single r]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [r.2]),
          Option.getD_some, List.getElem_map, List.getElem_range]
        simp
      · intro k _ hkr
        have hne : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [k.2]),
          Option.getD_some, List.getElem_map, List.getElem_range]
        simp [hne]
      · intro h; exact absurd (mem_univ r) h
    rw [hsum, Int.cast_zero]
    constructor <;> intro h <;> linarith
  have hrep1 : linIneqSat x ⟨List.replicate S.length 1, 1⟩ ↔
      ∑ r : Fin S.length, x r.1 ≤ 1 := by
    unfold linIneqSat
    rw [List.length_replicate, ← Fin.sum_univ_eq_sum_range]
    have hsum : (∑ r : Fin S.length, ((List.replicate S.length (1 : ℤ)).getD r.1 0 : ℝ) * x r.1) =
        ∑ r : Fin S.length, x r.1 := Finset.sum_congr rfl fun r _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [r.2]),
        Option.getD_some, List.getElem_replicate]
      simp
    rw [hsum]; simp
  have hrepN1 : linIneqSat x ⟨List.replicate S.length (-1), -1⟩ ↔
      1 ≤ ∑ r : Fin S.length, x r.1 := by
    unfold linIneqSat
    rw [List.length_replicate, ← Fin.sum_univ_eq_sum_range]
    have hsum : (∑ r : Fin S.length, ((List.replicate S.length (-1 : ℤ)).getD r.1 0 : ℝ) * x r.1) =
        -(∑ r : Fin S.length, x r.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [r.2]),
        Option.getD_some, List.getElem_replicate]
      simp
    rw [hsum, Int.cast_neg, Int.cast_one]
    constructor <;> intro h <;> linarith
  have hobj : linIneqSat x ⟨S.map fun raw => -inst.scaledPureObj raw, -inst.scaledObjThresh⟩ ↔
      (inst.threshold : ℝ) ≤
        ∑ r : Fin S.length, x r.1 * inst.pureObjValue (rawToPureProfile hG S[r.1] (hS r)) := by
    unfold linIneqSat
    rw [linIneqSat_sum_map_list]
    have hDpos : (0 : ℝ) < (inst.objDenom : ℝ) := by exact_mod_cast inst.objDenom_pos
    have hLHS : (∑ r : Fin S.length, ((-inst.scaledPureObj S[r.1] : ℤ) : ℝ) * x r.1) =
        -((inst.objDenom : ℝ) *
          ∑ r : Fin S.length, x r.1 * inst.pureObjValue (rawToPureProfile hG S[r.1] (hS r))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Int.cast_neg, inst.scaledPureObj_cast_real hG (hS r)]
      ring
    rw [hLHS, Int.cast_neg, inst.scaledObjThresh_cast_real]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  simp only [baseRows, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro hall
    refine ⟨hnonneg.mp fun r => hall _ (Or.inl ⟨r.1, r.2, rfl⟩), ?_, ?_⟩
    · have hle := hrep1.mp (hall _ (Or.inr (Or.inl rfl)))
      have hge := hrepN1.mp (hall _ (Or.inr (Or.inr (Or.inl rfl))))
      linarith
    · exact hobj.mp (hall _ (Or.inr (Or.inr (Or.inr rfl))))
  · rintro ⟨hx0, hx1, hobj'⟩ c hc
    rcases hc with ⟨r, hr, rfl⟩ | rfl | rfl | rfl
    · exact (hnonneg.mpr hx0) ⟨r, hr⟩
    · exact hrep1.mpr (le_of_eq hx1)
    · exact hrepN1.mpr (le_of_eq hx1.symm)
    · exact hobj.mpr hobj'

theorem list_sum_map_range_cast_real (n : ℕ) (f : ℕ → ℤ) :
    (((List.range n).map f).sum : ℝ) = ∑ k : Fin n, (f k.1 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (f k : ℝ))]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Int.cast_add, Finset.sum_range_succ, ih]

/-! ### 2. Polynomial-Time Computability of Shared LP Primitives -/

@[fun_prop]
theorem computableInPolyTime_rawSupportGuard :
    ComputableInPolyTime rawSupportGuard
      (encPair encEFGInstance (encList encRawProfile)) encBool := by
  let encIn := encPair encEFGInstance (encList encRawProfile)
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hG := encEFGInstance_game_polyTime hI
  have hval := computableInPolyTime_instanceValidBool.comp hI
  have hSlen := (length encRawProfile).comp hS
  have hN := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hB := binary_add' (binary_mul' (unary_to_binary.comp hN)
    (binary_add' (unary_to_binary.comp hN) (const 1))) (const 1)
  have hlenOk := binary_le' (unary_to_binary.comp hSlen) hB
  have hstep : ComputableInPolyTime
      (fun q : (EFGInstance × List RawProfile) × RawProfile =>
        rawProfileValid q.1.1.game q.2)
      (encPair encIn encRawProfile) encBool :=
    computableInPolyTime_rawProfileValid.comp
      ((encEFGInstance_game_polyTime (hI.comp (fst _ _))).prod (snd _ _))
  exact (bool_and' (bool_and' hval hlenOk) (allWithInput hS hstep)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_rawSupportGuardTwoPlayerNoChance :
    ComputableInPolyTime rawSupportGuardTwoPlayerNoChance
      (encPair encEFGInstance (encList encRawProfile)) encBool := by
  have hI := fst encEFGInstance (encList encRawProfile)
  have h2p := computableInPolyTime_isTwoPlayerNoChanceBool.comp (encEFGInstance_game_polyTime hI)
  exact (bool_and' computableInPolyTime_rawSupportGuard h2p).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_oneHotCoeffs :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => oneHotCoeffs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encIntBin) (encList encIntBin) := by
  let encIn := encPair (encPair encUnary encUnary) encIntBin
  have hn := (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encIntBin)
  have hj := (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encIntBin)
  have hv := snd (encPair encUnary encUnary) encIntBin
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℤ) × ℕ => if q.2 = q.1.1.2 then q.1.2 else 0)
      (encPair encIn encUnary) encIntBin :=
    (ComputableInPolyTime.ite
      (decide_eq' (snd _ _) (hj.comp (fst _ _))) (hv.comp (fst _ _)) (const (0 : ℤ))).of_enc_eq
      fun _ => by simp
  exact (mapWithInput (unary_range' hn) hstep).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_baseRows :
    ComputableInPolyTime (fun p : EFGInstance × List RawProfile => baseRows p.1 p.2)
      (encPair encEFGInstance (encList encRawProfile)) (encList encLinearInequality) := by
  let encIn := encPair encEFGInstance (encList encRawProfile)
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hlen := (length encRawProfile).comp hS
  have hnonneg : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        (List.range p.2.length).map fun r =>
          LinearInequality.mk (oneHotCoeffs p.2.length r (-1)) 0)
      encIn (encList encLinearInequality) := by
    have hrow : ComputableInPolyTime
        (fun q : (EFGInstance × List RawProfile) × ℕ =>
          LinearInequality.mk (oneHotCoeffs q.1.2.length q.2 (-1)) 0)
        (encPair encIn encUnary) encLinearInequality :=
      encLinearInequality_mk_polyTime
        (computableInPolyTime_oneHotCoeffs.comp
          (((hlen.comp (fst _ _)).prod (snd _ _)).prod (const (-1 : ℤ))))
        (const (0 : ℤ))
    exact mapWithInput (unary_range' hlen) hrow
  have hrow1 : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        LinearInequality.mk (List.replicate p.2.length 1) 1)
      encIn encLinearInequality :=
    encLinearInequality_mk_polyTime (replicate hlen (const (1 : ℤ))) (const (1 : ℤ))
  have hrowN1 : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        LinearInequality.mk (List.replicate p.2.length (-1)) (-1))
      encIn encLinearInequality :=
    encLinearInequality_mk_polyTime (replicate hlen (const (-1 : ℤ))) (const (-1 : ℤ))
  have hobjCoeffs : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        p.2.map fun raw => -p.1.scaledPureObj raw)
      encIn (encList encIntBin) := by
    have hstep : ComputableInPolyTime
        (fun q : (EFGInstance × List RawProfile) × RawProfile =>
          -q.1.1.scaledPureObj q.2)
        (encPair encIn encRawProfile) encIntBin :=
      polyTime_of_eq (intBin_neg.comp (computableInPolyTime_scaledPureObj.comp
        ((hI.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)))) fun _ => rfl
    exact mapWithInput hS hstep
  have hrowObj : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        LinearInequality.mk (p.2.map fun raw => -p.1.scaledPureObj raw) (-p.1.scaledObjThresh))
      encIn encLinearInequality :=
    encLinearInequality_mk_polyTime hobjCoeffs
      (intBin_neg.comp (computableInPolyTime_scaledObjThresh.comp hI))
  have htail : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile =>
        [LinearInequality.mk (List.replicate p.2.length 1) 1,
         LinearInequality.mk (List.replicate p.2.length (-1)) (-1),
         LinearInequality.mk (p.2.map fun raw => -p.1.scaledPureObj raw) (-p.1.scaledObjThresh)])
      encIn (encList encLinearInequality) :=
    listCons_polyTime hrow1 (listCons_polyTime hrowN1 (listCons_polyTime hrowObj (const [])))
  exact polyTime_of_eq (listAppend_polyTime hnonneg htail) fun _ => rfl

/-! ### 3. Integer LP Emitters for AFCE and AFCCE -/

/-- Exact integer coefficient of `x_r` in the AFCE deviation constraint `(i, I, a, a')`. -/
@[expose] def afceDevCoeff (G : EFG) (i I a a' : ℕ) (raw : RawProfile) : ℤ :=
  ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v then
      (if ((G.playerHistoryFast i v).any fun q => decide (q = (I, a'))) &&
            rawMatchesAFCE G raw i I a v then
        G.scaledLeafPayoff v i else 0) -
      (if ((G.playerHistoryFast i v).any fun q => decide (q = (I, a))) &&
            rawMatchesNode G raw v then
        G.scaledLeafPayoff v i else 0)
    else 0).sum

/-- Full integer LP system for **AFCE** given instance `inst` and raw support `S`. -/
@[expose] def afceRows (inst : EFGInstance) (S : List RawProfile) : List LinearInequality :=
  let G := inst.game
  baseRows inst S ++
  ((List.range G.numPlayers).map fun i =>
    ((G.infoSetsDedup i).map fun I =>
      ((List.range (G.arityFast i I)).map fun a =>
        (List.range (G.arityFast i I)).map fun a' =>
          ⟨S.map fun raw => afceDevCoeff G i I a a' raw, 0⟩).flatten).flatten).flatten

/-- Exact integer coefficient of `x_r` in the AFCCE deviation constraint `(i, I, a')`. -/
@[expose] def afcceDevCoeff (G : EFG) (i I a' : ℕ) (raw : RawProfile) : ℤ :=
  ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v then
      (if ((G.playerHistoryFast i v).any fun q => decide (q = (I, a'))) &&
            rawMatchesAFCCE G raw i I v then
        G.scaledLeafPayoff v i else 0) -
      (if G.descendantOfInfoSetFast i I v && rawMatchesNode G raw v then
        G.scaledLeafPayoff v i else 0)
    else 0).sum

/-- Full integer LP system for **AFCCE** given instance `inst` and raw support `S`. -/
@[expose] def afcceRows (inst : EFGInstance) (S : List RawProfile) : List LinearInequality :=
  let G := inst.game
  baseRows inst S ++
  ((List.range G.numPlayers).map fun i =>
    ((G.infoSetsDedup i).map fun I =>
      (List.range (G.arityFast i I)).map fun a' =>
        ⟨S.map fun raw => afcceDevCoeff G i I a' raw, 0⟩).flatten).flatten

private theorem afceDevCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a a' : G.Actions i I) :
    (afceDevCoeff G i.1 I.1 a.1 a'.1 raw : ℝ) =
      (G.cpDenom : ℝ) * (
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indHistoryTuple (rawToPureProfile hG raw hraw) (G.afceDevHistTuple I a v.1)) -
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (rawToPureProfile hG raw hraw) v.1)) := by
  classical
  unfold afceDevCoeff
  rw [list_sum_map_range_cast_real]
  rw [EFG.leaves_eq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, ↓reduceIte, Int.cast_sub, mul_sub]
    have hhist : G.playerHistoryFast i.1 v.1 = G.playerHistory i.1 v.1 :=
      G.playerHistoryFast_eq_playerHistory hG.1 v.2
    have hm1 : rawMatchesAFCE G raw i.1 I.1 a.1 v.1 = true ↔
        G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.afceDevHistTuple I a v.1) :=
      rawMatchesAFCE_eq_true_iff hG hraw I a v.2
    have hm2 : rawMatchesNode G raw v.1 = true ↔
        G.matchesNode (rawToPureProfile hG raw hraw) v.1 :=
      rawMatchesNode_eq_true_iff hG hraw v.2
    have hmem1 : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a'.1))) = true ↔
        (I.1, a'.1) ∈ G.playerHistory i.1 v.1 := by
      rw [hhist, List.any_eq_true]
      simp
    have hmem2 : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a.1))) = true ↔
        (I.1, a.1) ∈ G.playerHistory i.1 v.1 := by
      rw [hhist, List.any_eq_true]
      simp
    congr 1
    · by_cases hc1 : (I.1, a'.1) ∈ G.playerHistory i.1 v.1
      · simp only [hc1, ↓reduceIte, G.indHistoryTuple_eq_ite]
        by_cases hma : G.matchesHistoryTuple (rawToPureProfile hG raw hraw)
            (G.afceDevHistTuple I a v.1)
        · simp only [hmem1.mpr hc1, hm1.mpr hma, Bool.and_self, ↓reduceIte, hma, mul_one]
          rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
        · have hmf : rawMatchesAFCE G raw i.1 I.1 a.1 v.1 = false :=
            Bool.eq_false_iff.mpr fun h => hma (hm1.mp h)
          simp [hmf, hma]
      · have hcf : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a'.1))) = false :=
          Bool.eq_false_iff.mpr fun h => hc1 (hmem1.mp h)
        simp [hc1, hcf]
    · by_cases hc2 : (I.1, a.1) ∈ G.playerHistory i.1 v.1
      · simp only [hc2, ↓reduceIte, G.indNode_eq_ite]
        by_cases hmn : G.matchesNode (rawToPureProfile hG raw hraw) v.1
        · simp only [hmem2.mpr hc2, hm2.mpr hmn, Bool.and_self, ↓reduceIte, hmn, mul_one]
          rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
        · have hmf : rawMatchesNode G raw v.1 = false :=
            Bool.eq_false_iff.mpr fun h => hmn (hm2.mp h)
          simp [hmf, hmn]
      · have hcf : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a.1))) = false :=
          Bool.eq_false_iff.mpr fun h => hc2 (hmem2.mp h)
        simp [hc2, hcf]
  · simp [hleaf]

private theorem afcceDevCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a' : G.Actions i I) :
    (afcceDevCoeff G i.1 I.1 a'.1 raw : ℝ) =
      (G.cpDenom : ℝ) * (
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indHistoryTuple (rawToPureProfile hG raw hraw) (G.afcceDevHistTuple I v.1)) -
        (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (rawToPureProfile hG raw hraw) v.1)) := by
  classical
  unfold afcceDevCoeff
  rw [list_sum_map_range_cast_real]
  rw [EFG.leaves_eq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, ↓reduceIte, Int.cast_sub, mul_sub]
    have hhist : G.playerHistoryFast i.1 v.1 = G.playerHistory i.1 v.1 :=
      G.playerHistoryFast_eq_playerHistory hG.1 v.2
    have hm1 : rawMatchesAFCCE G raw i.1 I.1 v.1 = true ↔
        G.matchesHistoryTuple (rawToPureProfile hG raw hraw) (G.afcceDevHistTuple I v.1) :=
      rawMatchesAFCCE_eq_true_iff hG hraw I v.2
    have hm2 : rawMatchesNode G raw v.1 = true ↔
        G.matchesNode (rawToPureProfile hG raw hraw) v.1 :=
      rawMatchesNode_eq_true_iff hG hraw v.2
    have hmem1 : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a'.1))) = true ↔
        (I.1, a'.1) ∈ G.playerHistory i.1 v.1 := by
      rw [hhist, List.any_eq_true]
      simp
    have hdesc : G.descendantOfInfoSetFast i.1 I.1 v.1 = G.descendantOfInfoSet i.1 I.1 v.1 :=
      G.descendantOfInfoSetFast_eq hG.1 v.2
    congr 1
    · by_cases hc1 : (I.1, a'.1) ∈ G.playerHistory i.1 v.1
      · simp only [hc1, ↓reduceIte, G.indHistoryTuple_eq_ite]
        by_cases hma : G.matchesHistoryTuple (rawToPureProfile hG raw hraw)
            (G.afcceDevHistTuple I v.1)
        · simp only [hmem1.mpr hc1, hm1.mpr hma, Bool.and_self, ↓reduceIte, hma, mul_one]
          rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
        · have hmf : rawMatchesAFCCE G raw i.1 I.1 v.1 = false :=
            Bool.eq_false_iff.mpr fun h => hma (hm1.mp h)
          simp [hmf, hma]
      · have hcf : ((G.playerHistoryFast i.1 v.1).any fun q => decide (q = (I.1, a'.1))) = false :=
          Bool.eq_false_iff.mpr fun h => hc1 (hmem1.mp h)
        simp [hc1, hcf]
    · rw [hdesc]
      by_cases hd : G.descendantOfInfoSet i.1 I.1 v.1 = true
      · simp only [hd, Bool.true_and, ↓reduceIte, G.indNode_eq_ite]
        by_cases hmn : G.matchesNode (rawToPureProfile hG raw hraw) v.1
        · simp only [hm2.mpr hmn, ↓reduceIte, hmn, mul_one]
          rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
        · have hmf : rawMatchesNode G raw v.1 = false :=
            Bool.eq_false_iff.mpr fun h => hmn (hm2.mp h)
          simp [hmf, hmn]
      · have hdf : G.descendantOfInfoSet i.1 I.1 v.1 = false := Bool.eq_false_iff.mpr hd
        simp [hdf]
  · simp [hleaf]

theorem afceRows_mem_LPFeasibility_iff {inst : EFGInstance} (hG : inst.game.Valid)
    {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true) :
    afceRows inst S ∈ LPFeasibility ↔
      inst.HasAFCELPList (S.attach.map fun ⟨raw, hraw⟩ =>
        rawToPureProfile hG raw (by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
          exact hS ⟨k, hk⟩)) := by
  classical
  let G := inst.game
  let SP : List G.PureProfile := S.attach.map fun ⟨raw, hraw⟩ =>
    rawToPureProfile hG raw (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hS ⟨k, hk⟩)
  have hSPlen : SP.length = S.length := by simp [SP]
  have hrow_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers) (I : G.InfoSet i) (a a' : G.Actions i I),
      linIneqSat x ⟨S.map fun raw => afceDevCoeff G i.1 I.1 a.1 a'.1 raw, 0⟩ ↔
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                (G.afceDevHistTuple I a v.1))) ≤
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1)) := by
    intro x i I a a'
    unfold linIneqSat
    rw [linIneqSat_sum_map_list, Int.cast_zero]
    have hDpos : (0 : ℝ) < (G.cpDenom : ℝ) := by exact_mod_cast G.cpDenom_pos
    have hLHS : (∑ r : Fin S.length, (afceDevCoeff G i.1 I.1 a.1 a'.1 S[r.1] : ℝ) * x r.1) =
        (G.cpDenom : ℝ) * (
          (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.afceDevHistTuple I a v.1))) -
          (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := by
      have h1 : ∀ r : Fin S.length,
          (afceDevCoeff G i.1 I.1 a.1 a'.1 S[r.1] : ℝ) * x r.1 =
            (G.cpDenom : ℝ) * (
              (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
                (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (x r.1 * G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                    (G.afceDevHistTuple I a v.1))) -
              (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
                (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := by
        intro r
        rw [afceDevCoeff_cast_real hG (hS r) I a a', mul_assoc, sub_mul,
          Finset.sum_mul, Finset.sum_mul]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun v _ => by ring
        · refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [hLHS]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [mem_LPFeasibility_iff_exists_real]
  constructor
  · rintro ⟨x, hx⟩
    have hbase := (baseRows_sat_iff hG hS x).mp fun c hc =>
      hx c (List.mem_append_left _ hc)
    let x' : Fin SP.length → ℝ := fun r => x r.1
    refine ⟨x', fun r => hbase.1 ⟨r.1, hSPlen ▸ r.2⟩, ?_, ?_, fun i I a a' => ?_⟩
    · rw [← hbase.2.1]
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => rfl
    · refine hbase.2.2.trans_eq ?_
      exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
    · have hrow : ⟨S.map fun raw => afceDevCoeff G i.1 I.1 a.1 a'.1 raw, 0⟩ ∈ afceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        refine ⟨_, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, ?_⟩
        rw [List.mem_flatten]
        refine ⟨_, List.mem_map.mpr ⟨I.1, (G.mem_infoSetsDedup_iff i.1 I.1).mpr I.2, rfl⟩, ?_⟩
        rw [List.mem_flatten]
        have ha_lt : a.1 < G.arityFast i.1 I.1 := by rw [G.arityFast_eq_arity hG I.2]; exact a.2
        have ha'_lt : a'.1 < G.arityFast i.1 I.1 := by rw [G.arityFast_eq_arity hG I.2]; exact a'.2
        refine ⟨_, List.mem_map.mpr ⟨a.1, List.mem_range.mpr ha_lt, rfl⟩,
          List.mem_map.mpr ⟨a'.1, List.mem_range.mpr ha'_lt, rfl⟩⟩
      have hdev := (hrow_iff x i I a a').mp (hx _ hrow)
      refine (le_of_eq ?_).trans (hdev.trans_eq ?_)
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 (hSPlen ▸ r.2)]
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indHistoryTuple p _)
            (rawToPureProfile_congr hG _ _ (by simp)))
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
  · rintro ⟨x', hx0, hx1, hobj, hdev⟩
    let x : ℕ → ℝ := fun k => if hk : k < S.length then x' ⟨k, hSPlen.symm ▸ hk⟩ else 0
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hbase | hrest
    · refine (baseRows_sat_iff hG hS x).mpr ⟨fun r => ?_, ?_, ?_⟩ c hbase
      · simp only [x, r.2, ↓reduceDIte]; exact hx0 _
      · rw [← hx1]
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [x, r.2, ↓reduceDIte, finCongr_apply]
          exact congrArg x' (Fin.ext rfl)
      · refine hobj.trans_eq ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg _ (rawToPureProfile_congr hG _ _ (by simp)))
    · rw [List.mem_flatten] at hrest
      obtain ⟨l1, hl1, hc1⟩ := hrest
      obtain ⟨iN, hiN, rfl⟩ := List.mem_map.mp hl1
      rw [List.mem_flatten] at hc1
      obtain ⟨l2, hl2, hc2⟩ := hc1
      obtain ⟨IN, hIN, rfl⟩ := List.mem_map.mp hl2
      rw [List.mem_flatten] at hc2
      obtain ⟨l3, hl3, hc3⟩ := hc2
      obtain ⟨aN, haN, rfl⟩ := List.mem_map.mp hl3
      obtain ⟨a'N, ha'N, rfl⟩ := List.mem_map.mp hc3
      let i : Fin G.numPlayers := ⟨iN, List.mem_range.mp hiN⟩
      let I : G.InfoSet i := ⟨IN, (G.mem_infoSetsDedup_iff iN IN).mp hIN⟩
      let a : G.Actions i I := ⟨aN, by
        rw [← G.arityFast_eq_arity hG I.2]; exact List.mem_range.mp haN⟩
      let a' : G.Actions i I := ⟨a'N, by
        rw [← G.arityFast_eq_arity hG I.2]; exact List.mem_range.mp ha'N⟩
      refine (hrow_iff x i I a a').mpr ?_
      refine (le_of_eq ?_).trans ((hdev i I a a').trans_eq ?_)
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x, r.2, ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
          exact congrArg₂ (· * ·) (congrArg x' (Fin.ext rfl)) rfl
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indNode p v.1)
            (rawToPureProfile_congr hG _ _ (by simp)))

theorem afcceRows_mem_LPFeasibility_iff {inst : EFGInstance} (hG : inst.game.Valid)
    {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true) :
    afcceRows inst S ∈ LPFeasibility ↔
      inst.HasAFCCELPList (S.attach.map fun ⟨raw, hraw⟩ =>
        rawToPureProfile hG raw (by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
          exact hS ⟨k, hk⟩)) := by
  classical
  let G := inst.game
  let SP : List G.PureProfile := S.attach.map fun ⟨raw, hraw⟩ =>
    rawToPureProfile hG raw (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hS ⟨k, hk⟩)
  have hSPlen : SP.length = S.length := by simp [SP]
  have hrow_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers) (I : G.InfoSet i) (a' : G.Actions i I),
      linIneqSat x ⟨S.map fun raw => afcceDevCoeff G i.1 I.1 a'.1 raw, 0⟩ ↔
        (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                (G.afcceDevHistTuple I v.1))) ≤
        (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1)) := by
    intro x i I a'
    unfold linIneqSat
    rw [linIneqSat_sum_map_list, Int.cast_zero]
    have hDpos : (0 : ℝ) < (G.cpDenom : ℝ) := by exact_mod_cast G.cpDenom_pos
    have hLHS : (∑ r : Fin S.length, (afcceDevCoeff G i.1 I.1 a'.1 S[r.1] : ℝ) * x r.1) =
        (G.cpDenom : ℝ) * (
          (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.afcceDevHistTuple I v.1))) -
          (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := by
      have h1 : ∀ r : Fin S.length,
          (afcceDevCoeff G i.1 I.1 a'.1 S[r.1] : ℝ) * x r.1 =
            (G.cpDenom : ℝ) * (
              (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
                (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (x r.1 * G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                    (G.afcceDevHistTuple I v.1))) -
              (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
                (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := by
        intro r
        rw [afcceDevCoeff_cast_real hG (hS r) I a', mul_assoc, sub_mul,
          Finset.sum_mul, Finset.sum_mul]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun v _ => by ring
        · refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [hLHS]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [mem_LPFeasibility_iff_exists_real]
  constructor
  · rintro ⟨x, hx⟩
    have hbase := (baseRows_sat_iff hG hS x).mp fun c hc =>
      hx c (List.mem_append_left _ hc)
    let x' : Fin SP.length → ℝ := fun r => x r.1
    refine ⟨x', fun r => hbase.1 ⟨r.1, hSPlen ▸ r.2⟩, ?_, ?_, fun i I a' => ?_⟩
    · rw [← hbase.2.1]
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => rfl
    · refine hbase.2.2.trans_eq ?_
      exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
    · have hrow : ⟨S.map fun raw => afcceDevCoeff G i.1 I.1 a'.1 raw, 0⟩ ∈ afcceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        refine ⟨_, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, ?_⟩
        rw [List.mem_flatten]
        have ha'_lt : a'.1 < G.arityFast i.1 I.1 := by rw [G.arityFast_eq_arity hG I.2]; exact a'.2
        refine ⟨_, List.mem_map.mpr ⟨I.1, (G.mem_infoSetsDedup_iff i.1 I.1).mpr I.2, rfl⟩,
          List.mem_map.mpr ⟨a'.1, List.mem_range.mpr ha'_lt, rfl⟩⟩
      have hdev := (hrow_iff x i I a').mp (hx _ hrow)
      refine (le_of_eq ?_).trans (hdev.trans_eq ?_)
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 (hSPlen ▸ r.2)]
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indHistoryTuple p _)
            (rawToPureProfile_congr hG _ _ (by simp)))
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
  · rintro ⟨x', hx0, hx1, hobj, hdev⟩
    let x : ℕ → ℝ := fun k => if hk : k < S.length then x' ⟨k, hSPlen.symm ▸ hk⟩ else 0
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hbase | hrest
    · refine (baseRows_sat_iff hG hS x).mpr ⟨fun r => ?_, ?_, ?_⟩ c hbase
      · simp only [x, r.2, ↓reduceDIte]; exact hx0 _
      · rw [← hx1]
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [x, r.2, ↓reduceDIte, finCongr_apply]
          exact congrArg x' (Fin.ext rfl)
      · refine hobj.trans_eq ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg _ (rawToPureProfile_congr hG _ _ (by simp)))
    · rw [List.mem_flatten] at hrest
      obtain ⟨l1, hl1, hc1⟩ := hrest
      obtain ⟨iN, hiN, rfl⟩ := List.mem_map.mp hl1
      rw [List.mem_flatten] at hc1
      obtain ⟨l2, hl2, hc2⟩ := hc1
      obtain ⟨IN, hIN, rfl⟩ := List.mem_map.mp hl2
      obtain ⟨a'N, ha'N, rfl⟩ := List.mem_map.mp hc2
      let i : Fin G.numPlayers := ⟨iN, List.mem_range.mp hiN⟩
      let I : G.InfoSet i := ⟨IN, (G.mem_infoSetsDedup_iff iN IN).mp hIN⟩
      let a' : G.Actions i I := ⟨a'N, by
        rw [← G.arityFast_eq_arity hG I.2]; exact List.mem_range.mp ha'N⟩
      refine (hrow_iff x i I a').mpr ?_
      refine (le_of_eq ?_).trans ((hdev i I a').trans_eq ?_)
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x, r.2, ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
          exact congrArg₂ (· * ·) (congrArg x' (Fin.ext rfl)) rfl
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indNode p v.1)
            (rawToPureProfile_congr hG _ _ (by simp)))

/-! ### 4. Polynomial-Time Computability of `afceRows` and `afcceRows` -/

private def histContains (G : EFG) (i v I a : ℕ) : Bool :=
  (G.playerHistoryFast i v).any fun r => decide (r = (I, a))

private theorem computableInPolyTime_histContains :
    ComputableInPolyTime
      (fun p : (EFG × (ℕ × ℕ)) × (ℕ × ℕ) => histContains p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encPair encUnary encUnary)) (encPair encNat encUnary)) encBool := by
  let encA := encPair encEFG (encPair encUnary encUnary)
  let encB := encPair encNat encUnary
  let encIn := encPair encA encB
  have hG := (fst encEFG (encPair encUnary encUnary)).comp (fst encA encB)
  have hiv := (snd encEFG (encPair encUnary encUnary)).comp (fst encA encB)
  have hi := (fst encUnary encUnary).comp hiv
  have hv := (snd encUnary encUnary).comp hiv
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hG.prod ((unary_to_binary.comp hi).prod hv))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => decide (q.2 = q.1.2))
      (encPair encIn encB) encBool :=
    polyTime_of_eq
      (decide_eq' (snd encIn encB) ((snd encA encB).comp (fst encIn encB))) fun _ => rfl
  exact polyTime_of_eq (anyWithInput hhist hstep) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_afceDevCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        afceDevCoeff p.1.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 p.1.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) (encPair encUnary encUnary))) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) (encPair encUnary encUnary)
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) _).comp hp2)
  have ha := (fst encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have ha' := (snd encUnary encUnary).comp ((snd (encPair encUnary encNat) _).comp hp2)
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        if q.1.1.1.isLeaf q.2 then
          (if histContains q.1.1.1 q.1.2.1.1 q.2 q.1.2.1.2 q.1.2.2.2 &&
              rawMatchesAFCE q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.2 then
            q.1.1.1.scaledLeafPayoff q.2 q.1.2.1.1 else 0) -
          (if histContains q.1.1.1 q.1.2.1.1 q.2 q.1.2.1.2 q.1.2.2.1 &&
              rawMatchesNode q.1.1.1 q.1.1.2 q.2 then
            q.1.1.1.scaledLeafPayoff q.2 q.1.2.1.1 else 0)
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqGR := hGR.comp hq1
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hqI := hI.comp hq1
    have hqa := ha.comp hq1
    have hqa' := ha'.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hmem1 := computableInPolyTime_histContains.comp
      ((hqG.prod (hqi.prod hqv)).prod (hqI.prod hqa'))
    have hmem2 := computableInPolyTime_histContains.comp
      ((hqG.prod (hqi.prod hqv)).prod (hqI.prod hqa))
    have hm1 := computableInPolyTime_rawMatchesAFCE.comp
      (hqGR.prod ((hqi.prod hqI).prod (hqa.prod hqv)))
    have hm2 := computableInPolyTime_rawMatchesNode.comp (hqGR.prod hqv)
    have hw := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    have ht1 := ComputableInPolyTime.ite (bool_and' hmem1 hm1) hw (const (0 : ℤ))
    have ht2 := ComputableInPolyTime.ite (bool_and' hmem2 hm2) hw (const (0 : ℤ))
    exact (ComputableInPolyTime.ite hleaf (intBin_sub' ht1 ht2) (const (0 : ℤ))).of_enc_eq
      fun _ => rfl
  exact (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_afcceDevCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × ℕ) =>
        afcceDevCoeff p.1.1 p.2.1.1 p.2.1.2 p.2.2 p.1.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) encUnary)) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encP2 := encPair (encPair encUnary encNat) encUnary
  let encIn := encPair encGR encP2
  have hGR := fst encGR encP2
  have hG := (fst encEFG encRawProfile).comp hGR
  have hp2 := snd encGR encP2
  have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have hI := (snd encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hp2)
  have ha' := (snd (encPair encUnary encNat) encUnary).comp hp2
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        if q.1.1.1.isLeaf q.2 then
          (if histContains q.1.1.1 q.1.2.1.1 q.2 q.1.2.1.2 q.1.2.2 &&
              rawMatchesAFCCE q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.2 then
            q.1.1.1.scaledLeafPayoff q.2 q.1.2.1.1 else 0) -
          (if q.1.1.1.descendantOfInfoSetFast q.1.2.1.1 q.1.2.1.2 q.2 &&
              rawMatchesNode q.1.1.1 q.1.1.2 q.2 then
            q.1.1.1.scaledLeafPayoff q.2 q.1.2.1.1 else 0)
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqGR := hGR.comp hq1
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hqI := hI.comp hq1
    have hqa' := ha'.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hmem1 := computableInPolyTime_histContains.comp
      ((hqG.prod (hqi.prod hqv)).prod (hqI.prod hqa'))
    have hm1 := computableInPolyTime_rawMatchesAFCCE.comp
      (hqGR.prod ((hqi.prod hqI).prod hqv))
    have hdesc := computableInPolyTime_descendantOfInfoSetFast.comp
      (hqG.prod ((unary_to_binary.comp hqi).prod (hqI.prod hqv)))
    have hm2 := computableInPolyTime_rawMatchesNode.comp (hqGR.prod hqv)
    have hw := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    have ht1 := ComputableInPolyTime.ite (bool_and' hmem1 hm1) hw (const (0 : ℤ))
    have ht2 := ComputableInPolyTime.ite (bool_and' hdesc hm2) hw (const (0 : ℤ))
    exact (ComputableInPolyTime.ite hleaf (intBin_sub' ht1 ht2) (const (0 : ℤ))).of_enc_eq
      fun _ => rfl
  exact (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep)).of_enc_eq fun _ => rfl

private def afceRowOne (G : EFG) (S : List RawProfile) (i I a a' : ℕ) : LinearInequality :=
  ⟨S.map fun raw => afceDevCoeff G i I a a' raw, 0⟩

private def afceRowsA (G : EFG) (S : List RawProfile) (i I a : ℕ) : List LinearInequality :=
  (List.range (G.arityFast i I)).map fun a' => afceRowOne G S i I a a'

private def afceRowsI (G : EFG) (S : List RawProfile) (i I : ℕ) : List LinearInequality :=
  ((List.range (G.arityFast i I)).map fun a => afceRowsA G S i I a).flatten

private def afceRowsP (G : EFG) (S : List RawProfile) (i : ℕ) : List LinearInequality :=
  ((G.infoSetsDedup i).map fun I => afceRowsI G S i I).flatten

private theorem computableInPolyTime_afceRowOne :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        afceRowOne p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encEFG (encList encRawProfile))
        (encPair (encPair encUnary encNat) (encPair encUnary encUnary)))
      encLinearInequality := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encP2 := encPair (encPair encUnary encNat) (encPair encUnary encUnary)
  let encIn := encPair encGS encP2
  have hG := (fst encEFG (encList encRawProfile)).comp (fst encGS encP2)
  have hS := (snd encEFG (encList encRawProfile)).comp (fst encGS encP2)
  have hp2 := snd encGS encP2
  have hcell : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × ((ℕ × ℕ) × (ℕ × ℕ))) × RawProfile =>
        afceDevCoeff r.1.1.1 r.1.2.1.1 r.1.2.1.2 r.1.2.2.1 r.1.2.2.2 r.2)
      (encPair encIn encRawProfile) encIntBin :=
    polyTime_of_eq (computableInPolyTime_afceDevCoeff.comp
      (((hG.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)).prod
        (hp2.comp (fst encIn encRawProfile)))) fun _ => rfl
  exact polyTime_of_eq
    (encLinearInequality_mk_polyTime (mapWithInput hS hcell) (const (0 : ℤ))) fun _ => rfl

private theorem computableInPolyTime_afceRowsA :
    ComputableInPolyTime
      (fun p : ((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ =>
        afceRowsA p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encEFG (encList encRawProfile))
        (encPair encUnary encNat)) encUnary)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encA := encPair encGS encPI
  let encIn := encPair encA encUnary
  have hGS := (fst encGS encPI).comp (fst encA encUnary)
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hPI := (snd encGS encPI).comp (fst encA encUnary)
  have hi := (fst encUnary encNat).comp hPI
  have hI := (snd encUnary encNat).comp hPI
  have ha := snd encA encUnary
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI))
  have hstep : ComputableInPolyTime
      (fun q : (((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ) × ℕ =>
        afceRowOne q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair encIn encUnary) encLinearInequality :=
    polyTime_of_eq (computableInPolyTime_afceRowOne.comp
      ((hGS.comp (fst encIn encUnary)).prod
        ((hPI.comp (fst encIn encUnary)).prod
          ((ha.comp (fst encIn encUnary)).prod (snd encIn encUnary))))) fun _ => rfl
  exact polyTime_of_eq (mapWithInput (unary_range' har) hstep) fun _ => rfl

private theorem computableInPolyTime_afceRowsI :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) =>
        afceRowsI p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  have hG := (fst encEFG (encList encRawProfile)).comp (fst encGS encPI)
  have hi := (fst encUnary encNat).comp (snd encGS encPI)
  have hI := (snd encUnary encNat).comp (snd encGS encPI)
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI))
  exact polyTime_of_eq
    (flatMap_map_polyTime (unary_range' har) computableInPolyTime_afceRowsA) fun _ => rfl

private theorem computableInPolyTime_afceRowsP :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ => afceRowsP p.1.1 p.1.2 p.2)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encIn := encPair encGS encUnary
  have hGS := fst encGS encUnary
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hi := snd encGS encUnary
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × List RawProfile) × ℕ) × ℕ => afceRowsI q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encIn encNat) (encList encLinearInequality) :=
    polyTime_of_eq (computableInPolyTime_afceRowsI.comp
      ((hGS.comp (fst encIn encNat)).prod
        ((hi.comp (fst encIn encNat)).prod (snd encIn encNat)))) fun _ => rfl
  exact polyTime_of_eq (flatMap_map_polyTime hIS hstep) fun _ => rfl

private def afceDevRows (G : EFG) (S : List RawProfile) : List LinearInequality :=
  ((List.range G.numPlayers).map fun i => afceRowsP G S i).flatten

private theorem computableInPolyTime_afceDevRows :
    ComputableInPolyTime (fun p : EFG × List RawProfile => afceDevRows p.1 p.2)
      (encPair encEFG (encList encRawProfile)) (encList encLinearInequality) := by
  have hG := fst encEFG (encList encRawProfile)
  have hnp := encEFG_numPlayers_polyTime hG
  exact polyTime_of_eq (flatMap_map_polyTime (unary_range' hnp) computableInPolyTime_afceRowsP)
    fun _ => rfl

theorem computableInPolyTime_afceRows :
    ComputableInPolyTime (fun p : EFGInstance × List RawProfile => afceRows p.1 p.2)
      (encPair encEFGInstance (encList encRawProfile)) LPFeasibility.encSystem := by
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hdev : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile => afceDevRows p.1.game p.2)
      (encPair encEFGInstance (encList encRawProfile)) (encList encLinearInequality) :=
    polyTime_of_eq
      (computableInPolyTime_afceDevRows.comp ((encEFGInstance_game_polyTime hI).prod hS))
      fun _ => rfl
  exact polyTime_of_eq (listAppend_polyTime computableInPolyTime_baseRows hdev) fun _ => rfl

private def afcceRowOne (G : EFG) (S : List RawProfile) (i I a' : ℕ) : LinearInequality :=
  ⟨S.map fun raw => afcceDevCoeff G i I a' raw, 0⟩

private def afcceRowsI (G : EFG) (S : List RawProfile) (i I : ℕ) : List LinearInequality :=
  (List.range (G.arityFast i I)).map fun a' => afcceRowOne G S i I a'

private def afcceRowsP (G : EFG) (S : List RawProfile) (i : ℕ) : List LinearInequality :=
  ((G.infoSetsDedup i).map fun I => afcceRowsI G S i I).flatten

private theorem computableInPolyTime_afcceRowOne :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ((ℕ × ℕ) × ℕ) =>
        afcceRowOne p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile))
        (encPair (encPair encUnary encNat) encUnary))
      encLinearInequality := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encP2 := encPair (encPair encUnary encNat) encUnary
  let encIn := encPair encGS encP2
  have hG := (fst encEFG (encList encRawProfile)).comp (fst encGS encP2)
  have hS := (snd encEFG (encList encRawProfile)).comp (fst encGS encP2)
  have hp2 := snd encGS encP2
  have hcell : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × ((ℕ × ℕ) × ℕ)) × RawProfile =>
        afcceDevCoeff r.1.1.1 r.1.2.1.1 r.1.2.1.2 r.1.2.2 r.2)
      (encPair encIn encRawProfile) encIntBin :=
    polyTime_of_eq (computableInPolyTime_afcceDevCoeff.comp
      (((hG.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)).prod
        (hp2.comp (fst encIn encRawProfile)))) fun _ => rfl
  exact polyTime_of_eq
    (encLinearInequality_mk_polyTime (mapWithInput hS hcell) (const (0 : ℤ))) fun _ => rfl

private theorem computableInPolyTime_afcceRowsI :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) =>
        afcceRowsI p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encIn := encPair encGS encPI
  have hGS := fst encGS encPI
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hPI := snd encGS encPI
  have hi := (fst encUnary encNat).comp hPI
  have hI := (snd encUnary encNat).comp hPI
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ =>
        afcceRowOne q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encIn encUnary) encLinearInequality :=
    polyTime_of_eq (computableInPolyTime_afcceRowOne.comp
      ((hGS.comp (fst encIn encUnary)).prod
        ((hPI.comp (fst encIn encUnary)).prod (snd encIn encUnary)))) fun _ => rfl
  exact polyTime_of_eq (mapWithInput (unary_range' har) hstep) fun _ => rfl

private theorem computableInPolyTime_afcceRowsP :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ => afcceRowsP p.1.1 p.1.2 p.2)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encIn := encPair encGS encUnary
  have hGS := fst encGS encUnary
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hi := snd encGS encUnary
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × List RawProfile) × ℕ) × ℕ => afcceRowsI q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encIn encNat) (encList encLinearInequality) :=
    polyTime_of_eq (computableInPolyTime_afcceRowsI.comp
      ((hGS.comp (fst encIn encNat)).prod
        ((hi.comp (fst encIn encNat)).prod (snd encIn encNat)))) fun _ => rfl
  exact polyTime_of_eq (flatMap_map_polyTime hIS hstep) fun _ => rfl

private def afcceDevRows (G : EFG) (S : List RawProfile) : List LinearInequality :=
  ((List.range G.numPlayers).map fun i => afcceRowsP G S i).flatten

private theorem computableInPolyTime_afcceDevRows :
    ComputableInPolyTime (fun p : EFG × List RawProfile => afcceDevRows p.1 p.2)
      (encPair encEFG (encList encRawProfile)) (encList encLinearInequality) := by
  have hG := fst encEFG (encList encRawProfile)
  have hnp := encEFG_numPlayers_polyTime hG
  exact polyTime_of_eq (flatMap_map_polyTime (unary_range' hnp) computableInPolyTime_afcceRowsP)
    fun _ => rfl

theorem computableInPolyTime_afcceRows :
    ComputableInPolyTime (fun p : EFGInstance × List RawProfile => afcceRows p.1 p.2)
      (encPair encEFGInstance (encList encRawProfile)) LPFeasibility.encSystem := by
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hdev : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile => afcceDevRows p.1.game p.2)
      (encPair encEFGInstance (encList encRawProfile)) (encList encLinearInequality) :=
    polyTime_of_eq
      (computableInPolyTime_afcceDevRows.comp ((encEFGInstance_game_polyTime hI).prod hS))
      fun _ => rfl
  exact polyTime_of_eq (listAppend_polyTime computableInPolyTime_baseRows hdev) fun _ => rfl

/-! ### 5. `NP` Membership and `NP`-Completeness for AFCE and AFCCE -/

theorem attach_map_pureProfileToRaw_eq {G : EFG} (hG : G.Valid)
    (S : List G.PureProfile)
    (hS : ∀ r : Fin (S.map (pureProfileToRaw G)).length,
      rawProfileValid G (S.map (pureProfileToRaw G))[r.1] = true) :
    ((S.map (pureProfileToRaw G)).attach.map fun ⟨raw, hraw⟩ =>
      rawToPureProfile hG raw (by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
        exact hS ⟨k, hk⟩)) = S := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map]
  exact (rawToPureProfile_congr hG _ (rawProfileValid_pureProfileToRaw hG S[i]) (by simp)).trans
    (rawToPureProfile_pureProfileToRaw hG S[i])

private theorem rawSupport_witness_props {inst : EFGInstance} (hV : inst.Valid)
    (S : List inst.game.PureProfile)
    (hSlen : S.length ≤ inst.game.nodes.length * (inst.game.nodes.length + 1) + 1) :
    let Sraw := S.map (pureProfileToRaw inst.game)
    (∀ r : Fin Sraw.length, rawProfileValid inst.game Sraw[r.1] = true) ∧
    rawSupportGuard (inst, Sraw) = true ∧
    (encList encRawProfile Sraw).length ≤ supportWitnessPoly.eval (encEFGInstance inst).length := by
  intro Sraw
  have hSvalid : ∀ r : Fin Sraw.length, rawProfileValid inst.game Sraw[r.1] = true := fun r => by
    have hr : r.1 < S.length := by simpa [Sraw] using r.2
    simpa [Sraw, List.getElem_map] using rawProfileValid_pureProfileToRaw hV.1 S[r.1]
  refine ⟨hSvalid, ?_, ?_⟩
  · simp only [rawSupportGuard, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hV, by simpa [Sraw] using hSlen⟩, fun raw hraw => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
    exact hSvalid ⟨k, hk⟩
  · have hN : inst.game.nodes.length ≤ (encEFGInstance inst).length :=
      (nodes_length_le_length_encEFG inst.game).trans (encEFGInstance_game_length_le inst)
    exact length_encList_pureProfileToRaw_le_poly hV.1 S hSlen
      (Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right hN 1)) 1)

/-- **`NP` membership of `AFCEThreshold`**. -/
theorem AFCEThreshold_mem_NP : AFCEThreshold ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuard computableInPolyTime_afceRows supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuard, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (afceRows_mem_LPFeasibility_iff hguard.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1, (inst.hasAFCELPList_iff hguard.1.1.1).mpr
      ⟨_, by simpa using hguard.1.2, hlist⟩⟩
  · rintro inst ⟨hV, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasAFCELPList_iff hV.1).mp hmu
    obtain ⟨hSvalid, hguard, hlen⟩ := rawSupport_witness_props hV S hSlen
    refine ⟨S.map (pureProfileToRaw inst.game), hguard, ?_, hlen⟩
    rw [afceRows_mem_LPFeasibility_iff hV.1 hSvalid, attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
    exact hlist

/-- **`NP` membership of `AFCCEThreshold`**. -/
theorem AFCCEThreshold_mem_NP : AFCCEThreshold ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuard computableInPolyTime_afcceRows supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuard, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (afcceRows_mem_LPFeasibility_iff hguard.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1, (inst.hasAFCCELPList_iff hguard.1.1.1).mpr
      ⟨_, by simpa using hguard.1.2, hlist⟩⟩
  · rintro inst ⟨hV, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasAFCCELPList_iff hV.1).mp hmu
    obtain ⟨hSvalid, hguard, hlen⟩ := rawSupport_witness_props hV S hSlen
    refine ⟨S.map (pureProfileToRaw inst.game), hguard, ?_, hlen⟩
    rw [afcceRows_mem_LPFeasibility_iff hV.1 hSvalid, attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
    exact hlist

/-- **`NP` membership of `AFCEThresholdTwoPlayerNoChance`**. -/
theorem AFCEThresholdTwoPlayerNoChance_mem_NP :
    AFCEThresholdTwoPlayerNoChance ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuardTwoPlayerNoChance computableInPolyTime_afceRows
    supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuardTwoPlayerNoChance, rawSupportGuard, Bool.and_eq_true,
      EFGInstance.validBool_eq_true_iff, EFG.isTwoPlayerNoChanceBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.1.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (afceRows_mem_LPFeasibility_iff hguard.1.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1.1, hguard.2, (inst.hasAFCELPList_iff hguard.1.1.1.1).mpr
      ⟨_, by simpa using hguard.1.1.2, hlist⟩⟩
  · rintro inst ⟨hV, h2p, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasAFCELPList_iff hV.1).mp hmu
    obtain ⟨hSvalid, hguard, hlen⟩ := rawSupport_witness_props hV S hSlen
    refine ⟨S.map (pureProfileToRaw inst.game), ?_, ?_, hlen⟩
    · simp only [rawSupportGuardTwoPlayerNoChance, Bool.and_eq_true,
        EFG.isTwoPlayerNoChanceBool_eq_true_iff]
      exact ⟨hguard, h2p⟩
    · rw [afceRows_mem_LPFeasibility_iff hV.1 hSvalid,
      attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
      exact hlist

/-- **`NP` membership of `AFCCEThresholdTwoPlayerNoChance`**. -/
theorem AFCCEThresholdTwoPlayerNoChance_mem_NP :
    AFCCEThresholdTwoPlayerNoChance ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuardTwoPlayerNoChance computableInPolyTime_afcceRows
    supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuardTwoPlayerNoChance, rawSupportGuard, Bool.and_eq_true,
      EFGInstance.validBool_eq_true_iff, EFG.isTwoPlayerNoChanceBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.1.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (afcceRows_mem_LPFeasibility_iff hguard.1.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1.1, hguard.2, (inst.hasAFCCELPList_iff hguard.1.1.1.1).mpr
      ⟨_, by simpa using hguard.1.1.2, hlist⟩⟩
  · rintro inst ⟨hV, h2p, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasAFCCELPList_iff hV.1).mp hmu
    obtain ⟨hSvalid, hguard, hlen⟩ := rawSupport_witness_props hV S hSlen
    refine ⟨S.map (pureProfileToRaw inst.game), ?_, ?_, hlen⟩
    · simp only [rawSupportGuardTwoPlayerNoChance, Bool.and_eq_true,
        EFG.isTwoPlayerNoChanceBool_eq_true_iff]
      exact ⟨hguard, h2p⟩
    · rw [afcceRows_mem_LPFeasibility_iff hV.1 hSvalid,
      attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
      exact hlist

/-- **`NP`-completeness of `AFCEThreshold`** (AFCE part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem AFCEThreshold_npComplete : NPComplete encEFGInstance AFCEThreshold :=
  ⟨AFCEThreshold_mem_NP, AFCEThreshold_npHard⟩

/-- **`NP`-completeness of `AFCCEThreshold`** (AFCCE part of Theorem 2 /
`theo:Correlated-NPCom`). -/
theorem AFCCEThreshold_npComplete : NPComplete encEFGInstance AFCCEThreshold :=
  ⟨AFCCEThreshold_mem_NP, AFCCEThreshold_npHard⟩

/-- **`NP`-completeness of `AFCEThresholdTwoPlayerNoChance`** (part of Proposition 2 /
`prop:AFCE`). -/
theorem AFCEThresholdTwoPlayerNoChance_npComplete :
    NPComplete encEFGInstance AFCEThresholdTwoPlayerNoChance :=
  ⟨AFCEThresholdTwoPlayerNoChance_mem_NP, AFCEThresholdTwoPlayerNoChance_npHard⟩

/-- **`NP`-completeness of `AFCCEThresholdTwoPlayerNoChance`** (part of Proposition 2 /
`prop:AFCE`). -/
theorem AFCCEThresholdTwoPlayerNoChance_npComplete :
    NPComplete encEFGInstance AFCCEThresholdTwoPlayerNoChance :=
  ⟨AFCCEThresholdTwoPlayerNoChance_mem_NP, AFCCEThresholdTwoPlayerNoChance_npHard⟩

/-- Characterization of `rawSupportGuard`. -/
theorem rawSupportGuard_eq (p : EFGInstance × List RawProfile) :
    rawSupportGuard p =
      (p.1.validBool &&
       decide (p.2.length ≤ p.1.game.nodes.length * (p.1.game.nodes.length + 1) + 1) &&
       p.2.all (rawProfileValid p.1.game)) := rfl

/-- Characterization of `linIneqSat`. -/
theorem linIneqSat_iff (x : ℕ → ℝ) (c : LinearInequality) :
    linIneqSat x c ↔
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := Iff.rfl

end Papers.arxiv_2507_11509
