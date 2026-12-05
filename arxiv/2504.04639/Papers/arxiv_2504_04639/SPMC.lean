module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Complexity
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Search Promise Minor Condition Problems and Log-Space Equivalence (`th:spcsp_to_spmc`)

This module formalizes the encodings of minor conditions and polymorphism assignments, the search
promise minor condition problem `sPMC_N(M, N)`, and the log-space equivalence with left-infinite
search PCSPs (`arXiv:2504.04639`, Sections 2, 4, and 7):

- Base-`b` tuple encoding/decoding (`encodeTuple`, `decodeTuple`).
- Canonical bitstring encoding `encMinorCondition h : MinorCondition h ↪ List Bool`, assignment
  encoding `encMinorAssign`, polymorphism element encoding `encPolElem`, and `sPMC` / `sPMCPol`.
- Log-space reduction along partial minion homomorphisms (`logspace_sPMC_of_partialHom`).
- **Theorem `th:spcsp_to_spmc`** (`logspace_sPMC_to_sPCSP`, `logspace_sPCSP_to_sPMC`,
  `logspaceEquiv_sPMC_sPCSP`, `main.tex:1142-1176`): for any minion `M`, arity bound `N`, and
  finite template `(A, B)` with `M → Pol(A, B)`, `sPMC_N(M, Pol(A, B))` reduces in log-space to
  `sPCSP(F_M(A), B)`, and when `N ≥ |A|` and `N ≥ |R^A|` for every relation `R`, the two problems
  are log-space equivalent.
- **Proposition `prop:PMC_reduction_warm-up`** (`logspaceEquiv_sPCSPRelax_sPMC`,
  `main.tex:564-567`): when `Q ∈ {AIP, BLP, BLP+AIP}` solves `PCSP(A, B)`, the rounding problem
  `sPCSP_Q(A, B)` is log-space equivalent to `sPMC_N(M_Q, Pol(A, B))`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Log-Space Frame Splitting Helper -/

/-- Splitting an arbitrary raw bitstring into its framed segments is computable in logarithmic
space (via the 3-state transducer `framesT`). -/
theorem logspace_frames : ComputableInLogSpace frames encBits (encList encBits) :=
  framesT.computableInLogSpace fun w => (framesT_run w).symm

/-! ### Base-`b` Tuple Encoding (`Fin n → Fin b` ↔ `Fin (b ^ n)`) -/

/-- Decode a natural number `c` in base `b > 0` into a tuple `Fin n → Fin b` (least significant
digit first). -/
@[expose] def decodeTuple (b : ℕ) (hb : 0 < b) (n : ℕ) (c : ℕ) : Fin n → Fin b :=
  fun i => ⟨(c / b ^ i.val) % b, Nat.mod_lt _ hb⟩

/-- Encode a tuple `Fin n → Fin b` as a natural number in base `b` (least significant digit
first). -/
@[expose] def encodeTuple (b : ℕ) : ∀ {n : ℕ}, (Fin n → Fin b) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).val + b * encodeTuple b (fun i => f i.succ)

theorem encodeTuple_lt (b : ℕ) : ∀ {n : ℕ} (f : Fin n → Fin b), encodeTuple b f < b ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, f => by
    have h0 : (f 0).val < b := (f 0).isLt
    have ih : encodeTuple b (fun i => f i.succ) < b ^ n := encodeTuple_lt b _
    rw [encodeTuple, pow_succ']
    nlinarith

theorem decodeTuple_encodeTuple (b : ℕ) (hb : 0 < b) :
    ∀ {n : ℕ} (f : Fin n → Fin b), decodeTuple b hb n (encodeTuple b f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | n + 1, f => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [decodeTuple, encodeTuple, Fin.val_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · apply Fin.ext
      simp only [decodeTuple, encodeTuple, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (f 0).isLt, zero_add]
      exact congrArg Fin.val (congrFun (decodeTuple_encodeTuple b hb (fun k => f k.succ)) j)

theorem encodeTuple_decodeTuple (b : ℕ) (hb : 0 < b) :
    ∀ {n c : ℕ}, c < b ^ n → encodeTuple b (decodeTuple b hb n c) = c
  | 0, c, hc => by simp only [pow_zero] at hc; simp [encodeTuple]; omega
  | n + 1, c, hc => by
    rw [encodeTuple]
    have h0 : (decodeTuple b hb (n + 1) c 0).val = c % b := by
      simp [decodeTuple]
    have hsucc : (fun i : Fin n => decodeTuple b hb (n + 1) c i.succ) =
        decodeTuple b hb n (c / b) := by
      funext i
      apply Fin.ext
      simp [decodeTuple, pow_succ', Nat.div_div_eq_div_mul]
    have hdiv : c / b < b ^ n := by
      rw [pow_succ'] at hc
      exact Nat.div_lt_of_lt_mul hc
    rw [h0, hsucc, encodeTuple_decodeTuple b hb hdiv, Nat.mod_add_div]

/-! ### Canonical Encoding of Minor Conditions and `sPMC` -/

/-- Raw representation of `Φ : MinorCondition h`: list of positive variable arities paired with
the list of equations `((lhs, rhs), map_values)`. -/
def minorConditionToRaw {h : ℕ+} (Φ : MinorCondition h) :
    List ℕ × List ((ℕ × ℕ) × List ℕ) :=
  ((List.finRange Φ.numVars).map fun i => (Φ.varAr i).val.val,
   Φ.eqns.map fun e =>
     ((e.lhs.val, e.rhs.val),
      (List.finRange (Φ.varAr e.rhs).val).map fun r => (e.map r).val))

/-- First projection of `minorConditionToRaw Φ`. -/
theorem minorConditionToRaw_fst {h : ℕ+} (Φ : MinorCondition h) :
    (minorConditionToRaw Φ).1 = (List.finRange Φ.numVars).map fun i => (Φ.varAr i).val.val := by
  rfl

/-- Second projection of `minorConditionToRaw Φ`. -/
theorem minorConditionToRaw_snd {h : ℕ+} (Φ : MinorCondition h) :
    (minorConditionToRaw Φ).2 = Φ.eqns.map fun e =>
      ((e.lhs.val, e.rhs.val),
       (List.finRange (Φ.varAr e.rhs).val).map fun r => (e.map r).val) := by
  rfl

private theorem minorConditionToRaw_injective {h : ℕ+} :
    Function.Injective (minorConditionToRaw (h := h)) := by
  rintro ⟨n₁, ar₁, eq₁⟩ ⟨n₂, ar₂, eq₂⟩ heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  unfold minorConditionToRaw at h1 h2
  dsimp only at h1 h2
  have hn : n₁ = n₂ := by
    have := congrArg List.length h1
    simpa using this
  subst hn
  have har : ar₁ = ar₂ := by
    funext i
    apply Subtype.ext
    apply PNat.eq
    have hi := (List.ext_getElem_iff.mp h1).2 i.val (by simp [i.isLt]) (by simp [i.isLt])
    simpa using hi
  subst har
  congr 1
  have hlen : eq₁.length = eq₂.length := by
    have := congrArg List.length h2
    simpa using this
  refine List.ext_getElem hlen fun k hk1 hk2 => ?_
  have hk := (List.ext_getElem_iff.mp h2).2 k (by simp [hk1]) (by simp [hk2])
  simp only [List.getElem_map] at hk
  rcases h1k : eq₁[k] with ⟨l₁, r₁, m₁⟩
  rcases h2k : eq₂[k] with ⟨l₂, r₂, m₂⟩
  rw [h1k, h2k] at hk
  have hl : l₁ = l₂ := Fin.ext (congrArg (fun p => p.1.1) hk)
  have hr : r₁ = r₂ := Fin.ext (congrArg (fun p => p.1.2) hk)
  subst hl; subst hr
  congr 1
  funext j
  apply Fin.ext
  have hm := congrArg Prod.snd hk
  have hj := (List.ext_getElem_iff.mp hm).2 j.val (by simp [j.isLt]) (by simp [j.isLt])
  simpa using hj

/-- Bitstring encoding of raw minor condition data: arities and minor-map entries in unary
(each `≤ h`, a fixed constant) and variable indices in binary. -/
@[expose] def encMinorConditionRaw :
    List ℕ × List ((ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList (encPair (encPair encNat encNat) (encList encUnary)))

/-- Canonical bitstring encoding of closed minor conditions of arity bounded by `h`. -/
def encMinorCondition (h : ℕ+) : MinorCondition h ↪ List Bool :=
  ⟨fun Φ => encMinorConditionRaw (minorConditionToRaw Φ),
   fun _ _ heq => minorConditionToRaw_injective (encMinorConditionRaw.injective heq)⟩

/-- Unfolding lemma for `encMinorCondition`. -/
theorem encMinorCondition_apply (h : ℕ+) (Φ : MinorCondition h) :
    encMinorCondition h Φ = encMinorConditionRaw (minorConditionToRaw Φ) := by rfl

/-- Canonical bitstring encoding of a satisfying assignment `a : MinorAssignment Φ N` given an
element encoding `encElem` on `N` up to arity `h`. -/
@[expose] def encMinorAssign {h : ℕ+} {N : Minion}
    (encElem : ∀ {n : ℕ+}, n ≤ h → N.Elem n ↪ List Bool) {Φ : MinorCondition h}
    (a : MinorAssignment Φ N) : List Bool :=
  encList encBits ((List.finRange Φ.numVars).map fun i => encElem (Φ.varAr i).2 (a.val i))

theorem frames_encMinorAssign {h : ℕ+} {N : Minion}
    (encElem : ∀ {n : ℕ+}, n ≤ h → N.Elem n ↪ List Bool) {Φ : MinorCondition h}
    (a : MinorAssignment Φ N) :
    frames (encMinorAssign encElem a) =
      (List.finRange Φ.numVars).map fun i => encElem (Φ.varAr i).2 (a.val i) := by
  rw [encMinorAssign, frames_encList, List.map_map]; rfl

/-- The search promise minor condition problem `sPMC_h(M, N)` (`main.tex:457-460`, `1145`):
given a minor condition `Φ` of arity `≤ h` promised to be satisfiable in `M`, output the encoding
of a satisfying assignment of `Φ` in `N`. -/
@[expose] def sPMC {h : ℕ+} (M N : Minion)
    (encElem : ∀ {n : ℕ+}, n ≤ h → N.Elem n ↪ List Bool) :
    PromiseSearchProblem (MinorCondition h) where
  Promise Φ := Φ.Satisfiable M
  Sol Φ w := ∃ a : MinorAssignment Φ N, w = encMinorAssign encElem a

/-- Canonical bitstring encoding of an `n`-ary polymorphism `f ∈ Pol(A, B)(n)` as its value table
in lexicographic base-`|A|` order (`encList encNat`). -/
def encPolElem {sig : RelSig} (A B : FinRelStruct sig) {n : ℕ+} :
    (polMinion A.toRelStruct B.toRelStruct).Elem n ↪ List Bool :=
  ⟨fun f =>
    if hA : 0 < A.size then
      encList encNat ((List.range (A.size ^ (n : ℕ))).map fun c =>
        (f.toFun (decodeTuple A.size hA n c) : Fin B.size).val)
    else [],
   by
    intro f g hfg
    by_cases hA : 0 < A.size
    · simp only [hA, ↓reduceDIte] at hfg
      have hlist := (encList encNat).injective hfg
      apply RelHom.ext
      funext (τ : Fin n → Fin A.size)
      apply Fin.ext
      let c := encodeTuple A.size τ
      have hc : c < A.size ^ (n : ℕ) := encodeTuple_lt A.size τ
      have hget := (List.ext_getElem_iff.mp hlist).2 c (by simp [hc]) (by simp [hc])
      simp only [List.getElem_map, List.getElem_range] at hget
      have hdec : decodeTuple A.size hA n c = τ := decodeTuple_encodeTuple A.size hA τ
      simpa only [hdec] using hget
    · apply RelHom.ext
      funext (τ : Fin n → Fin A.size)
      have hlt := (τ ⟨0, n.pos⟩).isLt
      omega⟩

/-- Unfolding lemma for `encPolElem` when `0 < A.size`. -/
theorem encPolElem_pos {sig : RelSig} (A B : FinRelStruct sig) {n : ℕ+} (hA : 0 < A.size)
    (f : (polMinion A.toRelStruct B.toRelStruct).Elem n) :
    encPolElem A B f = encList encNat ((List.range (A.size ^ (n : ℕ))).map fun c =>
      (f.toFun (decodeTuple A.size hA n c) : Fin B.size).val) := by
  change (if h : 0 < A.size then _ else _) = _
  simp only [hA, ↓reduceDIte]

/-- Unfolding lemma for `encPolElem` when `A.size = 0`. -/
theorem encPolElem_zero {sig : RelSig} (A B : FinRelStruct sig) {n : ℕ+} (hA : A.size = 0)
    (f : (polMinion A.toRelStruct B.toRelStruct).Elem n) :
    encPolElem A B f = [] := by
  change (if h : 0 < A.size then _ else _) = _
  have hnot : ¬ 0 < A.size := by omega
  simp only [hnot, ↓reduceDIte]

/-- Shorthand for `sPMC_h(M, Pol(A, B))` with canonical polymorphism value-table encoding. -/
abbrev sPMCPol {sig : RelSig} {h : ℕ+} (M : Minion) (A B : FinRelStruct sig) :
    PromiseSearchProblem (MinorCondition h) :=
  sPMC (h := h) M (polMinion A.toRelStruct B.toRelStruct) (fun _ => encPolElem A B)

/-! ### Log-Space Reduction Along a Partial Minion Homomorphism -/

private def lookupAssocBits (tbl : List (List Bool × List Bool)) (key : List Bool) : List Bool :=
  match tbl with
  | [] => []
  | (k, v) :: rest => if key = k then v else lookupAssocBits rest key

private theorem lookupAssocBits_mem {tbl : List (List Bool × List Bool)}
    (hnodup : ∀ p₁ ∈ tbl, ∀ p₂ ∈ tbl, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    {k v : List Bool} (hkv : (k, v) ∈ tbl) :
    lookupAssocBits tbl k = v := by
  induction tbl with
  | nil => cases hkv
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [lookupAssocBits]
    by_cases heq : k = k₀
    · subst heq
      simp only [↓reduceIte]
      exact hnodup (k, v₀) List.mem_cons_self (k, v) hkv rfl
    · simp only [heq, ↓reduceIte]
      have htl : (k, v) ∈ tl := by
        rcases List.mem_cons.mp hkv with h | h
        · exact (heq (congrArg Prod.fst h)).elim
        · exact h
      exact ih (fun p₁ h₁ p₂ h₂ =>
        hnodup p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)) htl

private theorem logspace_lookupAssocBits (tbl : List (List Bool × List Bool)) :
    ComputableInLogSpace (lookupAssocBits tbl) encBits encBits := by
  induction tbl with
  | nil => exact ComputableInLogSpace.const []
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    have heq : ComputableInLogSpace (fun key : List Bool => decide (key = k₀)) encBits encBool :=
      logspace_bitsEq.comp' (ComputableInLogSpace.pair .id (ComputableInLogSpace.const k₀))
    exact (ComputableInLogSpace.ite_decide heq (ComputableInLogSpace.const v₀) ih).congr_fun
      fun key => by simp [lookupAssocBits]

/-- Any partial minion homomorphism `F : N₂ ⇀^h N₁` from a locally finite minion `N₂` yields a
log-space reduction from `sPMC_h(M, N₁)` to `sPMC_h(M, N₂)` (`main.tex:1201-1202`). -/
theorem logspace_sPMC_of_partialHom {h : ℕ+} {M N₁ N₂ : Minion}
    (hN₂fin : N₂.IsLocallyFinite)
    (enc₁ : ∀ {n : ℕ+}, n ≤ h → N₁.Elem n ↪ List Bool)
    (enc₂ : ∀ {n : ℕ+}, n ≤ h → N₂.Elem n ↪ List Bool)
    (F : PartialMinionHom N₂ N₁ h) :
    LogSpacePromiseSearchRed (encMinorCondition h) (encMinorCondition h)
      (sPMC (h := h) M N₁ enc₁) (sPMC (h := h) M N₂ enc₂) := by
  -- For each `n ≤ h`, tabulate `enc₂ e ↦ enc₁ (F e)` over the finite set `N₂.Elem n`.
  let tableOfAr (ar : ℕ) : List (List Bool × List Bool) :=
    if har : 0 < ar ∧ ar ≤ (h : ℕ) then
      let n : ℕ+ := ⟨ar, har.1⟩
      let hn : n ≤ h := har.2
      let _ : Fintype (N₂.Elem n) := @Fintype.ofFinite _ (hN₂fin n)
      Finset.univ.toList.map fun e => (enc₂ hn e, enc₁ hn (F.toFun hn e))
    else []
  have htable_lookup : ∀ {n : ℕ+} (hn : n ≤ h) (e : N₂.Elem n),
      lookupAssocBits (tableOfAr n.val) (enc₂ hn e) = enc₁ hn (F.toFun hn e) := by
    intro n hn e
    have har : 0 < n.val ∧ n.val ≤ (h : ℕ) := ⟨n.pos, hn⟩
    dsimp only [tableOfAr]
    rw [dite_eq_left_of_eq_true (eq_true har)]
    apply lookupAssocBits_mem
    · intro p₁ hp₁ p₂ hp₂ hfst
      change p₁ ∈ List.map _ _ at hp₁
      change p₂ ∈ List.map _ _ at hp₂
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨e₁, rfl⟩ := hp₁
      obtain ⟨e₂, rfl⟩ := hp₂
      have he : e₁ = e₂ := (enc₂ hn).injective hfst
      rw [he]
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨e, rfl⟩
  let mapOne (p : ℕ × List Bool) : List Bool := lookupAssocBits (tableOfAr (min p.1 h)) p.2
  have hmapOne : ComputableInLogSpace mapOne (encPair encUnary encBits) encBits := by
    have hcase : ∀ k : ℕ, k ≤ (h : ℕ) →
        ComputableInLogSpace (fun p : ℕ × List Bool => lookupAssocBits (tableOfAr k) p.2)
          (encPair encUnary encBits) encBits := fun k _ =>
      (logspace_lookupAssocBits (tableOfAr k)).comp (ComputableInLogSpace.snd encUnary encBits)
    -- Induction on `m ≤ h` via `unaryLeConst`.
    have hrec : ∀ m : ℕ, m ≤ (h : ℕ) →
        ComputableInLogSpace (fun p : ℕ × List Bool => lookupAssocBits (tableOfAr (min p.1 m)) p.2)
          (encPair encUnary encBits) encBits := by
      intro m hm
      induction m with
      | zero => simpa using hcase 0 (Nat.zero_le _)
      | succ m ih =>
        have hle : ComputableInLogSpace (fun p : ℕ × List Bool => decide (p.1 ≤ m))
            (encPair encUnary encBits) encBool :=
          ComputableInLogSpace.unaryLeConst m (ComputableInLogSpace.fst encUnary encBits)
        refine (ComputableInLogSpace.ite hle (ih (by omega)) (hcase (m + 1) hm)).congr_fun
          fun p => ?_
        by_cases hpm : p.1 ≤ m
        · simp [hpm, Nat.min_eq_left (Nat.le_succ_of_le hpm)]
        · have hgt : m + 1 ≤ p.1 := by omega
          simp [hpm, Nat.min_eq_right hgt]
    exact hrec h le_rfl
  let g (x : MinorCondition h × List Bool) : List Bool :=
    let arList := (minorConditionToRaw x.1).1
    let ws := frames x.2
    encList encBits ((List.range arList.length).map fun i =>
      mapOne (arList[i]?.getD 0, ws[i]?.getD []))
  have hg : ComputableInLogSpace g (encPair (encMinorCondition h) encBits) encBits := by
    have hraw : ComputableInLogSpace
        (fun x : MinorCondition h × List Bool => minorConditionToRaw x.1)
        (encPair (encMinorCondition h) encBits) encMinorConditionRaw :=
      (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply h Φ).symm).comp
        (ComputableInLogSpace.fst _ _)
    have harList : ComputableInLogSpace
        (fun x : MinorCondition h × List Bool => (minorConditionToRaw x.1).1)
        (encPair (encMinorCondition h) encBits) (encList encUnary) :=
      ComputableInLogSpace.fst' hraw
    have hlen : ComputableInLogSpace
        (fun x : MinorCondition h × List Bool => (minorConditionToRaw x.1).1.length)
        (encPair (encMinorCondition h) encBits) encUnary :=
      ComputableInLogSpace.listLength.comp' harList
    have hws : ComputableInLogSpace
        (fun x : MinorCondition h × List Bool => frames x.2)
        (encPair (encMinorCondition h) encBits) (encList encBits) :=
      logspace_frames.comp (ComputableInLogSpace.snd _ _)
    have hbody : ComputableInLogSpace
        (fun q : (MinorCondition h × List Bool) × ℕ =>
          mapOne (((minorConditionToRaw q.1.1).1)[q.2]?.getD 0, (frames q.1.2)[q.2]?.getD []))
        (encPair (encPair (encMinorCondition h) encBits) encUnary) encBits := by
      have hx := ComputableInLogSpace.fst (encPair (encMinorCondition h) encBits) encUnary
      have hi := ComputableInLogSpace.snd (encPair (encMinorCondition h) encBits) encUnary
      have ha : ComputableInLogSpace
          (fun q : (MinorCondition h × List Bool) × ℕ =>
            ((minorConditionToRaw q.1.1).1)[q.2]?.getD 0)
          (encPair (encPair (encMinorCondition h) encBits) encUnary) encUnary :=
        (ComputableInLogSpace.optionGetD 0).comp
          (ComputableInLogSpace.getElem?' (harList.comp hx) hi)
      have hb : ComputableInLogSpace
          (fun q : (MinorCondition h × List Bool) × ℕ => (frames q.1.2)[q.2]?.getD [])
          (encPair (encPair (encMinorCondition h) encBits) encUnary) encBits :=
        (ComputableInLogSpace.optionGetD []).comp
          (ComputableInLogSpace.getElem?' (hws.comp hx) hi)
      exact hmapOne.comp (ha.pair hb)
    exact (logspace_map_range hlen hbody).encoding_comp
  refine ⟨id, g, .id, hg, fun _ h => h, fun Φ w _ hw => ?_⟩
  obtain ⟨a, rfl⟩ := hw
  let a' : MinorAssignment Φ N₁ :=
    { val := fun i => F.toFun (Φ.varAr i).2 (a.val i)
      sat := fun e he => by
        rw [a.sat e he, F.map_minor (Φ.varAr e.rhs).2 (Φ.varAr e.lhs).2] }
  refine ⟨a', ?_⟩
  change encList encBits _ = encList encBits _
  congr 1
  have hlen : (minorConditionToRaw Φ).1.length = Φ.numVars := by
    rw [minorConditionToRaw_fst]; simp
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  have hi : i < Φ.numVars := by simpa [hlen] using hi1
  simp only [List.getElem_map, List.getElem_range]
  have hfin : (List.finRange Φ.numVars)[i]'(by simpa using hi2) = ⟨i, hi⟩ := by simp
  have hrhs : enc₁ (Φ.varAr ((List.finRange Φ.numVars)[i]'(by simpa using hi2))).2
      (a'.val ((List.finRange Φ.numVars)[i]'(by simpa using hi2))) =
      enc₁ (Φ.varAr ⟨i, hi⟩).2 (a'.val ⟨i, hi⟩) :=
    congrArg (fun x : Fin Φ.numVars => enc₁ (Φ.varAr x).2 (a'.val x)) hfin
  rw [hrhs]
  have har_get : (minorConditionToRaw Φ).1[i]? = some (Φ.varAr ⟨i, hi⟩).1.val := by
    rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [hi])]
    simp
  have hws_get : (frames (encMinorAssign enc₂ a))[i]? =
      some (enc₂ (Φ.varAr ⟨i, hi⟩).2 (a.val ⟨i, hi⟩)) := by
    rw [encMinorAssign, frames_encList, List.getElem?_eq_getElem (by simp [hi])]
    simp
  simp only [mapOne, har_get, hws_get, Option.getD_some]
  have hmin : min (Φ.varAr ⟨i, hi⟩).1.val (h : ℕ) = (Φ.varAr ⟨i, hi⟩).1.val :=
    Nat.min_eq_left (Φ.varAr ⟨i, hi⟩).2
  rw [hmin]
  exact htable_lookup (Φ.varAr ⟨i, hi⟩).2 (a.val ⟨i, hi⟩)

/-! ### Theorem `th:spcsp_to_spmc`, Direction 1: `sPMC_N(M, Pol(A, B)) ≤_L sPCSP(F_M(A), B)` -/

section SPMCtoSPCSP

variable {sig : RelSig} (N : ℕ+) (A : FinRelStruct sig)

private def sPMCVertBlock (N : ℕ+) {sig : RelSig} (A : FinRelStruct sig) : ℕ :=
  A.size ^ (N : ℕ)

private def sPMCEqMatchRaw (N : ℕ+) {sig : RelSig} (A : FinRelStruct sig)
    (arList : List ℕ) (eqns : List ((ℕ × ℕ) × List ℕ)) (u v : ℕ) : Bool :=
  let K := sPMCVertBlock N A
  let iu := u / K
  let cu := u % K
  let iv := v / K
  let cv := v % K
  let aru := arList[iu]?.getD 0
  let arv := arList[iv]?.getD 0
  decide (cu < A.size ^ aru) && decide (cv < A.size ^ arv) &&
  eqns.any fun e =>
    decide (e.1.1 = iu) && decide (e.1.2 = iv) &&
    (List.range arv).all fun r =>
      decide ((cv / A.size ^ r) % A.size = (cu / A.size ^ (e.2[r]?.getD 0)) % A.size)

private def sPMCAdjRaw (N : ℕ+) {sig : RelSig} (A : FinRelStruct sig)
    (arList : List ℕ) (eqns : List ((ℕ × ℕ) × List ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) &&
    (sPMCEqMatchRaw N A arList eqns u v || sPMCEqMatchRaw N A arList eqns v u)

private theorem sPMCAdjRaw_symm (arList : List ℕ) (eqns : List ((ℕ × ℕ) × List ℕ)) (u v : ℕ) :
    sPMCAdjRaw N A arList eqns u v = sPMCAdjRaw N A arList eqns v u := by
  simp only [sPMCAdjRaw, ne_comm, Bool.or_comm]

private theorem sPMCAdjRaw_loopless (arList : List ℕ) (eqns : List ((ℕ × ℕ) × List ℕ)) (u : ℕ) :
    sPMCAdjRaw N A arList eqns u u = false := by
  simp [sPMCAdjRaw]

private def sPMCUstconInst (Φ : MinorCondition N)
    (s t : Fin (Φ.numVars * sPMCVertBlock N A)) : USTCONInstance where
  n := Φ.numVars * sPMCVertBlock N A
  adj a b := sPMCAdjRaw N A (minorConditionToRaw Φ).1 (minorConditionToRaw Φ).2 a.val b.val
  symm a b := sPMCAdjRaw_symm N A _ _ a.val b.val
  loopless a := sPMCAdjRaw_loopless N A _ _ a.val
  s := s
  t := t

private noncomputable def sPMCConn (Φ : MinorCondition N) (u v : ℕ) : Bool :=
  let n := Φ.numVars * sPMCVertBlock N A
  if h : u < n ∧ v < n then
    @decide (sPMCUstconInst N A Φ ⟨u, h.1⟩ ⟨v, h.2⟩ ∈ USTCON) (Classical.propDecidable _)
  else false

private noncomputable def sPMCRep (Φ : MinorCondition N) (u : ℕ) : ℕ :=
  findMinRange (Φ.numVars * sPMCVertBlock N A) (fun v => sPMCConn N A Φ u v)

private theorem sPMCConn_eq_true_iff (Φ : MinorCondition N)
    {u v : ℕ} (hu : u < Φ.numVars * sPMCVertBlock N A)
    (hv : v < Φ.numVars * sPMCVertBlock N A) :
    sPMCConn N A Φ u v = true ↔
      (sPMCUstconInst N A Φ ⟨u, hu⟩ ⟨v, hv⟩).graph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [sPMCConn, hu, hv, and_self, ↓reduceDIte, decide_eq_true_eq]
  exact Iff.rfl

private theorem sPMCConn_refl (Φ : MinorCondition N) {u : ℕ}
    (hu : u < Φ.numVars * sPMCVertBlock N A) :
    sPMCConn N A Φ u u = true :=
  (sPMCConn_eq_true_iff N A Φ hu hu).mpr (SimpleGraph.Reachable.refl _)

private theorem sPMCRep_lt (Φ : MinorCondition N) {u : ℕ}
    (hu : u < Φ.numVars * sPMCVertBlock N A) :
    sPMCRep N A Φ u < Φ.numVars * sPMCVertBlock N A :=
  (findMinRange_spec ⟨u, hu, sPMCConn_refl N A Φ hu⟩).1

private theorem sPMCRep_conn (Φ : MinorCondition N) {u : ℕ}
    (hu : u < Φ.numVars * sPMCVertBlock N A) :
    sPMCConn N A Φ u (sPMCRep N A Φ u) = true :=
  (findMinRange_spec ⟨u, hu, sPMCConn_refl N A Φ hu⟩).2.1

private theorem sPMCRep_eq_of_conn (Φ : MinorCondition N) {u v : ℕ}
    (hu : u < Φ.numVars * sPMCVertBlock N A) (hv : v < Φ.numVars * sPMCVertBlock N A)
    (hconn : sPMCConn N A Φ u v = true) :
    sPMCRep N A Φ u = sPMCRep N A Φ v := by
  have huv : (sPMCUstconInst N A Φ ⟨u, hu⟩ ⟨v, hv⟩).graph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    (sPMCConn_eq_true_iff N A Φ hu hv).mp hconn
  have hfun : (fun w => sPMCConn N A Φ u w) = (fun w => sPMCConn N A Φ v w) := by
    funext w
    by_cases hw : w < Φ.numVars * sPMCVertBlock N A
    · apply Bool.eq_iff_iff.mpr
      rw [sPMCConn_eq_true_iff N A Φ hu hw, sPMCConn_eq_true_iff N A Φ hv hw]
      exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩
    · simp [sPMCConn, hw]
  simp only [sPMCRep, hfun]

private def composeTupleCode (R : sig.Sym) (ar : ℕ) (σCode : ℕ) (j : Fin (sig.ar R)) : ℕ :=
  if hR : 0 < (A.rels R).length then
    encodeTuple A.size (fun k : Fin ar =>
      (A.rels R)[(decodeTuple (A.rels R).length hR ar σCode k).val] j)
  else 0

private theorem composeTupleCode_lt (R : sig.Sym) (ar : ℕ) (σCode : ℕ) (j : Fin (sig.ar R))
    (hA : 0 < A.size) :
    composeTupleCode A R ar σCode j < A.size ^ ar := by
  unfold composeTupleCode
  split_ifs with hR
  · exact encodeTuple_lt A.size _
  · exact pow_pos hA ar

private noncomputable def sPMCStruct (Φ : MinorCondition N) (hA : 0 < A.size) :
    FinRelStruct sig where
  size := Φ.numVars * sPMCVertBlock N A
  rels R :=
    if hR : 0 < (A.rels R).length then
      (List.finRange Φ.numVars).flatMap fun i =>
        (List.range ((A.rels R).length ^ (Φ.varAr i).1.val)).map fun σCode =>
          fun j : Fin (sig.ar R) =>
            let code := composeTupleCode A R (Φ.varAr i).1.val σCode j
            have hcode : code < sPMCVertBlock N A :=
              (composeTupleCode_lt A R _ σCode j hA).trans_le
                (Nat.pow_le_pow_right hA (Φ.varAr i).2)
            have hu : i.val * sPMCVertBlock N A + code < Φ.numVars * sPMCVertBlock N A := by
              have hle : i.val + 1 ≤ Φ.numVars := i.isLt
              have hmul : (i.val + 1) * sPMCVertBlock N A ≤ Φ.numVars * sPMCVertBlock N A :=
                Nat.mul_le_mul_right _ hle
              rw [Nat.add_mul, one_mul] at hmul
              omega
            ⟨sPMCRep N A Φ (i.val * sPMCVertBlock N A + code),
              sPMCRep_lt N A Φ hu⟩
    else []

private theorem logspace_sPMCEqMatchRaw (hA : 0 < A.size) :
    ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        sPMCEqMatchRaw N A (minorConditionToRaw q.1).1 (minorConditionToRaw q.1).2 q.2.1 q.2.2)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encBool := by
  let K := sPMCVertBlock N A
  have hKpos : 0 < K := pow_pos hA N
  have hraw : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => minorConditionToRaw q.1)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encMinorConditionRaw :=
    (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm).comp
      (ComputableInLogSpace.fst _ _)
  have harList : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => (minorConditionToRaw q.1).1)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) (encList encUnary) :=
    ComputableInLogSpace.fst' hraw
  have heqns : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => (minorConditionToRaw q.1).2)
      (encPair (encMinorCondition N) (encPair encUnary encUnary))
      (encList (encPair (encPair encNat encNat) (encList encUnary))) :=
    ComputableInLogSpace.snd' hraw
  have hu : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.1)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.fst' (ComputableInLogSpace.snd _ _)
  have hv : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.2)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.snd' (ComputableInLogSpace.snd _ _)
  have hiu : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.1 / K)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.unaryDiv hu (ComputableInLogSpace.const K)
  have hcu : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.1 % K)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.unaryMod hu (ComputableInLogSpace.const K)
  have hiv : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.2 / K)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.unaryDiv hv (ComputableInLogSpace.const K)
  have hcv : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.2 % K)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    ComputableInLogSpace.unaryMod hv (ComputableInLogSpace.const K)
  have haru : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => ((minorConditionToRaw q.1).1)[q.2.1 / K]?.getD 0)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem?' harList hiu)
  have harv : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => ((minorConditionToRaw q.1).1)[q.2.2 / K]?.getD 0)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem?' harList hiv)
  have har_le : ∀ (Φ : MinorCondition N) (k : ℕ),
      ((minorConditionToRaw Φ).1)[k]?.getD 0 ≤ (N : ℕ) := by
    intro Φ k
    rw [minorConditionToRaw_fst]
    by_cases hk : k < Φ.numVars
    · rw [List.getElem?_eq_getElem (by simp [hk])]
      simpa using (Φ.varAr ⟨k, hk⟩).2
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact Nat.zero_le _
  have hpow : ComputableInLogSpace (fun a : ℕ => A.size ^ min a N) encUnary encUnary :=
    ComputableInLogSpace.unaryBoundedMap N (fun a => A.size ^ a)
  have hpowu : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        A.size ^ ((minorConditionToRaw q.1).1)[q.2.1 / K]?.getD 0)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    (hpow.comp haru).congr_fun fun q => by
      dsimp only [Function.comp_apply]; rw [Nat.min_eq_left (har_le q.1 _)]
  have hpowv : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        A.size ^ ((minorConditionToRaw q.1).1)[q.2.2 / K]?.getD 0)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encUnary :=
    (hpow.comp harv).congr_fun fun q => by
      dsimp only [Function.comp_apply]; rw [Nat.min_eq_left (har_le q.1 _)]
  have hcu_lt : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        decide (q.2.1 % K < A.size ^ ((minorConditionToRaw q.1).1)[q.2.1 / K]?.getD 0))
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encBool :=
    ComputableInLogSpace.unaryLt hcu hpowu
  have hcv_lt : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        decide (q.2.2 % K < A.size ^ ((minorConditionToRaw q.1).1)[q.2.2 / K]?.getD 0))
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encBool :=
    ComputableInLogSpace.unaryLt hcv hpowv
  -- Checking a single equation `e` against `(q, e)`.
  let α := MinorCondition N × (ℕ × ℕ)
  let encα : α ↪ List Bool := encPair (encMinorCondition N) (encPair encUnary encUnary)
  let encE : (ℕ × ℕ) × List ℕ ↪ List Bool :=
    encPair (encPair encNat encNat) (encList encUnary)
  have hcheckEq : ComputableInLogSpace
      (fun p : α × ((ℕ × ℕ) × List ℕ) =>
        decide (p.2.1.1 = p.1.2.1 / K) && decide (p.2.1.2 = p.1.2.2 / K) &&
        ((List.range (((minorConditionToRaw p.1.1).1)[p.1.2.2 / K]?.getD 0)).all fun r =>
          decide (((p.1.2.2 % K) / A.size ^ r) % A.size =
            ((p.1.2.1 % K) / A.size ^ (p.2.2[r]?.getD 0)) % A.size)))
      (encPair encα encE) encBool := by
    have hq := ComputableInLogSpace.fst encα encE
    have he := ComputableInLogSpace.snd encα encE
    have hlhs : ComputableInLogSpace (fun p : α × ((ℕ × ℕ) × List ℕ) => encNat p.2.1.1)
        (encPair encα encE) encBits :=
      (ComputableInLogSpace.fst' (ComputableInLogSpace.fst' he)).encoding_comp
    have hrhs : ComputableInLogSpace (fun p : α × ((ℕ × ℕ) × List ℕ) => encNat p.2.1.2)
        (encPair encα encE) encBits :=
      (ComputableInLogSpace.snd' (ComputableInLogSpace.fst' he)).encoding_comp
    have hiu_b : ComputableInLogSpace (fun p : α × ((ℕ × ℕ) × List ℕ) => encNat (p.1.2.1 / K))
        (encPair encα encE) encBits :=
      (ComputableInLogSpace.unaryToBinary (hiu.comp hq)).encoding_comp
    have hiv_b : ComputableInLogSpace (fun p : α × ((ℕ × ℕ) × List ℕ) => encNat (p.1.2.2 / K))
        (encPair encα encE) encBits :=
      (ComputableInLogSpace.unaryToBinary (hiv.comp hq)).encoding_comp
    have heq_l : ComputableInLogSpace
        (fun p : α × ((ℕ × ℕ) × List ℕ) => decide (p.2.1.1 = p.1.2.1 / K))
        (encPair encα encE) encBool :=
      (logspace_bitsEq.comp' (hlhs.pair hiu_b)).congr_fun fun p => by
        simp only [decide_eq_decide]; exact encNat.injective.eq_iff.symm
    have heq_r : ComputableInLogSpace
        (fun p : α × ((ℕ × ℕ) × List ℕ) => decide (p.2.1.2 = p.1.2.2 / K))
        (encPair encα encE) encBool :=
      (logspace_bitsEq.comp' (hrhs.pair hiv_b)).congr_fun fun p => by
        simp only [decide_eq_decide]; exact encNat.injective.eq_iff.symm
    have hdigit : ComputableInLogSpace
        (fun s : (α × ((ℕ × ℕ) × List ℕ)) × ℕ =>
          decide (((s.1.1.2.2 % K) / A.size ^ s.2) % A.size =
            ((s.1.1.2.1 % K) / A.size ^ (s.1.2.2[s.2]?.getD 0)) % A.size))
        (encPair (encPair encα encE) encUnary) encBool := by
      have hp := ComputableInLogSpace.fst (encPair encα encE) encUnary
      have hr := ComputableInLogSpace.snd (encPair encα encE) encUnary
      have hcv' := hcv.comp (hq.comp hp)
      have hcu' := hcu.comp (hq.comp hp)
      have hmap := ComputableInLogSpace.snd' (he.comp hp)
      have hmr : ComputableInLogSpace
          (fun s : (α × ((ℕ × ℕ) × List ℕ)) × ℕ => s.1.2.2[s.2]?.getD 0)
          (encPair (encPair encα encE) encUnary) encUnary :=
        (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem?' hmap hr)
      -- Clamp exponent at `N`: note `r < arv ≤ N`, and for `mr ≥ N`, `A.size^N = K > cu`, so
      -- `cu / A.size^mr = 0 = cu / A.size^(min mr N)`!
      have hpow_mr : ComputableInLogSpace
          (fun s : (α × ((ℕ × ℕ) × List ℕ)) × ℕ => A.size ^ min (s.1.2.2[s.2]?.getD 0) N)
          (encPair (encPair encα encE) encUnary) encUnary :=
        hpow.comp hmr
      have hpow_r : ComputableInLogSpace
          (fun s : (α × ((ℕ × ℕ) × List ℕ)) × ℕ => A.size ^ min s.2 N)
          (encPair (encPair encα encE) encUnary) encUnary :=
        hpow.comp hr
      have hd1 := ComputableInLogSpace.unaryMod
        (ComputableInLogSpace.unaryDiv hcv' hpow_r) (ComputableInLogSpace.const A.size)
      have hd2 := ComputableInLogSpace.unaryMod
        (ComputableInLogSpace.unaryDiv hcu' hpow_mr) (ComputableInLogSpace.const A.size)
      refine (ComputableInLogSpace.unaryEq hd1 hd2).congr_fun fun s => ?_
      have hdiv_clamp : ∀ (c e : ℕ), c < K → c / A.size ^ min e N = c / A.size ^ e := by
        intro c e hc
        by_cases heN : e ≤ (N : ℕ)
        · rw [Nat.min_eq_left heN]
        · rw [Nat.min_eq_right (by omega)]
          have h1 : c / A.size ^ (N : ℕ) = 0 := Nat.div_eq_of_lt hc
          have h2 : c / A.size ^ e = 0 :=
            Nat.div_eq_of_lt (hc.trans_le (Nat.pow_le_pow_right hA (by omega)))
          rw [h1, h2]
      dsimp only [Function.comp_apply]
      simp only [decide_eq_decide]
      rw [hdiv_clamp _ _ (Nat.mod_lt _ hKpos), hdiv_clamp _ _ (Nat.mod_lt _ hKpos)]
    have hall := logspace_all_range (harv.comp hq) hdigit
    exact ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and heq_l heq_r) hall
  have hcheckEqOpt : ComputableInLogSpace
      (fun p : α × Option ((ℕ × ℕ) × List ℕ) =>
        let e := p.2.getD ((0, 0), [])
        decide (e.1.1 = p.1.2.1 / K) && decide (e.1.2 = p.1.2.2 / K) &&
        ((List.range (((minorConditionToRaw p.1.1).1)[p.1.2.2 / K]?.getD 0)).all fun r =>
          decide (((p.1.2.2 % K) / A.size ^ r) % A.size =
            ((p.1.2.1 % K) / A.size ^ (e.2[r]?.getD 0)) % A.size)))
      (encPair encα (encOption encE)) encBool :=
    hcheckEq.comp ((ComputableInLogSpace.fst encα (encOption encE)).pair
      ((ComputableInLogSpace.optionGetD ((0, 0), [])).comp
        (ComputableInLogSpace.snd encα (encOption encE))))
  have hmapped := logspace_listMapWithInput heqns hcheckEqOpt
  have hany : ComputableInLogSpace
      (fun q : α => ((minorConditionToRaw q.1).2).any fun e =>
        decide (e.1.1 = q.2.1 / K) && decide (e.1.2 = q.2.2 / K) &&
        ((List.range (((minorConditionToRaw q.1).1)[q.2.2 / K]?.getD 0)).all fun r =>
          decide (((q.2.2 % K) / A.size ^ r) % A.size =
            ((q.2.1 % K) / A.size ^ (e.2[r]?.getD 0)) % A.size)))
      encα encBool := by
    have h1 := (ComputableInLogSpace.bitsAny id).comp (logspace_listBoolToBits.comp hmapped)
    exact h1.congr_fun fun q => by
      simp [List.any_map]
  exact ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and hcu_lt hcv_lt) hany

private theorem logspace_sPMCAdjRaw (hA : 0 < A.size) :
    ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) =>
        sPMCAdjRaw N A (minorConditionToRaw q.1).1 (minorConditionToRaw q.1).2 q.2.1 q.2.2)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encBool := by
  let encα := encPair (encMinorCondition N) (encPair encUnary encUnary)
  have hu : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.1) encα encUnary :=
    ComputableInLogSpace.fst' (ComputableInLogSpace.snd _ _)
  have hv : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => q.2.2) encα encUnary :=
    ComputableInLogSpace.snd' (ComputableInLogSpace.snd _ _)
  have hne : ComputableInLogSpace (fun q : MinorCondition N × (ℕ × ℕ) => decide (q.2.1 ≠ q.2.2))
      encα encBool :=
    ((ComputableInLogSpace.of_finite (encIn := encBool) not).comp
      (ComputableInLogSpace.unaryEq hu hv)).congr_fun fun q => by simp
  have hfwd := logspace_sPMCEqMatchRaw N A hA
  have hswap : ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => (q.1, (q.2.2, q.2.1))) encα encα :=
    (ComputableInLogSpace.fst _ _).pair (hv.pair hu)
  have hbwd := hfwd.comp hswap
  exact ComputableInLogSpace.bool_and hne (ComputableInLogSpace.bool_or hfwd hbwd)

private theorem logspace_sPMCConn (hA : 0 < A.size) :
    ComputableInLogSpace
      (fun q : MinorCondition N × (ℕ × ℕ) => sPMCConn N A q.1 q.2.1 q.2.2)
      (encPair (encMinorCondition N) (encPair encUnary encUnary)) encBool := by
  let K := sPMCVertBlock N A
  let α := MinorCondition N × (ℕ × ℕ)
  let encα : α ↪ List Bool := encPair (encMinorCondition N) (encPair encUnary encUnary)
  have hraw : ComputableInLogSpace (fun q : α => minorConditionToRaw q.1)
      encα encMinorConditionRaw :=
    (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm).comp
      (ComputableInLogSpace.fst _ _)
  have hnumV : ComputableInLogSpace (fun q : α => q.1.numVars) encα encUnary :=
    (ComputableInLogSpace.listLength.comp' (ComputableInLogSpace.fst' hraw)).congr_fun fun q => by
      rw [minorConditionToRaw_fst]; simp
  have hn : ComputableInLogSpace (fun q : α => q.1.numVars * K) encα encUnary :=
    ComputableInLogSpace.unaryMulConst K hnumV
  have hs : ComputableInLogSpace (fun q : α => q.2.1) encα encUnary :=
    ComputableInLogSpace.fst' (ComputableInLogSpace.snd _ _)
  have ht : ComputableInLogSpace (fun q : α => q.2.2) encα encUnary :=
    ComputableInLogSpace.snd' (ComputableInLogSpace.snd _ _)
  have hinB : ComputableInLogSpace
      (fun q : α => decide (q.2.1 < q.1.numVars * K) && decide (q.2.2 < q.1.numVars * K))
      encα encBool :=
    ComputableInLogSpace.bool_and (ComputableInLogSpace.unaryLt hs hn)
      (ComputableInLogSpace.unaryLt ht hn)
  -- Build the USTCONInstance encoding in LogSpace.
  let mkInst (q : α) : USTCONInstance :=
    if h : q.2.1 < q.1.numVars * K ∧ q.2.2 < q.1.numVars * K then
      sPMCUstconInst N A q.1 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩
    else USTCONInstance.emptyTwo
  have hmk : ComputableInLogSpace mkInst encα encUSTCON := by
    have hhdr : ComputableInLogSpace
        (fun q : α => encUnary (q.1.numVars * K) ++ [false] ++
          encUnary q.2.1 ++ [false] ++ encUnary q.2.2 ++ [false])
        encα encBits :=
      ComputableInLogSpace.bitsAppend
        (ComputableInLogSpace.bitsAppend
          (ComputableInLogSpace.bitsAppend
            (ComputableInLogSpace.bitsAppend
              (ComputableInLogSpace.bitsAppend hn.encoding_comp
                (ComputableInLogSpace.const [false]))
              hs.encoding_comp)
            (ComputableInLogSpace.const [false]))
          ht.encoding_comp)
        (ComputableInLogSpace.const [false])
    have hrow : ComputableInLogSpace
        (fun p : α × ℕ =>
          (List.range (p.1.1.numVars * K)).map fun b =>
            sPMCAdjRaw N A (minorConditionToRaw p.1.1).1 (minorConditionToRaw p.1.1).2 p.2 b)
        (encPair encα encUnary) (encList encBool) := by
      have hcell : ComputableInLogSpace
          (fun r : (α × ℕ) × ℕ =>
            sPMCAdjRaw N A (minorConditionToRaw r.1.1.1).1 (minorConditionToRaw r.1.1.1).2
              r.1.2 r.2)
          (encPair (encPair encα encUnary) encUnary) encBool :=
        (logspace_sPMCAdjRaw N A hA).comp
          ((ComputableInLogSpace.fst' (ComputableInLogSpace.fst'
            (ComputableInLogSpace.fst (encPair encα encUnary) encUnary))).pair
            ((ComputableInLogSpace.snd'
              (ComputableInLogSpace.fst (encPair encα encUnary) encUnary)).pair
              (ComputableInLogSpace.snd (encPair encα encUnary) encUnary)))
      exact logspace_map_range (hn.comp (ComputableInLogSpace.fst encα encUnary)) hcell
    have hmat : ComputableInLogSpace
        (fun q : α =>
          (List.range (q.1.numVars * K)).flatMap fun a =>
            (List.range (q.1.numVars * K)).map fun b =>
              sPMCAdjRaw N A (minorConditionToRaw q.1).1 (minorConditionToRaw q.1).2 a b)
        encα encBits :=
      (logspace_listBoolToBits.comp
        ((logspace_listFlatten encBool).comp (logspace_map_range hn hrow))).congr_fun fun q => by
        simp [List.flatMap_def]
    have hrawInst : ComputableInLogSpace
        (fun q : α =>
          if decide (q.2.1 < q.1.numVars * K) && decide (q.2.2 < q.1.numVars * K) then
            (encUnary (q.1.numVars * K) ++ [false] ++ encUnary q.2.1 ++ [false] ++
              encUnary q.2.2 ++ [false]) ++
            ((List.range (q.1.numVars * K)).flatMap fun a =>
              (List.range (q.1.numVars * K)).map fun b =>
                sPMCAdjRaw N A (minorConditionToRaw q.1).1 (minorConditionToRaw q.1).2 a b)
          else encUSTCON USTCONInstance.emptyTwo)
        encα encBits :=
      ComputableInLogSpace.ite hinB (ComputableInLogSpace.bitsAppend hhdr hmat)
        (ComputableInLogSpace.const (encUSTCON USTCONInstance.emptyTwo))
    refine hrawInst.congr fun q => ?_
    by_cases h : q.2.1 < q.1.numVars * K ∧ q.2.2 < q.1.numVars * K
    · simp only [mkInst, h, decide_true, Bool.and_self, ↓reduceIte]
      change (sPMCUstconInst N A q.1 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩).toSTCONInstance.encode = _
      unfold STCONInstance.encode STCONInstance.matrix
      simp only [USTCONInstance.toSTCONInstance, sPMCUstconInst, encUnary_apply,
        List.append_assoc, List.cons_append, List.nil_append, encBits_apply]
      dsimp only [K]
      rw [adjacencyMatrix_eq_flatMap _
        (fun a b => sPMCAdjRaw N A (minorConditionToRaw q.1).1 (minorConditionToRaw q.1).2 a b)
        fun _ _ => rfl]
    · have hf : (decide (q.2.1 < q.1.numVars * K) && decide (q.2.2 < q.1.numVars * K)) = false := by
        by_cases h1 : q.2.1 < q.1.numVars * K <;> simp_all
      simp only [mkInst, h, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte, encBits_apply]
  have hdec := Cslib.USTCON.computableInLogSpace_decide.comp hmk
  exact (ComputableInLogSpace.bool_and hinB hdec).congr_fun fun q => by
    dsimp only [Function.comp_apply, sPMCConn, mkInst, K]
    by_cases h : q.2.1 < q.1.numVars * sPMCVertBlock N A ∧ q.2.2 < q.1.numVars * sPMCVertBlock N A
    · simp [h]
    · have hf : (decide (q.2.1 < q.1.numVars * sPMCVertBlock N A) &&
          decide (q.2.2 < q.1.numVars * sPMCVertBlock N A)) = false := by
        by_cases h1 : q.2.1 < q.1.numVars * sPMCVertBlock N A <;> simp_all
      simp [h, hf]

private theorem logspace_sPMCRep (hA : 0 < A.size) :
    ComputableInLogSpace
      (fun q : MinorCondition N × ℕ => sPMCRep N A q.1 q.2)
      (encPair (encMinorCondition N) encUnary) encUnary := by
  let K := sPMCVertBlock N A
  let α := MinorCondition N × ℕ
  let encα : α ↪ List Bool := encPair (encMinorCondition N) encUnary
  have hraw : ComputableInLogSpace (fun q : α => minorConditionToRaw q.1)
      encα encMinorConditionRaw :=
    (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm).comp
      (ComputableInLogSpace.fst _ _)
  have hnumV : ComputableInLogSpace (fun q : α => q.1.numVars) encα encUnary :=
    (ComputableInLogSpace.listLength.comp' (ComputableInLogSpace.fst' hraw)).congr_fun fun q => by
      rw [minorConditionToRaw_fst]; simp
  have hn : ComputableInLogSpace (fun q : α => q.1.numVars * K) encα encUnary :=
    ComputableInLogSpace.unaryMulConst K hnumV
  have hconn : ComputableInLogSpace
      (fun p : α × ℕ => sPMCConn N A p.1.1 p.1.2 p.2)
      (encPair encα encUnary) encBool :=
    (logspace_sPMCConn N A hA).comp
      ((ComputableInLogSpace.fst' (ComputableInLogSpace.fst encα encUnary)).pair
        ((ComputableInLogSpace.snd' (ComputableInLogSpace.fst encα encUnary)).pair
          (ComputableInLogSpace.snd encα encUnary)))
  exact logspace_findMin_range hn hconn

private theorem logspace_sPMCStruct (hA : 0 < A.size) :
    ComputableInLogSpace (fun Φ : MinorCondition N => sPMCStruct N A Φ hA)
      (encMinorCondition N) (encFinRelStruct sig) := by
  let K := sPMCVertBlock N A
  have hraw : ComputableInLogSpace (minorConditionToRaw (h := N))
      (encMinorCondition N) encMinorConditionRaw :=
    ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm
  have harList : ComputableInLogSpace (fun Φ : MinorCondition N => (minorConditionToRaw Φ).1)
      (encMinorCondition N) (encList encUnary) :=
    ComputableInLogSpace.fst' hraw
  have hnumV : ComputableInLogSpace (fun Φ : MinorCondition N => Φ.numVars)
      (encMinorCondition N) encUnary :=
    (ComputableInLogSpace.listLength.comp' harList).congr_fun fun Φ => by
      rw [minorConditionToRaw_fst]; simp
  have hsize : ComputableInLogSpace (fun Φ : MinorCondition N => Φ.numVars * K)
      (encMinorCondition N) encUnary :=
    ComputableInLogSpace.unaryMulConst K hnumV
  -- For each fixed relation symbol `R`, emit its raw tuple list in LogSpace.
  have hrelOne : ∀ R : sig.Sym,
      ComputableInLogSpace
        (fun Φ : MinorCondition N =>
          ((sPMCStruct N A Φ hA).rels R).map fun t =>
            (List.finRange (sig.ar R)).map fun j => (t j).val)
        (encMinorCondition N) (encList (encList encNat)) := by
    intro R
    by_cases hR : 0 < (A.rels R).length
    · let M_R := (A.rels R).length ^ (N : ℕ)
      have hMR_pos : 0 < M_R := pow_pos hR N
      let boundR : ℕ → ℕ := fun ar => (A.rels R).length ^ ar
      have hpowR : ComputableInLogSpace (fun a : ℕ => boundR (min a N)) encUnary encUnary :=
        ComputableInLogSpace.unaryBoundedMap N boundR
      have hperVar : ComputableInLogSpace
          (fun p : MinorCondition N × ℕ =>
            let ar := ((minorConditionToRaw p.1).1)[p.2]?.getD 0
            (List.range (boundR (min ar N))).map fun σCode =>
              (List.range (sig.ar R)).map fun jNat =>
                if hj : jNat < (sig.ar R : ℕ) then
                  sPMCRep N A p.1
                    (p.2 * K + composeTupleCode A R (min ar N) (min σCode M_R) ⟨jNat, hj⟩)
                else 0)
          (encPair (encMinorCondition N) encUnary) (encList (encList encNat)) := by
        let β := MinorCondition N × ℕ
        let encβ : β ↪ List Bool := encPair (encMinorCondition N) encUnary
        have hΦ := ComputableInLogSpace.fst (encMinorCondition N) encUnary
        have hi := ComputableInLogSpace.snd (encMinorCondition N) encUnary
        have har : ComputableInLogSpace
            (fun p : β => ((minorConditionToRaw p.1).1)[p.2]?.getD 0) encβ encUnary :=
          (ComputableInLogSpace.optionGetD 0).comp
            (ComputableInLogSpace.getElem?' (harList.comp hΦ) hi)
        have hcnt : ComputableInLogSpace
            (fun p : β => boundR (min (((minorConditionToRaw p.1).1)[p.2]?.getD 0) N))
            encβ encUnary := hpowR.comp har
        -- Emit a single tuple of fixed length `sig.ar R` for `(p, σCode)`.
        have htuple : ComputableInLogSpace
            (fun q : β × ℕ =>
              (List.range (sig.ar R)).map fun jNat =>
                if hj : jNat < (sig.ar R : ℕ) then
                  sPMCRep N A q.1.1
                    (q.1.2 * K +
                      composeTupleCode A R (min (((minorConditionToRaw q.1.1).1)[q.1.2]?.getD 0) N)
                        (min q.2 M_R) ⟨jNat, hj⟩)
                else 0)
            (encPair encβ encUnary) (encList encNat) := by
          -- Fixed finite coordinate loop `jNat < sig.ar R`.
          have hentry : ComputableInLogSpace
              (fun s : (β × ℕ) × ℕ =>
                if hj : s.2 < (sig.ar R : ℕ) then
                  sPMCRep N A s.1.1.1
                    (s.1.1.2 * K +
                      composeTupleCode A R
                        (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N)
                        (min s.1.2 M_R) ⟨s.2, hj⟩)
                else 0)
              (encPair (encPair encβ encUnary) encUnary) encNat := by
            -- Pack `(min ar N, min σCode M_R, min jNat (sig.ar R))` into one bounded unary index!
            let B1 := M_R + 1
            let B2 := (sig.ar R : ℕ) + 1
            let Btot := (N : ℕ) * B1 * B2 + B1 * B2 + B2
            let decodeCode (idx : ℕ) : ℕ :=
              let jNat := idx % B2
              let rest := idx / B2
              let σc := rest % B1
              let ar := rest / B1
              if hj : jNat < (sig.ar R : ℕ) then composeTupleCode A R ar σc ⟨jNat, hj⟩ else 0
            have hq := ComputableInLogSpace.fst (encPair encβ encUnary) encUnary
            have hjN := ComputableInLogSpace.snd (encPair encβ encUnary) encUnary
            have hp := ComputableInLogSpace.fst encβ encUnary |>.comp hq
            have hσ := ComputableInLogSpace.snd encβ encUnary |>.comp hq
            have har_m :=
              ComputableInLogSpace.unaryMin (har.comp hp) (ComputableInLogSpace.const (N : ℕ))
            have hσ_m := ComputableInLogSpace.unaryMin hσ (ComputableInLogSpace.const M_R)
            have hj_m :=
              ComputableInLogSpace.unaryMin hjN (ComputableInLogSpace.const (sig.ar R : ℕ))
            have hidx : ComputableInLogSpace
                (fun s : (β × ℕ) × ℕ =>
                  (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N * B1 +
                    min s.1.2 M_R) * B2 + min s.2 (sig.ar R : ℕ))
                (encPair (encPair encβ encUnary) encUnary) encUnary :=
              ComputableInLogSpace.unaryAdd
                (ComputableInLogSpace.unaryMulConst B2
                  (ComputableInLogSpace.unaryAdd
                    (ComputableInLogSpace.unaryMulConst B1 har_m) hσ_m))
                hj_m
            have hcode : ComputableInLogSpace
                (fun s : (β × ℕ) × ℕ =>
                  if hj : s.2 < (sig.ar R : ℕ) then
                    composeTupleCode A R
                      (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N)
                      (min s.1.2 M_R) ⟨s.2, hj⟩
                  else 0)
                (encPair (encPair encβ encUnary) encUnary) encUnary := by
              refine ((ComputableInLogSpace.unaryBoundedMap Btot decodeCode).comp hidx).congr_fun
                fun s => ?_
              have hle1 : min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N ≤ (N : ℕ) :=
                Nat.min_le_right _ _
              have hle2 : min s.1.2 M_R ≤ M_R := Nat.min_le_right _ _
              have hle3 : min s.2 (sig.ar R : ℕ) ≤ (sig.ar R : ℕ) := Nat.min_le_right _ _
              have hle_tot : (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N * B1 +
                  min s.1.2 M_R) * B2 + min s.2 (sig.ar R : ℕ) ≤ Btot := by
                have ha : min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N * B1 +
                    min s.1.2 M_R ≤ (N : ℕ) * B1 + M_R := by nlinarith
                have hb : (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N * B1 +
                    min s.1.2 M_R) * B2 ≤ ((N : ℕ) * B1 + M_R) * B2 :=
                  Nat.mul_le_mul_right B2 ha
                have hc : ((N : ℕ) * B1 + M_R) * B2 + (sig.ar R : ℕ) ≤ Btot := by
                  dsimp only [B1, B2, Btot]; nlinarith
                omega
              dsimp only [Function.comp_apply]
              rw [Nat.min_eq_left hle_tot]
              dsimp only [decodeCode]
              have hlt3 : min s.2 (sig.ar R : ℕ) < B2 := by dsimp only [B2]; omega
              have hlt2 : min s.1.2 M_R < B1 := by dsimp only [B1]; omega
              have hB2pos : 0 < B2 := by dsimp only [B2]; omega
              have hB1pos : 0 < B1 := by dsimp only [B1]; omega
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt3,
                Nat.mul_comm _ B2, Nat.mul_add_div hB2pos, Nat.div_eq_of_lt hlt3, Nat.add_zero,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt2,
                Nat.mul_comm _ B1, Nat.mul_add_div hB1pos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
              by_cases hj : s.2 < (sig.ar R : ℕ)
              · simp [Nat.min_eq_left hj.le, hj]
              · have hnot : ¬ min s.2 (sig.ar R : ℕ) < (sig.ar R : ℕ) := by omega
                simp [hj, hnot]
            have hvert : ComputableInLogSpace
                (fun s : (β × ℕ) × ℕ =>
                  s.1.1.2 * K +
                    if hj : s.2 < (sig.ar R : ℕ) then
                      composeTupleCode A R
                        (min (((minorConditionToRaw s.1.1.1).1)[s.1.1.2]?.getD 0) N)
                        (min s.1.2 M_R) ⟨s.2, hj⟩
                    else 0)
                (encPair (encPair encβ encUnary) encUnary) encUnary :=
              ComputableInLogSpace.unaryAdd
                (ComputableInLogSpace.unaryMulConst K (hi.comp hp)) hcode
            have hrep := (logspace_sPMCRep N A hA).comp ((hΦ.comp hp).pair hvert)
            have hjlt :=
              ComputableInLogSpace.unaryLt hjN (ComputableInLogSpace.const (sig.ar R : ℕ))
            exact (ComputableInLogSpace.ite_decide hjlt (ComputableInLogSpace.unaryToBinary hrep)
              (ComputableInLogSpace.const 0)).congr_fun fun s => by
                by_cases hj : s.2 < (sig.ar R : ℕ) <;> simp [hj]
          exact ComputableInLogSpace.map_range_const (sig.ar R : ℕ) hentry
        exact logspace_map_range hcnt htuple
      refine (logspace_flatMap_range hnumV hperVar).congr_fun fun Φ => ?_
      simp only [sPMCStruct, hR, ↓reduceDIte, List.map_flatMap]
      have hr : (List.finRange Φ.numVars).map Fin.val = List.range Φ.numVars :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [← hr, List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      have har_get : ((minorConditionToRaw Φ).1)[i.val]?.getD 0 = (Φ.varAr i).1.val := by
        rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [i.isLt])]
        simp
      have hmin_ar : min (Φ.varAr i).1.val (N : ℕ) = (Φ.varAr i).1.val :=
        Nat.min_eq_left (Φ.varAr i).2
      simp only [har_get, hmin_ar, boundR, List.map_map]
      refine List.map_congr_left fun σCode hσ => ?_
      rw [List.mem_range] at hσ
      have hσ_le : σCode ≤ M_R :=
        (hσ.le).trans (Nat.pow_le_pow_right hR (Φ.varAr i).2)
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj : j < (sig.ar R : ℕ) := by simpa using hj1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, hj, ↓reduceDIte,
        Nat.min_eq_left hσ_le, Function.comp_apply, Fin.cast_mk]
      rfl
    · refine (ComputableInLogSpace.const []).congr_fun fun Φ => ?_
      simp [sPMCStruct, hR]
  have htables : ComputableInLogSpace
      (fun Φ : MinorCondition N => (finRelStructToRaw (sPMCStruct N A Φ hA)).2)
      (encMinorCondition N) (encList (encList (encList encNat))) := by
    let idxList := List.finRange (FinEnum.card sig.Sym)
    have hrec : ∀ l : List (Fin (FinEnum.card sig.Sym)),
        ComputableInLogSpace
          (fun Φ : MinorCondition N => l.map fun idx =>
            let R := (FinEnum.equiv (α := sig.Sym)).symm idx
            ((sPMCStruct N A Φ hA).rels R).map fun t =>
              (List.finRange (sig.ar R)).map fun j => (t j).val)
          (encMinorCondition N) (encList (encList (encList encNat))) := by
      intro l
      induction l with
      | nil => exact ComputableInLogSpace.const []
      | cons idx tl ih =>
        exact ComputableInLogSpace.listCons (hrelOne ((FinEnum.equiv (α := sig.Sym)).symm idx)) ih
    exact (hrec idxList).congr_fun fun Φ => finRelStructToRaw_snd _
  exact (hsize.pair htables).congr fun Φ => by
    rw [encFinRelStruct_apply]
    congr 1
    exact Prod.ext (finRelStructToRaw_fst _) rfl

/-- **Theorem `th:spcsp_to_spmc`, Direction 1** (`main.tex:1142-1158`):
For any minion `M`, arity bound `N`, and finite template `(A, B)`, `sPMC_N(M, Pol(A, B))` reduces
in logarithmic space to `sPCSP(F_M(A), B)`. -/
theorem logspace_sPMC_to_sPCSP {sig : RelSig} (M : Minion) (N : ℕ+) (A B : FinRelStruct sig) :
    LogSpacePromiseSearchRed (encMinorCondition N) (encFinRelStruct sig)
      (sPMCPol (h := N) M A B) (sPCSP (freeStruct M A) B) := by
  by_cases hA : 0 < A.size
  · let K := sPMCVertBlock N A
    have hKpos : 0 < K := pow_pos hA N
    -- Backward map: from `(Φ, encRelHom B F)` reconstruct `encMinorAssign` of `Pol(A, B)`.
    let g (x : MinorCondition N × List Bool) : List Bool :=
      let arList := (minorConditionToRaw x.1).1
      let fs := frames x.2
      encList encBits ((List.range arList.length).map fun i =>
        let ar := min (arList[i]?.getD 0) (N : ℕ)
        encList encBits ((List.range (A.size ^ ar)).map fun c =>
          fs[sPMCRep N A x.1 (i * K + c)]?.getD []))
    have hg : ComputableInLogSpace g (encPair (encMinorCondition N) encBits) encBits := by
      let α := MinorCondition N × List Bool
      let encα : α ↪ List Bool := encPair (encMinorCondition N) encBits
      have hΦ := ComputableInLogSpace.fst (encMinorCondition N) encBits
      have hw := ComputableInLogSpace.snd (encMinorCondition N) encBits
      have hraw : ComputableInLogSpace (fun x : α => minorConditionToRaw x.1)
          encα encMinorConditionRaw :=
        (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm).comp hΦ
      have harList := ComputableInLogSpace.fst' hraw
      have hlen : ComputableInLogSpace (fun x : α => (minorConditionToRaw x.1).1.length)
          encα encUnary := ComputableInLogSpace.listLength.comp' harList
      have hfs : ComputableInLogSpace (fun x : α => frames x.2) encα (encList encBits) :=
        logspace_frames.comp hw
      have hpow : ComputableInLogSpace (fun a : ℕ => A.size ^ min a (N : ℕ)) encUnary encUnary :=
        ComputableInLogSpace.unaryBoundedMap N (fun a => A.size ^ a)
      have hvarTable : ComputableInLogSpace
          (fun p : α × ℕ =>
            let ar := min (((minorConditionToRaw p.1.1).1)[p.2]?.getD 0) (N : ℕ)
            encList encBits ((List.range (A.size ^ ar)).map
              fun c => (frames p.1.2)[sPMCRep N A p.1.1 (p.2 * K + c)]?.getD []))
          (encPair encα encUnary) encBits := by
        let β := α × ℕ
        let encβ : β ↪ List Bool := encPair encα encUnary
        have hx := ComputableInLogSpace.fst encα encUnary
        have hi := ComputableInLogSpace.snd encα encUnary
        have har : ComputableInLogSpace
            (fun p : β => ((minorConditionToRaw p.1.1).1)[p.2]?.getD 0) encβ encUnary :=
          (ComputableInLogSpace.optionGetD 0).comp
            (ComputableInLogSpace.getElem?' (harList.comp hx) hi)
        have hcnt := hpow.comp har
        have hentry : ComputableInLogSpace
            (fun q : β × ℕ => (frames q.1.1.2)[sPMCRep N A q.1.1.1 (q.1.2 * K + q.2)]?.getD [])
            (encPair encβ encUnary) encBits := by
          have hp := ComputableInLogSpace.fst encβ encUnary
          have hc := ComputableInLogSpace.snd encβ encUnary
          have hu := ComputableInLogSpace.unaryAdd
            (ComputableInLogSpace.unaryMulConst K (hi.comp hp)) hc
          have hrep := (logspace_sPMCRep N A hA).comp ((hΦ.comp (hx.comp hp)).pair hu)
          exact (ComputableInLogSpace.optionGetD []).comp
            (ComputableInLogSpace.getElem?' (hfs.comp (hx.comp hp)) hrep)
        exact (logspace_map_range hcnt hentry).encoding_comp
      exact (logspace_map_range hlen hvarTable).encoding_comp
    refine ⟨fun Φ => sPMCStruct N A Φ hA, g, logspace_sPMCStruct N A hA, hg, ?_, ?_⟩
    -- Promise preservation: `M ⊨ Φ → I_Φ → F_M(A)`.
    · intro Φ hsat
      obtain ⟨a⟩ := hsat
      by_cases hpos : 0 < Φ.numVars
      · let rawVal (u : ℕ) : M.Elem (pnatOfPos A.size hA) :=
          if hu : u < Φ.numVars * K then
            have hi : u / K < Φ.numVars := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            let i : Fin Φ.numVars := ⟨u / K, hi⟩
            if hc : u % K < A.size ^ (Φ.varAr i).1.val then
              M.minor (a.val i) (decodeTuple A.size hA (Φ.varAr i).1.val (u % K))
            else M.minor (a.val ⟨0, hpos⟩) (fun _ => ⟨0, hA⟩)
          else M.minor (a.val ⟨0, hpos⟩) (fun _ => ⟨0, hA⟩)
        have hraw_eq_of_match : ∀ {u v : ℕ}, u < Φ.numVars * K → v < Φ.numVars * K →
            sPMCEqMatchRaw N A (minorConditionToRaw Φ).1 (minorConditionToRaw Φ).2 u v = true →
            rawVal u = rawVal v := by
          intro u v hu hv hm
          unfold sPMCEqMatchRaw at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
            List.mem_range] at hm
          obtain ⟨⟨hcu, hcv⟩, eRaw, heRaw, ⟨heL, heR⟩, hdig⟩ := hm
          rw [minorConditionToRaw_snd, List.mem_map] at heRaw
          obtain ⟨e, he, rfl⟩ := heRaw
          have hiu : u / K < Φ.numVars := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hiv : v / K < Φ.numVars := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have har_u : ((minorConditionToRaw Φ).1)[u / K]?.getD 0 =
            (Φ.varAr ⟨u / K, hiu⟩).1.val := by
            rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [hiu])]; simp
          have har_v : ((minorConditionToRaw Φ).1)[v / K]?.getD 0 =
            (Φ.varAr ⟨v / K, hiv⟩).1.val := by
            rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [hiv])]; simp
          rw [har_u] at hcu
          rw [har_v] at hcv
          rw [har_v] at hdig
          have hel : e.lhs = ⟨u / K, hiu⟩ := Fin.ext heL
          have her : e.rhs = ⟨v / K, hiv⟩ := Fin.ext heR
          dsimp only [K] at hcu hcv
          simp only [rawVal, K, hu, hv, ↓reduceDIte, hcu, hcv]
          have hsat_e := a.sat e he
          have hmap_eq : decodeTuple A.size hA (Φ.varAr e.rhs).1.val (v % K) =
              decodeTuple A.size hA (Φ.varAr e.lhs).1.val (u % K) ∘ e.map := by
            funext r
            apply Fin.ext
            have hr_lt : r.val < (Φ.varAr ⟨v / K, hiv⟩).1.val := by rw [← her]; exact r.isLt
            have hd := hdig r.val hr_lt
            have hget : ((List.finRange (Φ.varAr e.rhs).1.val).map fun j => (e.map j).val)[r.val]? =
                some (e.map r).val := by
              rw [List.getElem?_eq_getElem (by simp [r.isLt])]
              simp
            rw [hget, Option.getD_some] at hd
            exact hd
          have hcast : ∀ {i₁ i₂ : Fin Φ.numVars} (hi_eq : i₁ = i₂) (c : ℕ),
              M.minor (m := pnatOfPos A.size hA) (a.val i₁)
                (decodeTuple A.size hA (Φ.varAr i₁).1.val c) =
              M.minor (m := pnatOfPos A.size hA) (a.val i₂)
                (decodeTuple A.size hA (Φ.varAr i₂).1.val c) := by
            rintro i₁ _ rfl _; rfl
          rw [← hcast hel (u % K), ← hcast her (v % K), hsat_e]
          let πu : Fin (Φ.varAr e.lhs).1.val → Fin (pnatOfPos A.size hA) :=
            decodeTuple A.size hA (Φ.varAr e.lhs).1.val (u % K)
          let πv : Fin (Φ.varAr e.rhs).1.val → Fin (pnatOfPos A.size hA) :=
            decodeTuple A.size hA (Φ.varAr e.rhs).1.val (v % K)
          change M.minor (M.minor (a.val e.rhs) e.map) πu = M.minor (a.val e.rhs) πv
          rw [← M.minor_comp]
          exact congrArg (M.minor (a.val e.rhs)) hmap_eq.symm
        have hraw_eq_of_reach : ∀ {u v : Fin (Φ.numVars * K)},
            (sPMCUstconInst N A Φ u v).graph.Reachable u v → rawVal u.val = rawVal v.val := by
          intro u v hreach
          obtain ⟨p⟩ := hreach
          induction p with
          | nil => rfl
          | @cons x y z hadj _ ih =>
            have hstep : rawVal x.val = rawVal y.val := by
              change sPMCAdjRaw N A (minorConditionToRaw Φ).1 (minorConditionToRaw Φ).2
                x.val y.val = true at hadj
              simp only [sPMCAdjRaw, Bool.and_eq_true, Bool.or_eq_true] at hadj
              rcases hadj.2 with hm | hm
              · exact hraw_eq_of_match x.isLt y.isLt hm
              · exact (hraw_eq_of_match y.isLt x.isLt hm).symm
            exact hstep.trans ih
        refine ⟨⟨fun (u : Fin (Φ.numVars * sPMCVertBlock N A)) =>
            (freeStructDomEquiv M hA).symm (rawVal u.val),
          fun R (t : Fin (sig.ar R) → Fin (Φ.numVars * sPMCVertBlock N A)) ht => ?_⟩⟩
        change t ∈ (sPMCStruct N A Φ hA).rels R at ht
        dsimp only [sPMCStruct] at ht
        split_ifs at ht with hR
        · change t ∈ List.flatMap _ _ at ht
          rw [List.mem_flatMap] at ht
          obtain ⟨i, _, hi⟩ := ht
          rw [List.mem_map] at hi
          obtain ⟨σCode, hσCode, rfl⟩ := hi
          rw [List.mem_range] at hσCode
          rw [freeStruct_mem_rel_iff M hA R]
          let σ : Fin (Φ.varAr i).1.val → Fin (pnatOfPos (A.rels R).length hR) :=
            decodeTuple (A.rels R).length hR (Φ.varAr i).1.val σCode
          refine ⟨hR, M.minor (a.val i) σ, fun j => ?_⟩
          let code := composeTupleCode A R (Φ.varAr i).1.val σCode j
          change (freeStructDomEquiv M hA)
            ((freeStructDomEquiv M hA).symm (rawVal (sPMCRep N A Φ (i.val * K + code)))) = _
          rw [(freeStructDomEquiv M hA).apply_symm_apply]
          have hcode_lt_ar : code < A.size ^ (Φ.varAr i).1.val :=
            composeTupleCode_lt A R _ σCode j hA
          have hcode_lt_K : code < K := hcode_lt_ar.trans_le (Nat.pow_le_pow_right hA (Φ.varAr i).2)
          have hu : i.val * K + code < Φ.numVars * K := by
            have hmul : (i.val + 1) * K ≤ Φ.numVars * K := Nat.mul_le_mul_right K i.isLt
            rw [Nat.add_mul, one_mul] at hmul; omega
          have hrep_conn := sPMCRep_conn N A Φ hu
          have hrep_lt := sPMCRep_lt N A Φ hu
          have hreach := (sPMCConn_eq_true_iff N A Φ hu hrep_lt).mp hrep_conn
          have hval_eq := (hraw_eq_of_reach hreach).symm
          rw [hval_eq]
          have hdiv : (i.val * K + code) / K = i.val := by
            rw [Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hcode_lt_K, Nat.add_zero]
          have hmod : (i.val * K + code) % K = code := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcode_lt_K]
          have hdiv_lt : (i.val * K + code) / K < Φ.numVars := by rw [hdiv]; exact i.isLt
          have hi_eq : (⟨(i.val * K + code) / K, hdiv_lt⟩ : Fin Φ.numVars) = i :=
            Fin.ext hdiv
          have hcode_lt_ar' : code < A.size ^ (Φ.varAr ⟨(i.val * K +
            code) / K, hdiv_lt⟩).1.val := by
            rw [hi_eq]; exact hcode_lt_ar
          simp only [rawVal, hu, ↓reduceDIte, hmod]
          rw [dite_eq_left_of_eq_true (eq_true hcode_lt_ar')]
          have hstep : M.minor (m := pnatOfPos A.size hA)
              (a.val ⟨(i.val * K + code) / K, hdiv_lt⟩)
              (decodeTuple A.size hA (Φ.varAr ⟨(i.val * K + code) / K, hdiv_lt⟩).1.val code) =
              M.minor (m := pnatOfPos A.size hA) (a.val i)
                (decodeTuple A.size hA (Φ.varAr i).1.val code) :=
            congrArg (fun x : Fin Φ.numVars =>
              M.minor (m := pnatOfPos A.size hA) (a.val x)
                (decodeTuple A.size hA (Φ.varAr x).1.val code)) hi_eq
          rw [hstep]
          let π : Fin (Φ.varAr i).1.val → Fin (pnatOfPos A.size hA) :=
            decodeTuple A.size hA (Φ.varAr i).1.val code
          let ρ : Fin (pnatOfPos (A.rels R).length hR) → Fin (pnatOfPos A.size hA) :=
            fun r => (A.rels R)[r.val] j
          change M.minor (a.val i) π = M.minor (M.minor (a.val i) σ) ρ
          rw [← M.minor_comp]
          congr 1
          have hdec : π = ρ ∘ σ := by
            simp only [π, ρ, code, composeTupleCode, hR, ↓reduceDIte]
            exact decodeTuple_encodeTuple A.size hA _
          exact hdec
        · cases ht
      · have h0 : Φ.numVars = 0 := by omega
        refine ⟨⟨fun u => (by have := u.isLt; simp [sPMCStruct, h0] at this : False).elim,
          fun R t ht => ?_⟩⟩
        have hlt := (t ⟨0, (sig.ar R).pos⟩).isLt
        simp [sPMCStruct, h0] at hlt
    -- Solution pullback: from `F : I_Φ → B` build `a : MinorAssignment Φ (Pol(A, B))`.
    · intro Φ w _ hw
      obtain ⟨F, rfl⟩ := hw
      let fVal (i : Fin Φ.numVars) : (polMinion A.toRelStruct B.toRelStruct).Elem (Φ.varAr i).1 :=
        { toFun := fun (τ : Fin (Φ.varAr i).1.val → Fin A.size) =>
            let c := encodeTuple A.size τ
            have hc : c < K := (encodeTuple_lt A.size τ).trans_le
              (Nat.pow_le_pow_right hA (Φ.varAr i).2)
            have hu : i.val * K + c < Φ.numVars * K := by
              have hmul : (i.val + 1) * K ≤ Φ.numVars * K := Nat.mul_le_mul_right K i.isLt
              rw [Nat.add_mul, one_mul] at hmul; omega
            F.toFun ⟨sPMCRep N A Φ (i.val * K + c), sPMCRep_lt N A Φ hu⟩
          map_rel := fun R t ht => by
            have hcols : ∀ k : Fin (Φ.varAr i).1.val,
                ∃ idx : Fin (A.rels R).length, (A.rels R)[idx.val] = fun j => t j k := by
              intro k
              obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (ht k)
              exact ⟨⟨idx, hidx⟩, heq⟩
            choose σ hσ using hcols
            have hR : 0 < (A.rels R).length := (σ ⟨0, (Φ.varAr i).1.pos⟩).pos
            let σCode := encodeTuple (A.rels R).length σ
            have hσCode : σCode < (A.rels R).length ^ (Φ.varAr i).1.val :=
              encodeTuple_lt (A.rels R).length σ
            have hcode_eq : ∀ j : Fin (sig.ar R),
                composeTupleCode A R (Φ.varAr i).1.val σCode j = encodeTuple A.size (t j) := by
              intro j
              simp only [composeTupleCode, hR, ↓reduceDIte]
              congr 1
              funext k
              have hdec : decodeTuple (A.rels R).length hR (Φ.varAr i).1.val σCode k = σ k :=
                congrFun (decodeTuple_encodeTuple (A.rels R).length hR σ) k
              have hk : (A.rels R)[(σ k).val] j = (t j : Fin (Φ.varAr i).1.val → Fin A.size) k :=
                congrFun (hσ k) j
              rw [← hk]
              exact congrFun
                (congrArg (fun idx : Fin (A.rels R).length => (A.rels R)[idx.val]) hdec) j
            have htup_mem : (fun j : Fin (sig.ar R) =>
                (⟨sPMCRep N A Φ (i.val * K + encodeTuple A.size (t j)),
                  sPMCRep_lt N A Φ (by
                    have hc : encodeTuple A.size (t j) < sPMCVertBlock N A :=
                      (encodeTuple_lt A.size (t j)).trans_le
                        (Nat.pow_le_pow_right hA (Φ.varAr i).2)
                    have hmul : (i.val + 1) * sPMCVertBlock N A ≤
                        Φ.numVars * sPMCVertBlock N A :=
                      Nat.mul_le_mul_right _ i.isLt
                    rw [Nat.add_mul, one_mul] at hmul; dsimp only [K]; omega)⟩ :
                  Fin (sPMCStruct N A Φ hA).size)) ∈ (sPMCStruct N A Φ hA).rels R := by
              dsimp only [sPMCStruct]
              rw [dite_eq_left_of_eq_true (eq_true hR)]
              change _ ∈ List.flatMap _ _
              simp only [List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_map, List.mem_range]
              refine ⟨i, σCode, hσCode, ?_⟩
              funext j
              apply Fin.ext
              simp only [hcode_eq j]
              rfl
            exact F.map_rel R _ htup_mem }
      have hsat_a : ∀ e ∈ Φ.eqns,
          fVal e.lhs = (polMinion A.toRelStruct B.toRelStruct).minor (fVal e.rhs) e.map := by
        intro e he
        apply RelHom.ext
        funext (τ : Fin (Φ.varAr e.lhs).1.val → Fin A.size)
        change (fVal e.lhs).toFun τ = (fVal e.rhs).toFun (τ ∘ e.map)
        dsimp only [fVal]
        congr 1
        apply Fin.ext
        let cu := encodeTuple A.size τ
        let cv := encodeTuple A.size (τ ∘ e.map)
        let u := e.lhs.val * K + cu
        let v := e.rhs.val * K + cv
        have hcu_lt : cu < A.size ^ (Φ.varAr e.lhs).1.val := encodeTuple_lt A.size τ
        have hcv_lt : cv < A.size ^ (Φ.varAr e.rhs).1.val := encodeTuple_lt A.size (τ ∘ e.map)
        have hcu_K : cu < K := hcu_lt.trans_le (Nat.pow_le_pow_right hA (Φ.varAr e.lhs).2)
        have hcv_K : cv < K := hcv_lt.trans_le (Nat.pow_le_pow_right hA (Φ.varAr e.rhs).2)
        have hu : u < Φ.numVars * K := by
          have hmul : (e.lhs.val + 1) * K ≤ Φ.numVars * K := Nat.mul_le_mul_right K e.lhs.isLt
          rw [Nat.add_mul, one_mul] at hmul; omega
        have hv : v < Φ.numVars * K := by
          have hmul : (e.rhs.val + 1) * K ≤ Φ.numVars * K := Nat.mul_le_mul_right K e.rhs.isLt
          rw [Nat.add_mul, one_mul] at hmul; omega
        by_cases huv : u = v
        · exact congrArg (sPMCRep N A Φ) huv
        · apply sPMCRep_eq_of_conn N A Φ hu hv
          rw [sPMCConn_eq_true_iff N A Φ hu hv]
          apply SimpleGraph.Adj.reachable
          change sPMCAdjRaw N A (minorConditionToRaw Φ).1 (minorConditionToRaw Φ).2 u v = true
          simp only [sPMCAdjRaw, huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
            Bool.or_eq_true]
          left
          unfold sPMCEqMatchRaw
          have hdiv_u : u / K = e.lhs.val := by
            dsimp only [u]
            rw [Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hcu_K, Nat.add_zero]
          have hmod_u : u % K = cu := by
            dsimp only [u]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcu_K]
          have hdiv_v : v / K = e.rhs.val := by
            dsimp only [v]
            rw [Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hcv_K, Nat.add_zero]
          have hmod_v : v % K = cv := by
            dsimp only [v]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcv_K]
          have har_u : ((minorConditionToRaw Φ).1)[e.lhs.val]?.getD 0 = (Φ.varAr e.lhs).1.val := by
            rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [e.lhs.isLt])]; simp
          have har_v : ((minorConditionToRaw Φ).1)[e.rhs.val]?.getD 0 = (Φ.varAr e.rhs).1.val := by
            rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [e.rhs.isLt])]; simp
          dsimp only [K] at hdiv_u hmod_u hdiv_v hmod_v
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
            List.mem_range, hdiv_u, hdiv_v, hmod_u, hmod_v, har_u, har_v]
          refine ⟨⟨hcu_lt, hcv_lt⟩,
            ((e.lhs.val, e.rhs.val),
              (List.finRange (Φ.varAr e.rhs).1.val).map fun r => (e.map r).val),
            ?_, ⟨rfl, rfl⟩, fun r hr => ?_⟩
          · rw [minorConditionToRaw_snd]; exact List.mem_map.mpr ⟨e, he, rfl⟩
          · have hget : ((List.finRange (Φ.varAr e.rhs).1.val).map fun j => (e.map j).val)[r]? =
                some (e.map ⟨r, hr⟩).val := by
              rw [List.getElem?_eq_getElem (by simp [hr])]; simp
            rw [hget, Option.getD_some]
            have h1 : (decodeTuple A.size hA (Φ.varAr e.rhs).1.val cv ⟨r, hr⟩).val =
                (τ (e.map ⟨r, hr⟩)).val :=
              congrArg Fin.val (congrFun (decodeTuple_encodeTuple A.size hA (τ ∘ e.map)) ⟨r, hr⟩)
            have h2 : (decodeTuple A.size hA (Φ.varAr e.lhs).1.val cu (e.map ⟨r, hr⟩)).val =
                (τ (e.map ⟨r, hr⟩)).val :=
              congrArg Fin.val (congrFun (decodeTuple_encodeTuple A.size hA τ) (e.map ⟨r, hr⟩))
            exact h1.trans h2.symm
      refine ⟨⟨fVal, hsat_a⟩, ?_⟩
      change encList encBits _ = encList encBits _; congr 1
      have hlen : (minorConditionToRaw Φ).1.length = Φ.numVars := by
        rw [minorConditionToRaw_fst]; simp
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      have hi : i < Φ.numVars := by simpa [hlen] using hi1
      simp only [List.getElem_map, List.getElem_range]
      have hfin : (List.finRange Φ.numVars)[i]'(by simpa using hi2) = ⟨i, hi⟩ := by simp
      rw [congrArg (fun x : Fin Φ.numVars => encPolElem A B (fVal x)) hfin]
      have har_get : ((minorConditionToRaw Φ).1)[i]?.getD 0 = (Φ.varAr ⟨i, hi⟩).1.val := by
        rw [minorConditionToRaw_fst, List.getElem?_eq_getElem (by simp [hi])]; simp
      have hmin_ar : min (Φ.varAr ⟨i, hi⟩).1.val (N : ℕ) = (Φ.varAr ⟨i, hi⟩).1.val :=
        Nat.min_eq_left (Φ.varAr ⟨i, hi⟩).2
      rw [har_get, hmin_ar, encPolElem_pos A B hA, encList_eq_encList_bits_map (enc := encNat)]
      apply congrArg (encList encBits)
      refine List.ext_getElem (by simp) fun c hc1 hc2 => ?_
      have hc : c < A.size ^ (Φ.varAr ⟨i, hi⟩).1.val := by simpa using hc1
      simp only [List.getElem_map, List.getElem_range]
      have hc_K : c < K := hc.trans_le (Nat.pow_le_pow_right hA (Φ.varAr ⟨i, hi⟩).2)
      have hu : i * K + c < Φ.numVars * K := by
        have hmul : (i + 1) * K ≤ Φ.numVars * K := Nat.mul_le_mul_right K hi
        rw [Nat.add_mul, one_mul] at hmul; omega
      have hrep_lt := sPMCRep_lt N A Φ hu
      rw [frames_encRelHom, List.getElem?_eq_getElem (by simp [sPMCStruct, hrep_lt])]
      simp only [Option.getD_some, List.getElem_map, List.getElem_finRange, fVal]
      have henc : encodeTuple A.size (decodeTuple A.size hA (Φ.varAr ⟨i, hi⟩).1.val c) = c :=
        encodeTuple_decodeTuple A.size hA hc
      congr 1; congr 1; congr 1; apply Fin.ext
      exact (congrArg (fun x => sPMCRep N A Φ (i * K + x)) henc).symm
  -- Degenerate case `A.size = 0`.
  · have hA0 : A.size = 0 := by omega
    let emptyStruct : FinRelStruct sig := ⟨0, fun _ => []⟩
    let g (x : MinorCondition N × List Bool) : List Bool :=
      encList encBits ((List.range (minorConditionToRaw x.1).1.length).map fun _ => [])
    have hg : ComputableInLogSpace g (encPair (encMinorCondition N) encBits) encBits := by
      have hraw : ComputableInLogSpace
          (fun x : MinorCondition N × List Bool => minorConditionToRaw x.1)
          (encPair (encMinorCondition N) encBits) encMinorConditionRaw :=
        (ComputableInLogSpace.of_eq fun Φ => (encMinorCondition_apply N Φ).symm).comp
          (ComputableInLogSpace.fst _ _)
      have hlen := ComputableInLogSpace.listLength.comp' (ComputableInLogSpace.fst' hraw)
      exact (logspace_map_range hlen (ComputableInLogSpace.const ([] : List Bool))).encoding_comp
    refine ⟨fun _ => emptyStruct, g, ComputableInLogSpace.const emptyStruct, hg,
      fun _ _ => ⟨⟨fun v => Fin.elim0 v, fun _ _ ht => by cases ht⟩⟩, fun Φ _ _ _ => ?_⟩
    let fVal (i : Fin Φ.numVars) : (polMinion A.toRelStruct B.toRelStruct).Elem (Φ.varAr i).1 :=
      { toFun := fun τ => (by have := (τ ⟨0, (Φ.varAr i).1.pos⟩).isLt; omega : False).elim
        map_rel := fun R t _ =>
          (by have := (t ⟨0, (sig.ar R).pos⟩ ⟨0, (Φ.varAr i).1.pos⟩).isLt; omega : False).elim }
    have hsat : ∀ e ∈ Φ.eqns,
        fVal e.lhs = (polMinion A.toRelStruct B.toRelStruct).minor (fVal e.rhs) e.map := by
      intro e _; apply RelHom.ext; funext τ
      exact (by have := (τ ⟨0, (Φ.varAr e.lhs).1.pos⟩).isLt; omega : False).elim
    refine ⟨⟨fVal, hsat⟩, ?_⟩
    change encList encBits _ = encList encBits _; congr 1
    have hlen : (minorConditionToRaw Φ).1.length = Φ.numVars := by
      rw [minorConditionToRaw_fst]; simp
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp [encPolElem_zero A B hA0]

end SPMCtoSPCSP

end Papers.arxiv_2504_04639
