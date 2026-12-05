module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.MDPUpperBound
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.TFNP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Tactic

/-!
# NP Deviation Oracle and Oracle-Aided Polynomial-Time Verifier

This module constructs the polynomial-time machinery underlying **Theorem `thm:np-np-upper-bound`**
(`main.tex:577-580, 849-874`):

* `FNPWithOracle` and `searchDomain_mem_NPWithOracle`: oracle functional NP (`FNP^A`) and
  inclusion of its search domains in `NP^A`.
* `gamePrec`, `binRatToFloat`, `gameInduceMat`, `gameDevMat`: rational-to-float game encoding and
  induced floating-point Markov chains.
* `devOracle` (`devOracle_mem_NP : devOracle ∈ NP encBits`): the `NP` oracle deciding existence of
  an `(ε / 2)`-profitable pure unilateral deviation.
* `checkProfile`, `checkConstraints`, `verifyApproxCNE`, `approxCNESearch`, and
  `computableInPolyTimeWithOracle_verifyApproxCNE`: the single-query `P^{devOracle}` verifier for
  `approxCNESearch`.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Oracle functional NP (`FNP^A`) -/

/-- **Oracle functional NP (`FNP^A`)**: binary search relations with polynomially bounded witness
length whose membership predicate is computable in polynomial time with oracle `A`. -/
@[expose] def FNPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    Set (α → List Bool → Prop) :=
  {R | (∃ p : Polynomial ℕ, ∀ a w, R a w → w.length ≤ p.eval (enc a).length) ∧
    ∃ V : α × List Bool → Bool,
      ComputableInPolyTimeWithOracle A V (encPair enc encBits) encBool ∧
      ∀ a w, R a w ↔ V (a, w) = true}

/-- Domains of `FNP^A` search relations belong to `NP^A`. -/
theorem searchDomain_mem_NPWithOracle {A : Set (List Bool)} {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (hR : R ∈ FNPWithOracle A enc) :
    searchDomain R ∈ NPWithOracle A enc := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := hR
  let D : Decoder encBits := ⟨id, fun _ => rfl, ComputableInPolyTime.id'.exists_degree⟩
  refine mem_NPWithOracle.mpr ⟨2 * p + 1, witnessVerifier D V, ?_, ?_⟩
  · have hunf : ComputableInPolyTime (fun x : α × List Bool => (x.1, unframe x.2))
        (encPair enc encBits) (encPair enc encBits) :=
      (ComputableInPolyTime.fst enc encBits).prod
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd enc encBits))
    have hV' : ComputableInPolyTimeWithOracle A (fun x : α × List Bool => V (x.1, unframe x.2))
        (encPair enc encBits) encBool := hV.preprocess hunf
    have hpost : ComputableInPolyTime
        (fun q : (α × List Bool) × Bool =>
          decide (frame (unframe q.1.2) ++ dropFrame q.1.2 = q.1.2) && q.2)
        (encPair (encPair enc encBits) encBool) encBool := by
      have h1 : ComputableInPolyTime (fun q : (α × List Bool) × Bool => q.1.2)
          (encPair (encPair enc encBits) encBool) encBits :=
        (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst _ _)
      have h2 : ComputableInPolyTime (fun q : (α × List Bool) × Bool => q.2)
          (encPair (encPair enc encBits) encBool) encBool :=
        ComputableInPolyTime.snd _ _
      have hf : ComputableInPolyTime
          (fun q : (α × List Bool) × Bool => frame (unframe q.1.2) ++ dropFrame q.1.2)
          (encPair (encPair enc encBits) encBool) encBits :=
        ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.bitsFrame encBits).comp (ComputableInPolyTime.unframe.comp h1))
          (ComputableInPolyTime.dropFrame.comp h1)
      have heq := ComputableInPolyTime.decide_eq' hf h1
      exact ComputableInPolyTime.bool_and' heq h2
    exact hV'.map_with hpost
  · exact isVerifier_witnessVerifier D (fun a w => (hRV a w).symm)
      fun a w h => ⟨w, h, hp a w h⟩

/-! ### Precision parameter and rational-to-float conversion -/

/-- Unary working precision `ℓ = 1000 n^2 + ⌈log_2(eps.den)⌉ + 10` for `thm:np-np-upper-bound`. -/
@[expose] def gamePrec (g : GameInstance) : ℕ :=
  1000 * g.numVertices ^ 2 + g.eps.den.size + 10

theorem gamePrec_eq (g : GameInstance) :
    gamePrec g = 1000 * g.numVertices ^ 2 + g.eps.den.size + 10 := rfl

/-- Convert a nonnegative binary rational `q` to an `ℓ`-bit floating-point approximation. -/
@[expose] def binRatToFloat (ℓ : ℕ) (q : BinRat) : FloatNum :=
  if q.num = 0 then ⟨0, 0⟩
  else fpDiv ℓ (fpNorm ℓ q.num 0) (fpNorm ℓ q.den 0)

theorem binRatToFloat_isPrec (ℓ : ℕ) (q : BinRat) : (binRatToFloat ℓ q).IsPrec ℓ := by
  unfold binRatToFloat
  split_ifs
  · exact Nat.two_pow_pos ℓ
  · exact fpDiv_isPrec ℓ _ _

theorem binRatToFloat_isClose {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {q : BinRat} (hd : 0 < q.den) :
    IsClose ℓ 3 (binRatToFloat ℓ q).val q.val := by
  unfold binRatToFloat
  split_ifs with h0
  · rw [FloatNum.val_zero_mantissa, BinRat.val_eq_div, h0, Nat.cast_zero, zero_div]
    exact IsClose.zero_zero ℓ 3
  · have hn : IsClose ℓ 1 (fpNorm ℓ q.num 0).val (q.num : ℝ) := by
      simpa using fpNorm_isClose hℓ q.num 0
    have hdn : IsClose ℓ 1 (fpNorm ℓ q.den 0).val (q.den : ℝ) := by
      simpa using fpNorm_isClose hℓ q.den 0
    have hdR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hd
    rw [BinRat.val_eq_div]
    simpa using fpDiv_isClose hℓ hn hdn hdR

private theorem computableInPolyTime_gamePrec {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => gamePrec (f a)) enc encUnary := by
  unfold gamePrec
  have hn := computableInPolyTime_game_numVertices hf
  have hden := computableInPolyTime_binRat_den (computableInPolyTime_game_eps hf)
  have hsz : ComputableInPolyTime (fun a => (f a).eps.den.size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hden
  have hsq : ComputableInPolyTime (fun a => 1000 * (f a).numVertices ^ 2) enc encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 1000)
      ((ComputableInPolyTime.unary_pow 2).comp hn)
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hsq hsz)
    (ComputableInPolyTime.const 10)

private theorem computableInPolyTime_binRatToFloat {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {q : α → BinRat}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hq : ComputableInPolyTime q enc encBinRat) :
    ComputableInPolyTime (fun a => binRatToFloat (ℓ a) (q a)) enc encFloatNum := by
  unfold binRatToFloat
  have hnum := computableInPolyTime_binRat_num hq
  have hden := computableInPolyTime_binRat_den hq
  have h0 := ComputableInPolyTime.decide_eq' hnum (ComputableInPolyTime.const 0)
  have hfn := computableInPolyTime_fpNorm hℓ hnum (ComputableInPolyTime.const (0 : ℤ))
  have hfd := computableInPolyTime_fpNorm hℓ hden (ComputableInPolyTime.const (0 : ℤ))
  have hdiv := computableInPolyTime_fpDiv hℓ hfn hfd
  simpa only [decide_eq_true_eq] using h0.ite (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum)) hdiv

private theorem computableInPolyTime_unary_lt {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private theorem computableInPolyTime_unary_le {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by
  have hnot := ComputableInPolyTime.bool_not.comp (computableInPolyTime_unary_lt hg hf)
  have heq : (fun a => decide (f a ≤ g a)) = fun a => !decide (g a < f a) := funext fun a => by
    by_cases h : g a < f a
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  exact heq ▸ hnot

private theorem computableInPolyTime_binary_le {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by
  have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hg hf)
  have heq : (fun a => decide (f a ≤ g a)) = fun a => !decide (g a < f a) := funext fun a => by
    by_cases h : g a < f a
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  exact heq ▸ hnot

private theorem computableInPolyTime_option_some {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun a => some (f a)) encA (encOption encB) := by
  have hbits : ComputableInPolyTime (fun a => encB (f a)) encA encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp hf
  have hcons : ComputableInPolyTime (fun a => [true] ++ encB (f a)) encA encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hbits
  exact hcons.of_enc_eq fun a => by simp [encOption_some]

/-! ### Induced floating-point Markov chains for games and single-player deviations -/

/-- Terminal indicator mask for a `GameInstance`. -/
@[expose] def gameIsTermList (g : GameInstance) : List Bool :=
  (List.range g.numVertices).map fun v => (g.edges.getD v []).isEmpty

/-- Terminal payoff list for player `p` in a `GameInstance`. -/
@[expose] def gamePlayerPayoffs (g : GameInstance) (p : ℕ) : List BinRat :=
  (List.range g.numVertices).map fun v => (g.payoffs.getD v []).getD p BinRat.zero

/-- Floating-point weight matrix induced by profile matrix `W` on `g` (converting rational
stochastic transitions at precision `gamePrec g`). -/
@[expose] def gameInduceMat (g : GameInstance) (W : FloatMat) : FloatMat :=
  let ℓ := gamePrec g
  (List.range g.numVertices).map fun v =>
    (List.range g.numVertices).map fun w =>
      if (g.edges.getD v []).isEmpty then
        if w = v then ⟨1, 0⟩ else ⟨0, 0⟩
      else
        match g.owners.getD v none with
        | none => binRatToFloat ℓ ((g.probs.getD v []).getD w BinRat.zero)
        | some _ => matGet W v w

/-- Floating-point weight matrix when player `p` unilaterally deviates to pure strategy `π`
against profile matrix `W`. -/
@[expose] def gameDevMat (g : GameInstance) (W : FloatMat) (p : ℕ) (π : List ℕ) : FloatMat :=
  let ℓ := gamePrec g
  (List.range g.numVertices).map fun v =>
    (List.range g.numVertices).map fun w =>
      if (g.edges.getD v []).isEmpty then
        if w = v then ⟨1, 0⟩ else ⟨0, 0⟩
      else
        match g.owners.getD v none with
        | none => binRatToFloat ℓ ((g.probs.getD v []).getD w BinRat.zero)
        | some q =>
          if q = p then (if w = π.getD v 0 then ⟨1, 0⟩ else ⟨0, 0⟩)
          else matGet W v w

theorem gameIsTermList_getD {g : GameInstance} {v : ℕ} (hv : v < g.numVertices) :
    (gameIsTermList g).getD v false = (g.edges.getD v []).isEmpty := by
  unfold gameIsTermList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  simp

theorem gamePlayerPayoffs_getD {g : GameInstance} (p : ℕ) {v : ℕ} (hv : v < g.numVertices) :
    (gamePlayerPayoffs g p).getD v BinRat.zero = (g.payoffs.getD v []).getD p BinRat.zero := by
  unfold gamePlayerPayoffs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  simp

theorem gameInduceMat_matToFin {g : GameInstance} (W : FloatMat) (i j : Fin g.numVertices) :
    matToFin (gameInduceMat g W) i j =
      if (g.edges.getD i.1 []).isEmpty then
        if j.1 = i.1 then ⟨1, 0⟩ else ⟨0, 0⟩
      else
        match g.owners.getD i.1 none with
        | none => binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)
        | some _ => matGet W i.1 j.1 := by
  rw [matToFin_apply, matGet_eq]
  unfold gameInduceMat
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range j.2]
  simp only [Option.map_some, Option.getD_some]

theorem gameDevMat_matToFin {g : GameInstance} (W : FloatMat) (p : ℕ) (π : List ℕ)
    (i j : Fin g.numVertices) :
    matToFin (gameDevMat g W p π) i j =
      if (g.edges.getD i.1 []).isEmpty then
        if j.1 = i.1 then ⟨1, 0⟩ else ⟨0, 0⟩
      else
        match g.owners.getD i.1 none with
        | none => binRatToFloat (gamePrec g) ((g.probs.getD i.1 []).getD j.1 BinRat.zero)
        | some q =>
          if q = p then (if j.1 = π.getD i.1 0 then ⟨1, 0⟩ else ⟨0, 0⟩)
          else matGet W i.1 j.1 := by
  rw [matToFin_apply, matGet_eq]
  unfold gameDevMat
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range j.2]
  simp only [Option.map_some, Option.getD_some]

private theorem computableInPolyTime_gameIsTermList {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => gameIsTermList (f a)) enc (encList encBool) := by
  unfold gameIsTermList
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
    (ComputableInPolyTime.range.comp (computableInPolyTime_game_numVertices hf)) ?_
  have hedges := ComputableInPolyTime.listGetDWithInput
    ((computableInPolyTime_game_edges hf).comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary) []
  exact (ComputableInPolyTime.listIsEmpty' encUnary).comp hedges

private theorem computableInPolyTime_gamePlayerPayoffs {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} {p : α → ℕ}
    (hf : ComputableInPolyTime f enc encGameInstance)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun a => gamePlayerPayoffs (f a) (p a)) enc (encList encBinRat) := by
  unfold gamePlayerPayoffs
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBinRat)
    (ComputableInPolyTime.range.comp (computableInPolyTime_game_numVertices hf)) ?_
  have hrow := ComputableInPolyTime.listGetDWithInput
    ((computableInPolyTime_game_payoffs hf).comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary) []
  exact ComputableInPolyTime.listGetDWithInput hrow
    (hp.comp (ComputableInPolyTime.fst enc encUnary)) BinRat.zero

private theorem computableInPolyTime_gameInduceMat {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} {W : α → FloatMat}
    (hf : ComputableInPolyTime f enc encGameInstance)
    (hW : ComputableInPolyTime W enc encFloatMat) :
    ComputableInPolyTime (fun a => gameInduceMat (f a) (W a)) enc encFloatMat := by
  unfold gameInduceMat
  have hn := computableInPolyTime_game_numVertices hf
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encFloatNum)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
  have hf1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => f q.1.1)
      (encPair (encPair enc encUnary) encUnary) encGameInstance :=
    hf.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hW1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => W q.1.1)
      (encPair (encPair enc encUnary) encUnary) encFloatMat :=
    hW.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hterm := (ComputableInPolyTime.listIsEmpty' encUnary).comp
    (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_edges hf1) hv1 [])
  have hown := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_game_owners hf1) hv1 none
  have hisNone := ComputableInPolyTime.decide_eq' hown (ComputableInPolyTime.const none)
  have hprob := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_probs hf1) hv1 [])
    hw1 BinRat.zero
  have hfl := computableInPolyTime_binRatToFloat (computableInPolyTime_gamePrec hf1) hprob
  have hget := computableInPolyTime_matGet hW1 hv1 hw1
  have heq := ComputableInPolyTime.decide_eq' hw1 hv1
  have hbr1 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  have htot := hterm.ite hbr1 (hisNone.ite hfl hget)
  have hfun : (fun q : (α × ℕ) × ℕ =>
      if ((f q.1.1).edges.getD q.1.2 []).isEmpty then
        if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩
      else if decide ((f q.1.1).owners.getD q.1.2 none = none) then
        binRatToFloat (gamePrec (f q.1.1)) (((f q.1.1).probs.getD q.1.2 []).getD q.2 BinRat.zero)
      else matGet (W q.1.1) q.1.2 q.2) =
    (fun q : (α × ℕ) × ℕ =>
      if ((f q.1.1).edges.getD q.1.2 []).isEmpty then
        if q.2 = q.1.2 then ⟨1, 0⟩ else ⟨0, 0⟩
      else match (f q.1.1).owners.getD q.1.2 none with
        | none => binRatToFloat (gamePrec (f q.1.1))
            (((f q.1.1).probs.getD q.1.2 []).getD q.2 BinRat.zero)
        | some _ => matGet (W q.1.1) q.1.2 q.2) := by
    funext q; cases (f q.1.1).owners.getD q.1.2 none <;> simp
  exact hfun ▸ htot

private theorem computableInPolyTime_gameDevMat {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} {W : α → FloatMat} {p : α → ℕ} {π : α → List ℕ}
    (hf : ComputableInPolyTime f enc encGameInstance)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hp : ComputableInPolyTime p enc encUnary)
    (hπ : ComputableInPolyTime π enc (encList encUnary)) :
    ComputableInPolyTime (fun a => gameDevMat (f a) (W a) (p a) (π a)) enc encFloatMat := by
  unfold gameDevMat
  have hn := computableInPolyTime_game_numVertices hf
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encFloatNum)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
  have hf1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => f q.1.1)
      (encPair (encPair enc encUnary) encUnary) encGameInstance :=
    hf.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hW1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => W q.1.1)
      (encPair (encPair enc encUnary) encUnary) encFloatMat :=
    hW.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hp1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => p q.1.1)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    hp.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hπ1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => π q.1.1)
      (encPair (encPair enc encUnary) encUnary) (encList encUnary) :=
    hπ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hterm := (ComputableInPolyTime.listIsEmpty' encUnary).comp
    (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_edges hf1) hv1 [])
  have hown := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_game_owners hf1) hv1 none
  have hisNone := ComputableInPolyTime.decide_eq' hown (ComputableInPolyTime.const none)
  have hisP := ComputableInPolyTime.decide_eq' hown (computableInPolyTime_option_some hp1)
  have hprob := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_probs hf1) hv1 [])
    hw1 BinRat.zero
  have hfl := computableInPolyTime_binRatToFloat (computableInPolyTime_gamePrec hf1) hprob
  have hget := computableInPolyTime_matGet hW1 hv1 hw1
  have hπv := ComputableInPolyTime.listGetDWithInput hπ1 hv1 0
  have heq_wv := ComputableInPolyTime.decide_eq' hw1 hv1
  have heq_wπ := ComputableInPolyTime.decide_eq' hw1 hπv
  have hbr1 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq_wv.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  have hbrP : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        if decide (q.2 = (π q.1.1).getD q.1.2 0) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq_wπ.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  have htot := hterm.ite hbr1 (hisNone.ite hfl (hisP.ite hbrP hget))
  have hfun : (fun q : (α × ℕ) × ℕ =>
      if ((f q.1.1).edges.getD q.1.2 []).isEmpty then
        if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩
      else if decide ((f q.1.1).owners.getD q.1.2 none = none) then
        binRatToFloat (gamePrec (f q.1.1)) (((f q.1.1).probs.getD q.1.2 []).getD q.2 BinRat.zero)
      else if decide ((f q.1.1).owners.getD q.1.2 none = some (p q.1.1)) then
        if decide (q.2 = (π q.1.1).getD q.1.2 0) then ⟨1, 0⟩ else ⟨0, 0⟩
      else matGet (W q.1.1) q.1.2 q.2) =
    (fun q : (α × ℕ) × ℕ =>
      if ((f q.1.1).edges.getD q.1.2 []).isEmpty then
        if q.2 = q.1.2 then ⟨1, 0⟩ else ⟨0, 0⟩
      else match (f q.1.1).owners.getD q.1.2 none with
        | none => binRatToFloat (gamePrec (f q.1.1))
            (((f q.1.1).probs.getD q.1.2 []).getD q.2 BinRat.zero)
        | some r =>
          if r = p q.1.1 then (if q.2 = (π q.1.1).getD q.1.2 0 then ⟨1, 0⟩ else ⟨0, 0⟩)
          else matGet (W q.1.1) q.1.2 q.2) := by
    funext q; cases (f q.1.1).owners.getD q.1.2 none <;> simp
  exact hfun ▸ htot

/-! ### NP deviation oracle `devOracle` -/

/-- Encoding of oracle queries `(g, W)` (game instance + floating-point strategy profile). -/
abbrev encDevQuery : GameInstance × FloatMat ↪ List Bool :=
  encPair encGameInstance encFloatMat

/-- Polynomial-time decoder for `FloatMat`. -/
def decFloatMat : Decoder encFloatMat :=
  Decoder.list (Decoder.list decFloatNum)

/-- Polynomial-time decoder for `encDevQuery`. -/
def decDevQuery : Decoder encDevQuery :=
  Decoder.pair decGameInstance decFloatMat

/-- Polynomial-time check witnessing that player `p` has a pure stationary deviation `π`
improving her approximated expected payoff by strictly more than `ε / 2`. -/
@[expose] def checkDevWitness (x : (GameInstance × FloatMat) × (ℕ × List ℕ)) : Bool :=
  let g := x.1.1
  let W := x.1.2
  let p := x.2.1
  let π := x.2.2
  let ℓ := gamePrec g
  let isT := gameIsTermList g
  let pays := gamePlayerPayoffs g p
  let validP := decide (p < g.numPlayers)
  let validLen := decide (π.length = g.numVertices)
  let validChoices := (List.range g.numVertices).all fun v =>
    if decide (g.owners.getD v none = some p) && !((g.edges.getD v []).isEmpty) then
      (g.edges.getD v []).any (fun w => decide (w = π.getD v 0)) &&
        decide (π.getD v 0 < g.numVertices)
    else
      decide (π.getD v 0 = 0)
  let sBase := approxPayoffScaled ℓ g.numVertices (gameInduceMat g W) isT pays g.init
  let sDev := approxPayoffScaled ℓ g.numVertices (gameDevMat g W p π) isT pays g.init
  let profitable := decide (2 * sBase * g.eps.den + g.eps.num * 2 ^ (2 * ℓ) < 2 * sDev * g.eps.den)
  validP && validLen && validChoices && profitable

theorem checkDevWitness_eq (g : GameInstance) (W : FloatMat) (p : ℕ) (π : List ℕ) :
    checkDevWitness ((g, W), (p, π)) =
      let ℓ := gamePrec g
      let isT := gameIsTermList g
      let pays := gamePlayerPayoffs g p
      let validP := decide (p < g.numPlayers)
      let validLen := decide (π.length = g.numVertices)
      let validChoices := (List.range g.numVertices).all fun v =>
        if decide (g.owners.getD v none = some p) && !((g.edges.getD v []).isEmpty) then
          (g.edges.getD v []).any (fun w => decide (w = π.getD v 0)) &&
            decide (π.getD v 0 < g.numVertices)
        else
          decide (π.getD v 0 = 0)
      let sBase := approxPayoffScaled ℓ g.numVertices (gameInduceMat g W) isT pays g.init
      let sDev := approxPayoffScaled ℓ g.numVertices (gameDevMat g W p π) isT pays g.init
      let profitable :=
        decide (2 * sBase * g.eps.den + g.eps.num * 2 ^ (2 * ℓ) < 2 * sDev * g.eps.den)
      validP && validLen && validChoices && profitable := rfl

theorem computableInPolyTime_checkDevWitness :
    ComputableInPolyTime checkDevWitness
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encBool := by
  unfold checkDevWitness
  have hg : ComputableInPolyTime (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) => x.1.1)
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encGameInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hW : ComputableInPolyTime (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) => x.1.2)
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encFloatMat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) => x.2.1)
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hπ : ComputableInPolyTime (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) => x.2.2)
      (encPair encDevQuery (encPair encUnary (encList encUnary))) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hn := computableInPolyTime_game_numVertices hg
  have hℓ := computableInPolyTime_gamePrec hg
  have hisT := computableInPolyTime_gameIsTermList hg
  have hpays := computableInPolyTime_gamePlayerPayoffs hg hp
  have hvalidP := computableInPolyTime_unary_lt hp (computableInPolyTime_game_numPlayers hg)
  have hvalidLen := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length encUnary).comp hπ) hn
  have hvalidChoices : ComputableInPolyTime
      (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) =>
        (List.range x.1.1.numVertices).all fun v =>
          if decide (x.1.1.owners.getD v none = some x.2.1) &&
              !((x.1.1.edges.getD v []).isEmpty) then
            (x.1.1.edges.getD v []).any (fun w => decide (w = x.2.2.getD v 0)) &&
              decide (x.2.2.getD v 0 < x.1.1.numVertices)
          else decide (x.2.2.getD v 0 = 0))
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encBool := by
    refine ComputableInPolyTime.allWith
      (encP := encPair encDevQuery (encPair encUnary (encList encUnary)))
      (encA := encUnary)
      (test := fun q : ((GameInstance × FloatMat) × (ℕ × List ℕ)) × ℕ =>
        if decide (q.1.1.1.owners.getD q.2 none = some q.1.2.1) &&
            !((q.1.1.1.edges.getD q.2 []).isEmpty) then
          (q.1.1.1.edges.getD q.2 []).any (fun w => decide (w = q.1.2.2.getD q.2 0)) &&
            decide (q.1.2.2.getD q.2 0 < q.1.1.1.numVertices)
        else decide (q.1.2.2.getD q.2 0 = 0))
      (par := fun x => x) (list := fun x => List.range x.1.1.numVertices)
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    have hq1 := ComputableInPolyTime.fst
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encUnary
    have hv := ComputableInPolyTime.snd
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encUnary
    have hg1 := hg.comp hq1
    have hp1 := hp.comp hq1
    have hπ1 := hπ.comp hq1
    have hown := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_game_owners hg1) hv none
    have hisP := ComputableInPolyTime.decide_eq' hown (computableInPolyTime_option_some hp1)
    have hedg := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_edges hg1) hv []
    have hne := ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encUnary).comp hedg)
    have hcond := ComputableInPolyTime.bool_and' hisP hne
    have hπv := ComputableInPolyTime.listGetDWithInput hπ1 hv 0
    have hany : ComputableInPolyTime
        (fun q : ((GameInstance × FloatMat) × (ℕ × List ℕ)) × ℕ =>
          (q.1.1.1.edges.getD q.2 []).any fun w => decide (w = q.1.2.2.getD q.2 0))
        (encPair (encPair encDevQuery (encPair encUnary (encList encUnary))) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary) hedg ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd _ _)
        (hπv.comp (ComputableInPolyTime.fst _ _))
    have hlt := computableInPolyTime_unary_lt hπv (computableInPolyTime_game_numVertices hg1)
    have hbrT := ComputableInPolyTime.bool_and' hany hlt
    have hbrF := ComputableInPolyTime.decide_eq' hπv (ComputableInPolyTime.const 0)
    exact hcond.ite hbrT hbrF
  have hsBase := computableInPolyTime_approxPayoffScaled hℓ hn
    (computableInPolyTime_gameInduceMat hg hW) hisT hpays (computableInPolyTime_game_init hg)
  have hsDev := computableInPolyTime_approxPayoffScaled hℓ hn
    (computableInPolyTime_gameDevMat hg hW hp hπ) hisT hpays (computableInPolyTime_game_init hg)
  have h2ℓ : ComputableInPolyTime
      (fun x : (GameInstance × FloatMat) × (ℕ × List ℕ) => 2 ^ (2 * gamePrec x.1.1))
      (encPair encDevQuery (encPair encUnary (encList encUnary))) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hℓ)
  have hepsN := computableInPolyTime_binRat_num (computableInPolyTime_game_eps hg)
  have hepsD := computableInPolyTime_binRat_den (computableInPolyTime_game_eps hg)
  have hlhs1 := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hsBase)).prod hepsD)
  have hlhs2 := ComputableInPolyTime.binary_mul.comp (hepsN.prod h2ℓ)
  have hlhs := ComputableInPolyTime.binary_add' hlhs1 hlhs2
  have hrhs := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hsDev)).prod hepsD)
  have hprof := ComputableInPolyTime.binary_lt' hlhs hrhs
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hvalidP hvalidLen) hvalidChoices)
    hprof

/-- **The `NP` deviation oracle language**: encoded pairs `(g, W)` for which some player `p` has
a pure stationary deviation `π` improving her approximated expected payoff by strictly more than
`ε / 2`. -/
@[expose] def devOracle : Set (List Bool) :=
  {q | ∃ (g : GameInstance) (W : FloatMat) (p : ℕ) (π : List ℕ),
    q = encDevQuery (g, W) ∧ checkDevWitness ((g, W), (p, π)) = true}

/-- The deviation oracle `devOracle` belongs to `NP`. -/
theorem devOracle_mem_NP : devOracle ∈ NP encBits := by
  let encW := encPair encDevQuery (encPair encUnary (encList encUnary))
  let decW : Decoder encW :=
    Decoder.pair decDevQuery (Decoder.pair Decoder.unary (Decoder.list Decoder.unary))
  have hcheck : ComputableInPolyTime
      (fun x : List Bool × ((GameInstance × FloatMat) × (ℕ × List ℕ)) =>
        decide (encDevQuery x.2.1 = x.1) && checkDevWitness x.2)
      (encPair encBits encW) encBool := by
    have henc : ComputableInPolyTime
        (fun x : List Bool × ((GameInstance × FloatMat) × (ℕ × List ℕ)) => encDevQuery x.2.1)
        (encPair encBits encW) encBits :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have heq := ComputableInPolyTime.decide_eq' henc (ComputableInPolyTime.fst encBits encW)
    have hdev := computableInPolyTime_checkDevWitness.comp (ComputableInPolyTime.snd encBits encW)
    exact ComputableInPolyTime.bool_and' heq hdev
  refine mem_NP_of_check (p := Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 10)
    decW hcheck ?_ ?_
  · intro q w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨w.1.1, w.1.2, w.2.1, w.2.2, hw.1.symm, hw.2⟩
  · rintro q ⟨g, W, p, π, rfl, hdev⟩
    refine ⟨((g, W), (p, π)), by simp [hdev], ?_⟩
    have hdev' := hdev
    unfold checkDevWitness at hdev'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hdev'
    obtain ⟨⟨⟨hp_lt, hπ_len⟩, hchoices⟩, _⟩ := hdev'
    set L := (encDevQuery (g, W)).length
    have hgL : (encGameInstance g).length ≤ L := by
      dsimp only [L, encDevQuery]; rw [length_encPair]; dsimp only; omega
    have hnL : g.numVertices ≤ L := g.game_numVertices_le_encLen.trans hgL
    have hkL : g.numPlayers ≤ L := g.game_numPlayers_le_encLen.trans hgL
    have hπ_bd : ∀ u ∈ π, (encUnary u).length ≤ L := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi' : i < g.numVertices := by omega
      have hci := hchoices i hi'
      have hget : π.getD i 0 = π[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hget] at hci
      have hule : π[i] ≤ L := by
        split_ifs at hci
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hci; omega
        · simp only [decide_eq_true_eq] at hci; omega
      simpa [encUnary_apply, List.length_replicate] using hule
    have hπ_len_enc : (encList encUnary π).length ≤ L * (2 * L + 1) := by
      have h := length_encList_le_of_forall encUnary hπ_bd
      rw [hπ_len] at h
      exact h.trans (Nat.mul_le_mul_right _ hnL)
    have hp_enc : (encUnary p).length ≤ L := by
      simpa [encUnary_apply, List.length_replicate] using (le_of_lt hp_lt).trans hkL
    have hpair_len :
        (encPair encDevQuery (encPair encUnary (encList encUnary)) ((g, W), (p, π))).length =
        2 * L + 1 + (2 * (encUnary p).length + 1 + (encList encUnary π).length) := by
      dsimp only [L, encDevQuery]
      rw [length_encPair, length_encPair, length_encPair]
    rw [hpair_len]
    simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsq : L ≤ L ^ 2 + 1 := by cases L <;> nlinarith
    nlinarith

/-! ### Profile & constraint checker and FNP^{devOracle} verifier -/

/-- Check that `W` is a valid `n × n` `gamePrec g`-bit floating-point strategy profile for `g`. -/
@[expose] def checkProfile (g : GameInstance) (W : FloatMat) : Bool :=
  let ℓ := gamePrec g
  let dimOk := decide (W.length = g.numVertices) &&
    W.all fun row => decide (row.length = g.numVertices)
  let precOk := (List.range g.numVertices).all fun v =>
    (List.range g.numVertices).all fun w => decide ((matGet W v w).mantissa.size ≤ ℓ)
  let rowsOk := (List.range g.numVertices).all fun v =>
    if decide (g.owners.getD v none = none) || (g.edges.getD v []).isEmpty then true
    else
      ((List.range g.numVertices).any fun w =>
        (g.edges.getD v []).any (fun u => decide (u = w)) &&
          decide (0 < (matGet W v w).mantissa)) &&
      ((List.range g.numVertices).all fun w =>
        (g.edges.getD v []).any (fun u => decide (u = w)) ||
          decide ((matGet W v w).mantissa = 0))
  dimOk && precOk && rowsOk

/-- Check that for every player `p < g.numPlayers`, the approximated expected payoff satisfies
`x_p - ε / 4 ≤ S_p / 2^{2ℓ} ≤ y_p + ε / 4`. -/
@[expose] def checkConstraints (g : GameInstance) (W : FloatMat) : Bool :=
  let ℓ := gamePrec g
  let isT := gameIsTermList g
  let M := gameInduceMat g W
  let D := 2 ^ (2 * ℓ)
  (List.range g.numPlayers).all fun p =>
    let S := approxPayoffScaled ℓ g.numVertices M isT (gamePlayerPayoffs g p) g.init
    let x := g.lower.getD p BinRat.zero
    let y := g.upper.getD p BinRat.zero
    let loOk := decide (4 * x.num * g.eps.den * D ≤
      4 * S * x.den * g.eps.den + g.eps.num * x.den * D)
    let hiOk := decide (4 * S * y.den * g.eps.den ≤
      4 * y.num * g.eps.den * D + g.eps.num * y.den * D)
    loOk && hiOk

theorem checkProfile_eq (g : GameInstance) (W : FloatMat) :
    checkProfile g W =
      let ℓ := gamePrec g
      let dimOk := decide (W.length = g.numVertices) &&
        W.all fun row => decide (row.length = g.numVertices)
      let precOk := (List.range g.numVertices).all fun v =>
        (List.range g.numVertices).all fun w => decide ((matGet W v w).mantissa.size ≤ ℓ)
      let rowsOk := (List.range g.numVertices).all fun v =>
        if decide (g.owners.getD v none = none) || (g.edges.getD v []).isEmpty then true
        else
          ((List.range g.numVertices).any fun w =>
            (g.edges.getD v []).any (fun u => decide (u = w)) &&
              decide (0 < (matGet W v w).mantissa)) &&
          ((List.range g.numVertices).all fun w =>
            (g.edges.getD v []).any (fun u => decide (u = w)) ||
              decide ((matGet W v w).mantissa = 0))
      dimOk && precOk && rowsOk := rfl

theorem checkConstraints_eq (g : GameInstance) (W : FloatMat) :
    checkConstraints g W =
      let ℓ := gamePrec g
      let isT := gameIsTermList g
      let M := gameInduceMat g W
      let D := 2 ^ (2 * ℓ)
      (List.range g.numPlayers).all fun p =>
        let S := approxPayoffScaled ℓ g.numVertices M isT (gamePlayerPayoffs g p) g.init
        let x := g.lower.getD p BinRat.zero
        let y := g.upper.getD p BinRat.zero
        let loOk := decide (4 * x.num * g.eps.den * D ≤
          4 * S * x.den * g.eps.den + g.eps.num * x.den * D)
        let hiOk := decide (4 * S * y.den * g.eps.den ≤
          4 * y.num * g.eps.den * D + g.eps.num * y.den * D)
        loOk && hiOk := rfl

private theorem computableInPolyTime_checkProfile :
    ComputableInPolyTime (fun x : GameInstance × FloatMat => checkProfile x.1 x.2)
      encDevQuery encBool := by
  unfold checkProfile
  have hg := ComputableInPolyTime.fst encGameInstance encFloatMat
  have hW := ComputableInPolyTime.snd encGameInstance encFloatMat
  have hn := computableInPolyTime_game_numVertices hg
  have hℓ := computableInPolyTime_gamePrec hg
  have hdim1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length (encList encFloatNum)).comp hW) hn
  have hdim2 : ComputableInPolyTime (fun x : GameInstance × FloatMat =>
      x.2.all fun row => decide (row.length = x.1.numVertices)) encDevQuery encBool := by
    refine ComputableInPolyTime.allWith (encP := encDevQuery) (encA := encList encFloatNum)
      (test := fun q : (GameInstance × FloatMat) × List FloatNum =>
        decide (q.2.length = q.1.1.numVertices))
      (par := fun x => x) (list := fun x => x.2) ?_ ComputableInPolyTime.id' hW
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length encFloatNum).comp (ComputableInPolyTime.snd _ _))
      (hn.comp (ComputableInPolyTime.fst _ _))
  have hdim := ComputableInPolyTime.bool_and' hdim1 hdim2
  have hprec : ComputableInPolyTime (fun x : GameInstance × FloatMat =>
      (List.range x.1.numVertices).all fun v =>
        (List.range x.1.numVertices).all fun w =>
          decide ((matGet x.2 v w).mantissa.size ≤ gamePrec x.1)) encDevQuery encBool := by
    refine ComputableInPolyTime.allWith (encP := encDevQuery) (encA := encUnary)
      (test := fun q : (GameInstance × FloatMat) × ℕ =>
        (List.range q.1.1.numVertices).all fun w =>
          decide ((matGet q.1.2 q.2 w).mantissa.size ≤ gamePrec q.1.1))
      (par := fun x => x) (list := fun x => List.range x.1.numVertices)
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    refine ComputableInPolyTime.allWith (encP := encPair encDevQuery encUnary) (encA := encUnary)
      (test := fun r : ((GameInstance × FloatMat) × ℕ) × ℕ =>
        decide ((matGet r.1.1.2 r.1.2 r.2).mantissa.size ≤ gamePrec r.1.1.1))
      (par := fun q => q) (list := fun q => List.range q.1.1.numVertices)
      ?_ ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ _)))
    have hq1 := (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair encDevQuery encUnary) encUnary)
    have hv := (ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst (encPair encDevQuery encUnary) encUnary)
    have hw := ComputableInPolyTime.snd (encPair encDevQuery encUnary) encUnary
    have hent := computableInPolyTime_matGet (hW.comp hq1) hv hw
    have hsz := ComputableInPolyTime.binary_size.comp (computableInPolyTime_floatNum_mantissa hent)
    exact computableInPolyTime_unary_le hsz (hℓ.comp hq1)
  have hrows : ComputableInPolyTime (fun x : GameInstance × FloatMat =>
      (List.range x.1.numVertices).all fun v =>
        if decide (x.1.owners.getD v none = none) || (x.1.edges.getD v []).isEmpty then true
        else
          ((List.range x.1.numVertices).any fun w =>
            (x.1.edges.getD v []).any (fun u => decide (u = w)) &&
              decide (0 < (matGet x.2 v w).mantissa)) &&
          ((List.range x.1.numVertices).all fun w =>
            (x.1.edges.getD v []).any (fun u => decide (u = w)) ||
              decide ((matGet x.2 v w).mantissa = 0))) encDevQuery encBool := by
    refine ComputableInPolyTime.allWith (encP := encDevQuery) (encA := encUnary)
      (test := fun q : (GameInstance × FloatMat) × ℕ =>
        if decide (q.1.1.owners.getD q.2 none = none) || (q.1.1.edges.getD q.2 []).isEmpty then true
        else
          ((List.range q.1.1.numVertices).any fun w =>
            (q.1.1.edges.getD q.2 []).any (fun u => decide (u = w)) &&
              decide (0 < (matGet q.1.2 q.2 w).mantissa)) &&
          ((List.range q.1.1.numVertices).all fun w =>
            (q.1.1.edges.getD q.2 []).any (fun u => decide (u = w)) ||
              decide ((matGet q.1.2 q.2 w).mantissa = 0)))
      (par := fun x => x) (list := fun x => List.range x.1.numVertices)
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    have hq1 := ComputableInPolyTime.fst encDevQuery encUnary
    have hv := ComputableInPolyTime.snd encDevQuery encUnary
    have hg1 := hg.comp hq1
    have hown := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_game_owners hg1) hv none
    have hisNone := ComputableInPolyTime.decide_eq' hown (ComputableInPolyTime.const none)
    have hedg := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_game_edges hg1) hv []
    have hempty := (ComputableInPolyTime.listIsEmpty' encUnary).comp hedg
    have hskip := ComputableInPolyTime.bool_or' hisNone hempty
    have hn1 := hn.comp hq1
    have hmem_fn : ComputableInPolyTime
        (fun r : ((GameInstance × FloatMat) × ℕ) × ℕ =>
          (r.1.1.1.edges.getD r.1.2 []).any fun u => decide (u = r.2))
        (encPair (encPair encDevQuery encUnary) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary)
        (hedg.comp (ComputableInPolyTime.fst _ _)) ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd (encPair encDevQuery encUnary) encUnary).comp
          (ComputableInPolyTime.fst _ _))
    have hment := computableInPolyTime_floatNum_mantissa
      (computableInPolyTime_matGet (hW.comp (hq1.comp (ComputableInPolyTime.fst _ _)))
        (hv.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    have hpos := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hment
    have hzero := ComputableInPolyTime.decide_eq' hment (ComputableInPolyTime.const 0)
    have hany : ComputableInPolyTime
        (fun q : (GameInstance × FloatMat) × ℕ =>
          (List.range q.1.1.numVertices).any fun w =>
            (q.1.1.edges.getD q.2 []).any (fun u => decide (u = w)) &&
              decide (0 < (matGet q.1.2 q.2 w).mantissa))
        (encPair encDevQuery encUnary) encBool :=
      ComputableInPolyTime.anyWith (encP := encPair encDevQuery encUnary) (encA := encUnary)
        (par := fun q => q) (list := fun q => List.range q.1.1.numVertices)
        (ComputableInPolyTime.bool_and' hmem_fn hpos) ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hn1)
    have hall : ComputableInPolyTime
        (fun q : (GameInstance × FloatMat) × ℕ =>
          (List.range q.1.1.numVertices).all fun w =>
            (q.1.1.edges.getD q.2 []).any (fun u => decide (u = w)) ||
              decide ((matGet q.1.2 q.2 w).mantissa = 0))
        (encPair encDevQuery encUnary) encBool :=
      ComputableInPolyTime.allWith (encP := encPair encDevQuery encUnary) (encA := encUnary)
        (par := fun q => q) (list := fun q => List.range q.1.1.numVertices)
        (ComputableInPolyTime.bool_or' hmem_fn hzero) ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hn1)
    exact hskip.ite (ComputableInPolyTime.const true) (ComputableInPolyTime.bool_and' hany hall)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hdim hprec) hrows

private theorem computableInPolyTime_checkConstraints :
    ComputableInPolyTime (fun x : GameInstance × FloatMat => checkConstraints x.1 x.2)
      encDevQuery encBool := by
  unfold checkConstraints
  have hg := ComputableInPolyTime.fst encGameInstance encFloatMat
  have hW := ComputableInPolyTime.snd encGameInstance encFloatMat
  have hk := computableInPolyTime_game_numPlayers hg
  refine ComputableInPolyTime.allWith (encP := encDevQuery) (encA := encUnary)
    (test := fun q : (GameInstance × FloatMat) × ℕ =>
      let ℓ := gamePrec q.1.1
      let S := approxPayoffScaled ℓ q.1.1.numVertices (gameInduceMat q.1.1 q.1.2)
        (gameIsTermList q.1.1) (gamePlayerPayoffs q.1.1 q.2) q.1.1.init
      let D := 2 ^ (2 * ℓ)
      let x := q.1.1.lower.getD q.2 BinRat.zero
      let y := q.1.1.upper.getD q.2 BinRat.zero
      decide (4 * x.num * q.1.1.eps.den * D ≤
        4 * S * x.den * q.1.1.eps.den + q.1.1.eps.num * x.den * D) &&
      decide (4 * S * y.den * q.1.1.eps.den ≤
        4 * y.num * q.1.1.eps.den * D + q.1.1.eps.num * y.den * D))
    (par := fun x => x) (list := fun x => List.range x.1.numPlayers)
    ?_ ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hk)
  have hq1 := ComputableInPolyTime.fst encDevQuery encUnary
  have hp := ComputableInPolyTime.snd encDevQuery encUnary
  have hg1 := hg.comp hq1
  have hW1 := hW.comp hq1
  have hℓ := computableInPolyTime_gamePrec hg1
  have hn := computableInPolyTime_game_numVertices hg1
  have hS := computableInPolyTime_approxPayoffScaled hℓ hn
    (computableInPolyTime_gameInduceMat hg1 hW1)
    (computableInPolyTime_gameIsTermList hg1)
    (computableInPolyTime_gamePlayerPayoffs hg1 hp)
    (computableInPolyTime_game_init hg1)
  have hD : ComputableInPolyTime
      (fun q : (GameInstance × FloatMat) × ℕ => 2 ^ (2 * gamePrec q.1.1))
      (encPair encDevQuery encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hℓ)
  have hx := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_game_lower hg1) hp BinRat.zero
  have hy := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_game_upper hg1) hp BinRat.zero
  have heps := computableInPolyTime_game_eps hg1
  have hxn := computableInPolyTime_binRat_num hx
  have hxd := computableInPolyTime_binRat_den hx
  have hyn := computableInPolyTime_binRat_num hy
  have hyd := computableInPolyTime_binRat_den hy
  have hen := computableInPolyTime_binRat_num heps
  have hed := computableInPolyTime_binRat_den heps
  have hmul : ∀ {f g : (GameInstance × FloatMat) × ℕ → ℕ},
      ComputableInPolyTime f (encPair encDevQuery encUnary) encNat →
      ComputableInPolyTime g (encPair encDevQuery encUnary) encNat →
      ComputableInPolyTime (fun q => f q * g q) (encPair encDevQuery encUnary) encNat :=
    fun hf hg' => ComputableInPolyTime.binary_mul.comp (hf.prod hg')
  have hlo := computableInPolyTime_binary_le
    (hmul (hmul (hmul (ComputableInPolyTime.const 4) hxn) hed) hD)
    (ComputableInPolyTime.binary_add'
      (hmul (hmul (hmul (ComputableInPolyTime.const 4) hS) hxd) hed)
      (hmul (hmul hen hxd) hD))
  have hhi := computableInPolyTime_binary_le
    (hmul (hmul (hmul (ComputableInPolyTime.const 4) hS) hyd) hed)
    (ComputableInPolyTime.binary_add'
      (hmul (hmul (hmul (ComputableInPolyTime.const 4) hyn) hed) hD)
      (hmul (hmul hen hyd) hD))
  exact ComputableInPolyTime.bool_and' hlo hhi

/-- Concrete degree-5 polynomial bounding the bit-length of a succinct floating-point `ε`-CNE
certificate (`exists_succinct_floatingPoint_epsConstrainedNE`). -/
@[expose] noncomputable def approxCNEWitPoly : Polynomial ℕ :=
  Polynomial.C 13000 * Polynomial.X ^ 5 + Polynomial.C 100

theorem approxCNEWitPoly_eval (n : ℕ) :
    approxCNEWitPoly.eval n = 13000 * n ^ 5 + 100 := by
  unfold approxCNEWitPoly
  simp

/-- Oracle-aided polynomial-time verifier for `approxCNESearch`: checks length bound, canonical
`encFloatMat` decoding, profile validity, `ε / 4`-slack constraints, and absence of any
`(ε / 2)`-profitable pure deviation via a single query to `devOracle`. -/
@[expose] noncomputable def verifyApproxCNE (x : GameInstance × List Bool) : Bool :=
  let g := x.1
  let w := x.2
  let W := decFloatMat.decode w
  let lenOk := decide (w.length ≤ approxCNEWitPoly.eval (encGameInstance g).length)
  let decOk := decide (encFloatMat W = w)
  let noDev := !(@decide (encDevQuery (g, W) ∈ devOracle) (Classical.propDecidable _))
  lenOk && decOk && checkProfile g W && checkConstraints g W && noDev

/-- The `FNP^{devOracle}` search relation for approximate constrained stationary Nash equilibria:
pairs `(g, w)` where `w` encodes a valid floating-point `ε`-constrained NE of `g`. -/
@[expose] def approxCNESearch (g : GameInstance) (w : List Bool) : Prop :=
  verifyApproxCNE (g, w) = true

theorem approxCNESearch_iff (g : GameInstance) (w : List Bool) :
    approxCNESearch g w ↔
      w.length ≤ approxCNEWitPoly.eval (encGameInstance g).length ∧
      encFloatMat (decFloatMat.decode w) = w ∧
      checkProfile g (decFloatMat.decode w) = true ∧
      checkConstraints g (decFloatMat.decode w) = true ∧
      encDevQuery (g, decFloatMat.decode w) ∉ devOracle := by
  unfold approxCNESearch verifyApproxCNE
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => @decide_eq_false_iff_not _ (Classical.propDecidable _)

theorem computableInPolyTimeWithOracle_verifyApproxCNE :
    ComputableInPolyTimeWithOracle devOracle verifyApproxCNE
      (encPair encGameInstance encBits) encBool := by
  unfold verifyApproxCNE
  obtain ⟨_, _, hD⟩ := decFloatMat.computable
  have hdec : ComputableInPolyTime (fun x : GameInstance × List Bool => decFloatMat.decode x.2)
      (encPair encGameInstance encBits) encFloatMat :=
    hD.computableInPolyTime.comp (ComputableInPolyTime.snd encGameInstance encBits)
  have hpair : ComputableInPolyTime
      (fun x : GameInstance × List Bool => (x.1, decFloatMat.decode x.2))
      (encPair encGameInstance encBits) encDevQuery :=
    (ComputableInPolyTime.fst encGameInstance encBits).prod hdec
  have hqBits : ComputableInPolyTime
      (fun x : GameInstance × List Bool => encDevQuery (x.1, decFloatMat.decode x.2))
      (encPair encGameInstance encBits) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp hpair
  have horacle : ComputableInPolyTimeWithOracle devOracle
      (fun x : GameInstance × List Bool =>
        @decide (encDevQuery (x.1, decFloatMat.decode x.2) ∈ devOracle) (Classical.propDecidable _))
      (encPair encGameInstance encBits) encBool :=
    (computableInPolyTimeWithOracle_mem devOracle).preprocess hqBits
  have hprefix : ComputableInPolyTime
      (fun x : GameInstance × List Bool =>
        decide (x.2.length ≤ approxCNEWitPoly.eval (encGameInstance x.1).length) &&
          decide (encFloatMat (decFloatMat.decode x.2) = x.2) &&
          checkProfile x.1 (decFloatMat.decode x.2) &&
          checkConstraints x.1 (decFloatMat.decode x.2))
      (encPair encGameInstance encBits) encBool := by
    have hgb : ComputableInPolyTime (fun x : GameInstance × List Bool => encGameInstance x.1)
        (encPair encGameInstance encBits) encBits :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp
        (ComputableInPolyTime.fst encGameInstance encBits)
    have hglen : ComputableInPolyTime
        (fun x : GameInstance × List Bool => (encGameInstance x.1).length)
        (encPair encGameInstance encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hgb
    have hpoly := (ComputableInPolyTime.unary_eval approxCNEWitPoly).comp hglen
    have hwlen : ComputableInPolyTime (fun x : GameInstance × List Bool => x.2.length)
        (encPair encGameInstance encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encGameInstance encBits)
    have hlenOk := computableInPolyTime_unary_le hwlen hpoly
    have hencW : ComputableInPolyTime
        (fun x : GameInstance × List Bool => encFloatMat (decFloatMat.decode x.2))
        (encPair encGameInstance encBits) encBits :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp hdec
    have hdecOk := ComputableInPolyTime.decide_eq' hencW
      (ComputableInPolyTime.snd encGameInstance encBits)
    have hprof := computableInPolyTime_checkProfile.comp hpair
    have hcon := computableInPolyTime_checkConstraints.comp hpair
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlenOk hdecOk) hprof) hcon
  have hpost : ComputableInPolyTime
      (fun r : (GameInstance × List Bool) × Bool =>
        (decide (r.1.2.length ≤ approxCNEWitPoly.eval (encGameInstance r.1.1).length) &&
          decide (encFloatMat (decFloatMat.decode r.1.2) = r.1.2) &&
          checkProfile r.1.1 (decFloatMat.decode r.1.2) &&
          checkConstraints r.1.1 (decFloatMat.decode r.1.2)) && !r.2)
      (encPair (encPair encGameInstance encBits) encBool) encBool :=
    ComputableInPolyTime.bool_and'
      (hprefix.comp (ComputableInPolyTime.fst (encPair encGameInstance encBits) encBool))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.snd (encPair encGameInstance encBits) encBool))
  exact horacle.map_with
    (g := fun (x : GameInstance × List Bool) (b : Bool) =>
      (decide (x.2.length ≤ approxCNEWitPoly.eval (encGameInstance x.1).length) &&
        decide (encFloatMat (decFloatMat.decode x.2) = x.2) &&
        checkProfile x.1 (decFloatMat.decode x.2) &&
        checkConstraints x.1 (decFloatMat.decode x.2)) && !b) hpost

end Papers.arxiv_2508_15356
