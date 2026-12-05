module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.SparseDiophantine

import Mathlib.Tactic.Linarith

/-!
# Computable Rational Unmasked NoPE-AHAT Encoding and Polynomial Compiler

This module defines a `Primcodable` rational encoding of unmasked NoPE-AHAT transformers and a
primitive recursive compiler from sparse integer polynomials (`SparsePoly`) to uniform unmasked
NoPE-AHAT transformers, supporting Corollary 5 (`main.tex:701-703`) in `NoPEUndecidability.lean`:

- `RatCoeff`, `RatPLStep`, `RatUnmaskedLayer`, `RatNoPE_AHAT`: exact rational encoding of
  arbitrary unmasked NoPE-AHAT transformers over `Fin alphaSize`, with real realization
  `RatNoPE_AHAT.toTransformer` satisfying `toTransformer_allMode_unmasked` and
  `toTransformer_pe_noPE`.
- `compileSparsePolyToNoPE`: primitive recursive compilation of `(K, Q : SparsePoly)` into a
  uniform unmasked `RatNoPE_AHAT`, with `primrec_compileSparsePolyToNoPE`.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### `Primcodable` rational unmasked NoPE-AHAT encoding (`RatNoPE_AHAT`) -/

/-- Exact rational scalar represented as `(-1)^neg * num / (denPred + 1)`. -/
@[ext]
structure RatCoeff where
  /-- Sign bit (`true` for negative, `false` for nonnegative). -/
  neg : Bool
  /-- Numerator magnitude. -/
  num : ℕ
  /-- Denominator minus 1 (guaranteeing nonzero denominator `denPred + 1`). -/
  denPred : ℕ
  deriving DecidableEq

namespace RatCoeff

/-- Zero rational coefficient `0`. -/
@[expose]
def zero : RatCoeff := ⟨false, 0, 0⟩

/-- Unit rational coefficient `1`. -/
@[expose]
def one : RatCoeff := ⟨false, 1, 0⟩

/-- Negative one `-1`. -/
@[expose]
def negOne : RatCoeff := ⟨true, 1, 0⟩

/-- One half `1 / 2`. -/
@[expose]
def half : RatCoeff := ⟨false, 1, 1⟩

/-- Exact rational value in `ℚ`. -/
@[expose]
def toRat (q : RatCoeff) : ℚ :=
  (if q.neg then -(q.num : ℚ) else (q.num : ℚ)) / ((q.denPred + 1 : ℕ) : ℚ)

/-- Real value `(q.toRat : ℝ)`. -/
@[expose]
noncomputable def toReal (q : RatCoeff) : ℝ := (q.toRat : ℝ)

/-- Canonical `RatCoeff` representing any `q : ℚ`. -/
@[expose]
def ofRat (q : ℚ) : RatCoeff := ⟨decide (q.num < 0), q.num.natAbs, q.den - 1⟩

/-- Embed a signed integer `IntCoeff` as a `RatCoeff`. -/
@[expose]
def ofIntCoeff (c : IntCoeff) : RatCoeff := ⟨c.1, c.2, 0⟩

lemma toRat_ofRat (q : ℚ) : (ofRat q).toRat = q := by
  simp only [ofRat, toRat, decide_eq_true_eq]
  have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  rw [hden]
  by_cases hneg : q.num < 0
  · simp only [hneg, ↓reduceIte]
    have hz : -((q.num.natAbs : ℕ) : ℤ) = q.num := by
      have := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      linarith
    have hnum : -((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hz
    rw [hnum, Rat.num_div_den]
  · simp only [hneg, ↓reduceIte]
    have hz : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg (not_lt.mp hneg)
    have hnum : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hz
    rw [hnum, Rat.num_div_den]

lemma toReal_zero : zero.toReal = 0 := by simp [toReal, toRat, zero]
lemma toReal_one : one.toReal = 1 := by simp [toReal, toRat, one]
lemma toReal_negOne : negOne.toReal = -1 := by simp [toReal, toRat, negOne]
lemma toReal_half : half.toReal = 1 / 2 := by simp [toReal, toRat, half]

lemma toReal_ofIntCoeff (c : IntCoeff) : (ofIntCoeff c).toReal = (c.toInt : ℝ) := by
  cases c with
  | mk b n =>
    cases b with
    | false => simp [ofIntCoeff, toReal, toRat, IntCoeff.toInt_false]
    | true => simp [ofIntCoeff, toReal, toRat, IntCoeff.toInt_true]

/-- Equivalence `RatCoeff ≃ Bool × ℕ × ℕ` for `Primcodable`. -/
def equivProd : RatCoeff ≃ Bool × ℕ × ℕ where
  toFun q := (q.neg, q.num, q.denPred)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatCoeff := Primcodable.ofEquiv (Bool × ℕ × ℕ) equivProd

private lemma primrec_mk :
    Primrec (fun p : Bool × ℕ × ℕ => RatCoeff.mk p.1 p.2.1 p.2.2) :=
  Primrec.of_equiv_symm

private lemma primrec_ofIntCoeff : Primrec ofIntCoeff :=
  primrec_mk.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 0)))

end RatCoeff

/-- Single step of a rational piecewise linear program: either an affine map
`Sum.inl (outDim, matrix, bias)` or a coordinatewise `ReLU` at index `Sum.inr idx`. -/
abbrev RatPLStep := (ℕ × List (List RatCoeff) × List RatCoeff) ⊕ ℕ

/-- Output dimension of a rational piecewise linear step list starting from `inDim`. -/
@[expose]
def ratPLOutDim : ℕ → List RatPLStep → ℕ
  | d, [] => d
  | _, Sum.inl (t, _, _) :: rest => ratPLOutDim t rest
  | d, Sum.inr _ :: rest => ratPLOutDim d rest

/-- Real `PiecewiseLinear` realization of a `List RatPLStep`. -/
@[expose]
noncomputable def ratPLToPL :
    (d : ℕ) → (steps : List RatPLStep) → PiecewiseLinear d (ratPLOutDim d steps)
  | d, [] => PiecewiseLinear.id d
  | d, Sum.inl (t, A, c) :: rest =>
    let aff : PiecewiseLinear d t :=
      PiecewiseLinear.ofAffine
        (fun j k => (((A[j.val]?).getD [])[k.val]?.getD RatCoeff.zero).toReal)
        (fun j => ((c[j.val]?).getD RatCoeff.zero).toReal)
    (ratPLToPL t rest).comp aff
  | d, Sum.inr idx :: rest =>
    if h : idx < d then
      (ratPLToPL d rest).comp ((PiecewiseLinear.id d).relu ⟨idx, h⟩)
    else
      ratPLToPL d rest

/-- Linear pad/truncate map `ℝ^r₁ → ℝ^r₂` preserving coordinates `< min r₁ r₂` and zero-padding. -/
@[expose]
def padPL (r₁ r₂ : ℕ) : PiecewiseLinear r₁ r₂ :=
  PiecewiseLinear.ofLinear (fun j k => if j.val = k.val then 1 else 0)

lemma eval_padPL_zero (r : ℕ) (x : Fin 0 → ℝ) : (padPL 0 r).eval x = 0 := by
  funext j; simp [padPL]

/-- Computably encoded rational unmasked bilinear attention layer. -/
@[ext]
structure RatUnmaskedLayer where
  /-- Rational query program `A`. -/
  A : List RatPLStep
  /-- Rational key program `B`. -/
  B : List RatPLStep
  /-- Rational output combiner program `C` (applied to `ℝ^(r + r)`). -/
  C : List RatPLStep
  deriving DecidableEq

namespace RatUnmaskedLayer

/-- Output dimension of `L` given input dimension `r`. -/
@[expose]
def outDim (r : ℕ) (L : RatUnmaskedLayer) : ℕ := ratPLOutDim (r + r) L.C

/-- Real `AttentionLayer` realization of `L` at input dimension `r`. -/
@[expose]
noncomputable def toAttentionLayer (r : ℕ) (L : RatUnmaskedLayer) :
    AttentionLayer r (L.outDim r) where
  A := (padPL (ratPLOutDim r L.A) r).comp (ratPLToPL r L.A)
  B := (padPL (ratPLOutDim r L.B) r).comp (ratPLToPL r L.B)
  C := ratPLToPL (r + r) L.C

/-- Equivalence for `Primcodable RatUnmaskedLayer`. -/
def equivProd : RatUnmaskedLayer ≃ List RatPLStep × List RatPLStep × List RatPLStep where
  toFun L := (L.A, L.B, L.C)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatUnmaskedLayer :=
  Primcodable.ofEquiv (List RatPLStep × List RatPLStep × List RatPLStep) equivProd

private lemma primrec_mk :
    Primrec (fun p : List RatPLStep × List RatPLStep × List RatPLStep =>
      RatUnmaskedLayer.mk p.1 p.2.1 p.2.2) :=
  Primrec.of_equiv_symm

end RatUnmaskedLayer

/-- Output dimension of a list of `RatUnmaskedLayer`s starting from `d`. -/
@[expose]
def ratLayersOutDim : ℕ → List RatUnmaskedLayer → ℕ
  | d, [] => d
  | d, L :: rest => ratLayersOutDim (L.outDim d) rest

/-- Build a real `LayerStack` from a list of `RatUnmaskedLayer`s appended to an initial stack. -/
@[expose]
noncomputable def ratLayersToStackAux {d₀ : ℕ} :
    {d : ℕ} → LayerStack d₀ d → (ls : List RatUnmaskedLayer) →
      LayerStack d₀ (ratLayersOutDim d ls)
  | _, st, [] => st
  | d, st, L :: rest => ratLayersToStackAux (st.snoc (L.toAttentionLayer d) .unmasked) rest

lemma ratLayersToStackAux_allMode {d₀ d : ℕ} (st : LayerStack d₀ d)
    (hst : st.AllMode .unmasked) (ls : List RatUnmaskedLayer) :
    (ratLayersToStackAux st ls).AllMode .unmasked := by
  induction ls generalizing d with
  | nil => exact hst
  | cons L rest ih =>
    exact ih (st.snoc (L.toAttentionLayer d) .unmasked) (by simp [LayerStack.allMode_snoc, hst])

lemma ratLayersToStackAux_allUniform {d₀ d : ℕ} (st : LayerStack d₀ d)
    (hst : st.AllUniform) (ls : List RatUnmaskedLayer)
    (hls : ∀ L ∈ ls, L.A = [Sum.inl (0, [], [])] ∧ L.B = [Sum.inl (0, [], [])]) :
    (ratLayersToStackAux st ls).AllUniform := by
  induction ls generalizing d with
  | nil => exact hst
  | cons L rest ih =>
    have hL := hls L List.mem_cons_self
    have hU : (L.toAttentionLayer d).IsUniform := by
      rcases L with ⟨A, B, C⟩
      dsimp only at hL
      rcases hL with ⟨rfl, rfl⟩
      refine ⟨0, fun u v => ?_⟩
      simp [AttentionLayer.score_eq_dot, RatUnmaskedLayer.toAttentionLayer, ratPLToPL, ratPLOutDim,
        eval_padPL_zero]
    refine ih (st.snoc (L.toAttentionLayer d) .unmasked) ?_
      fun L' hL' => hls L' (List.mem_cons_of_mem L hL')
    simp only [LayerStack.allUniform_snoc]
    exact ⟨hst, hU⟩

lemma ratLayersOutDim_append (d : ℕ) (ls₁ ls₂ : List RatUnmaskedLayer) :
    ratLayersOutDim d (ls₁ ++ ls₂) = ratLayersOutDim (ratLayersOutDim d ls₁) ls₂ := by
  induction ls₁ generalizing d with
  | nil => rfl
  | cons L rest ih => exact ih (L.outDim d)

lemma ratLayersToStackAux_eval_factor {d₀ n : ℕ} (wt : WeightNormalizer) (x : Fin n → Fin d₀ → ℝ) :
    ∀ (ls : List RatUnmaskedLayer) {d : ℕ} (st : LayerStack d₀ d),
      (ratLayersToStackAux st ls).eval wt x =
        (ratLayersToStackAux (LayerStack.nil d) ls).eval wt (st.eval wt x)
  | [], _, _ => rfl
  | L :: rest, d, st => by
    change (ratLayersToStackAux (st.snoc (L.toAttentionLayer d) .unmasked) rest).eval wt x =
      (ratLayersToStackAux ((LayerStack.nil d).snoc (L.toAttentionLayer d) .unmasked) rest).eval wt
        (st.eval wt x)
    rw [ratLayersToStackAux_eval_factor wt x rest (st.snoc (L.toAttentionLayer d) .unmasked)]
    rw [ratLayersToStackAux_eval_factor wt (st.eval wt x) rest
          ((LayerStack.nil d).snoc (L.toAttentionLayer d) .unmasked)]
    rfl

lemma ratLayersToStackAux_eval_append_pt {d₀ n : ℕ} (wt : WeightNormalizer)
    (x : Fin n → Fin d₀ → ℝ) :
    ∀ (ls₁ ls₂ : List RatUnmaskedLayer) {d : ℕ} (st : LayerStack d₀ d)
      (i : Fin n) (k : Fin (ratLayersOutDim d (ls₁ ++ ls₂))),
      (ratLayersToStackAux st (ls₁ ++ ls₂)).eval wt x i k =
        (ratLayersToStackAux (LayerStack.nil (ratLayersOutDim d ls₁)) ls₂).eval wt
          ((ratLayersToStackAux st ls₁).eval wt x) i
          ⟨k.val, (ratLayersOutDim_append d ls₁ ls₂) ▸ k.isLt⟩
  | [], ls₂, d, st, i, k => by
    change (ratLayersToStackAux st ls₂).eval wt x i k =
      (ratLayersToStackAux (LayerStack.nil d) ls₂).eval wt (st.eval wt x) i k
    exact congrFun (congrFun (ratLayersToStackAux_eval_factor wt x ls₂ st) i) k
  | L :: rest, ls₂, d, st, i, k =>
    ratLayersToStackAux_eval_append_pt wt x rest ls₂ (st.snoc (L.toAttentionLayer d) .unmasked) i k

lemma ratLayersToStackAux_eval_cast {n m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ls : List RatUnmaskedLayer) (wt : WeightNormalizer)
    (u₁ : Fin n → Fin m₁ → ℝ) (u₂ : Fin n → Fin m₂ → ℝ)
    (hu : ∀ i (k : Fin m₁), u₁ i k = u₂ i ⟨k.val, hm ▸ k.isLt⟩)
    (i : Fin n) (k : Fin (ratLayersOutDim m₁ ls)) :
    (ratLayersToStackAux (LayerStack.nil m₁) ls).eval wt u₁ i k =
    (ratLayersToStackAux (LayerStack.nil m₂) ls).eval wt u₂ i
      ⟨k.val, by subst hm; exact k.isLt⟩ := by
  subst hm
  have heq : u₁ = u₂ := by funext i' k'; exact hu i' k'
  subst heq
  rfl

/-- Computably encoded rational-parameter unmasked NoPE-AHAT over `Fin alphaSize`. -/
@[ext]
structure RatNoPE_AHAT where
  /-- Alphabet size (`Fin alphaSize`). -/
  alphaSize : ℕ
  /-- Input embedding dimension `d`. -/
  inDim : ℕ
  /-- Rational token embeddings: row `0` for `EOS` (`none`), row `a + 1` for `some a`. -/
  tokenEmList : List (List RatCoeff)
  /-- Stack of rational unmasked attention layers. -/
  layers : List RatUnmaskedLayer
  /-- Rational acceptance readout vector. -/
  acceptVecList : List RatCoeff
  deriving DecidableEq

namespace RatNoPE_AHAT

/-- Output dimension of a `RatNoPE_AHAT`. -/
@[expose]
def outDim (T : RatNoPE_AHAT) : ℕ := ratLayersOutDim T.inDim T.layers

/-- Real-valued unmasked NoPE `Transformer` realized by `T`. -/
@[expose]
noncomputable def toTransformer (T : RatNoPE_AHAT) :
    Transformer (Fin T.alphaSize) T.inDim T.outDim where
  layers := ratLayersToStackAux (LayerStack.nil T.inDim) T.layers
  tokenEm := fun tok c =>
    let rowIdx := match tok with | none => 0 | some a => a.val + 1
    (((T.tokenEmList[rowIdx]?).getD [])[c.val]?.getD RatCoeff.zero).toReal
  pe := noPE T.inDim
  acceptVec := fun c => ((T.acceptVecList[c.val]?).getD RatCoeff.zero).toReal

/-- Every layer of `T.toTransformer` is unmasked. -/
theorem toTransformer_allMode_unmasked (T : RatNoPE_AHAT) :
    T.toTransformer.layers.AllMode .unmasked :=
  ratLayersToStackAux_allMode (LayerStack.nil T.inDim) (by simp [LayerStack.allMode_nil]) T.layers

/-- `T.toTransformer` uses zero position embeddings (`noPE`). -/
theorem toTransformer_pe_noPE (T : RatNoPE_AHAT) :
    T.toTransformer.pe = noPE T.inDim := rfl

/-- Equivalence for `Primcodable RatNoPE_AHAT`. -/
def equivProd :
    RatNoPE_AHAT ≃ ℕ × ℕ × List (List RatCoeff) × List RatUnmaskedLayer × List RatCoeff where
  toFun T := (T.alphaSize, T.inDim, T.tokenEmList, T.layers, T.acceptVecList)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatNoPE_AHAT :=
  Primcodable.ofEquiv
    (ℕ × ℕ × List (List RatCoeff) × List RatUnmaskedLayer × List RatCoeff) equivProd

private lemma primrec_mk :
    Primrec (fun p : ℕ × ℕ × List (List RatCoeff) × List RatUnmaskedLayer × List RatCoeff =>
      RatNoPE_AHAT.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  Primrec.of_equiv_symm

end RatNoPE_AHAT

/-! ### Primitive recursive compiler `compileSparsePolyToNoPE` -/

/-- Zero-output rational PL program used for uniform-attention query/key maps. -/
@[expose]
def zeroPLSteps : List RatPLStep := [Sum.inl (0, [], [])]

/-- Uniform layer `d → d + 1` preserving coords `< d` and appending `ReLU(x_c + x_t - 1)`. -/
@[expose]
def mkMulPLLayer (d c t : ℕ) : RatUnmaskedLayer :=
  let copyRows : List (List RatCoeff) :=
    (List.range d).map fun j =>
      (List.range d).map fun k => if j = k then RatCoeff.one else RatCoeff.zero
  let newRow : List RatCoeff :=
    (List.range d).map fun k => if k = c || k = t then RatCoeff.one else RatCoeff.zero
  let bias : List RatCoeff := (List.range d).map (fun _ => RatCoeff.zero) ++ [RatCoeff.negOne]
  { A := zeroPLSteps
    B := zeroPLSteps
    C := [Sum.inl (d + 1, copyRows ++ [newRow], bias), Sum.inr d] }

/-- Uniform layer `d → d + 1` preserving coords `< d` and appending the uniform average of `c`. -/
@[expose]
def mkAvgLayer (d c : ℕ) : RatUnmaskedLayer :=
  let copyRows : List (List RatCoeff) :=
    (List.range d).map fun j =>
      (List.range d).map fun k => if j = k then RatCoeff.one else RatCoeff.zero
  let avgRow : List RatCoeff :=
    (List.range (d + d)).map fun k => if k = d + c then RatCoeff.one else RatCoeff.zero
  { A := zeroPLSteps
    B := zeroPLSteps
    C := [Sum.inl (d + 1, copyRows ++ [avgRow], [])] }

/-- Append two uniform layers multiplying coord `c` by token indicator at coord `1 + tokIdx`. -/
@[expose]
def mkMulTokLayers (d c tokIdx : ℕ) : List RatUnmaskedLayer :=
  [mkMulPLLayer d c (1 + tokIdx), mkAvgLayer (d + 1) d]

/-- Compile a list of token indices `toks` starting from `(curDim, 0)` into uniform layers. -/
@[expose]
def compileMonomLayers (d : ℕ) (toks : List ℕ) : List RatUnmaskedLayer :=
  (toks.foldl (fun st tokIdx =>
    let dCur := st.1.1
    let cCur := st.1.2
    ((dCur + 2, dCur + 1), st.2 ++ mkMulTokLayers dCur cCur tokIdx)) ((d, 0), [])).2

/-- Upper bound `1 + max degree` of a `SparsePoly`. -/
@[expose]
def maxDegPlusOne (Q : SparsePoly) : ℕ :=
  1 + Q.foldl (fun acc t => acc + (t.2.length - acc)) 0

/-- Final uniform PL layer outputting `(1/2) * x_{idxNone} - (ReLU(h) + ReLU(-h))` in coord `0`. -/
@[expose]
def mkFinalLayer (d0 D : ℕ) (Q : SparsePoly) : RatUnmaskedLayer :=
  let zList (n : ℕ) : List RatCoeff := (List.range n).map fun _ => RatCoeff.zero
  let rowPos : List RatCoeff :=
    zList (d0 + 2 * D) ++ Q.flatMap fun t => zList (2 * D - 1) ++ [RatCoeff.ofIntCoeff t.1]
  let rowNeg : List RatCoeff :=
    zList (d0 + 2 * D) ++ Q.flatMap fun t => zList (2 * D - 1) ++ [RatCoeff.ofIntCoeff t.1.neg]
  let rowNone : List RatCoeff := zList (d0 + 2 * D - 1) ++ [RatCoeff.one]
  let combineMat : List (List RatCoeff) := [[RatCoeff.negOne, RatCoeff.negOne, RatCoeff.half]]
  { A := zeroPLSteps
    B := zeroPLSteps
    C := [Sum.inl (3, [rowPos, rowNeg, rowNone], []), Sum.inr 0, Sum.inr 1,
          Sum.inl (1, combineMat, [])] }

/-- Primitive recursive compilation of `(K, Q : SparsePoly)` into a uniform unmasked
`RatNoPE_AHAT` over `Fin K`. -/
@[expose]
def compileSparsePolyToNoPE (K : ℕ) (Q : SparsePoly) : RatNoPE_AHAT :=
  let d0 := K + 2
  let D := maxDegPlusOne Q
  let tokEm : List (List RatCoeff) :=
    (List.range (K + 1)).map fun rowIdx =>
      (List.range d0).map fun c =>
        if c = 0 || c = 1 + rowIdx then RatCoeff.one else RatCoeff.zero
  let noneToks : List ℕ := (List.range D).map fun _ => 0
  let noneLayers : List RatUnmaskedLayer := compileMonomLayers d0 noneToks
  let termLayers : List RatUnmaskedLayer :=
    (Q.foldl (fun st t =>
      let dCur := st.1
      let toks : List ℕ := t.2.map (· + 1) ++ (List.range (D - t.2.length)).map fun _ => 0
      (dCur + 2 * D, st.2 ++ compileMonomLayers dCur toks)) (d0 + 2 * D, [])).2
  let finalLayer := mkFinalLayer d0 D Q
  { alphaSize := K
    inDim := d0
    tokenEmList := tokEm
    layers := noneLayers ++ termLayers ++ [finalLayer]
    acceptVecList := [RatCoeff.one] }

/-! ### `Primrec` proof for `compileSparsePolyToNoPE` -/

private lemma primrec_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ → β → σ}
    (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec (fun p : α × σ × β => h p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (f a).foldl (h a) (g a)) :=
  Primrec.list_foldl (h := fun a q => h a q.1 q.2) hf hg hh

private lemma primrec_mkMulPLLayer :
    Primrec (fun p : ℕ × ℕ × ℕ => mkMulPLLayer p.1 p.2.1 p.2.2) := by
  have hCopy : Primrec (fun p : ℕ × ℕ × ℕ =>
      (List.range p.1).map fun j =>
        (List.range p.1).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) <|
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const RatCoeff.one) (Primrec.const RatCoeff.zero)
  have hNew : Primrec (fun p : ℕ × ℕ × ℕ =>
      (List.range p.1).map fun k =>
        if k = p.2.1 || k = p.2.2 then RatCoeff.one else RatCoeff.zero) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) <|
      Primrec.of_eq
        (Primrec.ite
          (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const RatCoeff.one)
          (Primrec.ite
            (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const RatCoeff.one) (Primrec.const RatCoeff.zero)))
        (fun q => by by_cases h1 : q.2 = q.1.2.1 <;> by_cases h2 : q.2 = q.1.2.2 <;> simp [h1, h2])
  have hBias : Primrec (fun p : ℕ × ℕ × ℕ =>
      (List.range p.1).map (fun _ => RatCoeff.zero) ++ [RatCoeff.negOne]) :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.const RatCoeff.zero))
      (Primrec.const [RatCoeff.negOne])
  have hMat : Primrec (fun p : ℕ × ℕ × ℕ =>
      ((List.range p.1).map fun j =>
        (List.range p.1).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) ++
      [(List.range p.1).map fun k =>
        if k = p.2.1 || k = p.2.2 then RatCoeff.one else RatCoeff.zero]) :=
    Primrec.list_append.comp hCopy (Primrec.list_cons.comp hNew (Primrec.const []))
  have hStep1 : Primrec (fun p : ℕ × ℕ × ℕ =>
      (Sum.inl (p.1 + 1,
        ((List.range p.1).map fun j =>
          (List.range p.1).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) ++
        [(List.range p.1).map fun k =>
          if k = p.2.1 || k = p.2.2 then RatCoeff.one else RatCoeff.zero],
        (List.range p.1).map (fun _ => RatCoeff.zero) ++ [RatCoeff.negOne]) : RatPLStep)) :=
    Primrec.sumInl.comp (Primrec.pair (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (Primrec.pair hMat hBias))
  have hStep2 : Primrec (fun p : ℕ × ℕ × ℕ => (Sum.inr p.1 : RatPLStep)) :=
    Primrec.sumInr.comp Primrec.fst
  have hC := Primrec.list_cons.comp hStep1 (Primrec.list_cons.comp hStep2 (Primrec.const []))
  exact RatUnmaskedLayer.primrec_mk.comp
    (Primrec.pair (Primrec.const zeroPLSteps) (Primrec.pair (Primrec.const zeroPLSteps) hC))

private lemma primrec_mkAvgLayer : Primrec₂ mkAvgLayer := by
  have hCopy : Primrec (fun p : ℕ × ℕ =>
      (List.range p.1).map fun j =>
        (List.range p.1).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) <|
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const RatCoeff.one) (Primrec.const RatCoeff.zero)
  have hAvg : Primrec (fun p : ℕ × ℕ =>
      (List.range (p.1 + p.1)).map fun k =>
        if k = p.1 + p.2 then RatCoeff.one else RatCoeff.zero) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst Primrec.fst)) <|
      Primrec.ite
        (Primrec.eq.comp Primrec.snd
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
        (Primrec.const RatCoeff.one) (Primrec.const RatCoeff.zero)
  have hMat := Primrec.list_append.comp hCopy (Primrec.list_cons.comp hAvg (Primrec.const []))
  have hStep : Primrec (fun p : ℕ × ℕ =>
      (Sum.inl (p.1 + 1,
        ((List.range p.1).map fun j =>
          (List.range p.1).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) ++
        [(List.range (p.1 + p.1)).map fun k =>
          if k = p.1 + p.2 then RatCoeff.one else RatCoeff.zero],
        []) : RatPLStep)) :=
    Primrec.sumInl.comp (Primrec.pair (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (Primrec.pair hMat (Primrec.const [])))
  have hC := Primrec.list_cons.comp hStep (Primrec.const [])
  exact RatUnmaskedLayer.primrec_mk.comp
    (Primrec.pair (Primrec.const zeroPLSteps) (Primrec.pair (Primrec.const zeroPLSteps) hC))

private lemma primrec_compileMonomLayers : Primrec₂ compileMonomLayers := by
  refine Primrec.snd.comp <| primrec_list_foldl' Primrec.snd
    (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const 0)) (Primrec.const [])) ?_
  have hd : Primrec (fun p : (ℕ × List ℕ) × ((ℕ × ℕ) × List RatUnmaskedLayer) × ℕ => p.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hc : Primrec (fun p : (ℕ × List ℕ) × ((ℕ × ℕ) × List RatUnmaskedLayer) × ℕ => p.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hls : Primrec (fun p : (ℕ × List ℕ) × ((ℕ × ℕ) × List RatUnmaskedLayer) × ℕ => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have htok : Primrec (fun p : (ℕ × List ℕ) × ((ℕ × ℕ) × List RatUnmaskedLayer) × ℕ => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hL1 := primrec_mkMulPLLayer.comp
    (Primrec.pair hd (Primrec.pair hc (Primrec.nat_add.comp (Primrec.const 1) htok)))
  have hL2 := primrec_mkAvgLayer.comp (Primrec.nat_add.comp hd (Primrec.const 1)) hd
  exact Primrec.pair
    (Primrec.pair (Primrec.nat_add.comp hd (Primrec.const 2))
      (Primrec.nat_add.comp hd (Primrec.const 1)))
    (Primrec.list_append.comp hls
      (Primrec.list_cons.comp hL1 (Primrec.list_cons.comp hL2 (Primrec.const []))))

private lemma primrec_maxDegPlusOne : Primrec maxDegPlusOne :=
  Primrec.nat_add.comp (Primrec.const 1) <|
    primrec_list_foldl' Primrec.id (Primrec.const 0) <|
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_sub.comp
          (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp Primrec.snd))

private lemma primrec_mkFinalLayer :
    Primrec (fun p : ℕ × ℕ × SparsePoly => mkFinalLayer p.1 p.2.1 p.2.2) := by
  have hz : Primrec (fun n : ℕ => (List.range n).map fun _ => RatCoeff.zero) :=
    Primrec.list_map Primrec.list_range (Primrec.const RatCoeff.zero)
  have hd0 : Primrec (fun p : ℕ × ℕ × SparsePoly => p.1) := Primrec.fst
  have hD : Primrec (fun p : ℕ × ℕ × SparsePoly => p.2.1) := Primrec.fst.comp Primrec.snd
  have hQ : Primrec (fun p : ℕ × ℕ × SparsePoly => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2D : Primrec (fun p : ℕ × ℕ × SparsePoly => 2 * p.2.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) hD
  have hRowPos : Primrec (fun p : ℕ × ℕ × SparsePoly =>
      ((List.range (p.1 + 2 * p.2.1)).map fun _ => RatCoeff.zero) ++
        p.2.2.flatMap fun t =>
          ((List.range (2 * p.2.1 - 1)).map fun _ => RatCoeff.zero) ++
            [RatCoeff.ofIntCoeff t.1]) :=
    Primrec.list_append.comp (hz.comp (Primrec.nat_add.comp hd0 h2D)) <|
      Primrec.list_flatMap hQ <|
        Primrec.list_append.comp
          (hz.comp (Primrec.nat_sub.comp (h2D.comp Primrec.fst) (Primrec.const 1)))
          (Primrec.list_cons.comp
            (RatCoeff.primrec_ofIntCoeff.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
  have hNeg : Primrec IntCoeff.neg :=
    Primrec.pair (Primrec.not.comp Primrec.fst) Primrec.snd
  have hRowNeg : Primrec (fun p : ℕ × ℕ × SparsePoly =>
      ((List.range (p.1 + 2 * p.2.1)).map fun _ => RatCoeff.zero) ++
        p.2.2.flatMap fun t =>
          ((List.range (2 * p.2.1 - 1)).map fun _ => RatCoeff.zero) ++
            [RatCoeff.ofIntCoeff t.1.neg]) :=
    Primrec.list_append.comp (hz.comp (Primrec.nat_add.comp hd0 h2D)) <|
      Primrec.list_flatMap hQ <|
        Primrec.list_append.comp
          (hz.comp (Primrec.nat_sub.comp (h2D.comp Primrec.fst) (Primrec.const 1)))
          (Primrec.list_cons.comp
            (RatCoeff.primrec_ofIntCoeff.comp (hNeg.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.const []))
  have hRowNone : Primrec (fun p : ℕ × ℕ × SparsePoly =>
      ((List.range (p.1 + 2 * p.2.1 - 1)).map fun _ => RatCoeff.zero) ++ [RatCoeff.one]) :=
    Primrec.list_append.comp
      (hz.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hd0 h2D) (Primrec.const 1)))
      (Primrec.const [RatCoeff.one])
  have hMat := Primrec.list_cons.comp hRowPos
    (Primrec.list_cons.comp hRowNeg (Primrec.list_cons.comp hRowNone (Primrec.const [])))
  have hStep1 : Primrec (fun p : ℕ × ℕ × SparsePoly =>
      (Sum.inl (3, _, []) : RatPLStep)) :=
    Primrec.sumInl.comp (Primrec.pair (Primrec.const 3) (Primrec.pair hMat (Primrec.const [])))
  have hC := Primrec.list_cons.comp hStep1
    (Primrec.const [Sum.inr 0, Sum.inr 1,
      Sum.inl (1, [[RatCoeff.negOne, RatCoeff.negOne, RatCoeff.half]], [])])
  exact RatUnmaskedLayer.primrec_mk.comp
    (Primrec.pair (Primrec.const zeroPLSteps) (Primrec.pair (Primrec.const zeroPLSteps) hC))

/-- `compileSparsePolyToNoPE` is primitive recursive. -/
theorem primrec_compileSparsePolyToNoPE :
    Primrec (fun p : ℕ × SparsePoly => compileSparsePolyToNoPE p.1 p.2) := by
  have hK : Primrec (fun p : ℕ × SparsePoly => p.1) := Primrec.fst
  have hQ : Primrec (fun p : ℕ × SparsePoly => p.2) := Primrec.snd
  have hd0 : Primrec (fun p : ℕ × SparsePoly => p.1 + 2) :=
    Primrec.nat_add.comp hK (Primrec.const 2)
  have hD : Primrec (fun p : ℕ × SparsePoly => maxDegPlusOne p.2) :=
    primrec_maxDegPlusOne.comp hQ
  have hTokEm : Primrec (fun p : ℕ × SparsePoly =>
      (List.range (p.1 + 1)).map fun rowIdx =>
        (List.range (p.1 + 2)).map fun c =>
          if c = 0 || c = 1 + rowIdx then RatCoeff.one else RatCoeff.zero) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp hK (Primrec.const 1))) <|
      Primrec.list_map (Primrec.list_range.comp (hd0.comp Primrec.fst)) <|
        Primrec.of_eq
          (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
            (Primrec.const RatCoeff.one)
            (Primrec.ite
              (Primrec.eq.comp Primrec.snd
                (Primrec.nat_add.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst)))
              (Primrec.const RatCoeff.one) (Primrec.const RatCoeff.zero)))
          (fun q => by
            by_cases h1 : q.2 = 0 <;> by_cases h2 : q.2 = 1 + q.1.2 <;> simp [h1, h2])
  have hNoneToks : Primrec (fun p : ℕ × SparsePoly =>
      (List.range (maxDegPlusOne p.2)).map fun _ => 0) :=
    Primrec.list_map (Primrec.list_range.comp hD) (Primrec.const 0)
  have hNoneLayers := primrec_compileMonomLayers.comp hd0 hNoneToks
  have hTermLayers : Primrec (fun p : ℕ × SparsePoly =>
      (p.2.foldl (fun st t =>
        let D := maxDegPlusOne p.2
        let dCur := st.1
        let toks : List ℕ := t.2.map (· + 1) ++ (List.range (D - t.2.length)).map fun _ => 0
        (dCur + 2 * D, st.2 ++ compileMonomLayers dCur toks))
        (p.1 + 2 + 2 * maxDegPlusOne p.2, [])).2) := by
    refine Primrec.snd.comp <| primrec_list_foldl' hQ
      (Primrec.pair (Primrec.nat_add.comp hd0 (Primrec.nat_mul.comp (Primrec.const 2) hD))
        (Primrec.const [])) ?_
    have hD' : Primrec (fun q : (ℕ × SparsePoly) × (ℕ × List RatUnmaskedLayer) ×
        (IntCoeff × List ℕ) => maxDegPlusOne q.1.2) := hD.comp Primrec.fst
    have hdCur : Primrec (fun q : (ℕ × SparsePoly) × (ℕ × List RatUnmaskedLayer) ×
        (IntCoeff × List ℕ) => q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hls : Primrec (fun q : (ℕ × SparsePoly) × (ℕ × List RatUnmaskedLayer) ×
        (IntCoeff × List ℕ) => q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hmon : Primrec (fun q : (ℕ × SparsePoly) × (ℕ × List RatUnmaskedLayer) ×
        (IntCoeff × List ℕ) => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have htoks := Primrec.list_append.comp
      (Primrec.list_map (g := fun _ n => n + 1) hmon
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.list_map (g := fun _ _ => 0)
        (Primrec.list_range.comp (Primrec.nat_sub.comp hD' (Primrec.list_length.comp hmon)))
        (Primrec.const 0))
    exact Primrec.pair (Primrec.nat_add.comp hdCur (Primrec.nat_mul.comp (Primrec.const 2) hD'))
      (Primrec.list_append.comp hls (primrec_compileMonomLayers.comp hdCur htoks))
  have hFinal := primrec_mkFinalLayer.comp (Primrec.pair hd0 (Primrec.pair hD hQ))
  have hLayers := Primrec.list_append.comp (Primrec.list_append.comp hNoneLayers hTermLayers)
    (Primrec.list_cons.comp hFinal (Primrec.const []))
  exact RatNoPE_AHAT.primrec_mk.comp
    (Primrec.pair hK (Primrec.pair hd0 (Primrec.pair hTokEm
      (Primrec.pair hLayers (Primrec.const [RatCoeff.one])))))

theorem ratPLOutDim_nil (d : ℕ) : ratPLOutDim d [] = d := rfl

theorem ratPLOutDim_inl (d t : ℕ) (A : List (List RatCoeff)) (c : List RatCoeff)
    (rest : List RatPLStep) :
    ratPLOutDim d (Sum.inl (t, A, c) :: rest) = ratPLOutDim t rest := rfl

theorem ratPLOutDim_inr (d idx : ℕ) (rest : List RatPLStep) :
    ratPLOutDim d (Sum.inr idx :: rest) = ratPLOutDim d rest := rfl

theorem ratPLToPL_nil (d : ℕ) : ratPLToPL d [] = PiecewiseLinear.id d := rfl

theorem ratPLToPL_inl (d t : ℕ) (A : List (List RatCoeff)) (c : List RatCoeff)
    (rest : List RatPLStep) :
    ratPLToPL d (Sum.inl (t, A, c) :: rest) =
      (ratPLToPL t rest).comp
        (PiecewiseLinear.ofAffine
          (fun j k => (((A[j.val]?).getD [])[k.val]?.getD RatCoeff.zero).toReal)
          (fun j => ((c[j.val]?).getD RatCoeff.zero).toReal)) := rfl

theorem ratPLToPL_inr_lt {d idx : ℕ} (h : idx < d) (rest : List RatPLStep) :
    ratPLToPL d (Sum.inr idx :: rest) =
      (ratPLToPL d rest).comp ((PiecewiseLinear.id d).relu ⟨idx, h⟩) := by
  simp only [ratPLToPL, h, ↓reduceDIte]
  rfl

theorem RatUnmaskedLayer.outDim_eq (d : ℕ) (L : RatUnmaskedLayer) :
    L.outDim d = ratPLOutDim (d + d) L.C := rfl

theorem RatUnmaskedLayer.toAttentionLayer_A (d : ℕ) (L : RatUnmaskedLayer) :
    (L.toAttentionLayer d).A = (padPL (ratPLOutDim d L.A) d).comp (ratPLToPL d L.A) := rfl

theorem RatUnmaskedLayer.toAttentionLayer_B (d : ℕ) (L : RatUnmaskedLayer) :
    (L.toAttentionLayer d).B = (padPL (ratPLOutDim d L.B) d).comp (ratPLToPL d L.B) := rfl

theorem RatUnmaskedLayer.toAttentionLayer_C (d : ℕ) (L : RatUnmaskedLayer) :
    (L.toAttentionLayer d).C = ratPLToPL (d + d) L.C := rfl

theorem RatNoPE_AHAT.outDim_eq (T : RatNoPE_AHAT) :
    T.outDim = ratLayersOutDim T.inDim T.layers := rfl

theorem RatNoPE_AHAT.toTransformer_layers (T : RatNoPE_AHAT) :
    T.toTransformer.layers = ratLayersToStackAux (LayerStack.nil T.inDim) T.layers := rfl

theorem RatNoPE_AHAT.toTransformer_tokenEm (T : RatNoPE_AHAT) (tok : Option (Fin T.alphaSize))
    (c : Fin T.inDim) :
    T.toTransformer.tokenEm tok c =
      (((T.tokenEmList[match tok with | none => 0 | some a => a.val + 1]?).getD [])[c.val]?.getD
        RatCoeff.zero).toReal := rfl

theorem RatNoPE_AHAT.toTransformer_acceptVec (T : RatNoPE_AHAT) (c : Fin T.outDim) :
    T.toTransformer.acceptVec c = ((T.acceptVecList[c.val]?).getD RatCoeff.zero).toReal := rfl

theorem zeroPLSteps_eq : zeroPLSteps = [Sum.inl (0, [], [])] := rfl

theorem mkMulPLLayer_C (d c t : ℕ) :
    (mkMulPLLayer d c t).C =
      [Sum.inl (d + 1,
        ((List.range d).map fun j =>
          (List.range d).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) ++
        [(List.range d).map fun k => if k = c || k = t then RatCoeff.one else RatCoeff.zero],
        (List.range d).map (fun _ => RatCoeff.zero) ++ [RatCoeff.negOne]),
       Sum.inr d] := rfl

theorem mkFinalLayer_C (d0 D : ℕ) (Q : SparsePoly) :
    (mkFinalLayer d0 D Q).C =
      let zList (n : ℕ) : List RatCoeff := (List.range n).map fun _ => RatCoeff.zero
      [Sum.inl (3,
        [zList (d0 + 2 * D) ++ Q.flatMap fun t => zList (2 * D - 1) ++ [RatCoeff.ofIntCoeff t.1],
         zList (d0 + 2 * D) ++ Q.flatMap fun t =>
           zList (2 * D - 1) ++ [RatCoeff.ofIntCoeff t.1.neg],
         zList (d0 + 2 * D - 1) ++ [RatCoeff.one]],
        []),
       Sum.inr 0, Sum.inr 1,
       Sum.inl (1, [[RatCoeff.negOne, RatCoeff.negOne, RatCoeff.half]], [])] := rfl

theorem mkAvgLayer_A (d c : ℕ) : (mkAvgLayer d c).A = zeroPLSteps := rfl

theorem mkAvgLayer_B (d c : ℕ) : (mkAvgLayer d c).B = zeroPLSteps := rfl

theorem mkAvgLayer_C (d c : ℕ) :
    (mkAvgLayer d c).C =
      [Sum.inl (d + 1,
        ((List.range d).map fun j =>
          (List.range d).map fun k => if j = k then RatCoeff.one else RatCoeff.zero) ++
        [(List.range (d + d)).map fun k => if k = d + c then RatCoeff.one else RatCoeff.zero],
        [])] := rfl

theorem mkMulTokLayers_eq (d c tokIdx : ℕ) :
    mkMulTokLayers d c tokIdx = [mkMulPLLayer d c (1 + tokIdx), mkAvgLayer (d + 1) d] := rfl

theorem compileMonomLayers_eq (d : ℕ) (toks : List ℕ) :
    compileMonomLayers d toks =
      (toks.foldl (fun st tokIdx =>
        ((st.1.1 + 2, st.1.1 + 1), st.2 ++ mkMulTokLayers st.1.1 st.1.2 tokIdx))
        ((d, 0), [])).2 := rfl

theorem maxDegPlusOne_eq (Q : SparsePoly) :
    maxDegPlusOne Q = 1 + Q.foldl (fun acc t => acc + (t.2.length - acc)) 0 := rfl

theorem compileSparsePolyToNoPE_layers (K : ℕ) (Q : SparsePoly) :
    (compileSparsePolyToNoPE K Q).layers =
      let d0 := K + 2
      let D := maxDegPlusOne Q
      compileMonomLayers d0 ((List.range D).map fun _ => 0) ++
        (Q.foldl (fun st t =>
          (st.1 + 2 * D, st.2 ++ compileMonomLayers st.1
            (t.2.map (· + 1) ++ (List.range (D - t.2.length)).map fun _ => 0)))
          (d0 + 2 * D, [])).2 ++
        [mkFinalLayer d0 D Q] := rfl

theorem compileSparsePolyToNoPE_acceptVecList (K : ℕ) (Q : SparsePoly) :
    (compileSparsePolyToNoPE K Q).acceptVecList = [RatCoeff.one] := rfl

theorem compileSparsePolyToNoPE_outDim (K : ℕ) (Q : SparsePoly) :
    (compileSparsePolyToNoPE K Q).outDim = 1 := by
  simp only [RatNoPE_AHAT.outDim_eq, compileSparsePolyToNoPE, ratLayersOutDim_append]
  rfl

theorem mkFinalLayer_outDim (d0 D : ℕ) (Q : SparsePoly) (dPre : ℕ) :
    (mkFinalLayer d0 D Q).outDim dPre = 1 := rfl

theorem mkAvgLayer_score_eq_zero (d c : ℕ) (u v : Fin d → ℝ) :
    ((mkAvgLayer d c).toAttentionLayer d).score u v = 0 := by
  simp [AttentionLayer.score_eq_dot, RatUnmaskedLayer.toAttentionLayer, mkAvgLayer, zeroPLSteps_eq,
    ratPLToPL, ratPLOutDim, eval_padPL_zero]

theorem eval_ratPLToPL_mkMulPLLayer_C (d c t : ℕ) (v : Fin (d + d) → ℝ) (j : Fin (d + 1)) :
    (ratPLToPL (d + d) (mkMulPLLayer d c t).C).eval v j =
      (((PiecewiseLinear.id (d + 1)).comp
        ((PiecewiseLinear.id (d + 1)).relu ⟨d, Nat.lt_succ_self d⟩)).comp
        (PiecewiseLinear.ofAffine
          (fun j' k =>
            ((((((List.range d).map fun r =>
              (List.range d).map fun k' => if r = k' then RatCoeff.one else RatCoeff.zero) ++
              [(List.range d).map fun k' =>
                if k' = c || k' = t then RatCoeff.one else RatCoeff.zero])[j'.val]?).getD
                  [])[k.val]?.getD RatCoeff.zero).toReal)
          (fun j' =>
            ((((List.range d).map (fun _ => RatCoeff.zero) ++
              [RatCoeff.negOne])[j'.val]?).getD RatCoeff.zero).toReal))).eval v j := by
  dsimp only [mkMulPLLayer, ratPLToPL, ratPLOutDim]
  simp only [Nat.lt_succ_self, ↓reduceDIte]

theorem eval_ratPLToPL_mkAvgLayer_C (d c : ℕ) (v : Fin (d + d) → ℝ) (j : Fin (d + 1)) :
    (ratPLToPL (d + d) (mkAvgLayer d c).C).eval v j =
      ((PiecewiseLinear.id (d + 1)).comp
        (PiecewiseLinear.ofAffine
          (fun j' k =>
            ((((((List.range d).map fun r =>
              (List.range d).map fun k' => if r = k' then RatCoeff.one else RatCoeff.zero) ++
              [(List.range (d + d)).map fun k' =>
                if k' = d + c then RatCoeff.one else RatCoeff.zero])[j'.val]?).getD
                  [])[k.val]?.getD RatCoeff.zero).toReal)
          (fun _ => RatCoeff.zero.toReal))).eval v j := by
  dsimp only [mkAvgLayer, ratPLToPL, ratPLOutDim]
  simp only [List.getElem?_nil, Option.getD_none]

theorem eval_ratPLToPL_mkFinalLayer_C (d0 D : ℕ) (Q : SparsePoly) (dPre : ℕ)
    (v : Fin (dPre + dPre) → ℝ) (j : Fin 1) :
    (ratPLToPL (dPre + dPre) (mkFinalLayer d0 D Q).C).eval v j =
      ((((PiecewiseLinear.id 1).comp
          (PiecewiseLinear.ofAffine
            (fun j' k =>
              ((([[RatCoeff.negOne, RatCoeff.negOne, RatCoeff.half]][j'.val]?).getD
                [])[k.val]?.getD RatCoeff.zero).toReal)
            (fun _ => RatCoeff.zero.toReal))).comp
        ((PiecewiseLinear.id 3).relu ⟨1, by omega⟩)).comp
        ((PiecewiseLinear.id 3).relu ⟨0, by omega⟩) |>.comp
        (PiecewiseLinear.ofAffine
          (fun j' k =>
            ((([((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
                Q.flatMap fun t =>
                  ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
                    [RatCoeff.ofIntCoeff t.1],
               ((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
                Q.flatMap fun t =>
                  ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
                    [RatCoeff.ofIntCoeff t.1.neg],
               ((List.range (d0 + 2 * D - 1)).map fun _ => RatCoeff.zero) ++
                [RatCoeff.one]][j'.val]?).getD [])[k.val]?.getD RatCoeff.zero).toReal)
          (fun _ => RatCoeff.zero.toReal))).eval v j := by
  dsimp only [mkFinalLayer, ratPLToPL, ratPLOutDim]
  simp only [show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, ↓reduceDIte,
    List.getElem?_nil, Option.getD_none]

end Papers.arxiv_2509_24024
