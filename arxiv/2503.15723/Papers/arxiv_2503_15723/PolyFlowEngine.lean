module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.PolyMaxFlow

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Compilation of Integer Max-Flow and Maximal Min-Cut (`arxiv-2503.15723`)

Constructs explicit `Computability.ComputableInPolyTime` bit-array implementations of the
Edmonds–Karp BFS pass (`bfsDist`), backward augmenting-path trace (`traceRun`), iterated
augmentation (`maxFlowRun`), backward sink reachability (`canReachT`), and maximal `0–1`
min-cut (`maxMinCut`) from `PolyMaxFlow`, proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.15723».polyTime_firstMatch`, `polyTime_rSrc`, `polyTime_rDst`,
  `polyTime_rAct`
- `Papers.«arxiv-2503.15723».polyTime_bfsDist`
- `Papers.«arxiv-2503.15723».polyTime_maxFlowRun`
- `Papers.«arxiv-2503.15723».polyTime_canReachT`, `polyTime_maxMinCut`

## Source correspondence

- `non-sparse_iz.tex:194` (`lem:onion-universality`(c)), `appendix_iz.tex:134-181`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_15723

open Computability

section PolyFlowEngine

/-- Polynomial-time boolean negation combinator. -/
lemma pnot {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.not

/-- Polynomial-time boolean conjunction combinator. -/
lemma pand {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) := hf.and hg

/-- Polynomial-time boolean disjunction combinator. -/
lemma por {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) := hf.or hg

private lemma list_any_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

/-- Pointwise congruence for `buildSlotArray` on indices `< m`. -/
lemma buildSlotArray_congr (m w : ℕ) {f g : ℕ → ℕ} (h : ∀ i < m, f i = g i) :
    buildSlotArray m w f = buildSlotArray m w g := by
  rw [buildSlotArray_def, buildSlotArray_def]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · refine List.map_congr_left fun idx hidx ↦ ?_
    rw [List.mem_range] at hidx
    rw [h (idx / w) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx))]

/-- Pointwise congruence for `buildBoolArray` on indices `< m`. -/
lemma buildBoolArray_congr (m : ℕ) {f g : ℕ → Bool} (h : ∀ i < m, f i = g i) :
    buildBoolArray m f = buildBoolArray m g := by
  rw [buildBoolArray_def, buildBoolArray_def]
  exact List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

/-- Polynomial upper bound on any unary-encoded polynomial-time natural function. -/
lemma polyTime_unary_bound {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ∃ P : Polynomial ℕ, ∀ x, f x ≤ P.eval (ea x).length := by
  obtain ⟨P, hP⟩ := hf.exists_output_length_poly
  exact ⟨P, fun x ↦ by simpa [length_unaryUnit] using hP x⟩

/-- Pointwise congruence for `firstMatch` on indices `< bound`. -/
lemma firstMatch_congr (bound : ℕ) {P Q : ℕ → Bool} (h : ∀ r < bound, P r = Q r) :
    firstMatch bound P = firstMatch bound Q := by
  rw [firstMatch_def, firstMatch_def]; congr 1
  refine List.filter_congr fun r hr ↦ ?_
  rw [List.mem_range] at hr; congr 1
  exact list_any_congr _ fun j hj ↦ h j (by rw [List.mem_range] at hj; omega)

/-- Right-half lookup in a concatenated `List Bool`. -/
lemma getD_append_right_bool (L₁ L₂ : List Bool) (j : ℕ) :
    (L₁ ++ L₂).getD (L₁.length + j) false = L₂.getD j false := by
  by_cases hj : j < L₂.length
  · have hlen : L₁.length + j < (L₁ ++ L₂).length := by simp [hj]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hj,
      List.getElem_append_right (Nat.le_add_right L₁.length j)]
    simp
  · have h1 : (L₁ ++ L₂).length ≤ L₁.length + j := by simp; omega
    have h2 : L₂.length ≤ j := by omega
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]

/-- Left-half lookup in a concatenated `List Bool`. -/
lemma getD_append_left_bool (L₁ L₂ : List Bool) {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i false = L₁.getD i false := by
  have hlen : i < (L₁ ++ L₂).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

/-- Polynomial-time computability of `firstMatch`. -/
lemma polyTime_firstMatch {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstMatch (bound x) (fun r ↦ P (x, r))) :=
  (hbound.count_lt (((psnd.comp computableInPolyTime_succ_unary).exists_lt
    (((pfst.comp pfst).prodMk psnd).comp hP)).not)).of_eq fun _ ↦ by
    rw [firstMatch_def]; rfl

/-- Polynomial-time computability of residual source endpoint `rSrc`. -/
lemma polyTime_rSrc {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {A : α → ℕ} {src dst : α → ℕ → ℕ}
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2)) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p ↦ rSrc (A p.1) (src p.1) (dst p.1) p.2) :=
  (piteNat (plt psnd (pfst.comp hA)) hsrc
    ((pfst.prodMk (psub psnd (pfst.comp hA))).comp hdst)).of_eq fun p ↦ by
    by_cases h : p.2 < A p.1 <;> simp [rSrc_def, h]

/-- Polynomial-time computability of residual target endpoint `rDst`. -/
lemma polyTime_rDst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {A : α → ℕ} {src dst : α → ℕ → ℕ}
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2)) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p ↦ rDst (A p.1) (src p.1) (dst p.1) p.2) :=
  (piteNat (plt psnd (pfst.comp hA)) hdst
    ((pfst.prodMk (psub psnd (pfst.comp hA))).comp hsrc)).of_eq fun p ↦ by
    by_cases h : p.2 < A p.1 <;> simp [rDst_def, h]

/-- Polynomial-time computability of residual-arc availability `rAct`. -/
lemma polyTime_rAct {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {A : α → ℕ} {cap f : α → ℕ → ℕ}
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ f p.1 p.2)) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ rAct (A p.1) (cap p.1) (f p.1) p.2) :=
  (piteBool (plt psnd (pfst.comp hA)) (plt hf hcap)
    (plt (pconst 0) ((pfst.prodMk (psub psnd (pfst.comp hA))).comp hf))).of_eq fun p ↦ by
    by_cases h : p.2 < A p.1 <;> simp [rAct_def, h]

/-- Polynomial-time BFS distance table `bfsDist ... (N x)` packed in a slot array. -/
theorem polyTime_bfsDist {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N A : α → ℕ} {src dst cap f : α → ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2))
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ f p.1 p.2))
    (hN_ge : ∀ x, 2 ≤ N x)
    (hsrc_lt : ∀ x, ∀ e < A x, src x e < N x)
    (hdst_lt : ∀ x, ∀ e < A x, dst x e < N x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildSlotArray (N x) (N x + 1)
        (bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) (N x))) := by
  obtain ⟨PN, hPN⟩ := polyTime_unary_bound hN
  let init : α → List Bool := fun x ↦
    buildSlotArray (N x) (N x + 1) (fun v ↦ if decide (v = 0) then 0 else N x + 1)
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    polyTime_buildSlotArray hN (padd hN (pconst 1))
      (piteNat (peq psnd (pconst 0)) (pconst 0) (padd (pfst.comp hN) (pconst 1)))
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1; let k := q.1.2; let distArr := q.2
    buildSlotArray (N x) (N x + 1) fun v ↦
      bfsPass (N x) (A x) (src x) (dst x) (cap x) (f x) k (readSlot distArr (N x + 1)) v
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step := by
    have hqN : ComputableInPolyTime eb unaryUnit (fun q : (α × ℕ) × List Bool ↦ N q.1.1) :=
      (pfst.comp pfst).comp hN
    let ec := encodeProdList eb unaryUnit
    have hxC : ComputableInPolyTime ec ea (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hNC : ComputableInPolyTime ec unaryUnit
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ N p.1.1.1) := hxC.comp hN
    have hAC : ComputableInPolyTime ec unaryUnit
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ A p.1.1.1) := hxC.comp hA
    have hkC : ComputableInPolyTime ec unaryUnit
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.1.2) := pfst.comp (pfst.comp psnd)
    have hArrC : ComputableInPolyTime ec (id : List Bool → List Bool)
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.2) := pfst.comp psnd
    have hdV : ComputableInPolyTime ec unaryUnit
        (fun p ↦ readSlot p.1.2 (N p.1.1.1 + 1) p.2) :=
      polyTime_readSlot hArrC (padd hNC (pconst 1)) psnd
    let ed := encodeProdList ec unaryUnit
    have huX : ComputableInPolyTime ed ea
        (fun u : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ u.1.1.1.1) := pfst.comp hxC
    have huN1 : ComputableInPolyTime ed unaryUnit
        (fun u : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ N u.1.1.1.1 + 1) :=
      padd (huX.comp hN) (pconst 1)
    have hrActU : ComputableInPolyTime ed encodeBool
        (fun u ↦ rAct (A u.1.1.1.1) (cap u.1.1.1.1) (f u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rAct hA hcap hf)
    have hrDstU : ComputableInPolyTime ed unaryUnit
        (fun u ↦ rDst (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rDst hA hsrc hdst)
    have hrSrcU : ComputableInPolyTime ed unaryUnit
        (fun u ↦ rSrc (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rSrc hA hsrc hdst)
    have hrDistU : ComputableInPolyTime ed unaryUnit
        (fun u ↦ readSlot u.1.1.2 (N u.1.1.1.1 + 1)
          (rSrc (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2)) :=
      polyTime_readSlot (pfst.comp hArrC) huN1 hrSrcU
    have hP : ComputableInPolyTime ed encodeBool
        (fun u ↦ rAct (A u.1.1.1.1) (cap u.1.1.1.1) (f u.1.1.1.1) u.2 &&
          decide (rDst (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2 = u.1.2) &&
          decide (readSlot u.1.1.2 (N u.1.1.1.1 + 1)
            (rSrc (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) < N u.1.1.1.1 + 1)) :=
      pand (pand hrActU (peq hrDstU (pfst.comp psnd))) (plt hrDistU huN1)
    have hany : ComputableInPolyTime ec encodeBool
        (fun p ↦ (List.range (2 * A p.1.1.1)).any fun r ↦
          rAct (A p.1.1.1) (cap p.1.1.1) (f p.1.1.1) r &&
          decide (rDst (A p.1.1.1) (src p.1.1.1) (dst p.1.1.1) r = p.2) &&
          decide (readSlot p.1.2 (N p.1.1.1 + 1)
            (rSrc (A p.1.1.1) (src p.1.1.1) (dst p.1.1.1) r) < N p.1.1.1 + 1)) :=
      (pmul (pconst 2) hAC).exists_lt hP
    exact polyTime_buildSlotArray hqN (padd hqN (pconst 1))
      ((piteNat (plt hdV (padd hNC (pconst 1))) hdV
        (piteNat hany (padd hkC (pconst 1)) (padd hNC (pconst 1)))).of_eq fun p ↦ by
        rw [bfsPass_def]
        by_cases h1 : readSlot p.1.2 (N p.1.1.1 + 1) p.2 < N p.1.1.1 + 1 <;> simp [h1])
  have hS : ∀ x j, j ≤ N x →
      (iterUnary step init x j).length ≤ (PN * (PN + 1)).eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = N x * (N x + 1) := by
      cases j with
      | zero => simp [init, length_buildSlotArray]
      | succ j => simp [iterUnary_succ, step, length_buildSlotArray]
    rw [hlen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
    have hx := hPN x; nlinarith
  have heq : ∀ x k, k ≤ N x → iterUnary step init x k =
      buildSlotArray (N x) (N x + 1) (bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) k) := by
    intro x k hk; induction k with
    | zero =>
      rw [iterUnary_zero]
      refine buildSlotArray_congr (N x) (N x + 1) fun v _ ↦ ?_
      rw [bfsDist_zero]; by_cases h : v = 0 <;> simp [h]
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega)]
      have hinv := (bfsDist_inv (hN_ge x) (hsrc_lt x) (hdst_lt x) k (by omega)
        (cap := cap x) (f := f x)).2.1
      refine buildSlotArray_congr (N x) (N x + 1) fun v hv ↦ ?_
      rw [bfsDist_succ, bfsPass_def]; dsimp only [step]
      rw [bfsPass_def]
      have hdv : readSlot (buildSlotArray (N x) (N x + 1)
          (bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) k)) (N x + 1) v =
          bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) k v :=
        readSlot_buildSlotArray _ hv (hinv v hv)
      rw [hdv]; congr 1; congr 1
      have hany_eq := list_any_congr (List.range (2 * A x))
        (p := fun r ↦ rAct (A x) (cap x) (f x) r &&
          decide (rDst (A x) (src x) (dst x) r = v) &&
          decide (readSlot (buildSlotArray (N x) (N x + 1)
            (bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) k)) (N x + 1)
            (rSrc (A x) (src x) (dst x) r) < N x + 1))
        (q := fun r ↦ rAct (A x) (cap x) (f x) r &&
          decide (rDst (A x) (src x) (dst x) r = v) &&
          decide (bfsDist (N x) (A x) (src x) (dst x) (cap x) (f x) k
            (rSrc (A x) (src x) (dst x) r) < N x + 1))
        fun r hr ↦ by
          rw [List.mem_range] at hr
          have hrs := rSrc_lt (hsrc_lt x) (hdst_lt x) hr
          rw [readSlot_buildSlotArray _ hrs (hinv _ hrs)]
      rw [hany_eq]
  exact (hN.iterate_unary hinit hstep (PN * (PN + 1)) hS).of_eq fun x ↦ heq x (N x) le_rfl

private noncomputable def traceArrRun {α : Type} (N A : α → ℕ)
    (src dst cap f dist : α → ℕ → ℕ) (x : α) (k : ℕ) : List Bool :=
  let init : α → List Bool := fun y ↦
    buildBoolArray (N y) (fun i ↦ decide (i < 1)) ++ buildBoolArray (2 * A y) (fun _ ↦ false)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let y := q.1.1; let s := q.2
    let cur := ((List.range (N y)).filter fun i ↦ s.getD i false).length
    if decide (cur = 0) then
      buildBoolArray (N y) (fun i ↦ decide (i < cur)) ++
        buildBoolArray (2 * A y) (fun j ↦ s.getD (N y + j) false)
    else
      let r := firstMatch (2 * A y) fun r ↦
        rAct (A y) (cap y) (f y) r && decide (rDst (A y) (src y) (dst y) r = cur) &&
          decide (dist y (rSrc (A y) (src y) (dst y) r) < dist y cur)
      let cur' := rSrc (A y) (src y) (dst y) r
      buildBoolArray (N y) (fun i ↦ decide (i < cur')) ++
        buildBoolArray (2 * A y) (fun j ↦ s.getD (N y + j) false || decide (j = r))
  iterUnary step init x k

private lemma polyTime_traceArrRun {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N A : α → ℕ} {src dst cap f dist : α → ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2))
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ f p.1 p.2))
    (hdist : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dist p.1 p.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ traceArrRun N A src dst cap f dist x (N x)) := by
  obtain ⟨PN, hPN⟩ := polyTime_unary_bound hN
  obtain ⟨PA, hPA⟩ := polyTime_unary_bound hA
  let init : α → List Bool := fun y ↦
    buildBoolArray (N y) (fun i ↦ decide (i < 1)) ++ buildBoolArray (2 * A y) (fun _ ↦ false)
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    pappend (polyTime_buildBoolArray hN (plt psnd (pconst 1)))
      (polyTime_buildBoolArray (pmul (pconst 2) hA) (pconst false))
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let y := q.1.1; let s := q.2
    let cur := ((List.range (N y)).filter fun i ↦ s.getD i false).length
    if decide (cur = 0) then
      buildBoolArray (N y) (fun i ↦ decide (i < cur)) ++
        buildBoolArray (2 * A y) (fun j ↦ s.getD (N y + j) false)
    else
      let r := firstMatch (2 * A y) fun r ↦
        rAct (A y) (cap y) (f y) r && decide (rDst (A y) (src y) (dst y) r = cur) &&
          decide (dist y (rSrc (A y) (src y) (dst y) r) < dist y cur)
      let cur' := rSrc (A y) (src y) (dst y) r
      buildBoolArray (N y) (fun i ↦ decide (i < cur')) ++
        buildBoolArray (2 * A y) (fun j ↦ s.getD (N y + j) false || decide (j = r))
  have hby : ComputableInPolyTime eb ea (fun q : (α × ℕ) × List Bool ↦ q.1.1) :=
    pfst.comp pfst
  have hbN : ComputableInPolyTime eb unaryUnit (fun q ↦ N q.1.1) := hby.comp hN
  have hbA2 : ComputableInPolyTime eb unaryUnit (fun q ↦ 2 * A q.1.1) :=
    pmul (pconst 2) (hby.comp hA)
  have hcur : ComputableInPolyTime eb unaryUnit
      (fun q : (α × ℕ) × List Bool ↦
        ((List.range (N q.1.1)).filter fun i ↦ q.2.getD i false).length) :=
    hbN.count_lt (pgetD (pfst.comp psnd) psnd)
  have hrPred : ComputableInPolyTime (encodeProdList eb unaryUnit) encodeBool
      (fun u : ((α × ℕ) × List Bool) × ℕ ↦
        rAct (A u.1.1.1) (cap u.1.1.1) (f u.1.1.1) u.2 &&
        decide (rDst (A u.1.1.1) (src u.1.1.1) (dst u.1.1.1) u.2 =
          ((List.range (N u.1.1.1)).filter fun i ↦ u.1.2.getD i false).length) &&
        decide (dist u.1.1.1 (rSrc (A u.1.1.1) (src u.1.1.1) (dst u.1.1.1) u.2) <
          dist u.1.1.1 ((List.range (N u.1.1.1)).filter fun i ↦ u.1.2.getD i false).length)) := by
    let ec := encodeProdList eb unaryUnit
    have huY : ComputableInPolyTime ec ea (fun u ↦ u.1.1.1) := pfst.comp hby
    have hcurU : ComputableInPolyTime ec unaryUnit
        (fun u ↦ ((List.range (N u.1.1.1)).filter fun i ↦ u.1.2.getD i false).length) :=
      pfst.comp hcur
    have hrActU := (huY.prodMk psnd).comp (polyTime_rAct hA hcap hf)
    have hrDstU := (huY.prodMk psnd).comp (polyTime_rDst hA hsrc hdst)
    have hrSrcU := (huY.prodMk psnd).comp (polyTime_rSrc hA hsrc hdst)
    have hd1 := (huY.prodMk hrSrcU).comp hdist
    have hd2 := (huY.prodMk hcurU).comp hdist
    exact pand (pand hrActU (peq hrDstU hcurU)) (plt hd1 hd2)
  have hrMatch : ComputableInPolyTime eb unaryUnit
      (fun q : (α × ℕ) × List Bool ↦ firstMatch (2 * A q.1.1) fun r ↦
        rAct (A q.1.1) (cap q.1.1) (f q.1.1) r &&
        decide (rDst (A q.1.1) (src q.1.1) (dst q.1.1) r =
          ((List.range (N q.1.1)).filter fun i ↦ q.2.getD i false).length) &&
        decide (dist q.1.1 (rSrc (A q.1.1) (src q.1.1) (dst q.1.1) r) <
          dist q.1.1 ((List.range (N q.1.1)).filter fun i ↦ q.2.getD i false).length)) :=
    polyTime_firstMatch hbA2 hrPred
  have hcur' : ComputableInPolyTime eb unaryUnit
      (fun q ↦ rSrc (A q.1.1) (src q.1.1) (dst q.1.1) (firstMatch (2 * A q.1.1) fun r ↦
        rAct (A q.1.1) (cap q.1.1) (f q.1.1) r &&
        decide (rDst (A q.1.1) (src q.1.1) (dst q.1.1) r =
          ((List.range (N q.1.1)).filter fun i ↦ q.2.getD i false).length) &&
        decide (dist q.1.1 (rSrc (A q.1.1) (src q.1.1) (dst q.1.1) r) <
          dist q.1.1 ((List.range (N q.1.1)).filter fun i ↦ q.2.getD i false).length))) :=
    (hby.prodMk hrMatch).comp (polyTime_rSrc hA hsrc hdst)
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step := by
    refine piteList (peq hcur (pconst 0)) ?_ ?_
    · exact pappend
        (polyTime_buildBoolArray hbN (plt psnd (pfst.comp hcur)))
        (polyTime_buildBoolArray hbA2 (pgetD (pfst.comp psnd) (padd (pfst.comp hbN) psnd)))
    · exact pappend
        (polyTime_buildBoolArray hbN (plt psnd (pfst.comp hcur')))
        (polyTime_buildBoolArray hbA2
          (por (pgetD (pfst.comp psnd) (padd (pfst.comp hbN) psnd))
            (peq psnd (pfst.comp hrMatch))))
  have hS : ∀ x j, j ≤ N x →
      (iterUnary step init x j).length ≤ (PN + Polynomial.C 2 * PA).eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = N x + 2 * A x := by
      cases j with
      | zero => simp [init, length_buildBoolArray]
      | succ j =>
        rw [iterUnary_succ]; dsimp only [step]
        split_ifs <;> simp [length_buildBoolArray]
    rw [hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := hPN x; have h2 := hPA x; omega
  exact (hN.iterate_unary hinit hstep (PN + Polynomial.C 2 * PA) hS).of_eq fun _ ↦ rfl

private lemma traceArrRun_const {α : Type} (N A : α → ℕ)
    (src dst cap f dist : α → ℕ → ℕ) (x : α) (k : ℕ) :
    traceArrRun N A src dst cap f dist x k =
      traceArrRun (fun _ : Unit ↦ N x) (fun _ ↦ A x) (fun _ ↦ src x) (fun _ ↦ dst x)
        (fun _ ↦ cap x) (fun _ ↦ f x) (fun _ ↦ dist x) () k := by
  dsimp only [traceArrRun]
  induction k with
  | zero => rw [iterUnary_zero, iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]

private lemma traceArrRun_eq {N A : ℕ} {src dst cap f₁ f₂ dist : ℕ → ℕ}
    (hN : 2 ≤ N) (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : ∀ e < A, f₂ e ≤ cap e) (hf_eq : ∀ e < A, f₁ e = f₂ e)
    (hreach : bfsDist N A src dst cap f₂ N 1 < N + 1)
    (hdist : ∀ v < N, dist v = bfsDist N A src dst cap f₂ N v) :
    ∀ k : ℕ, traceArrRun (fun _ : Unit ↦ N) (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ dst)
      (fun _ ↦ cap) (fun _ ↦ f₁) (fun _ ↦ dist) () k =
      buildBoolArray N (fun i ↦ decide (i < (traceRun A src dst cap f₂
        (bfsDist N A src dst cap f₂ N) k).1)) ++
      buildBoolArray (2 * A) (traceRun A src dst cap f₂ (bfsDist N A src dst cap f₂ N) k).2 := by
  let distEx := bfsDist N A src dst cap f₂ N
  intro k; induction k with
  | zero =>
    dsimp only [traceArrRun]
    rw [iterUnary_zero, traceRun_zero]
  | succ k ih =>
    obtain ⟨_, _, _, _, hcurr_lt, _, _, _⟩ := traceRun_inv hN hsrc hdst hf hreach k
    dsimp only [traceArrRun] at ih ⊢
    rw [iterUnary_succ]; dsimp only
    rw [ih]
    set st := traceRun A src dst cap f₂ distEx k
    set st' := traceRun A src dst cap f₂ distEx (k + 1)
    have hcur_eq : ((List.range N).filter fun i ↦
        (buildBoolArray N (fun i ↦ decide (i < st.1)) ++
          buildBoolArray (2 * A) st.2).getD i false).length = st.1 := by
      have hcongr : (List.range N).filter (fun i ↦
            (buildBoolArray N (fun i ↦ decide (i < st.1)) ++
              buildBoolArray (2 * A) st.2).getD i false) =
          (List.range N).filter (fun i ↦ decide (i < st.1)) := by
        refine List.filter_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi
        rw [getD_append_left_bool _ _ (by rw [length_buildBoolArray]; exact hi),
          getD_buildBoolArray _ hi]
      rw [hcongr]; exact count_range_lt_eq N st.1 hcurr_lt.le
    have hmask_eq : ∀ j < 2 * A,
        (buildBoolArray N (fun i ↦ decide (i < st.1)) ++
          buildBoolArray (2 * A) st.2).getD (N + j) false = st.2 j := fun j hj ↦ by
      have happ := getD_append_right_bool (buildBoolArray N (fun i ↦ decide (i < st.1)))
        (buildBoolArray (2 * A) st.2) j
      rw [length_buildBoolArray] at happ
      rw [happ, getD_buildBoolArray _ hj]
    rw [hcur_eq]
    by_cases hc0 : st.1 = 0
    · have hst' : st' = st := by
        change traceRun A src dst cap f₂ distEx (k + 1) = st
        rw [traceRun_succ, traceStep_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hc0 h
      rw [decide_eq_true hc0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hst']
      congr 1
      exact buildBoolArray_congr (2 * A) hmask_eq
    · rw [decide_eq_false hc0, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true)]
      have hPcongr : ∀ r < 2 * A,
          (rAct A cap f₁ r && decide (rDst A src dst r = st.1) &&
            decide (dist (rSrc A src dst r) < dist st.1)) =
          (rAct A cap f₂ r && decide (rDst A src dst r = st.1) &&
            decide (distEx (rSrc A src dst r) < distEx st.1)) := fun r hr ↦ by
        have hrAct : rAct A cap f₁ r = rAct A cap f₂ r := by
          rw [rAct_def, rAct_def]; split_ifs with hrA
          · rw [hf_eq r hrA]
          · rw [hf_eq (r - A) (by omega)]
        rw [hrAct, hdist _ (rSrc_lt hsrc hdst hr), hdist st.1 hcurr_lt]
      rw [firstMatch_congr (2 * A) hPcongr]
      have hstep' : st' = (rSrc A src dst (firstMatch (2 * A) fun r ↦
            rAct A cap f₂ r && decide (rDst A src dst r = st.1) &&
              decide (distEx (rSrc A src dst r) < distEx st.1)),
          fun j ↦ st.2 j || decide (j = firstMatch (2 * A) fun r ↦
            rAct A cap f₂ r && decide (rDst A src dst r = st.1) &&
              decide (distEx (rSrc A src dst r) < distEx st.1))) := by
        change traceRun A src dst cap f₂ distEx (k + 1) = _
        rw [traceRun_succ, traceStep_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hc0
      rw [hstep']; dsimp only; congr 1
      refine buildBoolArray_congr (2 * A) fun j hj ↦ ?_
      rw [hmask_eq j hj]

private lemma isFlow_augStep {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) :
    IsFlow N A src dst cap (augStep N A src dst cap f) := by
  rw [isFlow_iff] at hf
  let dist := bfsDist N A src dst cap f N
  by_cases hreach : dist 1 < N + 1
  · obtain ⟨_, _, hdle, hdz, _⟩ := bfsDist_inv hN hsrc hdst N le_rfl (cap := cap) (f := f)
    obtain ⟨S, hSm, _, _, hcurr_lt, hdist_dec, hcapS, hnetS⟩ :=
      traceRun_inv hN hsrc hdst hf.1 hreach N
    have hcurrN0 : (traceRun A src dst cap f dist N).1 = 0 := by
      rcases hdist_dec with h0 | hle
      · exact h0
      · by_contra hne
        have hpos : 0 < dist (traceRun A src dst cap f dist N).1 :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (hdz _ hcurr_lt h0)
        have hNle : dist 1 ≤ N := hdle 1 (by omega) hreach
        dsimp only [dist] at hpos hle hNle; omega
    have happly : ∀ e, applyArcs A f S e =
        if e ∈ S then f e + 1 else if A + e ∈ S then f e - 1 else f e := fun _ ↦ rfl
    have haug_eq : augStep N A src dst cap f = applyArcs A f S := by
      rw [augStep_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hreach h)]
      ext e; rw [happly e]
      cases hm1 : (traceRun A src dst cap f dist N).2 e <;>
        cases hm2 : (traceRun A src dst cap f dist N).2 (A + e)
      · have h1 : e ∉ S := fun h ↦ by rw [(hSm e).mpr h] at hm1; cases hm1
        have h2 : A + e ∉ S := fun h ↦ by rw [(hSm (A + e)).mpr h] at hm2; cases hm2
        simp [h1, h2]
      · have h1 : e ∉ S := fun h ↦ by rw [(hSm e).mpr h] at hm1; cases hm1
        have h2 : A + e ∈ S := (hSm (A + e)).mp hm2
        simp [h1, h2]
      · simp [(hSm e).mp hm1]
      · simp [(hSm e).mp hm1]
    rw [haug_eq, isFlow_iff]
    refine ⟨hcapS, fun x hx hx0 hx1 ↦ ?_⟩
    rw [hnetS x, hcurrN0, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx1.symm), hf.2 x hx hx0 hx1]
    ring
  · have haug_eq : augStep N A src dst cap f = f := by
      rw [augStep_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hreach
    rwa [haug_eq, isFlow_iff]

/-- Polynomial-time iterated Edmonds–Karp flow `maxFlowRun ... (B x + 1)` packed in a slot array.
-/
theorem polyTime_maxFlowRun {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N A B wCap : α → ℕ} {src dst cap : α → ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hB : ComputableInPolyTime ea unaryUnit B)
    (hwCap : ComputableInPolyTime ea unaryUnit wCap)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2))
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hN_ge : ∀ x, 2 ≤ N x)
    (hsrc_lt : ∀ x, ∀ e < A x, src x e < N x)
    (hdst_lt : ∀ x, ∀ e < A x, dst x e < N x)
    (hcap_le : ∀ x, ∀ e < A x, cap x e ≤ wCap x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildSlotArray (A x) (wCap x)
        (maxFlowRun (N x) (A x) (src x) (dst x) (cap x) (B x + 1))) := by
  obtain ⟨PA, hPA⟩ := polyTime_unary_bound hA
  obtain ⟨PwCap, hPwCap⟩ := polyTime_unary_bound hwCap
  let init : α → List Bool := fun x ↦ buildSlotArray (A x) (wCap x) (fun _ ↦ 0)
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    polyTime_buildSlotArray hA hwCap (pconst 0)
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let fCtx : (α × ℕ) × List Bool → ℕ → ℕ := fun q e ↦ readSlot q.2 (wCap q.1.1) e
  have hqX : ComputableInPolyTime eb ea (fun q : (α × ℕ) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hqN : ComputableInPolyTime eb unaryUnit (fun q ↦ N q.1.1) := hqX.comp hN
  have hqA : ComputableInPolyTime eb unaryUnit (fun q ↦ A q.1.1) := hqX.comp hA
  have hqwCap : ComputableInPolyTime eb unaryUnit (fun q ↦ wCap q.1.1) := hqX.comp hwCap
  have hqSrc : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit
      (fun p ↦ src p.1.1.1 p.2) := ((pfst.comp hqX).prodMk psnd).comp hsrc
  have hqDst : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit
      (fun p ↦ dst p.1.1.1 p.2) := ((pfst.comp hqX).prodMk psnd).comp hdst
  have hqCap : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit
      (fun p ↦ cap p.1.1.1 p.2) := ((pfst.comp hqX).prodMk psnd).comp hcap
  have hqf : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit
      (fun p ↦ fCtx p.1 p.2) :=
    polyTime_readSlot (pfst.comp psnd) (pfst.comp hqwCap) psnd
  have hDistArr : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun q ↦ buildSlotArray (N q.1.1) (N q.1.1 + 1)
        (bfsDist (N q.1.1) (A q.1.1) (src q.1.1) (dst q.1.1) (cap q.1.1) (fCtx q) (N q.1.1))) :=
    polyTime_bfsDist hqN hqA hqSrc hqDst hqCap hqf
      (fun q ↦ hN_ge q.1.1) (fun q ↦ hsrc_lt q.1.1) (fun q ↦ hdst_lt q.1.1)
  let distCtx : (α × ℕ) × List Bool → ℕ → ℕ := fun q v ↦
    readSlot (buildSlotArray (N q.1.1) (N q.1.1 + 1)
      (bfsDist (N q.1.1) (A q.1.1) (src q.1.1) (dst q.1.1) (cap q.1.1) (fCtx q) (N q.1.1)))
      (N q.1.1 + 1) v
  have hdistCtx : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit
      (fun p ↦ distCtx p.1 p.2) :=
    polyTime_readSlot (pfst.comp hDistArr) (padd (pfst.comp hqN) (pconst 1)) psnd
  have hTrArr : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun q ↦ traceArrRun (fun q' ↦ N q'.1.1) (fun q' ↦ A q'.1.1)
        (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1) (fun q' ↦ cap q'.1.1) fCtx distCtx
        q (N q.1.1)) :=
    polyTime_traceArrRun hqN hqA hqSrc hqDst hqCap hqf hdistCtx
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1
    let tr := traceArrRun (fun q' : (α × ℕ) × List Bool ↦ N q'.1.1) (fun q' ↦ A q'.1.1)
      (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1) (fun q' ↦ cap q'.1.1) fCtx distCtx q (N x)
    buildSlotArray (A x) (wCap x) fun e ↦
      if decide (distCtx q 1 < N x + 1) then
        if tr.getD (N x + e) false then fCtx q e + 1
        else if tr.getD (N x + (A x + e)) false then fCtx q e - 1
        else fCtx q e
      else fCtx q e
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step := by
    let ec := encodeProdList eb unaryUnit
    have hD1 : ComputableInPolyTime ec unaryUnit (fun p : ((α × ℕ) × List Bool) × ℕ ↦
        distCtx p.1 1) := (pfst.prodMk (pconst 1)).comp hdistCtx
    have hc1 : ComputableInPolyTime ec encodeBool
        (fun p ↦ decide (distCtx p.1 1 < N p.1.1.1 + 1)) :=
      plt hD1 (padd (pfst.comp hqN) (pconst 1))
    have hcFwd : ComputableInPolyTime ec encodeBool
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ (traceArrRun (fun q' ↦ N q'.1.1)
          (fun q' ↦ A q'.1.1) (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1)
          (fun q' ↦ cap q'.1.1) fCtx distCtx p.1 (N p.1.1.1)).getD (N p.1.1.1 + p.2) false) :=
      pgetD (pfst.comp hTrArr) (padd (pfst.comp hqN) psnd)
    have hcRev : ComputableInPolyTime ec encodeBool
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ (traceArrRun (fun q' ↦ N q'.1.1)
          (fun q' ↦ A q'.1.1) (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1)
          (fun q' ↦ cap q'.1.1) fCtx distCtx p.1 (N p.1.1.1)).getD
          (N p.1.1.1 + (A p.1.1.1 + p.2)) false) :=
      pgetD (pfst.comp hTrArr) (padd (pfst.comp hqN) (padd (pfst.comp hqA) psnd))
    exact polyTime_buildSlotArray hqA hqwCap
      (piteNat hc1
        (piteNat hcFwd (padd hqf (pconst 1))
          (piteNat hcRev (psub hqf (pconst 1)) hqf))
        hqf)
  have hS : ∀ x j, j ≤ B x + 1 →
      (iterUnary step init x j).length ≤ (PA * PwCap).eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = A x * wCap x := by
      cases j with
      | zero => simp [init, length_buildSlotArray]
      | succ j => simp [iterUnary_succ, step, length_buildSlotArray]
    rw [hlen, Polynomial.eval_mul]
    exact Nat.mul_le_mul (hPA x) (hPwCap x)
  have heq : ∀ x k, iterUnary step init x k =
      buildSlotArray (A x) (wCap x) (maxFlowRun (N x) (A x) (src x) (dst x) (cap x) k) ∧
      IsFlow (N x) (A x) (src x) (dst x) (cap x)
        (maxFlowRun (N x) (A x) (src x) (dst x) (cap x) k) := by
    intro x k; induction k with
    | zero =>
      rw [iterUnary_zero]
      refine ⟨buildSlotArray_congr (A x) (wCap x) fun e _ ↦ (maxFlowRun_zero _ _ _ _ _ e).symm, ?_⟩
      rw [isFlow_iff]
      exact ⟨fun e _ ↦ by rw [maxFlowRun_zero]; exact Nat.zero_le _,
        fun _ _ _ _ ↦ by simp [nodeNetOut_def, maxFlowRun_zero]⟩
    | succ k ih =>
      obtain ⟨ihArr, ihFlow⟩ := ih
      let q₀ : (α × ℕ) × List Bool := ((x, k), iterUnary step init x k)
      let g₂ := maxFlowRun (N x) (A x) (src x) (dst x) (cap x) k
      have hfCur : ∀ e < A x, fCtx q₀ e = g₂ e := fun e he ↦ by
        dsimp only [fCtx, q₀]; rw [ihArr]
        have hf_le := ((isFlow_iff _ _ _ _ _ _).mp ihFlow).1 e he
        exact readSlot_buildSlotArray _ he (hf_le.trans (hcap_le x e he))
      have hbfs_eq : bfsDist (N x) (A x) (src x) (dst x) (cap x) (fCtx q₀) =
          bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ := by
        have hcon : ∀ m v,
            bfsDist (N x) (A x) (src x) (dst x) (cap x) (fCtx q₀) m v =
            bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ m v := by
          intro m; induction m with
          | zero => intro v; rw [bfsDist_zero, bfsDist_zero]
          | succ m ihm =>
            intro v; rw [bfsDist_succ, bfsDist_succ, bfsPass_def, bfsPass_def, ihm v]
            congr 1; congr 1
            have hany_eq := list_any_congr (List.range (2 * A x))
              (p := fun r ↦ rAct (A x) (cap x) (fCtx q₀) r &&
                decide (rDst (A x) (src x) (dst x) r = v) &&
                decide (bfsDist (N x) (A x) (src x) (dst x) (cap x) (fCtx q₀) m
                  (rSrc (A x) (src x) (dst x) r) < N x + 1))
              (q := fun r ↦ rAct (A x) (cap x) g₂ r &&
                decide (rDst (A x) (src x) (dst x) r = v) &&
                decide (bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ m
                  (rSrc (A x) (src x) (dst x) r) < N x + 1))
              fun r hr ↦ by
                rw [List.mem_range] at hr
                rw [ihm (rSrc (A x) (src x) (dst x) r), rAct_def, rAct_def]
                split_ifs with hrA
                · rw [hfCur r hrA]
                · rw [hfCur (r - A x) (by omega)]
            rw [hany_eq]
        funext m v; exact hcon m v
      have hdist_v : ∀ v < N x,
          distCtx q₀ v = bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x) v := fun v hv ↦ by
        dsimp only [distCtx]; rw [hbfs_eq]
        have hinv := (bfsDist_inv (hN_ge x) (hsrc_lt x) (hdst_lt x) (N x) le_rfl
          (cap := cap x) (f := g₂)).2.1 v hv
        exact readSlot_buildSlotArray _ hv hinv
      have hdist_1 : distCtx q₀ 1 = bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x) 1 :=
        hdist_v 1 (by have := hN_ge x; omega)
      refine ⟨?_, ?_⟩
      · rw [iterUnary_succ, maxFlowRun_succ]
        dsimp only [step]
        refine buildSlotArray_congr (A x) (wCap x) fun e he ↦ ?_
        change (if decide (distCtx q₀ 1 < N x + 1) then _ else fCtx q₀ e) =
          augStep (N x) (A x) (src x) (dst x) (cap x) g₂ e
        have haug_app : augStep (N x) (A x) (src x) (dst x) (cap x) g₂ e =
            if bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x) 1 < N x + 1 then
              let mask := (traceRun (A x) (src x) (dst x) (cap x) g₂
                (bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x)) (N x)).2
              if mask e then g₂ e + 1 else if mask (A x + e) then g₂ e - 1 else g₂ e
            else g₂ e := by
          rw [congrFun (augStep_def _ _ _ _ _ _) e]; dsimp only
          by_cases hr : bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x) 1 < N x + 1
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
        rw [hdist_1, haug_app]
        by_cases hreach : bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x) 1 < N x + 1
        · rw [decide_eq_true hreach, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hreach h)]
          have hf₂_le := ((isFlow_iff _ _ _ _ _ _).mp ihFlow).1
          have htr := (traceArrRun_const
            (fun q' : (α × ℕ) × List Bool ↦ N q'.1.1) (fun q' ↦ A q'.1.1)
            (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1) (fun q' ↦ cap q'.1.1)
            fCtx distCtx q₀ (N x)).trans
            (traceArrRun_eq (hN_ge x) (hsrc_lt x) (hdst_lt x) hf₂_le hfCur hreach hdist_v (N x))
          let trSt := traceRun (A x) (src x) (dst x) (cap x) g₂
            (bfsDist (N x) (A x) (src x) (dst x) (cap x) g₂ (N x)) (N x)
          have hget : ∀ j < 2 * A x,
              (traceArrRun (fun q' : (α × ℕ) × List Bool ↦ N q'.1.1) (fun q' ↦ A q'.1.1)
                (fun q' ↦ src q'.1.1) (fun q' ↦ dst q'.1.1) (fun q' ↦ cap q'.1.1)
                fCtx distCtx q₀ (N x)).getD (N x + j) false = trSt.2 j := fun j hj ↦ by
            rw [htr]
            have happ := getD_append_right_bool
              (buildBoolArray (N x) (fun i ↦ decide (i < trSt.1)))
              (buildBoolArray (2 * A x) trSt.2) j
            rw [length_buildBoolArray] at happ
            rw [happ, getD_buildBoolArray _ hj]
          rw [hget e (by omega), hget (A x + e) (by omega), hfCur e he]
        · rw [decide_eq_false hreach, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hreach)]
          exact hfCur e he
      · rw [maxFlowRun_succ]
        exact isFlow_augStep (hN_ge x) (hsrc_lt x) (hdst_lt x) ihFlow
  exact ((padd hB (pconst 1)).iterate_unary hinit hstep (PA * PwCap) hS).of_eq fun x ↦
    (heq x (B x + 1)).1

/-- Polynomial-time backward residual reachability table `canReachT ... (N x)` as a bit array. -/
theorem polyTime_canReachT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N A : α → ℕ} {src dst cap f : α → ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2))
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ f p.1 p.2))
    (hsrc_lt : ∀ x, ∀ e < A x, src x e < N x)
    (hdst_lt : ∀ x, ∀ e < A x, dst x e < N x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (N x) (canReachT (A x) (src x) (dst x) (cap x) (f x) (N x))) := by
  obtain ⟨PN, hPN⟩ := polyTime_unary_bound hN
  let init : α → List Bool := fun x ↦ buildBoolArray (N x) (fun v ↦ decide (v = 1))
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    polyTime_buildBoolArray hN (peq psnd (pconst 1))
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1; let reachArr := q.2
    buildBoolArray (N x) fun v ↦
      reachPass (A x) (src x) (dst x) (cap x) (f x) (fun u ↦ reachArr.getD u false) v
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step := by
    have hqN : ComputableInPolyTime eb unaryUnit (fun q : (α × ℕ) × List Bool ↦ N q.1.1) :=
      (pfst.comp pfst).comp hN
    let ec := encodeProdList eb unaryUnit
    have hxC : ComputableInPolyTime ec ea (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hAC : ComputableInPolyTime ec unaryUnit
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ A p.1.1.1) := hxC.comp hA
    have hArrC : ComputableInPolyTime ec (id : List Bool → List Bool)
        (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.2) := pfst.comp psnd
    have hrv : ComputableInPolyTime ec encodeBool (fun p ↦ p.1.2.getD p.2 false) :=
      pgetD hArrC psnd
    let ed := encodeProdList ec unaryUnit
    have huX : ComputableInPolyTime ed ea
        (fun u : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ u.1.1.1.1) := pfst.comp hxC
    have hrActU : ComputableInPolyTime ed encodeBool
        (fun u ↦ rAct (A u.1.1.1.1) (cap u.1.1.1.1) (f u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rAct hA hcap hf)
    have hrSrcU : ComputableInPolyTime ed unaryUnit
        (fun u ↦ rSrc (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rSrc hA hsrc hdst)
    have hrDstU : ComputableInPolyTime ed unaryUnit
        (fun u ↦ rDst (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) :=
      (huX.prodMk psnd).comp (polyTime_rDst hA hsrc hdst)
    have hrReachU : ComputableInPolyTime ed encodeBool
        (fun u ↦ u.1.1.2.getD (rDst (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) false) :=
      pgetD (pfst.comp hArrC) hrDstU
    have hP : ComputableInPolyTime ed encodeBool
        (fun u ↦ rAct (A u.1.1.1.1) (cap u.1.1.1.1) (f u.1.1.1.1) u.2 &&
          decide (rSrc (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2 = u.1.2) &&
          u.1.1.2.getD (rDst (A u.1.1.1.1) (src u.1.1.1.1) (dst u.1.1.1.1) u.2) false) :=
      pand (pand hrActU (peq hrSrcU (pfst.comp psnd))) hrReachU
    have hany : ComputableInPolyTime ec encodeBool
        (fun p ↦ (List.range (2 * A p.1.1.1)).any fun r ↦
          rAct (A p.1.1.1) (cap p.1.1.1) (f p.1.1.1) r &&
          decide (rSrc (A p.1.1.1) (src p.1.1.1) (dst p.1.1.1) r = p.2) &&
          p.1.2.getD (rDst (A p.1.1.1) (src p.1.1.1) (dst p.1.1.1) r) false) :=
      (pmul (pconst 2) hAC).exists_lt hP
    exact polyTime_buildBoolArray hqN
      ((por hrv hany).of_eq fun _ ↦ by rw [reachPass_def])
  have hS : ∀ x j, j ≤ N x → (iterUnary step init x j).length ≤ PN.eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = N x := by
      cases j with
      | zero => simp [init, length_buildBoolArray]
      | succ j => simp [iterUnary_succ, step, length_buildBoolArray]
    rw [hlen]; exact hPN x
  have heq : ∀ x k, iterUnary step init x k =
      buildBoolArray (N x) (canReachT (A x) (src x) (dst x) (cap x) (f x) k) := by
    intro x k; induction k with
    | zero =>
      rw [iterUnary_zero]
      exact buildBoolArray_congr (N x) fun v _ ↦ (canReachT_zero _ _ _ _ _ v).symm
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      refine buildBoolArray_congr (N x) fun v hv ↦ ?_
      rw [canReachT_succ, reachPass_def, reachPass_def, getD_buildBoolArray _ hv]
      congr 1
      exact list_any_congr (List.range (2 * A x)) fun r hr ↦ by
        rw [List.mem_range] at hr
        rw [getD_buildBoolArray _ (rDst_lt (hsrc_lt x) (hdst_lt x) hr)]
  exact (hN.iterate_unary hinit hstep PN hS).of_eq fun x ↦ heq x (N x)

/-- Polynomial-time inclusion-maximal minimum `0–1` cut `maxMinCut` as a bit array. -/
theorem polyTime_maxMinCut {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N A : α → ℕ} {src dst cap f : α → ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea unaryUnit A)
    (hsrc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ src p.1 p.2))
    (hdst : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ dst p.1 p.2))
    (hcap : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ cap p.1 p.2))
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ f p.1 p.2))
    (hsrc_lt : ∀ x, ∀ e < A x, src x e < N x)
    (hdst_lt : ∀ x, ∀ e < A x, dst x e < N x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (N x) (maxMinCut (N x) (A x) (src x) (dst x) (cap x) (f x))) := by
  have hreach := polyTime_canReachT hN hA hsrc hdst hcap hf hsrc_lt hdst_lt
  have hreachP : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ buildBoolArray (N p.1)
        (canReachT (A p.1) (src p.1) (dst p.1) (cap p.1) (f p.1) (N p.1))) :=
    pfst.comp hreach
  refine (polyTime_buildBoolArray (val := fun x v ↦
      !(buildBoolArray (N x)
        (canReachT (A x) (src x) (dst x) (cap x) (f x) (N x))).getD v false)
    hN (pnot (pgetD hreachP psnd))).of_eq fun x ↦ ?_
  refine buildBoolArray_congr (N x) fun v hv ↦ ?_
  rw [getD_buildBoolArray _ hv, maxMinCut_def, decide_eq_true hv, Bool.true_and]

end PolyFlowEngine

end Papers.arxiv_2503_15723
