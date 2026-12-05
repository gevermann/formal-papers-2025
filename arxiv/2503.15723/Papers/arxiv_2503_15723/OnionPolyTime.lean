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

public import Papers.arxiv_2503_15723.PolyFlowEngine
public import Papers.arxiv_2503_15723.OnionLayerAlg

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Algorithm for the Onion Decomposition (`arxiv-2503.15723`)

Constructive deterministic polynomial-time algorithm computing the complete onion decomposition
(`onionLength`, `onionLayer`) and all exact rational breakpoint and exponent parameters determining
the piecewise-constant threshold curve $(\varphi_q)_{q \in [0, 1]}$ (`phiThresh`), formalizing
`\label{lem:onion-universality}`(c) (`non-sparse_iz.tex:194`) and the polynomial-time computability
claim of `\label{thm:inf_main}` (`intro3_iz.tex:98`) under standard Lean axioms.

On `SimpleGraph.FinGraph` (`Σ n : ℕ, SimpleGraph (Fin n)`), `SimpleGraph.encodeFinGraph ⟨n, H⟩` has
bit-length $n^2$, so `computableInPolyTime_onionDecomp` runs in $\mathrm{poly}(n)$ steps on all
finite graphs (`thm:inf_main`, bullet 2) and in $\mathrm{poly}(|H|)$ steps whenever $n \le 2 |H|$
(in particular on all graphs without isolated vertices, `exists_tm2_onionDecomp_poly_edgeCard` and
`exists_tm2_onionDecomp_poly_edgeCard_of_noIsolated`, matching `lem:onion-universality`(c)).

## Main declarations

- `Papers.«arxiv-2503.15723».polyTime_finGraph_n`, `polyTime_adjH`
- `Papers.«arxiv-2503.15723».polyTime_pqOptW`, `polyTime_pqBestW`, `polyTime_onionMaskSeq`
- `Papers.«arxiv-2503.15723».OnionStepParams`, `OnionDecompRecord`, `onionDecomp`
- `Papers.«arxiv-2503.15723».encodeOnionDecomp`, `encodeOnionDecomp_injective`
- `Papers.«arxiv-2503.15723».onionDecomp_phiThresh_spec`
- `Papers.«arxiv-2503.15723».computableInPolyTime_onionDecomp`
- `Papers.«arxiv-2503.15723».finGraph_n_le_two_mul_edges_of_support_univ`,
  `exists_tm2_onionDecomp_poly_edgeCard`, `exists_tm2_onionDecomp_poly_edgeCard_of_noIsolated`

## Source correspondence

- `non-sparse_iz.tex:194` (`\label{lem:onion-universality}`(c)).
- `intro3_iz.tex:98` (`\label{thm:inf_main}`, bullet 2).
- `appendix_iz.tex:134-181` (`\label{sec:charikar}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_15723

open Computability SimpleGraph
open scoped ENNReal

/-! ### 1. Graph Input Primitives and Network Congruence Helpers -/

section GraphInputAndCongr

/-- Polynomial-time recovery of the vertex count `g.1` from `SimpleGraph.encodeFinGraph g`. -/
theorem polyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit Sigma.fst :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun g ↦ by
    rw [Function.comp_apply, SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Polynomial-time boolean adjacency query `adjH g.1 g.2 i j` on `SimpleGraph.FinGraph`. -/
theorem polyTime_adjH :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adjH p.1.1 p.1.2 p.2.1 p.2.2) := by
  let ep := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  have hg : ComputableInPolyTime ep SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hn : ComputableInPolyTime ep unaryUnit (fun p ↦ p.1.1) := hg.comp polyTime_finGraph_n
  have hi : ComputableInPolyTime ep unaryUnit (fun p ↦ p.2.1) := psnd.comp pfst
  have hj : ComputableInPolyTime ep unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd
  have hbits : ComputableInPolyTime ep (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1) :=
    hg.comp ((pid (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  refine (pand (pand (plt hi hn) (plt hj hn))
    (pgetD hbits (padd (pmul hi hn) hj))).of_eq fun p ↦ ?_
  classical
  rw [adjH_def]
  by_cases hij : p.2.1 < p.1.1 ∧ p.2.2 < p.1.1
  · rcases hij with ⟨hi_lt, hj_lt⟩
    have hget := encodeFinGraph_getD_eq_true p.1.1 p.1.2 ⟨p.2.1, hi_lt⟩ ⟨p.2.2, hj_lt⟩
    have heta : (⟨p.1.1, p.1.2⟩ : SimpleGraph.FinGraph) = p.1 := Sigma.eta p.1
    rw [heta] at hget
    simp only [hi_lt, hj_lt, and_self, ↓reduceDIte, decide_true, Bool.and_self, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hget)
  · simp only [hij, ↓reduceDIte]
    by_cases hi_lt : p.2.1 < p.1.1
    · have hj_nlt : ¬ p.2.2 < p.1.1 := fun hj_lt ↦ hij ⟨hi_lt, hj_lt⟩
      simp [hi_lt, hj_nlt]
    · simp [hi_lt]

private lemma list_any_congr_local {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma rAct_congr {A : ℕ} {cap₁ cap₂ f₁ f₂ : ℕ → ℕ}
    (hc : ∀ e < A, cap₁ e = cap₂ e) (hf : ∀ e < A, f₁ e = f₂ e) {r : ℕ} (hr : r < 2 * A) :
    rAct A cap₁ f₁ r = rAct A cap₂ f₂ r := by
  rw [rAct_def, rAct_def]; split_ifs with h
  · rw [hc r h, hf r h]
  · rw [hf (r - A) (by omega)]

private lemma bfsDist_congr {N A : ℕ} {src dst cap₁ cap₂ f₁ f₂ : ℕ → ℕ}
    (hc : ∀ e < A, cap₁ e = cap₂ e) (hf : ∀ e < A, f₁ e = f₂ e) :
    bfsDist N A src dst cap₁ f₁ = bfsDist N A src dst cap₂ f₂ := by
  funext m v; induction m generalizing v with
  | zero => rw [bfsDist_zero, bfsDist_zero]
  | succ m ih =>
    rw [bfsDist_succ, bfsDist_succ, bfsPass_def, bfsPass_def, ih v]
    congr 1; congr 1
    have hany := list_any_congr_local (List.range (2 * A))
      (p := fun r ↦ rAct A cap₁ f₁ r && decide (rDst A src dst r = v) &&
        decide (bfsDist N A src dst cap₁ f₁ m (rSrc A src dst r) < N + 1))
      (q := fun r ↦ rAct A cap₂ f₂ r && decide (rDst A src dst r = v) &&
        decide (bfsDist N A src dst cap₂ f₂ m (rSrc A src dst r) < N + 1))
      fun r hr ↦ by
        rw [List.mem_range] at hr
        rw [rAct_congr hc hf hr, ih (rSrc A src dst r)]
    rw [hany]

private lemma traceRun_congr {A : ℕ} {src dst cap₁ cap₂ f₁ f₂ dist : ℕ → ℕ}
    (hc : ∀ e < A, cap₁ e = cap₂ e) (hf : ∀ e < A, f₁ e = f₂ e) (k : ℕ) :
    traceRun A src dst cap₁ f₁ dist k = traceRun A src dst cap₂ f₂ dist k := by
  induction k with
  | zero => rw [traceRun_zero, traceRun_zero]
  | succ k ih =>
    rw [traceRun_succ, traceRun_succ, ih, traceStep_def, traceStep_def]
    by_cases h0 : (traceRun A src dst cap₂ f₂ dist k).1 = 0
    · simp [h0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      have hfm := firstMatch_congr (2 * A)
        (P := fun r ↦ rAct A cap₁ f₁ r &&
          decide (rDst A src dst r = (traceRun A src dst cap₂ f₂ dist k).1) &&
          decide (dist (rSrc A src dst r) < dist (traceRun A src dst cap₂ f₂ dist k).1))
        (Q := fun r ↦ rAct A cap₂ f₂ r &&
          decide (rDst A src dst r = (traceRun A src dst cap₂ f₂ dist k).1) &&
          decide (dist (rSrc A src dst r) < dist (traceRun A src dst cap₂ f₂ dist k).1))
        fun r hr ↦ by rw [rAct_congr hc hf hr]
      dsimp only; rw [hfm]

private lemma maxFlowRun_congr {N A : ℕ} {src dst cap₁ cap₂ : ℕ → ℕ}
    (hc : ∀ e < A, cap₁ e = cap₂ e) :
    ∀ k, ∀ e < A, maxFlowRun N A src dst cap₁ k e = maxFlowRun N A src dst cap₂ k e := by
  intro k; induction k with
  | zero => intro e _; rw [maxFlowRun_zero, maxFlowRun_zero]
  | succ k ih =>
    intro e he
    rw [maxFlowRun_succ, maxFlowRun_succ, congrFun (augStep_def _ _ _ _ _ _) e,
      congrFun (augStep_def _ _ _ _ _ _) e]
    dsimp only
    have hd := bfsDist_congr (N := N) (src := src) (dst := dst) hc ih
    rw [hd, traceRun_congr hc ih N]
    by_cases hr : bfsDist N A src dst cap₂ (maxFlowRun N A src dst cap₂ k) N 1 < N + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hr h), ih e he]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr), ih e he]

private lemma maxMinCut_congr {N A : ℕ} {src dst cap₁ cap₂ f₁ f₂ : ℕ → ℕ}
    (hc : ∀ e < A, cap₁ e = cap₂ e) (hf : ∀ e < A, f₁ e = f₂ e) :
    maxMinCut N A src dst cap₁ f₁ = maxMinCut N A src dst cap₂ f₂ := by
  have hcan : canReachT A src dst cap₁ f₁ = canReachT A src dst cap₂ f₂ := by
    funext k v; induction k generalizing v with
    | zero => rw [canReachT_zero, canReachT_zero]
    | succ k ih =>
      rw [canReachT_succ, canReachT_succ, reachPass_def, reachPass_def, ih v]
      congr 1
      exact list_any_congr_local (List.range (2 * A)) fun r hr ↦ by
        rw [List.mem_range] at hr
        rw [rAct_congr hc hf hr, ih (rDst A src dst r)]
  funext v; rw [maxMinCut_def, maxMinCut_def, hcan]

private lemma pqEdgeValid_congr_U {n : ℕ} {adj : ℕ → ℕ → Bool} {U₁ U₂ : ℕ → Bool}
    (hU : ∀ v < n, U₁ v = U₂ v) (k : ℕ) :
    pqEdgeValid n adj U₁ k = pqEdgeValid n adj U₂ k := by
  rw [pqEdgeValid_def, pqEdgeValid_def]
  by_cases hk : k < n * n
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    rw [hU (k / n) (Nat.div_lt_of_lt_mul hk), hU (k % n) (Nat.mod_lt k hn)]
  · simp [hk]

private lemma pqCap_congr_U {n : ℕ} {adj : ℕ → ℕ → Bool} {U₁ U₂ : ℕ → Bool}
    (hU : ∀ v < n, U₁ v = U₂ v) (a b : ℕ) {e : ℕ} (he : e < pqA n) :
    pqCap n adj U₁ a b e = pqCap n adj U₂ a b e := by
  rw [pqA_def] at he
  rw [pqCap_def, pqCap_def]
  by_cases h1 : e < n * n
  · simp only [h1, ↓reduceIte, pqEdgeValid_congr_U hU e]
  · by_cases h2 : e < 2 * (n * n)
    · have hk : e - n * n < n * n := by omega
      simp only [h1, h2, ↓reduceIte, pqEdgeValid_congr_U hU _, hU _ (Nat.div_lt_of_lt_mul hk)]
    · by_cases h3 : e < 3 * (n * n)
      · have hk : e - 2 * (n * n) < n * n := by omega
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
        simp only [h1, h2, h3, ↓reduceIte, pqEdgeValid_congr_U hU _, hU _ (Nat.mod_lt _ hn)]
      · have hv : e - 3 * (n * n) < n := by rw [mul_assoc] at he; omega
        simp only [h1, h2, h3, ↓reduceIte, hU _ hv]

private lemma pqOptW_congr_U {n : ℕ} {adj : ℕ → ℕ → Bool} {U₁ U₂ : ℕ → Bool}
    (hU : ∀ v < n, U₁ v = U₂ v) (a b : ℕ) :
    pqOptW n adj U₁ a b = pqOptW n adj U₂ a b := by
  funext v; rw [pqOptW_def, pqOptW_def]
  by_cases hv : v < n
  · have hc := fun e (he : e < pqA n) ↦ pqCap_congr_U (adj := adj) hU a b he
    have hf := maxFlowRun_congr (N := pqN n) (src := pqSrc n) (dst := pqDst n) hc (n * n * n + 1)
    rw [hU v hv, maxMinCut_congr hc hf]
  · simp [hv]

private lemma pqBestW_congr_U {n : ℕ} {adj : ℕ → ℕ → Bool} {U₁ U₂ : ℕ → Bool}
    (hU : ∀ v < n, U₁ v = U₂ v) :
    pqBestW n adj U₁ = pqBestW n adj U₂ := by
  rw [pqBestW_def, pqBestW_def]; congr 2
  suffices ∀ m, pqBestRun n adj U₁ m = pqBestRun n adj U₂ m from this (n * n * n)
  intro m; induction m with
  | zero => rw [pqBestRun_zero, pqBestRun_zero]
  | succ m ih =>
    rw [pqBestRun_succ, pqBestRun_succ, ih, pqBestStep_def, pqBestStep_def]
    dsimp only; rw [pqOptW_congr_U hU]

end GraphInputAndCongr

/-! ### 2. Polynomial-Time Compilation of `pqOptW`, `pqBestW`, and `onionMaskSeq` -/

section PolyTimePicardQueyranne

private lemma polyTime_pqEdgeValid {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {adj : α → ℕ → ℕ → Bool} {uArr : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hadj : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1 p.2.1 p.2.2))
    (huArr : ComputableInPolyTime ea (id : List Bool → List Bool) uArr) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ pqEdgeValid (n p.1) (adj p.1) (fun v ↦ (uArr p.1).getD v false) p.2) := by
  let ep := encodeProdList ea unaryUnit
  have hnP : ComputableInPolyTime ep unaryUnit (fun p ↦ n p.1) := pfst.comp hn
  have hkDiv : ComputableInPolyTime ep unaryUnit (fun p ↦ p.2 / n p.1) := pdiv psnd hnP
  have hkMod : ComputableInPolyTime ep unaryUnit (fun p ↦ p.2 % n p.1) := pmod psnd hnP
  have hadjP : ComputableInPolyTime ep encodeBool
      (fun p ↦ adj p.1 (p.2 / n p.1) (p.2 % n p.1)) :=
    (pfst.prodMk (hkDiv.prodMk hkMod)).comp hadj
  have hu1 : ComputableInPolyTime ep encodeBool
      (fun p ↦ (uArr p.1).getD (p.2 / n p.1) false) := pgetD (pfst.comp huArr) hkDiv
  have hu2 : ComputableInPolyTime ep encodeBool
      (fun p ↦ (uArr p.1).getD (p.2 % n p.1) false) := pgetD (pfst.comp huArr) hkMod
  exact (pand (pand (pand (plt psnd (pmul hnP hnP)) (plt hkDiv hkMod)) hadjP)
    (pnot (pand hu1 hu2))).of_eq fun _ ↦ by rw [pqEdgeValid_def]

/-- Polynomial-time computation of the Picard–Queyranne augmentation mask `pqOptW`. -/
theorem polyTime_pqOptW {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n a b : α → ℕ} {adj : α → ℕ → ℕ → Bool} {U : α → ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b)
    (hadj : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1 p.2.1 p.2.2))
    (hU : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (n x) (U x)))
    (ha_le : ∀ x, a x ≤ n x * n x) (hb_le : ∀ x, b x ≤ n x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (n x) (pqOptW (n x) (adj x) (U x) (a x) (b x))) := by
  let uCtx : α → ℕ → Bool := fun x v ↦ (buildBoolArray (n x) (U x)).getD v false
  have hn2 : ComputableInPolyTime ea unaryUnit (fun x ↦ n x * n x) := pmul hn hn
  have hN : ComputableInPolyTime ea unaryUnit (fun x ↦ pqN (n x)) :=
    (padd (padd (pconst 2) hn) hn2).of_eq fun x ↦ (pqN_def (n x)).symm
  have hA : ComputableInPolyTime ea unaryUnit (fun x ↦ pqA (n x)) :=
    (padd (pmul (pmul (pconst 3) hn) hn) hn).of_eq fun x ↦ (pqA_def (n x)).symm
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ n x * n x * n x) := pmul hn2 hn
  have hwCap : ComputableInPolyTime ea unaryUnit (fun x ↦ n x * n x + 1) := padd hn2 (pconst 1)
  let ep := encodeProdList ea unaryUnit
  have hnP : ComputableInPolyTime ep unaryUnit (fun p ↦ n p.1) := pfst.comp hn
  have hn2P : ComputableInPolyTime ep unaryUnit (fun p ↦ n p.1 * n p.1) := pfst.comp hn2
  have haP : ComputableInPolyTime ep unaryUnit (fun p ↦ a p.1) := pfst.comp ha
  have hbP : ComputableInPolyTime ep unaryUnit (fun p ↦ b p.1) := pfst.comp hb
  have hev : ComputableInPolyTime ep encodeBool
      (fun p ↦ pqEdgeValid (n p.1) (adj p.1) (uCtx p.1) p.2) :=
    polyTime_pqEdgeValid hn hadj hU
  have hsrc : ComputableInPolyTime ep unaryUnit (fun p ↦ pqSrc (n p.1) p.2) :=
    (piteNat (plt psnd hn2P) (pconst 0)
      (piteNat (plt psnd (pmul (pconst 2) hn2P))
        (padd (padd (pconst 2) hnP) (psub psnd hn2P))
        (piteNat (plt psnd (pmul (pconst 3) hn2P))
          (padd (padd (pconst 2) hnP) (psub psnd (pmul (pconst 2) hn2P)))
          (padd (pconst 2) (psub psnd (pmul (pconst 3) hn2P)))))).of_eq fun p ↦ by
      rw [pqSrc_def]
      by_cases h1 : p.2 < n p.1 * n p.1
      · simp [h1]
      · by_cases h2 : p.2 < 2 * (n p.1 * n p.1)
        · simp [h1, h2]
        · by_cases h3 : p.2 < 3 * (n p.1 * n p.1) <;> simp [h1, h2, h3]
  have hdst : ComputableInPolyTime ep unaryUnit (fun p ↦ pqDst (n p.1) p.2) :=
    (piteNat (plt psnd hn2P) (padd (padd (pconst 2) hnP) psnd)
      (piteNat (plt psnd (pmul (pconst 2) hn2P))
        (padd (pconst 2) (pdiv (psub psnd hn2P) hnP))
        (piteNat (plt psnd (pmul (pconst 3) hn2P))
          (padd (pconst 2) (pmod (psub psnd (pmul (pconst 2) hn2P)) hnP))
          (pconst 1)))).of_eq fun p ↦ by
      rw [pqDst_def]
      by_cases h1 : p.2 < n p.1 * n p.1
      · simp [h1]
      · by_cases h2 : p.2 < 2 * (n p.1 * n p.1)
        · simp [h1, h2]
        · by_cases h3 : p.2 < 3 * (n p.1 * n p.1) <;> simp [h1, h2, h3]
  have hcap : ComputableInPolyTime ep unaryUnit
      (fun p ↦ pqCap (n p.1) (adj p.1) (uCtx p.1) (a p.1) (b p.1) p.2) := by
    have hev1 := (pfst.prodMk (psub psnd hn2P)).comp hev
    have hev2 := (pfst.prodMk (psub psnd (pmul (pconst 2) hn2P))).comp hev
    have hu1 := pgetD (pfst.comp hU) (pdiv (psub psnd hn2P) hnP)
    have hu2 := pgetD (pfst.comp hU) (pmod (psub psnd (pmul (pconst 2) hn2P)) hnP)
    have hu3 := pgetD (pfst.comp hU) (psub psnd (pmul (pconst 3) hn2P))
    refine (piteNat (plt psnd hn2P) (piteNat hev hbP (pconst 0))
      (piteNat (plt psnd (pmul (pconst 2) hn2P))
        (piteNat (pand hev1 (pnot hu1)) (padd hbP (pconst 1)) (pconst 0))
        (piteNat (plt psnd (pmul (pconst 3) hn2P))
          (piteNat (pand hev2 (pnot hu2)) (padd hbP (pconst 1)) (pconst 0))
          (piteNat (pnot hu3) haP (pconst 0))))).of_eq fun p ↦ ?_
    rw [pqCap_def]
    by_cases h1 : p.2 < n p.1 * n p.1
    · simp [h1]
    · by_cases h2 : p.2 < 2 * (n p.1 * n p.1)
      · simp [h1, h2, uCtx]
      · by_cases h3 : p.2 < 3 * (n p.1 * n p.1) <;> simp [h1, h2, h3, uCtx]
  have hFlowArr := polyTime_maxFlowRun
    (src := fun x ↦ pqSrc (n x)) (dst := fun x ↦ pqDst (n x))
    (cap := fun x ↦ pqCap (n x) (adj x) (uCtx x) (a x) (b x))
    hN hA hB hwCap hsrc hdst hcap
    (fun x ↦ by rw [pqN_def]; omega) (fun x _ he ↦ pqSrc_lt (n x) he)
    (fun x _ he ↦ pqDst_lt (n x) he) (fun x _ _ ↦ pqCap_le (ha_le x) (hb_le x))
  let fCtx : α → ℕ → ℕ := fun x e ↦
    readSlot (buildSlotArray (pqA (n x)) (n x * n x + 1)
      (maxFlowRun (pqN (n x)) (pqA (n x)) (pqSrc (n x)) (pqDst (n x))
        (pqCap (n x) (adj x) (uCtx x) (a x) (b x)) (n x * n x * n x + 1)))
      (n x * n x + 1) e
  have hfCtx : ComputableInPolyTime ep unaryUnit (fun p ↦ fCtx p.1 p.2) :=
    polyTime_readSlot (pfst.comp hFlowArr) (pfst.comp hwCap) psnd
  have hCutArr := polyTime_maxMinCut
    (src := fun x ↦ pqSrc (n x)) (dst := fun x ↦ pqDst (n x))
    (cap := fun x ↦ pqCap (n x) (adj x) (uCtx x) (a x) (b x)) (f := fCtx)
    hN hA hsrc hdst hcap hfCtx
    (fun x _ he ↦ pqSrc_lt (n x) he) (fun x _ he ↦ pqDst_lt (n x) he)
  refine (polyTime_buildBoolArray (val := fun x v ↦
      !((buildBoolArray (n x) (U x)).getD v false) &&
        (buildBoolArray (pqN (n x))
          (maxMinCut (pqN (n x)) (pqA (n x)) (pqSrc (n x)) (pqDst (n x))
            (pqCap (n x) (adj x) (uCtx x) (a x) (b x)) (fCtx x))).getD (2 + v) false)
    hn (pand (pnot (pgetD (pfst.comp hU) psnd))
      (pgetD (pfst.comp hCutArr) (padd (pconst 2) psnd)))).of_eq fun x ↦ ?_
  refine buildBoolArray_congr (n x) fun v hv ↦ ?_
  have h2v : 2 + v < pqN (n x) := by rw [pqN_def]; omega
  rw [getD_buildBoolArray _ hv, getD_buildBoolArray _ h2v]
  have hU_eq : ∀ u < n x, uCtx x u = U x u := fun u hu ↦ getD_buildBoolArray _ hu
  have hc_eq : ∀ e < pqA (n x), pqCap (n x) (adj x) (uCtx x) (a x) (b x) e =
      pqCap (n x) (adj x) (U x) (a x) (b x) e := fun e he ↦
    pqCap_congr_U hU_eq (a x) (b x) he
  have hflow_valid := (maxFlowRun_spec (N := pqN (n x)) (A := pqA (n x)) (src := pqSrc (n x))
    (dst := pqDst (n x)) (cap := pqCap (n x) (adj x) (uCtx x) (a x) (b x))
    (by rw [pqN_def]; omega) (fun _ he ↦ pqSrc_lt (n x) he) (fun _ he ↦ pqDst_lt (n x) he)
    (n x * n x * n x) (pqCutCap0_le (hb_le x))).1
  have hf_eq : ∀ e < pqA (n x), fCtx x e =
      maxFlowRun (pqN (n x)) (pqA (n x)) (pqSrc (n x)) (pqDst (n x))
        (pqCap (n x) (adj x) (U x) (a x) (b x)) (n x * n x * n x + 1) e := fun e he ↦ by
    have hle := (((isFlow_iff _ _ _ _ _ _).mp hflow_valid).1 e he).trans
      (pqCap_le (ha_le x) (hb_le x))
    dsimp only [fCtx]
    rw [readSlot_buildSlotArray _ he hle]
    exact maxFlowRun_congr hc_eq (n x * n x * n x + 1) e he
  rw [maxMinCut_congr hc_eq hf_eq, pqOptW_def, decide_eq_true hv, Bool.true_and]

private lemma readSlot_append_left (L₁ L₂ : List Bool) {w i : ℕ}
    (hi : (i + 1) * w ≤ L₁.length) :
    readSlot (L₁ ++ L₂) w i = readSlot L₁ w i := by
  rw [readSlot_def, readSlot_def]; congr 1
  refine List.filter_congr fun r hr ↦ ?_
  rw [List.mem_range] at hr
  exact getD_append_left_bool L₁ L₂ (by rw [Nat.add_one_mul] at hi; omega)

/-- Polynomial-time computation of `pqBestW` across all `n^3` candidate density ratios. -/
theorem polyTime_pqBestW {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {adj : α → ℕ → ℕ → Bool} {U : α → ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hadj : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1 p.2.1 p.2.2))
    (hU : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (n x) (U x))) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (n x) (pqBestW (n x) (adj x) (U x))) := by
  obtain ⟨PN, hPN⟩ := polyTime_unary_bound hn
  let wSlot : α → ℕ := fun x ↦ n x * n x + 1
  have hwSlot : ComputableInPolyTime ea unaryUnit wSlot := padd (pmul hn hn) (pconst 1)
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ n x * n x * n x) := pmul (pmul hn hn) hn
  let init : α → List Bool := fun x ↦
    buildSlotArray 2 (wSlot x) (fun i ↦ if decide (i = 0) then 0 else 1) ++
      buildBoolArray (n x) (fun _ ↦ false)
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    pappend (polyTime_buildSlotArray (pconst 2) hwSlot
        (piteNat (peq psnd (pconst 0)) (pconst 0) (pconst 1)))
      (polyTime_buildBoolArray hn (pconst false))
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hqX : ComputableInPolyTime eb ea (fun q : (α × ℕ) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hqM : ComputableInPolyTime eb unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hqN : ComputableInPolyTime eb unaryUnit (fun q ↦ n q.1.1) := hqX.comp hn
  have hqWSlot : ComputableInPolyTime eb unaryUnit (fun q ↦ wSlot q.1.1) := hqX.comp hwSlot
  have hqB : ComputableInPolyTime eb unaryUnit (fun q ↦ n q.1.1 * n q.1.1 * n q.1.1) :=
    hqX.comp hB
  let aCand : (α × ℕ) × List Bool → ℕ := fun q ↦
    if decide (q.1.2 < n q.1.1 * n q.1.1 * n q.1.1) then q.1.2 / n q.1.1 + 1 else 0
  let bCand : (α × ℕ) × List Bool → ℕ := fun q ↦
    if decide (q.1.2 < n q.1.1 * n q.1.1 * n q.1.1) then q.1.2 % n q.1.1 + 1 else 0
  have haCand : ComputableInPolyTime eb unaryUnit aCand :=
    piteNat (plt hqM hqB) (padd (pdiv hqM hqN) (pconst 1)) (pconst 0)
  have hbCand : ComputableInPolyTime eb unaryUnit bCand :=
    piteNat (plt hqM hqB) (padd (pmod hqM hqN) (pconst 1)) (pconst 0)
  have haCand_le : ∀ q, aCand q ≤ n q.1.1 * n q.1.1 := fun q ↦ by
    dsimp only [aCand]; split_ifs with h
    · simp only [decide_eq_true_eq] at h
      have hlt : q.1.2 / n q.1.1 < n q.1.1 * n q.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [← mul_assoc]; exact h)
      omega
    · exact Nat.zero_le _
  have hbCand_le : ∀ q, bCand q ≤ n q.1.1 := fun q ↦ by
    dsimp only [bCand]; split_ifs with h
    · simp only [decide_eq_true_eq] at h
      have hn_pos : 0 < n q.1.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
      have := Nat.mod_lt q.1.2 hn_pos; omega
    · exact Nat.zero_le _
  have hqAdj : ComputableInPolyTime (encodeProdList eb (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1.1.1 p.2.1 p.2.2) :=
    ((pfst.comp hqX).prodMk psnd).comp hadj
  have hWcandArr : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun q ↦ buildBoolArray (n q.1.1)
        (pqOptW (n q.1.1) (adj q.1.1) (U q.1.1) (aCand q) (bCand q))) :=
    polyTime_pqOptW hqN haCand hbCand hqAdj (hqX.comp hU) haCand_le hbCand_le
  have hAst : ComputableInPolyTime eb unaryUnit
      (fun q ↦ readSlot q.2 (wSlot q.1.1) 0) := polyTime_readSlot psnd hqWSlot (pconst 0)
  have hBst : ComputableInPolyTime eb unaryUnit
      (fun q ↦ readSlot q.2 (wSlot q.1.1) 1) := polyTime_readSlot psnd hqWSlot (pconst 1)
  have hanyW : ComputableInPolyTime eb encodeBool
      (fun q ↦ (List.range (n q.1.1)).any fun v ↦
        (buildBoolArray (n q.1.1)
          (pqOptW (n q.1.1) (adj q.1.1) (U q.1.1) (aCand q) (bCand q))).getD v false) :=
    hqN.exists_lt (pgetD (pfst.comp hWcandArr) psnd)
  have hCond : ComputableInPolyTime eb encodeBool
      (fun q ↦ ((List.range (n q.1.1)).any fun v ↦
          (buildBoolArray (n q.1.1)
            (pqOptW (n q.1.1) (adj q.1.1) (U q.1.1) (aCand q) (bCand q))).getD v false) &&
        decide (readSlot q.2 (wSlot q.1.1) 0 * bCand q <
          aCand q * readSlot q.2 (wSlot q.1.1) 1)) :=
    pand hanyW (plt (pmul hAst hbCand) (pmul haCand hBst))
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1
    let wArr := buildBoolArray (n x) (pqOptW (n x) (adj x) (U x) (aCand q) (bCand q))
    if ((List.range (n x)).any fun v ↦ wArr.getD v false) &&
        decide (readSlot q.2 (wSlot x) 0 * bCand q < aCand q * readSlot q.2 (wSlot x) 1) then
      buildSlotArray 2 (wSlot x) (fun i ↦ if decide (i = 0) then aCand q else bCand q) ++ wArr
    else
      buildSlotArray 2 (wSlot x)
          (fun i ↦ if decide (i = 0) then readSlot q.2 (wSlot x) 0 else readSlot q.2 (wSlot x) 1) ++
        buildBoolArray (n x) (fun v ↦ q.2.getD (2 * wSlot x + v) false)
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step := by
    refine piteList hCond ?_ ?_
    · exact pappend (polyTime_buildSlotArray (pconst 2) hqWSlot
        (piteNat (peq psnd (pconst 0)) (pfst.comp haCand) (pfst.comp hbCand))) hWcandArr
    · exact pappend (polyTime_buildSlotArray (pconst 2) hqWSlot
        (piteNat (peq psnd (pconst 0)) (pfst.comp hAst) (pfst.comp hBst)))
        (polyTime_buildBoolArray hqN
          (pgetD (pfst.comp psnd) (padd (pmul (pconst 2) (pfst.comp hqWSlot)) psnd)))
  let polyS : Polynomial ℕ := Polynomial.C 2 * (PN * PN + 1) + PN
  have hS : ∀ x j, j ≤ n x * n x * n x →
      (iterUnary step init x j).length ≤ polyS.eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = 2 * wSlot x + n x := by
      cases j with
      | zero => simp [init, length_buildSlotArray, length_buildBoolArray]
      | succ j =>
        rw [iterUnary_succ]; dsimp only [step]
        split_ifs <;> simp [length_buildSlotArray, length_buildBoolArray]
    rw [hlen]; dsimp only [polyS, wSlot]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    have hx := hPN x; nlinarith
  have hRunArr := hB.iterate_unary hinit hstep polyS hS
  have heq : ∀ x m, m ≤ n x * n x * n x →
      let st := pqBestRun (n x) (adj x) (U x) m
      st.1 ≤ wSlot x ∧ st.2.1 ≤ wSlot x ∧
      iterUnary step init x m =
        buildSlotArray 2 (wSlot x) (fun i ↦ if decide (i = 0) then st.1 else st.2.1) ++
          buildBoolArray (n x) st.2.2 := by
    intro x m hm; induction m with
    | zero =>
      rw [iterUnary_zero, pqBestRun_zero]
      exact ⟨Nat.zero_le _, by dsimp only [wSlot]; omega, rfl⟩
    | succ m ih =>
      obtain ⟨ha_st, hb_st, ihArr⟩ := ih (by omega)
      set st := pqBestRun (n x) (adj x) (U x) m
      let q₀ : (α × ℕ) × List Bool := ((x, m), iterUnary step init x m)
      have hm_lt : m < n x * n x * n x := by omega
      have haC : aCand q₀ = m / n x + 1 := by simp [aCand, q₀, hm_lt]
      have hbC : bCand q₀ = m % n x + 1 := by simp [bCand, q₀, hm_lt]
      have hread0 : readSlot q₀.2 (wSlot x) 0 = st.1 := by
        dsimp only [q₀]
        rw [ihArr, readSlot_append_left _ _ (by simp [length_buildSlotArray]; omega),
          readSlot_buildSlotArray _ (by omega) (by simpa using ha_st)]
        simp
      have hread1 : readSlot q₀.2 (wSlot x) 1 = st.2.1 := by
        dsimp only [q₀]
        rw [ihArr, readSlot_append_left _ _ (by simp [length_buildSlotArray]),
          readSlot_buildSlotArray _ (by omega) (by simpa using hb_st)]
        simp
      have hany_eq : ((List.range (n x)).any fun v ↦
            (buildBoolArray (n x)
              (pqOptW (n x) (adj x) (U x) (aCand q₀) (bCand q₀))).getD v false) =
          ((List.range (n x)).any fun v ↦
            pqOptW (n x) (adj x) (U x) (m / n x + 1) (m % n x + 1) v) := by
        rw [haC, hbC]
        exact list_any_congr_local (List.range (n x)) fun v hv ↦
          getD_buildBoolArray _ (List.mem_range.mp hv)
      rw [pqBestRun_succ, pqBestStep_def, iterUnary_succ]
      change _ ∧ _ ∧ step q₀ = _
      dsimp only [step]
      rw [hany_eq, hread0, hread1]
      have ha_le_w : m / n x + 1 ≤ wSlot x := by
        have hle := haCand_le q₀; dsimp only [q₀] at hle; rw [haC] at hle
        dsimp only [wSlot]; omega
      have hb_le_w : m % n x + 1 ≤ wSlot x := by
        have hle := hbCand_le q₀; dsimp only [q₀] at hle; rw [hbC] at hle
        dsimp only [wSlot]; nlinarith
      by_cases hcond : (((List.range (n x)).any fun v ↦
            pqOptW (n x) (adj x) (U x) (m / n x + 1) (m % n x + 1) v) &&
          decide (st.1 * (m % n x + 1) < (m / n x + 1) * st.2.1)) = true
      · have hcond' : (((List.range (n x)).any fun v ↦
              pqOptW (n x) (adj x) (U x) (m / n x + 1) (m % n x + 1) v) &&
            decide (st.1 * bCand q₀ < aCand q₀ * st.2.1)) = true := by
          rwa [haC, hbC]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h), haC, hbC]
        exact ⟨ha_le_w, hb_le_w, rfl⟩
      · have hcond' : ¬ (((List.range (n x)).any fun v ↦
              pqOptW (n x) (adj x) (U x) (m / n x + 1) (m % n x + 1) v) &&
            decide (st.1 * bCand q₀ < aCand q₀ * st.2.1)) = true := by
          rwa [haC, hbC]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcond')]
        refine ⟨ha_st, hb_st, congrArg₂ (· ++ ·) rfl ?_⟩
        refine buildBoolArray_congr (n x) fun v hv ↦ ?_
        dsimp only [q₀]; rw [ihArr]
        have happ := getD_append_right_bool
          (buildSlotArray 2 (wSlot x) (fun i ↦ if decide (i = 0) then st.1 else st.2.1))
          (buildBoolArray (n x) st.2.2) v
        rw [length_buildSlotArray] at happ
        rw [happ, getD_buildBoolArray _ hv]
  refine (polyTime_buildBoolArray (val := fun x v ↦
      (iterUnary step init x (n x * n x * n x)).getD (2 * wSlot x + v) false)
    hn (pgetD (pfst.comp hRunArr)
      (padd (pmul (pconst 2) (pfst.comp hwSlot)) psnd))).of_eq fun x ↦ ?_
  refine buildBoolArray_congr (n x) fun v hv ↦ ?_
  rw [(heq x (n x * n x * n x) le_rfl).2.2, pqBestW_def]
  have happ := getD_append_right_bool
    (buildSlotArray 2 (wSlot x)
      (fun i ↦ if decide (i = 0) then (pqBestRun (n x) (adj x) (U x) (n x * n x * n x)).1
        else (pqBestRun (n x) (adj x) (U x) (n x * n x * n x)).2.1))
    (buildBoolArray (n x) (pqBestRun (n x) (adj x) (U x) (n x * n x * n x)).2.2) v
  rw [length_buildSlotArray] at happ
  rw [happ, getD_buildBoolArray _ hv]

/-- Polynomial-time computation of the `t`-th onion-layer vertex mask `onionMaskSeq`. -/
theorem polyTime_onionMaskSeq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n t : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (ht : ComputableInPolyTime ea unaryUnit t)
    (hadj : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1 p.2.1 p.2.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildBoolArray (n x) (onionMaskSeq (n x) (adj x) (t x))) := by
  obtain ⟨PN, hPN⟩ := polyTime_unary_bound hn
  let init : α → List Bool := fun x ↦ buildBoolArray (n x) (fun _ ↦ false)
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    polyTime_buildBoolArray hn (pconst false)
  let eb := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hqX : ComputableInPolyTime eb ea (fun q : (α × ℕ) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hqN : ComputableInPolyTime eb unaryUnit (fun q ↦ n q.1.1) := hqX.comp hn
  let uCtx : (α × ℕ) × List Bool → ℕ → Bool := fun q v ↦ q.2.getD v false
  have hqU : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun q ↦ buildBoolArray (n q.1.1) (uCtx q)) :=
    polyTime_buildBoolArray hqN (pgetD (pfst.comp psnd) psnd)
  have hqAdj : ComputableInPolyTime (encodeProdList eb (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ adj p.1.1.1 p.2.1 p.2.2) :=
    ((pfst.comp hqX).prodMk psnd).comp hadj
  have hBestArr := polyTime_pqBestW (adj := fun q ↦ adj q.1.1) hqN hqAdj hqU
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1
    let wArr := buildBoolArray (n x) (pqBestW (n x) (adj x) (uCtx q))
    buildBoolArray (n x) fun v ↦ q.2.getD v false || wArr.getD v false
  have hstep : ComputableInPolyTime eb (id : List Bool → List Bool) step :=
    polyTime_buildBoolArray (val := fun q v ↦
        q.2.getD v false ||
          (buildBoolArray (n q.1.1) (pqBestW (n q.1.1) (adj q.1.1) (uCtx q))).getD v false)
      hqN (por (pgetD (pfst.comp psnd) psnd) (pgetD (pfst.comp hBestArr) psnd))
  have hS : ∀ x j, j ≤ t x → (iterUnary step init x j).length ≤ PN.eval (ea x).length := by
    intro x j _
    have hlen : (iterUnary step init x j).length = n x := by
      cases j with
      | zero => simp [init, length_buildBoolArray]
      | succ j => simp [iterUnary_succ, step, length_buildBoolArray]
    rw [hlen]; exact hPN x
  have heq : ∀ x k, iterUnary step init x k =
      buildBoolArray (n x) (onionMaskSeq (n x) (adj x) k) := by
    intro x k; induction k with
    | zero =>
      rw [iterUnary_zero, onionMaskSeq_def, Function.iterate_zero_apply]
    | succ k ih =>
      have hseq_succ : onionMaskSeq (n x) (adj x) (k + 1) =
          onionMaskStep (n x) (adj x) (onionMaskSeq (n x) (adj x) k) := by
        rw [onionMaskSeq_def, onionMaskSeq_def, Function.iterate_succ_apply']
      rw [iterUnary_succ, ih, hseq_succ]
      dsimp only [step]
      have hU_eq : ∀ u < n x,
          uCtx ((x, k), buildBoolArray (n x) (onionMaskSeq (n x) (adj x) k)) u =
            onionMaskSeq (n x) (adj x) k u := fun u hu ↦ getD_buildBoolArray _ hu
      refine buildBoolArray_congr (n x) fun v hv ↦ ?_
      rw [getD_buildBoolArray _ hv, getD_buildBoolArray _ hv, pqBestW_congr_U hU_eq,
        onionMaskStep_def]
  exact (ht.iterate_unary hinit hstep PN hS).of_eq fun x ↦ heq x (t x)

end PolyTimePicardQueyranne

/-! ### 3. Lossless Onion Output Representation, Threshold Characterization, and Complexity -/

section OnionDecompositionAlgorithm

/-- Exact integer invariants at step `t < onionLength H` determining the breakpoint
`q_t = layerEdges / totalEdges`, next breakpoint `q_{t+1} = (layerEdges + cutEdges) / totalEdges`,
cut density `ρ(J^{(t+1)} | J^{(t)}) = cutEdges / cutVertices`, and threshold value
`φ_q = n ^ (- cutVertices / cutEdges)` on `[q_t, q_{t+1})`. -/
structure OnionStepParams where
  /-- Edge count `|J^{(t)}| = (onionLayer H t).edgeSet.ncard`. -/
  layerEdges : ℕ
  /-- Total edge count `|H| = H.edgeSet.ncard`. -/
  totalEdges : ℕ
  /-- Vertex-support increment `|V(J^{(t+1)}) \ V(J^{(t)})|`. -/
  cutVertices : ℕ
  /-- Edge increment `|J^{(t+1)} \ J^{(t)}|`. -/
  cutEdges : ℕ
  deriving DecidableEq

/-- Complete output record of the onion decomposition of a finite graph `⟨n, H⟩`. -/
structure OnionDecompRecord where
  /-- Ambient vertex count `n`. -/
  ambientN : ℕ
  /-- Number of peeling steps `M = onionLength H`. -/
  numLayers : ℕ
  /-- Full layer chain `[⟨n, J^{(0)}⟩, ..., ⟨n, J^{(M)}⟩]`. -/
  layers : List SimpleGraph.FinGraph
  /-- Rational breakpoint and exponent parameters for `t = 0, ..., M - 1`. -/
  discontinuities : List OnionStepParams

/-- Mathematical onion decomposition record associated to `g : SimpleGraph.FinGraph`. -/
noncomputable def onionDecomp (g : SimpleGraph.FinGraph) : OnionDecompRecord where
  ambientN := g.1
  numLayers := onionLength g.2
  layers := (List.range (onionLength g.2 + 1)).map fun t ↦ ⟨g.1, onionLayer g.2 t⟩
  discontinuities := (List.range (onionLength g.2)).map fun t ↦
    { layerEdges := (onionLayer g.2 t).edgeSet.ncard
      totalEdges := g.2.edgeSet.ncard
      cutVertices := ((onionLayer g.2 (t + 1)).support \ (onionLayer g.2 t).support).ncard
      cutEdges := (onionLayer g.2 (t + 1) \ onionLayer g.2 t).edgeSet.ncard }

/-- Definitional unfolding of `onionDecomp`. -/
lemma onionDecomp_def (g : SimpleGraph.FinGraph) :
    onionDecomp g =
      { ambientN := g.1
        numLayers := onionLength g.2
        layers := (List.range (onionLength g.2 + 1)).map fun t ↦ ⟨g.1, onionLayer g.2 t⟩
        discontinuities := (List.range (onionLength g.2)).map fun t ↦
          { layerEdges := (onionLayer g.2 t).edgeSet.ncard
            totalEdges := g.2.edgeSet.ncard
            cutVertices := ((onionLayer g.2 (t + 1)).support \ (onionLayer g.2 t).support).ncard
            cutEdges := (onionLayer g.2 (t + 1) \ onionLayer g.2 t).edgeSet.ncard } } := by rfl

/-- Self-delimiting bit-block encoding mapping each bit `b` to `[true, b]` and terminating with
`[false, false]`. -/
def encodeBitBlock (B : List Bool) : List Bool :=
  B.flatMap (fun b ↦ [true, b]) ++ [false, false]

/-- Definitional unfolding of `encodeBitBlock`. -/
lemma encodeBitBlock_def (B : List Bool) :
    encodeBitBlock B = B.flatMap (fun b ↦ [true, b]) ++ [false, false] := by rfl

/-- Concatenation of self-delimiting bit blocks. -/
def encodeBitBlocks (Bs : List (List Bool)) : List Bool :=
  Bs.flatMap encodeBitBlock

/-- Definitional unfolding of `encodeBitBlocks`. -/
lemma encodeBitBlocks_def (Bs : List (List Bool)) :
    encodeBitBlocks Bs = Bs.flatMap encodeBitBlock := by rfl

/-- Four-block unary representation of an `OnionStepParams` entry. -/
def encodeStepParams (p : OnionStepParams) : List (List Bool) :=
  [List.replicate p.layerEdges true, List.replicate p.totalEdges true,
    List.replicate p.cutVertices true, List.replicate p.cutEdges true]

/-- Definitional unfolding of `encodeStepParams`. -/
lemma encodeStepParams_def (p : OnionStepParams) :
    encodeStepParams p =
      [List.replicate p.layerEdges true, List.replicate p.totalEdges true,
        List.replicate p.cutVertices true, List.replicate p.cutEdges true] := by rfl

/-- Canonical lossless bit-string encoding of `OnionDecompRecord`. -/
noncomputable def encodeOnionDecomp (rec : OnionDecompRecord) : List Bool :=
  encodeBitBlocks
    ([List.replicate rec.ambientN true, List.replicate rec.numLayers true,
        List.replicate rec.layers.length true] ++
      rec.layers.map SimpleGraph.encodeFinGraph ++
      (rec.discontinuities.map encodeStepParams).flatten)

/-- Definitional unfolding of `encodeOnionDecomp`. -/
lemma encodeOnionDecomp_def (rec : OnionDecompRecord) :
    encodeOnionDecomp rec =
      encodeBitBlocks
        ([List.replicate rec.ambientN true, List.replicate rec.numLayers true,
            List.replicate rec.layers.length true] ++
          rec.layers.map SimpleGraph.encodeFinGraph ++
          (rec.discontinuities.map encodeStepParams).flatten) := by rfl

private lemma encodeBitBlock_prefix_inj {B₁ B₂ r₁ r₂ : List Bool}
    (h : encodeBitBlock B₁ ++ r₁ = encodeBitBlock B₂ ++ r₂) : B₁ = B₂ ∧ r₁ = r₂ := by
  rw [encodeBitBlock_def, encodeBitBlock_def, List.append_assoc, List.append_assoc] at h
  induction B₁ generalizing B₂ with
  | nil =>
    cases B₂ with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons b bs => simp at h
  | cons a as ih =>
    cases B₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨rfl, hr⟩ := ih h'
      exact ⟨rfl, hr⟩

private lemma encodeBitBlocks_injective : Function.Injective encodeBitBlocks := by
  intro Bs₁
  induction Bs₁ with
  | nil =>
    intro Bs₂ h
    cases Bs₂ with
    | nil => rfl
    | cons B₂ rest₂ => simp [encodeBitBlocks_def, encodeBitBlock_def] at h
  | cons B₁ rest₁ ih =>
    intro Bs₂ h
    cases Bs₂ with
    | nil => simp [encodeBitBlocks_def, encodeBitBlock_def] at h
    | cons B₂ rest₂ =>
      simp only [encodeBitBlocks_def, List.flatMap_cons] at h
      obtain ⟨rfl, hr⟩ := encodeBitBlock_prefix_inj h
      rw [ih hr]

private lemma flatten_encodeStepParams_inj {ps₁ ps₂ : List OnionStepParams}
    (h : (ps₁.map encodeStepParams).flatten = (ps₂.map encodeStepParams).flatten) :
    ps₁ = ps₂ := by
  induction ps₁ generalizing ps₂ with
  | nil =>
    cases ps₂ with
    | nil => rfl
    | cons p₂ rest₂ => simp [encodeStepParams_def] at h
  | cons p₁ rest₁ ih =>
    cases ps₂ with
    | nil => simp [encodeStepParams_def] at h
    | cons p₂ rest₂ =>
      simp only [List.map_cons, List.flatten_cons, encodeStepParams_def, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, hrest⟩
      have hp : p₁ = p₂ := by
        cases p₁; cases p₂; simp only [OnionStepParams.mk.injEq]
        exact ⟨by simpa using congrArg List.length h1,
          by simpa using congrArg List.length h2,
          by simpa using congrArg List.length h3,
          by simpa using congrArg List.length h4⟩
      rw [hp, ih hrest]

/-- Losslessness of `encodeOnionDecomp`: distinct `OnionDecompRecord` values have distinct bit
encodings. -/
theorem encodeOnionDecomp_injective : Function.Injective encodeOnionDecomp := by
  intro r₁ r₂ h
  rw [encodeOnionDecomp_def, encodeOnionDecomp_def] at h
  have hb := encodeBitBlocks_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hb
  rcases hb with ⟨hN, hM, hlen, htail⟩
  have hN' : r₁.ambientN = r₂.ambientN := by simpa using congrArg List.length hN
  have hM' : r₁.numLayers = r₂.numLayers := by simpa using congrArg List.length hM
  have hlen' : r₁.layers.length = r₂.layers.length := by simpa using congrArg List.length hlen
  obtain ⟨hlayers, hdisc⟩ := List.append_inj htail (by simp [hlen'])
  have hlayers' : r₁.layers = r₂.layers :=
    (List.map_injective_iff.mpr SimpleGraph.encodeFinGraph_injective) hlayers
  have hdisc' : r₁.discontinuities = r₂.discontinuities := flatten_encodeStepParams_inj hdisc
  cases r₁; cases r₂; simp_all

/-- Exact determination of `(ρ_q, φ_q)_{q ∈ [0, 1)}` from `onionDecomp g`: for any nonempty graph
`g` and `q ∈ [0, 1)`, there is a unique index `t < (onionDecomp g).discontinuities.length` whose
rational interval `[layerEdges / totalEdges, (layerEdges + cutEdges) / totalEdges)` contains `q`,
and `rhoThresh` and `phiThresh` at `q` are given directly by `cutEdges`, `cutVertices`, and
`ambientN`. -/
theorem onionDecomp_phiThresh_spec {g : SimpleGraph.FinGraph} (hH : 0 < g.2.edgeSet.ncard)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃! t : ℕ, ∃ ht : t < (onionDecomp g).discontinuities.length,
      let p := (onionDecomp g).discontinuities[t]
      (p.layerEdges : ℝ) / (p.totalEdges : ℝ) ≤ q ∧
      q < ((p.layerEdges + p.cutEdges : ℕ) : ℝ) / (p.totalEdges : ℝ) ∧
      rhoThresh g.2 q = (p.cutEdges : ℝ≥0∞) / (p.cutVertices : ℝ≥0∞) ∧
      phiThresh g.1 g.2 q =
        ((onionDecomp g).ambientN : ℝ) ^ (- ((p.cutVertices : ℝ) / (p.cutEdges : ℝ))) := by
  have hposR : (0 : ℝ) < (g.2.edgeSet.ncard : ℝ) := by exact_mod_cast hH
  have hlen : (onionDecomp g).discontinuities.length = onionLength g.2 := by
    simp [onionDecomp_def]
  have hcard_add : ∀ t < onionLength g.2,
      (onionLayer g.2 t).edgeSet.ncard + (onionLayer g.2 (t + 1) \ onionLayer g.2 t).edgeSet.ncard =
        (onionLayer g.2 (t + 1)).edgeSet.ncard := fun t _ ↦ by
    have h := edgeSet_sdiff_ncard_add (bot_le : ⊥ ≤ onionLayer g.2 t)
      (onionLayer_mono g.2 (Nat.le_add_right t 1))
    simpa [sdiff_bot] using h.symm
  obtain ⟨t₀, ⟨ht₀, hlo₀, hhi₀⟩, huniq⟩ := existsUnique_onionIndex hH hq0 hq1
  refine ⟨t₀, ?_, fun t₁ ⟨ht₁, hlo₁, hhi₁, _, _⟩ ↦ huniq t₁ ⟨hlen ▸ ht₁, ?_, ?_⟩⟩
  · refine ⟨hlen.symm ▸ ht₀, ?_⟩
    have hp : (onionDecomp g).discontinuities[t₀]'(hlen.symm ▸ ht₀) =
        { layerEdges := (onionLayer g.2 t₀).edgeSet.ncard
          totalEdges := g.2.edgeSet.ncard
          cutVertices := ((onionLayer g.2 (t₀ + 1)).support \ (onionLayer g.2 t₀).support).ncard
          cutEdges := (onionLayer g.2 (t₀ + 1) \ onionLayer g.2 t₀).edgeSet.ncard } := by
      simp [onionDecomp_def]
    dsimp only; rw [hp]; dsimp only
    rw [hcard_add t₀ ht₀, div_le_iff₀ hposR, lt_div_iff₀ hposR]
    have hphi := (phiThresh_eq_onionLayer hH hq1 ht₀ hlo₀ hhi₀).2
    have hrho := rhoThresh_eq_onionLayer hH hq1 ht₀ hlo₀ hhi₀
    rw [rhoCut_def] at hrho
    exact ⟨hlo₀, hhi₀, hrho, by simpa [onionDecomp_def] using hphi⟩
  · have hp : (onionDecomp g).discontinuities[t₁]'ht₁ =
        { layerEdges := (onionLayer g.2 t₁).edgeSet.ncard
          totalEdges := g.2.edgeSet.ncard
          cutVertices := ((onionLayer g.2 (t₁ + 1)).support \ (onionLayer g.2 t₁).support).ncard
          cutEdges := (onionLayer g.2 (t₁ + 1) \ onionLayer g.2 t₁).edgeSet.ncard } := by
      simp [onionDecomp_def]
    rw [hp, div_le_iff₀ hposR] at hlo₁
    exact hlo₁
  · have hp : (onionDecomp g).discontinuities[t₁]'ht₁ =
        { layerEdges := (onionLayer g.2 t₁).edgeSet.ncard
          totalEdges := g.2.edgeSet.ncard
          cutVertices := ((onionLayer g.2 (t₁ + 1)).support \ (onionLayer g.2 t₁).support).ncard
          cutEdges := (onionLayer g.2 (t₁ + 1) \ onionLayer g.2 t₁).edgeSet.ncard } := by
      simp [onionDecomp_def]
    rw [hp] at hhi₁; dsimp only at hhi₁
    rw [hcard_add t₁ (hlen ▸ ht₁), lt_div_iff₀ hposR] at hhi₁
    exact hhi₁

private lemma polyTime_encodeBitBlock :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeBitBlock := by
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  let ep := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hpair : ComputableInPolyTime ep (id : List Bool → List Bool)
      (fun p ↦ [true, p.1.getD p.2 false]) :=
    ((pconst true).prodMk ((pgetD pfst psnd).comp
      computableInPolyTime_list_encodeBool_to_list)).comp computableInPolyTime_list_cons
  refine (pappend (hlen.build_flatMap_bool hpair) (pconst [false, false])).of_eq fun L ↦ ?_
  rw [encodeBitBlock_def]; dsimp only [id]; congr 1
  have hmap : (List.range L.length).map (fun i ↦ L.getD i false) = L :=
    List.ext_getElem (by simp) fun i _ hi ↦ by simp [hi]
  rw [← List.flatMap_map (fun i ↦ L.getD i false) (fun b ↦ [true, b]), hmap]

private lemma induceMask_edgeSet_ncard_eq_filter {n : ℕ} (H : SimpleGraph (Fin n))
    (W : ℕ → Bool) :
    (induceMask n H W).edgeSet.ncard =
      ((List.range (n * n)).filter fun k ↦
        decide (k / n < k % n) && adjH n H (k / n) (k % n) && W (k / n) && W (k % n)).length := by
  have h := edgeSet_ncard_induceMask_sdiff n H (fun _ ↦ false) W
  have hbot : induceMask n H (fun _ ↦ false) = ⊥ := by ext; simp [induceMask_adj]
  have hor : (fun v ↦ false || W v) = W := funext fun _ ↦ Bool.false_or _
  rw [hbot, hor, sdiff_bot] at h
  rw [h, pqEdgeIn_def]; congr 1
  refine List.filter_congr fun k hk ↦ ?_
  rw [List.mem_range] at hk
  rw [pqEdgeValid_def, decide_eq_true hk]
  simp [Bool.and_assoc]

private lemma polyTime_onionLength :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun g ↦ onionLength g.2) := by
  let eg := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hMask : ComputableInPolyTime eg (id : List Bool → List Bool)
      (fun p ↦ buildBoolArray p.1.1 (onionMaskSeq p.1.1 (adjH p.1.1 p.1.2) p.2)) :=
    polyTime_onionMaskSeq (pfst.comp polyTime_finGraph_n) psnd
      (((pfst.comp pfst).prodMk psnd).comp polyTime_adjH)
  have hMaskN : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun g ↦ buildBoolArray g.1 (onionMaskSeq g.1 (adjH g.1 g.2) g.1)) :=
    ((pid SimpleGraph.encodeFinGraph).prodMk polyTime_finGraph_n).comp hMask
  let egv := encodeProdList eg unaryUnit
  have diffPred : ComputableInPolyTime egv encodeBool
      (fun q ↦ !((buildBoolArray q.1.1.1
          (onionMaskSeq q.1.1.1 (adjH q.1.1.1 q.1.1.2) q.1.2)).getD q.2 false) &&
        (buildBoolArray q.1.1.1
          (onionMaskSeq q.1.1.1 (adjH q.1.1.1 q.1.1.2) q.1.1.1)).getD q.2 false) :=
    pand (pnot (pgetD (pfst.comp hMask) psnd))
      (pgetD ((pfst.comp pfst).comp hMaskN) psnd)
  have hany : ComputableInPolyTime eg encodeBool
      (fun p ↦ (List.range p.1.1).any fun v ↦
        !((buildBoolArray p.1.1
            (onionMaskSeq p.1.1 (adjH p.1.1 p.1.2) p.2)).getD v false) &&
          (buildBoolArray p.1.1
            (onionMaskSeq p.1.1 (adjH p.1.1 p.1.2) p.1.1)).getD v false) :=
    (pfst.comp polyTime_finGraph_n).exists_lt diffPred
  refine (polyTime_finGraph_n.count_lt hany).of_eq fun g ↦ ?_
  have hspec := onionMaskSeq_spec g.2
  have hle := onionLength_le_n g.2
  have hEnd := hspec.2 g.1 hle
  have hcongr : (List.range g.1).filter (fun t ↦ (List.range g.1).any fun v ↦
        !((buildBoolArray g.1 (onionMaskSeq g.1 (adjH g.1 g.2) t)).getD v false) &&
          (buildBoolArray g.1 (onionMaskSeq g.1 (adjH g.1 g.2) g.1)).getD v false) =
      (List.range g.1).filter (fun t ↦ decide (t < onionLength g.2)) := by
    refine List.filter_congr fun t ht ↦ ?_
    rw [List.mem_range] at ht
    by_cases hlt : t < onionLength g.2
    · rw [decide_eq_true hlt]
      obtain ⟨v₀, hv₀⟩ := onionLayer_support_sdiff_nonempty hlt
      have hv_in_M : v₀ ∈ (onionLayer g.2 (onionLength g.2)).support :=
        SimpleGraph.support_mono (onionLayer_mono g.2 hlt) hv₀.1
      rw [List.any_eq_true]
      refine ⟨v₀.1, List.mem_range.mpr v₀.2, ?_⟩
      rw [getD_buildBoolArray _ v₀.2, getD_buildBoolArray _ v₀.2, hEnd]
      have hf : onionMaskSeq g.1 (adjH g.1 g.2) t v₀.1 = false :=
        Bool.eq_false_iff.mpr fun h ↦ hv₀.2 ((hspec.1 t hlt.le).2 v₀ |>.mp h)
      have ht' : onionMaskSeq g.1 (adjH g.1 g.2) (onionLength g.2) v₀.1 = true :=
        ((hspec.1 (onionLength g.2) le_rfl).2 v₀).mpr hv_in_M
      simp [hf, ht']
    · rw [decide_eq_false hlt]
      refine Bool.eq_false_iff.mpr (mt List.any_eq_true.mp ?_)
      rintro ⟨v, hv, hboth⟩
      rw [List.mem_range] at hv
      have ht_eq := hspec.2 t (Nat.le_of_not_lt hlt)
      rw [getD_buildBoolArray _ hv, getD_buildBoolArray _ hv, ht_eq, hEnd] at hboth
      cases onionMaskSeq g.1 (adjH g.1 g.2) (onionLength g.2) v <;> simp at hboth
  rw [hcongr]
  exact count_range_lt_eq g.1 (onionLength g.2) hle

private lemma flatMap_flatten_map {α β γ : Type*} (l : List α) (g : α → List (List β))
    (f : List β → List γ) :
    ((l.map g).flatten).flatMap f = l.flatMap (fun a ↦ (g a).flatMap f) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Deterministic polynomial-time computability of the complete onion decomposition and all
$\varphi_q$ discontinuity parameters (`\label{lem:onion-universality}`(c), `non-sparse_iz.tex:194`,
and `\label{thm:inf_main}` bullet 2, `intro3_iz.tex:98`). -/
theorem computableInPolyTime_onionDecomp :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeOnionDecomp onionDecomp := by
  let maskArr (g : SimpleGraph.FinGraph) (t : ℕ) : List Bool :=
    buildBoolArray g.1 (onionMaskSeq g.1 (adjH g.1 g.2) t)
  let layerBits (g : SimpleGraph.FinGraph) (t : ℕ) : List Bool :=
    buildBoolArray (g.1 * g.1) fun k ↦
      adjH g.1 g.2 (k / g.1) (k % g.1) &&
        (maskArr g t).getD (k / g.1) false && (maskArr g t).getD (k % g.1) false
  let layerCard (g : SimpleGraph.FinGraph) (t : ℕ) : ℕ :=
    ((List.range (g.1 * g.1)).filter fun k ↦
      decide (k / g.1 < k % g.1) && adjH g.1 g.2 (k / g.1) (k % g.1) &&
        (maskArr g t).getD (k / g.1) false && (maskArr g t).getD (k % g.1) false).length
  let totCard (g : SimpleGraph.FinGraph) : ℕ :=
    ((List.range (g.1 * g.1)).filter fun k ↦
      decide (k / g.1 < k % g.1) && adjH g.1 g.2 (k / g.1) (k % g.1)).length
  let cutVerts (g : SimpleGraph.FinGraph) (t : ℕ) : ℕ :=
    ((List.range g.1).filter fun v ↦
      !((maskArr g t).getD v false) && (maskArr g (t + 1)).getD v false).length
  have hn := polyTime_finGraph_n
  have hM := polyTime_onionLength
  have hM1 := padd hM (pconst 1)
  let eg := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hMask : ComputableInPolyTime eg (id : List Bool → List Bool)
      (fun p ↦ maskArr p.1 p.2) :=
    polyTime_onionMaskSeq (pfst.comp hn) psnd (((pfst.comp pfst).prodMk psnd).comp polyTime_adjH)
  have hMaskSucc : ComputableInPolyTime eg (id : List Bool → List Bool)
      (fun p ↦ maskArr p.1 (p.2 + 1)) :=
    (pfst.prodMk (padd psnd (pconst 1))).comp hMask
  let egk := encodeProdList eg unaryUnit
  have hkN : ComputableInPolyTime egk unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp hn
  have hkDiv : ComputableInPolyTime egk unaryUnit (fun q ↦ q.2 / q.1.1.1) := pdiv psnd hkN
  have hkMod : ComputableInPolyTime egk unaryUnit (fun q ↦ q.2 % q.1.1.1) := pmod psnd hkN
  have hkAdj : ComputableInPolyTime egk encodeBool
      (fun q ↦ adjH q.1.1.1 q.1.1.2 (q.2 / q.1.1.1) (q.2 % q.1.1.1)) :=
    (((pfst.comp pfst).prodMk (hkDiv.prodMk hkMod))).comp polyTime_adjH
  have hkU1 := pgetD (pfst.comp hMask) hkDiv
  have hkU2 := pgetD (pfst.comp hMask) hkMod
  have hLayerRaw : ComputableInPolyTime eg (id : List Bool → List Bool)
      (fun p ↦ layerBits p.1 p.2) :=
    polyTime_buildBoolArray (pmul (pfst.comp hn) (pfst.comp hn)) (pand (pand hkAdj hkU1) hkU2)
  have hLayersEnc := hM1.build_flatMap_bool (hLayerRaw.comp polyTime_encodeBitBlock)
  have hLayerEdges : ComputableInPolyTime eg unaryUnit (fun p ↦ layerCard p.1 p.2) :=
    (pmul (pfst.comp hn) (pfst.comp hn)).count_lt
      (pand (pand (pand (plt hkDiv hkMod) hkAdj) hkU1) hkU2)
  have hLayerEdgesSucc : ComputableInPolyTime eg unaryUnit (fun p ↦ layerCard p.1 (p.2 + 1)) :=
    (pfst.prodMk (padd psnd (pconst 1))).comp hLayerEdges
  have hCutEdges := psub hLayerEdgesSucc hLayerEdges
  have hTotEdges : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit totCard := by
    let egi := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
    have hiN : ComputableInPolyTime egi unaryUnit (fun q ↦ q.1.1) := pfst.comp hn
    have hiDiv := pdiv psnd hiN
    have hiMod := pmod psnd hiN
    exact (pmul hn hn).count_lt
      (pand (plt hiDiv hiMod) ((pfst.prodMk (hiDiv.prodMk hiMod)).comp polyTime_adjH))
  have hCutVerts : ComputableInPolyTime eg unaryUnit (fun p ↦ cutVerts p.1 p.2) :=
    (pfst.comp hn).count_lt
      (pand (pnot (pgetD (pfst.comp hMask) psnd)) (pgetD (pfst.comp hMaskSucc) psnd))
  have hUnaryBlk : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ},
      ComputableInPolyTime ea unaryUnit f →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ encodeBitBlock (List.replicate (f x) true)) := fun hf ↦
    (preplicate hf (pconst true)).comp polyTime_encodeBitBlock
  have hStepEnc : ComputableInPolyTime eg (id : List Bool → List Bool)
      (fun p ↦
        encodeBitBlock (List.replicate (layerCard p.1 p.2) true) ++
          (encodeBitBlock (List.replicate (totCard p.1) true) ++
            (encodeBitBlock (List.replicate (cutVerts p.1 p.2) true) ++
              encodeBitBlock (List.replicate (layerCard p.1 (p.2 + 1) - layerCard p.1 p.2)
                true)))) :=
    pappend (hUnaryBlk hLayerEdges)
      (pappend (hUnaryBlk (pfst.comp hTotEdges))
        (pappend (hUnaryBlk hCutVerts) (hUnaryBlk hCutEdges)))
  have hDiscEnc := hM.build_flatMap_bool hStepEnc
  have hHdrEnc := pappend
    (pappend (hUnaryBlk hn) (hUnaryBlk hM)) (hUnaryBlk hM1)
  have hAll := pappend (pappend hHdrEnc hLayersEnc) hDiscEnc
  rcases computableInPolyTime_iff.mp hAll with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun g ↦ ?_ }⟩
  suffices heq : encodeOnionDecomp (onionDecomp g) =
      (((encodeBitBlock (List.replicate g.1 true) ++
            encodeBitBlock (List.replicate (onionLength g.2) true)) ++
          encodeBitBlock (List.replicate (onionLength g.2 + 1) true)) ++
        ((List.range (onionLength g.2 + 1)).flatMap fun t ↦ encodeBitBlock (layerBits g t))) ++
      ((List.range (onionLength g.2)).flatMap fun t ↦
        encodeBitBlock (List.replicate (layerCard g t) true) ++
          (encodeBitBlock (List.replicate (totCard g) true) ++
            (encodeBitBlock (List.replicate (cutVerts g t) true) ++
              encodeBitBlock (List.replicate (layerCard g (t + 1) - layerCard g t) true)))) by
    simpa [heq] using M.outputsFun g
  have hspec := (onionMaskSeq_spec g.2).1
  have hlayer_bits : ∀ t ≤ onionLength g.2,
      SimpleGraph.encodeFinGraph ⟨g.1, onionLayer g.2 t⟩ = layerBits g t := by
    intro t ht
    refine List.ext_getElem
      (by rw [SimpleGraph.length_encodeFinGraph, length_buildBoolArray]) fun k hk₁ hk₂ ↦ ?_
    have hk_lt : k < g.1 * g.1 := by simpa [SimpleGraph.length_encodeFinGraph] using hk₁
    have hn_pos : 0 < g.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk_lt
    have hi : k / g.1 < g.1 := Nat.div_lt_of_lt_mul hk_lt
    have hj : k % g.1 < g.1 := Nat.mod_lt k hn_pos
    have hk_eq : (k / g.1) * g.1 + k % g.1 = k := by rw [mul_comm, Nat.div_add_mod]
    let iFin : Fin g.1 := ⟨k / g.1, hi⟩
    let jFin : Fin g.1 := ⟨k % g.1, hj⟩
    have hgetL : (SimpleGraph.encodeFinGraph ⟨g.1, onionLayer g.2 t⟩)[k]'hk₁ =
        (SimpleGraph.encodeFinGraph ⟨g.1, onionLayer g.2 t⟩).getD
          (iFin.1 * g.1 + jFin.1) false := by
      rw [← List.getD_eq_getElem _ false hk₁]
      exact congrArg
        (fun idx ↦ (SimpleGraph.encodeFinGraph ⟨g.1, onionLayer g.2 t⟩).getD idx false) hk_eq.symm
    have hgetR : (layerBits g t)[k]'hk₂ =
        (adjH g.1 g.2 (k / g.1) (k % g.1) &&
          onionMaskSeq g.1 (adjH g.1 g.2) t (k / g.1) &&
          onionMaskSeq g.1 (adjH g.1 g.2) t (k % g.1)) := by
      dsimp only [layerBits, maskArr]
      rw [← List.getD_eq_getElem _ false hk₂, getD_buildBoolArray _ hk_lt,
        getD_buildBoolArray _ hi, getD_buildBoolArray _ hj]
    rw [hgetL, hgetR]
    refine Bool.eq_iff_iff.mpr ?_
    rw [encodeFinGraph_getD_eq_true g.1 (onionLayer g.2 t) iFin jFin, ← (hspec t ht).1,
      induceMask_adj, adjH_def]
    dsimp only [iFin, jFin]
    simp [hi, hj, Bool.and_assoc]
  have hlayer_card : ∀ t ≤ onionLength g.2,
      (onionLayer g.2 t).edgeSet.ncard = layerCard g t := fun t ht ↦ by
    dsimp only [layerCard, maskArr]
    rw [← (hspec t ht).1, induceMask_edgeSet_ncard_eq_filter]; congr 1
    refine List.filter_congr fun k hk ↦ ?_
    rw [List.mem_range] at hk
    have hn_pos : 0 < g.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    rw [getD_buildBoolArray _ (Nat.div_lt_of_lt_mul hk),
      getD_buildBoolArray _ (Nat.mod_lt k hn_pos)]
  have htot_card : g.2.edgeSet.ncard = totCard g := by
    have htop : induceMask g.1 g.2 (fun _ ↦ true) = g.2 := by ext; simp [induceMask_adj]
    calc g.2.edgeSet.ncard
        = (induceMask g.1 g.2 (fun _ ↦ true)).edgeSet.ncard := by rw [htop]
      _ = totCard g := by rw [induceMask_edgeSet_ncard_eq_filter]; simp [totCard]
  have hcut_verts : ∀ t < onionLength g.2,
      ((onionLayer g.2 (t + 1)).support \ (onionLayer g.2 t).support).ncard = cutVerts g t :=
    fun t ht ↦ by
      let U := onionMaskSeq g.1 (adjH g.1 g.2) t
      let W : ℕ → Bool := fun v ↦ !(U v) && onionMaskSeq g.1 (adjH g.1 g.2) (t + 1) v
      have hset : ((onionLayer g.2 (t + 1)).support \ (onionLayer g.2 t).support) =
          {v : Fin g.1 | W v.1 = true} := by
        ext v; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, W, U, Bool.and_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, (hspec t ht.le).2 v, (hspec (t + 1) ht).2 v]
        tauto
      rw [hset, ← pqMaskCard_eq_ncard U W (fun v _ hw ↦ by
          simp only [W, Bool.and_eq_true, Bool.not_eq_true'] at hw; exact hw.1), pqMaskCard_def]
      dsimp only [cutVerts, maskArr]; congr 1
      refine List.filter_congr fun v hv ↦ ?_
      rw [List.mem_range] at hv
      rw [getD_buildBoolArray _ hv, getD_buildBoolArray _ hv]
      dsimp only [U, W]; cases onionMaskSeq g.1 (adjH g.1 g.2) t v <;> simp
  have hcut_edges : ∀ t < onionLength g.2,
      (onionLayer g.2 (t + 1) \ onionLayer g.2 t).edgeSet.ncard =
        (onionLayer g.2 (t + 1)).edgeSet.ncard - (onionLayer g.2 t).edgeSet.ncard := fun t _ ↦ by
    have h := edgeSet_sdiff_ncard_add (bot_le : ⊥ ≤ onionLayer g.2 t)
      (onionLayer_mono g.2 (Nat.le_add_right t 1))
    rw [sdiff_bot, sdiff_bot] at h; omega
  rw [onionDecomp_def, encodeOnionDecomp_def, encodeBitBlocks_def]
  simp only [List.length_map, List.length_range, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_map, List.flatMap_map, flatMap_flatten_map,
    Function.comp_def, encodeStepParams_def, List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl ?_))
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.flatMap_congr fun t ht ↦ ?_
    rw [List.mem_range] at ht
    rw [hlayer_bits t (by omega)]
  · refine List.flatMap_congr fun t ht ↦ ?_
    rw [List.mem_range] at ht
    rw [hlayer_card t ht.le, htot_card, hcut_verts t ht, hcut_edges t ht,
      hlayer_card (t + 1) ht, hlayer_card t ht.le]

/-- On any finite graph without isolated vertices (`g.2.support = Set.univ`), the vertex count `g.1`
is at most twice the edge count `2 * g.2.edgeSet.ncard`. -/
theorem finGraph_n_le_two_mul_edges_of_support_univ {g : SimpleGraph.FinGraph}
    (hsupp : g.2.support = Set.univ) : g.1 ≤ 2 * g.2.edgeSet.ncard := by
  classical
  have hmem : ∀ v : Fin g.1, ∃ u : Fin g.1, g.2.Adj v u := fun v ↦ by
    have hv : v ∈ g.2.support := hsupp.symm ▸ Set.mem_univ v
    exact g.2.mem_support.mp hv
  let f : Fin g.1 → g.2.edgeSet × Bool := fun v ↦
    (⟨s(v, Classical.choose (hmem v)), Classical.choose_spec (hmem v)⟩,
      decide (v < Classical.choose (hmem v)))
  have hf : Function.Injective f := fun v₁ v₂ h ↦ by
    have heq : s(v₁, Classical.choose (hmem v₁)) = s(v₂, Classical.choose (hmem v₂)) :=
      congrArg (fun x : g.2.edgeSet × Bool ↦ x.1.1) h
    have hlt : decide (v₁ < Classical.choose (hmem v₁)) =
        decide (v₂ < Classical.choose (hmem v₂)) :=
      congrArg Prod.snd h
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hv₁, hu₁⟩
    · rfl
    · exfalso
      have hne := g.2.ne_of_adj (Classical.choose_spec (hmem v₁))
      rw [hu₁] at hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have h1_l : v₁ < Classical.choose (hmem v₁) := hu₁ ▸ h1
        have h2_r : ¬ v₂ < Classical.choose (hmem v₂) := not_lt.mpr (hv₁ ▸ h1.le)
        simp [h1_l, h2_r] at hlt
      · have h1_l : ¬ v₁ < Classical.choose (hmem v₁) := not_lt.mpr (hu₁ ▸ h1.le)
        have h2_r : v₂ < Classical.choose (hmem v₂) := hv₁ ▸ h1
        simp [h1_l, h2_r] at hlt
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] at hcard
  exact hcard

/-- Explicit polynomial-in-$|H|$ running-time bound (`\label{lem:onion-universality}`(c),
`non-sparse_iz.tex:194`): there exists a single multi-stack Turing machine `M` and polynomial `Q`
such that on every graph `g` with `g.1 ≤ 2 * |g.2|` (so `|encodeFinGraph g| = g.1^2 ≤ 4 |g.2|^2`),
`M` halts outputting `encodeOnionDecomp (onionDecomp g)` within `Q(|g.2|)` steps. -/
theorem exists_tm2_onionDecomp_poly_edgeCard :
    ∃ (M : Turing.TM2ComputableInPolyTime SimpleGraph.encodeFinGraph
          encodeOnionDecomp onionDecomp)
      (Q : Polynomial ℕ),
      ∀ g : SimpleGraph.FinGraph, g.1 ≤ 2 * g.2.edgeSet.ncard →
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((SimpleGraph.encodeFinGraph g).map M.inputAlphabet.invFun)
          (some ((encodeOnionDecomp (onionDecomp g)).map M.outputAlphabet.invFun))
          (Q.eval g.2.edgeSet.ncard)) := by
  obtain ⟨M⟩ := computableInPolyTime_iff.mp computableInPolyTime_onionDecomp
  refine ⟨M, M.time.comp (Polynomial.C 4 * Polynomial.X ^ 2), fun g hg ↦ ⟨(M.outputsFun g).mono ?_⟩⟩
  rw [SimpleGraph.length_encodeFinGraph, Polynomial.eval_comp]
  refine M.time.monotone_eval_nat ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
  nlinarith

/-- Specialization of `exists_tm2_onionDecomp_poly_edgeCard` to graphs without isolated vertices
(`g.2.support = Set.univ`), where `|H|` bounds `n` up to a factor of `2`. -/
theorem exists_tm2_onionDecomp_poly_edgeCard_of_noIsolated :
    ∃ (M : Turing.TM2ComputableInPolyTime SimpleGraph.encodeFinGraph
          encodeOnionDecomp onionDecomp)
      (Q : Polynomial ℕ),
      ∀ g : SimpleGraph.FinGraph, g.2.support = Set.univ →
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((SimpleGraph.encodeFinGraph g).map M.inputAlphabet.invFun)
          (some ((encodeOnionDecomp (onionDecomp g)).map M.outputAlphabet.invFun))
          (Q.eval g.2.edgeSet.ncard)) := by
  obtain ⟨M, Q, hMQ⟩ := exists_tm2_onionDecomp_poly_edgeCard
  exact ⟨M, Q, fun g hsupp ↦ hMQ g (finGraph_n_le_two_mul_edges_of_support_univ hsupp)⟩

/-- Non-vacuity witness on `K₃` (`⟨3, ⊤⟩`): the hypotheses of `onionDecomp_phiThresh_spec` and
`exists_tm2_onionDecomp_poly_edgeCard_of_noIsolated` hold jointly on `⟨3, ⊤⟩`. -/
lemma onionDecomp_k3_nonvacuous :
    let g : SimpleGraph.FinGraph := ⟨3, ⊤⟩
    0 < g.2.edgeSet.ncard ∧ g.2.support = Set.univ ∧ 1 ≤ (onionDecomp g).numLayers := by
  dsimp only
  have hsupp : (⊤ : SimpleGraph (Fin 3)).support = Set.univ := by
    ext v; simp only [SimpleGraph.mem_support, SimpleGraph.top_adj, Set.mem_univ, iff_true]
    exact ⟨if v = 0 then 1 else 0, by revert v; decide⟩
  have hpos : 0 < (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard := by
    rw [Set.ncard_pos (Set.toFinite _)]
    exact ⟨s((0 : Fin 3), 1), by simp⟩
  have hM : 1 ≤ (onionDecomp ⟨3, ⊤⟩).numLayers := by
    rw [onionDecomp_def]; dsimp only
    exact onionLength_pos_iff.mpr fun hbot ↦ by
      have : ¬ (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by rw [hbot]; simp
      exact this (by decide)
  exact ⟨hpos, hsupp, hM⟩

end OnionDecompositionAlgorithm

end Papers.arxiv_2503_15723
