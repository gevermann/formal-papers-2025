module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.PPTHardcore
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Supported Uniform Strict PPT Hardcore Sampler

Constructs the clique-supported uniform strict PPT sampler for `thm:main-clique`
(`intro.tex:142-145`, `applications.tex:91-97`) by tracking the planted clique indicator vector
through `pptHardcoreWithSupport` and `pptPermutedVertexResampleWithSupport`, falling back to a
deterministic $k$-clique graph whenever fewer than `kMin n` planted vertices survive. Using
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (multiplicative Chernoff bound), the fallback
probability is exponentially small in $n p q$, so the output distribution is 100% supported on
graphs containing a clique of size at least `kMin n` and exponentially close in TV distance to
$M^{\mathrm{sym}}_p(P')$.

## Main definitions

* `Papers.arxiv_2505_01990.detCliqueGraph`, `detCliqueBits`: deterministic $k$-clique fallback.
* `Papers.arxiv_2505_01990.IsCliqueSupport`: invariant asserting that `G` has a clique on `x`.
* `Papers.arxiv_2505_01990.pptPermutedVertexResampleWithSupport`: support-tracking PPT
  realization of permuted vertex resampling.
* `Papers.arxiv_2505_01990.pptHardcoreCliqueSampler`: uniform strict PPT sampler supported on
  graphs with a clique of size at least `kMin n`.

## Main results

* `Papers.arxiv_2505_01990.isPPTOn_pptHardcoreCliqueSampler`: uniform strict PPT certificate.
* `Papers.arxiv_2505_01990.bernoulli_and_small_tail_le_exp`: Chernoff lower-tail bound for
  surviving planted clique vertices.
* `Papers.arxiv_2505_01990.eval_pptHardcoreCliqueSampler_props`: 100% clique-support guarantee
  and TV distance bound to $M^{\mathrm{sym}}_p(P_{\mathrm{alg}})$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset BigOperators Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF

/-! ### Deterministic $k$-Clique Fallback and Support-Tracking Helpers -/

section SupportHelpers

/-- Deterministic $n$-vertex graph whose edges are all pairs among `{0, ..., k - 1}`. -/
@[expose] def detCliqueGraph (n k : ℕ) : GraphBits n :=
  fun e ↦ decide (e.1.1.val < k ∧ e.1.2.val < k)

/-- Bitstring encoding of `detCliqueGraph n k`. -/
@[expose] def detCliqueBits (n k : ℕ) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦ decide (u ≠ v ∧ u < k ∧ v < k)

/-- `detCliqueBits n k` equals `encodeGraphBits n (detCliqueGraph n k)`. -/
theorem detCliqueBits_encodeGraphBits (n k : ℕ) :
    detCliqueBits n k = encodeGraphBits n (detCliqueGraph n k) := by
  unfold detCliqueBits; rw [encodeGraphBits_eq_flatMap]
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrange, List.flatMap_map]
  congr 1; funext u
  rw [List.map_map]
  congr 1; funext v
  simp only [Function.comp_apply, detCliqueGraph]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hne : u.val ≠ v.val := Nat.ne_of_lt huv
    simp [huv, hne]
  · simp
  · have hne : u.val ≠ v.val := (Nat.ne_of_lt hvu).symm
    have hnot : ¬ u < v := not_lt.mpr hvu.le
    simp only [hnot, hvu, ↓reduceDIte, hne, ne_eq, not_false_eq_true, true_and]
    by_cases hu : u.val < k <;> by_cases hv : v.val < k <;> simp [hu, hv]

/-- Whenever `k ≤ n`, `detCliqueGraph n k` contains a clique of size at least `k`. -/
theorem hasCliqueOfSize_detCliqueGraph {n k : ℕ} (hk : k ≤ n) :
    hasCliqueOfSize n (detCliqueGraph n k) k := by
  let S : Finset (Fin n) := univ.filter fun v : Fin n ↦ v.val < k
  have hcard : S.card = k := by
    have hbij : S = (univ : Finset (Fin k)).map
        ⟨fun i : Fin k ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext v
      simp only [S, mem_filter, mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [hbij, card_map, card_univ, Fintype.card_fin]
  refine ⟨S, hcard.ge, fun i hi j hj hij ↦ ?_⟩
  simp only [detCliqueGraph, decide_eq_true_eq]
  exact ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩

private theorem detCliqueInner_polyTime :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (r.1.2 ≠ r.2 ∧ r.1.2 < r.1.1.2 ∧ r.2 < r.1.1.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by
  let enc0 := encPair encUnary encUnary
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  have hk : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2) enc2 encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst enc0 encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary))).of_enc_eq fun _ ↦ rfl
  have hu : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2) enc2 encUnary :=
    ((ComputableInPolyTime.snd enc0 encUnary).comp
      (ComputableInPolyTime.fst enc1 encUnary)).of_enc_eq fun _ ↦ rfl
  have hv : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.2) enc2 encUnary :=
    ComputableInPolyTime.snd enc1 encUnary
  have hne : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ !decide (r.1.2 = r.2))
      enc2 encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hu hv)).of_enc_eq
      fun _ ↦ rfl
  have huk := ComputableInPolyTime.unary_lt' hu hk
  have hvk := ComputableInPolyTime.unary_lt' hv hk
  exact (ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_and' huk hvk)).of_enc_eq
    fun r ↦ by congr 1

/-- `detCliqueBits` is computable in polynomial time. -/
theorem detCliqueBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ detCliqueBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  unfold detCliqueBits
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
  have hrange : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ List.range q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst _ encUnary))).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.mapToBitsWithInput hrange detCliqueInner_polyTime

/-- Apply Fisher–Yates permutation offsets `rs` to a vertex indicator bitstring `xBits`. -/
@[expose] def applyPermSwapsVec (n : ℕ) (rs : List ℕ) (xBits : List Bool) : List Bool :=
  (List.range n).map fun v ↦ xBits.getD (applyInvSwaps n rs v) false

private theorem applyPermSwapsVecBody_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ q.1.2.2.getD (applyInvSwaps q.1.1 q.1.2.1 q.2) false)
      (encPair (encPair encUnary (encPair (encList encNat) encBits)) encUnary) encBool := by
  let hIn := encPair encUnary (encPair (encList encNat) encBits)
  let hE := encPair hIn encUnary
  have hn : ComputableInPolyTime (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ q.1.1) hE encUnary :=
    ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst hIn encUnary)).of_enc_eq
      fun _ ↦ rfl
  have hrs : ComputableInPolyTime (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ q.1.2.1)
      hE (encList encNat) :=
    ((ComputableInPolyTime.fst (encList encNat) encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.fst hIn encUnary))).of_enc_eq fun _ ↦ rfl
  have hx : ComputableInPolyTime (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ q.1.2.2) hE encBits :=
    ((ComputableInPolyTime.snd (encList encNat) encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.fst hIn encUnary))).of_enc_eq fun _ ↦ rfl
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ q.2) hE encUnary :=
    ComputableInPolyTime.snd hIn encUnary
  have hv' : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List Bool) × ℕ ↦ applyInvSwaps q.1.1 q.1.2.1 q.2) hE encUnary :=
    (applyInvSwaps_polyTime.comp (hn.prod (hrs.prod hv))).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.bitsGetDWithInput hx hv' false

/-- `applyPermSwapsVec` is computable in polynomial time. -/
theorem applyPermSwapsVec_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List Bool ↦ applyPermSwapsVec p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encNat) encBits)) encBits := by
  unfold applyPermSwapsVec
  exact ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary _))
    applyPermSwapsVecBody_polyTime

/-- On `List.ofFn x`, `applyPermSwapsVec n rs` computes
`List.ofFn (permuteVec (permOfSwapList n rs) x)`. -/
theorem applyPermSwapsVec_ofFn (n : ℕ) (rs : List ℕ) (x : Fin n → Bool) :
    applyPermSwapsVec n rs (List.ofFn x) = List.ofFn (permuteVec (permOfSwapList n rs) x) := by
  unfold applyPermSwapsVec
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrange, List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.getElem_ofFn,
    permuteVec_eq_comp, Fin.val_cast]
  rw [applyInvSwaps_eq_permOfSwapList_symm n rs ⟨i, hi'⟩]
  simp [List.getD_eq_getElem?_getD]

/-- Coordinatewise AND of two length-`n` vertex indicator bitstrings. -/
@[expose] def intersectVecBits (n : ℕ) (xBits zBits : List Bool) : List Bool :=
  (List.range n).map fun v ↦ xBits.getD v false && zBits.getD v false

private theorem intersectVecBitsBody_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ ↦ q.1.2.1.getD q.2 false && q.1.2.2.getD q.2 false)
      (encPair (encPair encUnary (encPair encBits encBits)) encUnary) encBool := by
  let hIn := encPair encUnary (encPair encBits encBits)
  let hE := encPair hIn encUnary
  have hx : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × ℕ ↦ q.1.2.1) hE encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.fst hIn encUnary))).of_enc_eq fun _ ↦ rfl
  have hz : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × ℕ ↦ q.1.2.2) hE encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.fst hIn encUnary))).of_enc_eq fun _ ↦ rfl
  have hv : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × ℕ ↦ q.2) hE encUnary :=
    ComputableInPolyTime.snd hIn encUnary
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bitsGetDWithInput hx hv false)
    (ComputableInPolyTime.bitsGetDWithInput hz hv false)

/-- `intersectVecBits` is computable in polynomial time. -/
theorem intersectVecBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool ↦ intersectVecBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  unfold intersectVecBits
  exact ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary _))
    intersectVecBitsBody_polyTime

/-- On `(List.ofFn x, List.ofFn z)`, `intersectVecBits n` computes
`List.ofFn (fun v ↦ x v && z v)`. -/
theorem intersectVecBits_ofFn (n : ℕ) (x z : Fin n → Bool) :
    intersectVecBits n (List.ofFn x) (List.ofFn z) = List.ofFn fun v ↦ x v && z v := by
  unfold intersectVecBits
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp [List.getD_eq_getElem?_getD, hi']

/-- Count the number of `true` bits in the first `n` positions of `xBits`. -/
@[expose] def countTrueBits (n : ℕ) (xBits : List Bool) : ℕ :=
  (List.range n).countP fun v ↦ xBits.getD v false

/-- `countTrueBits` is computable in polynomial time. -/
theorem countTrueBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ countTrueBits p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  unfold countTrueBits
  refine ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encBits)) ?_
  have hx : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encBits) encUnary) encBits :=
    ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst _ encUnary)).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.bitsGetDWithInput hx (ComputableInPolyTime.snd _ encUnary) false

/-- On `List.ofFn x`, `countTrueBits n` equals the exact Hamming weight of `x`. -/
theorem countTrueBits_ofFn (n : ℕ) (x : Fin n → Bool) :
    countTrueBits n (List.ofFn x) = (univ.filter fun v : Fin n ↦ x v = true).card := by
  unfold countTrueBits
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrange, List.countP_map]
  have hpred : (fun v : Fin n ↦ (List.ofFn x).getD v.val false) = x :=
    funext fun v ↦ by simp [List.getD_eq_getElem?_getD, v.isLt]
  change (List.finRange n).countP (fun v : Fin n ↦ (List.ofFn x).getD v.val false) = _
  rw [hpred, List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter x).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext v; simp

/-- Invariant asserting that every pair of distinct vertices in `x` is connected by an edge
in `G`. -/
@[expose] def IsCliqueSupport (n : ℕ) (x : Fin n → Bool) (G : GraphBits n) : Prop :=
  ∀ e : Edge n, x e.1.1 = true → x e.1.2 = true → G e = true

/-- `plantClique x G` always satisfies `IsCliqueSupport n x`. -/
theorem isCliqueSupport_plantClique (n : ℕ) (x : Fin n → Bool) (G : GraphBits n) :
    IsCliqueSupport n x (plantClique x G) := fun e h1 h2 ↦ by
  simp [plantClique_eq_or, h1, h2]

/-- Vertex resampling preserves `IsCliqueSupport` on the surviving subset `x && z`. -/
theorem isCliqueSupport_vertexResample (n : ℕ) {x : Fin n → Bool} {G : GraphBits n}
    (h : IsCliqueSupport n x G) (z : Fin n → Bool) (R : GraphBits n) :
    IsCliqueSupport n (fun v ↦ x v && z v)
      (fun e ↦ if z e.1.1 && z e.1.2 then G e else R e) := fun e h1 h2 ↦ by
  simp only [Bool.and_eq_true] at h1 h2
  simp [h1.2, h2.2, h e h1.1 h2.1]

/-- Vertex permutation preserves `IsCliqueSupport`. -/
theorem isCliqueSupport_permute (n : ℕ) {x : Fin n → Bool} {G : GraphBits n}
    (h : IsCliqueSupport n x G) (π : Equiv.Perm (Fin n)) :
    IsCliqueSupport n (permuteVec π x) (permuteGraph π G) := fun e h1 h2 ↦ by
  simp only [permuteVec_eq_comp] at h1 h2
  simp only [permuteGraph_eq_comp, permuteEdge_eq_ite]
  split_ifs with hlt
  · exact h ⟨(π⁻¹ e.1.1, π⁻¹ e.1.2), hlt⟩ h1 h2
  · exact h ⟨(π⁻¹ e.1.2, π⁻¹ e.1.1),
      lt_of_le_of_ne (not_lt.mp hlt) (π⁻¹.injective.ne e.2.ne.symm)⟩ h2 h1

/-- If `IsCliqueSupport n x G` holds and `x` has at least `k` `true` coordinates, then `G`
contains a clique of size at least `k`. -/
theorem hasCliqueOfSize_of_isCliqueSupport {n k : ℕ} {x : Fin n → Bool} {G : GraphBits n}
    (h : IsCliqueSupport n x G) (hcard : k ≤ (univ.filter fun v : Fin n ↦ x v = true).card) :
    hasCliqueOfSize n G k :=
  ⟨univ.filter fun v : Fin n ↦ x v = true, hcard, fun i hi j hj hij ↦
    h ⟨(i, j), hij⟩ (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩

end SupportHelpers

/-! ### Support-Tracking Permuted Vertex Resampling and Clique-Supported Hardcore Sampler -/

section CliqueSampler

/-- Uniform strict PPT permuted vertex resampling tracking both `(xBits, gBits)`. -/
@[expose] noncomputable def pptPermutedVertexResampleWithSupport (pNum : ℕ → ℕ → ℕ)
    (wRes : ℕ → ℕ) (n : ℕ) (xg : List Bool × List Bool) : ProbComp (List Bool × List Bool) := do
  let z ← sampleApproxBernoulliVec n (wRes n) (pNum n (wRes n))
  let r ← sampleErdosRenyiBits n
  let rs ← samplePermSwaps n (wRes n)
  let xOut := applyPermSwapsVec n rs (intersectVecBits n xg.1 z)
  let gOut := applyPermSwapsBits n rs (vertexResampleBits n z xg.2 r)
  return (xOut, gOut)

/-- `pptPermutedVertexResampleWithSupport` is uniformly strict PPT. -/
theorem isPPTOn_pptPermutedVertexResampleWithSupport {pNum : ℕ → ℕ → ℕ} {wRes : ℕ → ℕ}
    (hwRes : ComputableInPolyTime wRes encUnary encUnary)
    (hpNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ pNum p.1 p.2)
      (encPair encUnary encUnary) encNat) :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
      (fun p : ℕ × (List Bool × List Bool) ↦
        pptPermutedVertexResampleWithSupport pNum wRes p.1 p.2) := by
  let encXG := encPair encBits encBits
  let enc0 := encPair encUnary encXG
  have hn0 : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦ p.1) enc0 encUnary :=
    ComputableInPolyTime.fst encUnary encXG
  have hw0 : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦ wRes p.1) enc0 encUnary :=
    (hwRes.comp hn0).of_enc_eq fun _ ↦ rfl
  have hp0 : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦ pNum p.1 (wRes p.1))
      enc0 encNat := (hpNum.comp (hn0.prod hw0)).of_enc_eq fun _ ↦ rfl
  have hz : IsPPTOn enc0 encBits (fun p : ℕ × (List Bool × List Bool) ↦
      sampleApproxBernoulliVec p.1 (wRes p.1) (pNum p.1 (wRes p.1))) :=
    isPPTOn_sampleApproxBernoulliVec.preprocess (hn0.prod (hw0.prod hp0))
  unfold pptPermutedVertexResampleWithSupport
  refine hz.bind_with ?_
  let enc1 := encPair enc0 encBits
  have hr : IsPPTOn enc1 encBits (fun q : (ℕ × (List Bool × List Bool)) × List Bool ↦
      sampleErdosRenyiBits q.1.1) :=
    isPPTOn_sampleErdosRenyiBits.preprocess (hn0.comp (ComputableInPolyTime.fst enc0 encBits))
  refine hr.bind_with ?_
  let enc2 := encPair enc1 encBits
  have hn2 : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool ↦ q.1.1.1) enc2 encUnary :=
    (hn0.comp ((ComputableInPolyTime.fst enc0 encBits).comp
      (ComputableInPolyTime.fst enc1 encBits))).of_enc_eq fun _ ↦ rfl
  have hrs : IsPPTOn enc2 (encList encNat)
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool ↦
        samplePermSwaps q.1.1.1 (wRes q.1.1.1)) :=
    isPPTOn_samplePermSwaps.preprocess (hn2.prod ((hwRes.comp hn2).of_enc_eq fun _ ↦ rfl))
  let enc3 := encPair enc2 (encList encNat)
  let T3 := (((ℕ × (List Bool × List Bool)) × List Bool) × List Bool) × List ℕ
  have hn3 : ComputableInPolyTime (fun r : T3 ↦ r.1.1.1.1) enc3 encUnary :=
    (hn2.comp (ComputableInPolyTime.fst enc2 (encList encNat))).of_enc_eq fun _ ↦ rfl
  have hxg3 : ComputableInPolyTime (fun r : T3 ↦ r.1.1.1.2) enc3 encXG :=
    ((ComputableInPolyTime.snd encUnary encXG).comp
      ((ComputableInPolyTime.fst enc0 encBits).comp
        ((ComputableInPolyTime.fst enc1 encBits).comp
          (ComputableInPolyTime.fst enc2 (encList encNat))))).of_enc_eq fun _ ↦ rfl
  have hx3 : ComputableInPolyTime (fun r : T3 ↦ r.1.1.1.2.1) enc3 encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp hxg3).of_enc_eq fun _ ↦ rfl
  have hg3 : ComputableInPolyTime (fun r : T3 ↦ r.1.1.1.2.2) enc3 encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp hxg3).of_enc_eq fun _ ↦ rfl
  have hz3 : ComputableInPolyTime (fun r : T3 ↦ r.1.1.2) enc3 encBits :=
    ((ComputableInPolyTime.snd enc0 encBits).comp
      ((ComputableInPolyTime.fst enc1 encBits).comp
        (ComputableInPolyTime.fst enc2 (encList encNat)))).of_enc_eq fun _ ↦ rfl
  have hr3 : ComputableInPolyTime (fun r : T3 ↦ r.1.2) enc3 encBits :=
    ((ComputableInPolyTime.snd enc1 encBits).comp
      (ComputableInPolyTime.fst enc2 (encList encNat))).of_enc_eq fun _ ↦ rfl
  have hrs3 : ComputableInPolyTime (fun r : T3 ↦ r.2) enc3 (encList encNat) :=
    ComputableInPolyTime.snd enc2 (encList encNat)
  have hxSurv : ComputableInPolyTime (fun r : T3 ↦ intersectVecBits r.1.1.1.1 r.1.1.1.2.1 r.1.1.2)
      enc3 encBits :=
    (intersectVecBits_polyTime.comp (hn3.prod (hx3.prod hz3))).of_enc_eq fun _ ↦ rfl
  have hxOut : ComputableInPolyTime
      (fun r : T3 ↦ applyPermSwapsVec r.1.1.1.1 r.2
        (intersectVecBits r.1.1.1.1 r.1.1.1.2.1 r.1.1.2)) enc3 encBits :=
    (applyPermSwapsVec_polyTime.comp (hn3.prod (hrs3.prod hxSurv))).of_enc_eq fun _ ↦ rfl
  have hgRes : ComputableInPolyTime
      (fun r : T3 ↦ vertexResampleBits r.1.1.1.1 r.1.1.2 r.1.1.1.2.2 r.1.2) enc3 encBits :=
    (vertexResampleBits_polyTime.comp (hn3.prod (hz3.prod (hg3.prod hr3)))).of_enc_eq fun _ ↦ rfl
  have hgOut : ComputableInPolyTime
      (fun r : T3 ↦ applyPermSwapsBits r.1.1.1.1 r.2
        (vertexResampleBits r.1.1.1.1 r.1.1.2 r.1.1.1.2.2 r.1.2)) enc3 encBits :=
    (applyPermSwapsBits_polyTime.comp (hn3.prod (hrs3.prod hgRes))).of_enc_eq fun _ ↦ rfl
  simpa only [bind_pure_comp] using hrs.map_with (hxOut.prod hgOut)

/-- Uniform strict PPT hardcore sampler with deterministic $k$-clique fallback
(`thm:main-clique`). -/
@[expose] noncomputable def pptHardcoreCliqueSampler (d : ℕ) (qNum pNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej wRes kMin : ℕ → ℕ) (n : ℕ) : ProbComp (List Bool) := do
  let xg ← pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n
  let xg' ← pptPermutedVertexResampleWithSupport pNum wRes n xg
  return if decide (kMin n ≤ countTrueBits n xg'.1) then xg'.2 else detCliqueBits n (kMin n)

/-- `pptHardcoreCliqueSampler` is uniformly strict PPT. -/
theorem isPPTOn_pptHardcoreCliqueSampler (d : ℕ) {qNum pNum : ℕ → ℕ → ℕ}
    {wP D_δ T S M_η wCoin K_rej wRes kMin : ℕ → ℕ}
    (hqNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ qNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hpNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ pNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hwP : ComputableInPolyTime wP encUnary encUnary)
    (hD_δ : ComputableInPolyTime D_δ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hS : ComputableInPolyTime S encUnary encNat)
    (hM_η : ComputableInPolyTime M_η encUnary encNat)
    (hwCoin : ComputableInPolyTime wCoin encUnary encUnary)
    (hK : ComputableInPolyTime K_rej encUnary encUnary)
    (hwRes : ComputableInPolyTime wRes encUnary encUnary)
    (hkMin : ComputableInPolyTime kMin encUnary encUnary)
    (hM1 : ∀ n, 1 ≤ M_η n) :
    IsPPTOn encUnary encBits
      (pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes kMin) := by
  unfold pptHardcoreCliqueSampler
  let encXG := encPair encBits encBits
  have h1 := isPPTOn_pptHardcoreWithSupport d hqNum hwP hD_δ hT hS hM_η hwCoin hK hM1
  have h2 := isPPTOn_pptPermutedVertexResampleWithSupport hwRes hpNum
  refine h1.bind_with ?_
  refine h2.bind_with ?_
  let encS := encPair (encPair encUnary encXG) encXG
  have hn : ComputableInPolyTime (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
      r.1.1) encS encUnary :=
    ((ComputableInPolyTime.fst encUnary encXG).comp
      (ComputableInPolyTime.fst _ encXG)).of_enc_eq fun _ ↦ rfl
  have hx' : ComputableInPolyTime (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
      r.2.1) encS encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd _ encXG)).of_enc_eq fun _ ↦ rfl
  have hg' : ComputableInPolyTime (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
      r.2.2) encS encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd _ encXG)).of_enc_eq fun _ ↦ rfl
  have hcnt : ComputableInPolyTime
      (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦ countTrueBits r.1.1 r.2.1)
      encS encUnary :=
    (countTrueBits_polyTime.comp (hn.prod hx')).of_enc_eq fun _ ↦ rfl
  have hk : ComputableInPolyTime (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
      kMin r.1.1) encS encUnary := (hkMin.comp hn).of_enc_eq fun _ ↦ rfl
  have hcond : ComputableInPolyTime
      (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
        decide (kMin r.1.1 ≤ countTrueBits r.1.1 r.2.1)) encS encBool :=
    ComputableInPolyTime.unary_le' hk hcnt
  have hfb : ComputableInPolyTime
      (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
        detCliqueBits r.1.1 (kMin r.1.1)) encS encBits :=
    (detCliqueBits_polyTime.comp (hn.prod hk)).of_enc_eq fun _ ↦ rfl
  have hpost : ComputableInPolyTime
      (fun r : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) ↦
        if decide (kMin r.1.1 ≤ countTrueBits r.1.1 r.2.1) then r.2.2
        else detCliqueBits r.1.1 (kMin r.1.1)) encS encBits :=
    (hcond.ite' hg' hfb).of_enc_eq fun _ ↦ rfl
  have hseed := IsPPTOn.of_seeded (count := fun _ ↦ 0)
    (ComputableInPolyTime.const 0) (hpost.comp (ComputableInPolyTime.fst encS encBits))
  exact hseed.congr fun r ↦ by simp [Cslib.BitString.sampleList]

/-- Multiplicative Chernoff lower-tail bound for the intersection of two independent Bernoulli
vectors: under `bernoulliPi n q × bernoulliPi n p`, the probability that fewer than
`(n * p * q) / 2` vertices survive is at most `exp (-(n * p * q / 8))`. -/
theorem bernoulli_and_small_tail_le_exp (n : ℕ) {q p : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (((bernoulliPi n q hq0 hq1).bind fun x ↦
        (bernoulliPi n p hp0 hp1).map fun z ↦ (x, z)).toOuterMeasure
        {xz | ((univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card : ℝ) ≤
          (n : ℝ) * p * q / 2}).toReal ≤
      Real.exp (-((n : ℝ) * p * q / 8)) := by
  let pairCoord : Fin n → PMF (Bool × Bool) := fun _ ↦
    (bernoulliPMF q hq0 hq1).bind fun a ↦ (bernoulliPMF p hp0 hp1).map fun b ↦ (a, b)
  let toPair : (Fin n → Bool × Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun xz i ↦ (xz.1 i, xz.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlaw : ((bernoulliPi n q hq0 hq1).bind fun x ↦
        (bernoulliPi n p hp0 hp1).map fun z ↦ (x, z)) =
      (Cslib.Probability.PMF.pi pairCoord).map toPair := by
    ext ⟨x, z⟩
    have hL : ((bernoulliPi n q hq0 hq1).bind fun x' ↦
          (bernoulliPi n p hp0 hp1).map fun z' ↦ (x', z')) (x, z) =
        bernoulliPi n q hq0 hq1 x * bernoulliPi n p hp0 hp1 z := by
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
      · congr 1
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; simp [Ne.symm hz']
        · intro h; exact False.elim (h (mem_univ z))
      · intro x' _ hx'
        have h0 : ((bernoulliPi n p hp0 hp1).map fun z' ↦ (x', z')) (x, z) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact sum_eq_zero fun z' _ ↦ by simp [Ne.symm hx']
        rw [h0, mul_zero]
      · intro h; exact False.elim (h (mem_univ x))
    have hR : ((Cslib.Probability.PMF.pi pairCoord).map toPair) (x, z) =
        ∏ i : Fin n, pairCoord i (x i, z i) := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (toPair.symm (x, z))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.pi_apply]; rfl
      · intro f _ hf
        have hne : (x, z) ≠ toPair f := fun h ↦ hf (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact False.elim (h (mem_univ _))
    have hcoord (i : Fin n) : pairCoord i (x i, z i) =
        bernoulliPMF q hq0 hq1 (x i) * bernoulliPMF p hp0 hp1 (z i) := by
      simp only [pairCoord, PMF.bind_apply, tsum_fintype]
      rw [Finset.sum_eq_single (x i)]
      · congr 1
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (z i)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact False.elim (h (mem_univ _))
      · intro a _ ha
        have h0 : ((bernoulliPMF p hp0 hp1).map fun b ↦ (a, b)) (x i, z i) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
        rw [h0, mul_zero]
      · intro h; exact False.elim (h (mem_univ _))
    rw [hL, hR]
    simp_rw [hcoord, prod_mul_distrib]
    congr 1
    · change ENNReal.ofReal (Cslib.BitString.bernoulliWeight q x) = _
      rw [Cslib.BitString.bernoulliWeight,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by split_ifs <;> linarith]
      exact prod_congr rfl fun i _ ↦ by cases x i <;> rfl
    · change ENNReal.ofReal (Cslib.BitString.bernoulliWeight p z) = _
      rw [Cslib.BitString.bernoulliWeight,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by split_ifs <;> linarith]
      exact prod_congr rfl fun i _ ↦ by cases z i <;> rfl
  let score : Fin n → Bool × Bool → ℝ := fun _ ab ↦ if (ab.1 && ab.2) = true then 1 else 0
  have hscore : ∀ i ab, ab ∈ (pairCoord i).support → score i ab ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ ab _; dsimp only [score]; split_ifs <;> simp
  have hmean : (n : ℝ) * p * q ≤
      ∑ i : Fin n, ∑ ab : Bool × Bool, (pairCoord i ab).toReal * score i ab := by
    have h1 (i : Fin n) : ∑ ab : Bool × Bool, (pairCoord i ab).toReal * score i ab = p * q := by
      rw [Finset.sum_eq_single (true, true)]
      · simp only [score, Bool.and_self, ↓reduceIte, mul_one, pairCoord,
          Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
        have hf : (((bernoulliPMF p hp0 hp1).map fun b ↦ (false, b)) (true, true)).toReal = 0 := by
          simp [PMF.map_apply]
        have ht : (((bernoulliPMF p hp0 hp1).map fun b ↦ (true, b)) (true, true)).toReal = p := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single true]
          · simp only [↓reduceIte]
            change (ENNReal.ofReal p).toReal = p
            exact ENNReal.toReal_ofReal hp0
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact False.elim (h (mem_univ _))
        rw [hf, ht, mul_zero, add_zero]
        have hq_true : (bernoulliPMF q hq0 hq1 true).toReal = q := ENNReal.toReal_ofReal hq0
        rw [hq_true, mul_comm]
      · intro ⟨a, b⟩ _ hab
        cases a <;> cases b <;> simp_all [score]
      · intro h; exact False.elim (h (mem_univ _))
    simp_rw [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul pairCoord score hscore hmean
    (δ := 1 / 2) (by norm_num)
  have hev : ((Cslib.Probability.PMF.pi pairCoord).map toPair).toOuterMeasure
        {xz | ((univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card : ℝ) ≤
          (n : ℝ) * p * q / 2} =
      (Cslib.Probability.PMF.pi pairCoord).toOuterMeasure
        {outcome | ∑ i : Fin n, score i (outcome i) ≤ (1 - 1 / 2) * ((n : ℝ) * p * q)} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, toPair, Equiv.coe_fn_mk, score,
      show (1 - (1 : ℝ) / 2) * ((n : ℝ) * p * q) = (n : ℝ) * p * q / 2 by ring]
    have hcard : (∑ i : Fin n, if ((f i).1 && (f i).2) = true then (1 : ℝ) else 0) =
        ((univ.filter fun i : Fin n ↦ ((f i).1 && (f i).2) = true).card : ℝ) := by
      rw [sum_boole]
    rw [hcard]
  rw [hlaw, hev]
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  linarith

private theorem dist_fallback_map_le {α β : Type*} [Finite α] [Fintype β]
    (μ : PMF α) (f g : α → β) (E : Set α)
    (hagree : ∀ x, x ∉ E → f x = g x) :
    dist (μ.map f) (μ.map g) ≤ (μ.toOuterMeasure E).toReal := by
  classical
  have := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.dist_eq]
  have hdiff (y : β) :
      |(μ.map f y).toReal - (μ.map g y).toReal| ≤
        ∑ x : α, if x ∈ E then (μ x).toReal *
          ((if y = f x then (1 : ℝ) else 0) + (if y = g x then (1 : ℝ) else 0)) else 0 := by
    have h1 : (μ.map f y).toReal = ∑ x : α, (μ x).toReal * (if y = f x then (1 : ℝ) else 0) := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
      refine sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    have h2 : (μ.map g y).toReal = ∑ x : α, (μ x).toReal * (if y = g x then (1 : ℝ) else 0) := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
      refine sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    rw [h1, h2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs <;> norm_num
    · simp [hx, hagree x hx]
  calc (∑ y : β, |(μ.map f y).toReal - (μ.map g y).toReal|) / 2
      ≤ (∑ y : β, ∑ x : α, if x ∈ E then (μ x).toReal *
          ((if y = f x then (1 : ℝ) else 0) + (if y = g x then (1 : ℝ) else 0)) else 0) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun y _ ↦ hdiff y) (by norm_num)
    _ = (μ.toOuterMeasure E).toReal := by
        rw [sum_comm, ← expectPMF_indicator_one, expectPMF_eq_sum, sum_div]
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ E
        · simp only [hx, ↓reduceIte, mul_one, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ]
          ring
        · simp [hx]

private theorem pmf_eq_of_map_encodeGraphBits (n : ℕ) {ν₁ ν₂ : PMF (GraphBits n)}
    (h : ν₁.map (encodeGraphBits n) = ν₂.map (encodeGraphBits n)) : ν₁ = ν₂ := by
  ext G
  have h1 := congrArg (fun ν : PMF (List Bool) ↦ ν (encodeGraphBits n G)) h
  have hinj (ν : PMF (GraphBits n)) : (ν.map (encodeGraphBits n)) (encodeGraphBits n G) = ν G := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single G]
    · simp
    · intro G' _ hG'
      simp [show encodeGraphBits n G ≠ encodeGraphBits n G' from
        fun heq ↦ hG' (encodeGraphBits_injective n heq).symm]
    · intro hmem; exact False.elim (hmem (mem_univ G))
  rwa [hinj, hinj] at h1

/-- Master guarantee for `pptHardcoreCliqueSampler`: given any joint distribution `P_alg_sup`
realizing `pptHardcoreWithSupport` with pointwise density `≤ C_dens` against
`plantedCliqueWithSupport n q'`, `pptHardcoreCliqueSampler` outputs a graph distribution `μ_clique`
supported 100% on graphs with a clique of size at least `kMin n` and within TV distance
`((n + n^2) / 2^(wRes n)) + C_dens * exp(-n * p' * q' / 8)` of
`markovPushforward (permutedVertexResample n p) (P_alg_sup.map Prod.snd)`. -/
theorem eval_pptHardcoreCliqueSampler_props (d : ℕ) (qNum pNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej wRes kMin : ℕ → ℕ) (n : ℕ)
    {q' p p' C_dens : ℝ} (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp'_eq : p' = ((min (2 ^ wRes n) (pNum n (wRes n)) : ℕ) : ℝ) / ((2 ^ wRes n : ℕ) : ℝ))
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (hp_approx : |p' - p| ≤ 1 / ((2 ^ wRes n : ℕ) : ℝ))
    (hC_nn : 0 ≤ C_dens)
    (hk_le_n : kMin n ≤ n)
    (hk_le_mean : (kMin n : ℝ) ≤ (n : ℝ) * p' * q' / 2)
    (P_alg_sup : PMF ((Fin n → Bool) × GraphBits n))
    (hP_eval : ProbComp.eval (pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n) =
      P_alg_sup.map (fun pair ↦ (List.ofFn pair.1, encodeGraphBits n pair.2)))
    (hP_dens : ∀ pair, (P_alg_sup pair).toReal ≤
      C_dens * (plantedCliqueWithSupport n q' hq'0 hq'1 pair).toReal) :
    ∃ μ_clique : PMF (GraphBits n),
      ProbComp.eval
        (pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes kMin n) =
        μ_clique.map (encodeGraphBits n) ∧
      (∀ G ∈ μ_clique.support, hasCliqueOfSize n G (kMin n)) ∧
      dist μ_clique
        (markovPushforward (permutedVertexResample n p hp0 hp1) (P_alg_sup.map Prod.snd)) ≤
        ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
          C_dens * Real.exp (-((n : ℝ) * p' * q' / 8)) := by
  let πLaw : PMF (Equiv.Perm (Fin n)) :=
    (ProbComp.eval (samplePermSwaps n (wRes n))).map (permOfSwapList n)
  let resSupStep (pair : (Fin n → Bool) × GraphBits n) : PMF ((Fin n → Bool) × GraphBits n) :=
    (bernoulliPi n p' hp'0 hp'1).bind fun z ↦
      (erdosRenyi n).bind fun R ↦
        πLaw.map fun π ↦
          (permuteVec π (fun v ↦ pair.1 v && z v),
           permuteGraph π (fun e ↦ if z e.1.1 && z e.1.2 then pair.2 e else R e))
  let μ_sup : PMF ((Fin n → Bool) × GraphBits n) := P_alg_sup.bind resSupStep
  let fallbackFn (pair : (Fin n → Bool) × GraphBits n) : GraphBits n :=
    if decide (kMin n ≤ (univ.filter fun v : Fin n ↦ pair.1 v = true).card) then pair.2
    else detCliqueGraph n (kMin n)
  let μ_clique : PMF (GraphBits n) := μ_sup.map fallbackFn
  -- Exact evaluation of `pptPermutedVertexResampleWithSupport` on encoded `(x, G)`.
  have hres_eval (pair : (Fin n → Bool) × GraphBits n) :
      ProbComp.eval (pptPermutedVertexResampleWithSupport pNum wRes n
          (List.ofFn pair.1, encodeGraphBits n pair.2)) =
        (resSupStep pair).map (fun q ↦ (List.ofFn q.1, encodeGraphBits n q.2)) := by
    obtain ⟨hp'0', hp'1', hz_law⟩ := eval_sampleApproxBernoulliVec n (wRes n) (pNum n (wRes n))
    simp only [pptPermutedVertexResampleWithSupport, resSupStep, πLaw, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind]
    rw [show ProbComp.eval (sampleApproxBernoulliVec n (wRes n) (pNum n (wRes n))) =
        (bernoulliPi n p' hp'0 hp'1).map List.ofFn by
      convert hz_law using 2; simp [hp'_eq]]
    rw [PMF.bind_map]
    congr 1; funext z
    simp only [Function.comp_apply, eval_sampleErdosRenyiBits, PMF.bind_map, PMF.map_comp]
    congr 1; funext R
    simp only [Function.comp_apply, intersectVecBits_ofFn, vertexResampleBits_encodeGraphBits]
    change ((ProbComp.eval (samplePermSwaps n (wRes n))).map fun rs ↦
        (applyPermSwapsVec n rs (List.ofFn fun v ↦ pair.1 v && z v),
         applyPermSwapsBits n rs
          (encodeGraphBits n fun e ↦ if z e.1.1 && z e.1.2 then pair.2 e else R e))) =
      ((ProbComp.eval (samplePermSwaps n (wRes n))).map fun rs ↦
        (List.ofFn (permuteVec (permOfSwapList n rs) fun v ↦ pair.1 v && z v),
         encodeGraphBits n (permuteGraph (permOfSwapList n rs)
          fun e ↦ if z e.1.1 && z e.1.2 then pair.2 e else R e)))
    congr 1; funext rs
    rw [applyPermSwapsVec_ofFn, applyPermSwapsBits_encodeGraphBits]
  -- Exact evaluation of `pptHardcoreCliqueSampler`.
  have hclique_eval :
      ProbComp.eval (pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes kMin n) =
        μ_clique.map (encodeGraphBits n) := by
    simp only [pptHardcoreCliqueSampler, ProbComp.eval_bind, ProbComp.eval_pure, hP_eval,
      PMF.bind_map, μ_clique, μ_sup, PMF.map_comp, PMF.map_bind]
    congr 1; funext pair
    simp only [Function.comp_apply, hres_eval pair, PMF.bind_map]
    change ((resSupStep pair).map fun q ↦
        if decide (kMin n ≤ countTrueBits n (List.ofFn q.1)) then encodeGraphBits n q.2
        else detCliqueBits n (kMin n)) =
      ((resSupStep pair).map fun q ↦ encodeGraphBits n (fallbackFn q))
    congr 1; funext q
    simp only [countTrueBits_ofFn, detCliqueBits_encodeGraphBits, fallbackFn]
    split_ifs <;> rfl
  -- Support invariant: every `(x, G) ∈ P_alg_sup.support` satisfies `IsCliqueSupport n x G`.
  have hP_clq : ∀ pair ∈ P_alg_sup.support, IsCliqueSupport n pair.1 pair.2 := by
    intro pair hpair
    have hQne : plantedCliqueWithSupport n q' hq'0 hq'1 pair ≠ 0 := by
      intro hQ0
      have hle := hP_dens pair
      rw [hQ0, ENNReal.toReal_zero, mul_zero] at hle
      have h0 : (P_alg_sup pair).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      exact (PMF.mem_support_iff _ _).mp hpair
        ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (P_alg_sup.apply_ne_top pair))
    have hmem := (PMF.mem_support_iff _ _).mpr hQne
    rw [plantedCliqueWithSupport_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨x, _, hG⟩ := hmem
    rw [PMF.mem_support_map_iff] at hG
    obtain ⟨G, _, heq⟩ := hG
    rw [← heq]
    exact isCliqueSupport_plantClique n x G
  have hμ_clq : ∀ pair ∈ μ_sup.support, IsCliqueSupport n pair.1 pair.2 := by
    intro q hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨pair, hpair, hq⟩ := hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨z, _, hq⟩ := hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨R, _, hq⟩ := hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨π, _, rfl⟩ := hq
    exact isCliqueSupport_permute n (isCliqueSupport_vertexResample n (hP_clq pair hpair) z R) π
  -- 100% clique support of `μ_clique`.
  have hsupp_clq : ∀ G ∈ μ_clique.support, hasCliqueOfSize n G (kMin n) := by
    intro G hG
    rw [PMF.mem_support_map_iff] at hG
    obtain ⟨q, hq, rfl⟩ := hG
    dsimp only [fallbackFn]
    by_cases hc : kMin n ≤ (univ.filter fun v : Fin n ↦ q.1 v = true).card
    · simp only [hc, decide_true, ↓reduceIte]
      exact hasCliqueOfSize_of_isCliqueSupport (hμ_clq q hq) hc
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hasCliqueOfSize_detCliqueGraph hk_le_n
  -- TV distance step 1: `dist μ_clique (μ_sup.map Prod.snd) ≤ Pr_{μ_sup}[fallback triggers]`.
  let Efail : Set ((Fin n → Bool) × GraphBits n) :=
    {q | (univ.filter fun v : Fin n ↦ q.1 v = true).card < kMin n}
  have htv_fb : dist μ_clique (μ_sup.map Prod.snd) ≤ (μ_sup.toOuterMeasure Efail).toReal :=
    dist_fallback_map_le μ_sup fallbackFn Prod.snd Efail fun q hq ↦ by
      have hge : kMin n ≤ (univ.filter fun v : Fin n ↦ q.1 v = true).card := not_lt.mp hq
      simp [fallbackFn, hge]
  -- Bound `(μ_sup.toOuterMeasure Efail).toReal ≤ C_dens * exp(-n * p' * q' / 8)`.
  have hfail_prob : (μ_sup.toOuterMeasure Efail).toReal ≤
      C_dens * Real.exp (-((n : ℝ) * p' * q' / 8)) := by
    have hcard_perm (π : Equiv.Perm (Fin n)) (y : Fin n → Bool) :
        (univ.filter fun v : Fin n ↦ permuteVec π y v = true).card =
          (univ.filter fun v : Fin n ↦ y v = true).card := by
      refine card_bij (fun v _ ↦ π⁻¹ v) ?_ ?_ ?_
      · intro v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      · intro a _ b _ h; exact π⁻¹.injective h
      · intro b hb
        exact ⟨π b, mem_filter.mpr ⟨mem_univ _,
          by simpa [permuteVec_eq_comp] using (mem_filter.mp hb).2⟩,
          by simp⟩
    have hEfail_eq : (μ_sup.toOuterMeasure Efail).toReal =
        expectPMF P_alg_sup fun pair ↦
          expectPMF (bernoulliPi n p' hp'0 hp'1) fun z ↦
            if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n
            then (1 : ℝ) else 0 := by
      rw [← expectPMF_indicator_one, expectPMF_bind]
      refine sum_congr rfl fun pair _ ↦ ?_
      congr 1
      dsimp only [resSupStep]
      rw [expectPMF_bind]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 1
      dsimp only
      rw [expectPMF_bind]
      have hinner (R : GraphBits n) :
          expectPMF (πLaw.map fun π ↦
              (permuteVec π fun v ↦ pair.1 v && z v,
               permuteGraph π fun e ↦ if z e.1.1 && z e.1.2 then pair.2 e else R e))
            (fun q ↦ if q ∈ Efail then (1 : ℝ) else 0) =
          if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) =
            true).card < kMin n then 1 else 0 := by
        rw [expectPMF_map]
        have hpt (π : Equiv.Perm (Fin n)) :
            ((permuteVec π fun v ↦ pair.1 v && z v,
              permuteGraph π fun e ↦ if z e.1.1 && z e.1.2 then pair.2 e else R e) ∈ Efail) ↔
            (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n := by
          change (univ.filter fun v : Fin n ↦
            permuteVec π (fun v ↦ pair.1 v && z v) v = true).card < kMin n ↔ _
          rw [hcard_perm]
        simp_rw [hpt, expectPMF_const]
      simp_rw [hinner, expectPMF_const]
    rw [hEfail_eq]
    have hdens_le : expectPMF P_alg_sup (fun pair ↦
          expectPMF (bernoulliPi n p' hp'0 hp'1) fun z ↦
            if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n
            then (1 : ℝ) else 0) ≤
        C_dens * expectPMF (plantedCliqueWithSupport n q' hq'0 hq'1) (fun pair ↦
          expectPMF (bernoulliPi n p' hp'0 hp'1) fun z ↦
            if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n
            then (1 : ℝ) else 0) := by
      rw [expectPMF_eq_sum, expectPMF_eq_sum, mul_sum]
      refine sum_le_sum fun pair _ ↦ ?_
      have hnn : 0 ≤ expectPMF (bernoulliPi n p' hp'0 hp'1) fun z ↦
          if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n
          then (1 : ℝ) else 0 := expectPMF_nonneg _ fun _ ↦ by split_ifs <;> norm_num
      have := mul_le_mul_of_nonneg_right (hP_dens pair) hnn
      linarith
    refine hdens_le.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
    have hmarg : expectPMF (plantedCliqueWithSupport n q' hq'0 hq'1) (fun pair ↦
          expectPMF (bernoulliPi n p' hp'0 hp'1) fun z ↦
            if (univ.filter fun v : Fin n ↦ (pair.1 v && z v) = true).card < kMin n
            then (1 : ℝ) else 0) =
        (((bernoulliPi n q' hq'0 hq'1).bind fun x ↦
            (bernoulliPi n p' hp'0 hp'1).map fun z ↦ (x, z)).toOuterMeasure
          {xz | (univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card < kMin n}).toReal := by
      rw [← expectPMF_indicator_one, plantedCliqueWithSupport_eq_bind, expectPMF_bind,
        expectPMF_bind]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1
      dsimp only
      rw [expectPMF_map, expectPMF_map]
      simp_rw [expectPMF_const]
      rfl
    rw [hmarg]
    have hsub : {xz : (Fin n → Bool) × (Fin n → Bool) |
          (univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card < kMin n} ⊆
        {xz | ((univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card : ℝ) ≤
          (n : ℝ) * p' * q' / 2} := fun xz hxz ↦ by
      have h1 : ((univ.filter fun v : Fin n ↦ (xz.1 v && xz.2 v) = true).card : ℝ) <
          (kMin n : ℝ) := by exact_mod_cast hxz
      exact h1.le.trans hk_le_mean
    exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
      (bernoulli_and_small_tail_le_exp n hq'0 hq'1 hp'0 hp'1)
  -- TV distance step 2: `dist (μ_sup.map Prod.snd) (markovPushforward M (P_alg_sup.map Prod.snd))`.
  have htv_res : dist (μ_sup.map Prod.snd)
        (markovPushforward (permutedVertexResample n p hp0 hp1) (P_alg_sup.map Prod.snd)) ≤
      ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) := by
    have hL : μ_sup.map Prod.snd = P_alg_sup.bind fun pair ↦
        ((vertexResample n p' hp'0 hp'1).step pair.2).bind fun H ↦
          πLaw.map fun π ↦ permuteGraph π H := by
      simp only [μ_sup, resSupStep, vertexResample_step_eq, PMF.map_bind, PMF.bind_bind,
        PMF.map_comp,
        PMF.bind_map]
      rfl
    have hR : markovPushforward (permutedVertexResample n p hp0 hp1) (P_alg_sup.map Prod.snd) =
        P_alg_sup.bind fun pair ↦ (permutedVertexResample n p hp0 hp1).step pair.2 := by
      simp only [markovPushforward_eq_bind, PMF.bind_map]
      rfl
    rw [hL, hR]
    refine dist_bind_right_le P_alg_sup _ _ fun pair ↦ ?_
    obtain ⟨μG, hμG_eval, hμG_dist⟩ := eval_pptPermutedVertexResample_approx pNum wRes n hp0 hp1
      (by simpa [hp'_eq] using hp_approx) pair.2
    have hμG_eq : μG = ((vertexResample n p' hp'0 hp'1).step pair.2).bind fun H ↦
        πLaw.map fun π ↦ permuteGraph π H := by
      refine pmf_eq_of_map_encodeGraphBits n ?_
      rw [← hμG_eval]
      have hcomp : ProbComp.eval (pptPermutedVertexResample pNum wRes n
            (encodeGraphBits n pair.2)) =
          (ProbComp.eval (pptPermutedVertexResampleWithSupport pNum wRes n
            (List.ofFn pair.1, encodeGraphBits n pair.2))).map Prod.snd := by
        simp only [pptPermutedVertexResample_eq_bind, pptPermutedVertexResampleWithSupport,
          ProbComp.eval_bind, ProbComp.eval_pure]
        rw [PMF.map_bind]; congr 1; funext z
        rw [PMF.map_bind]; congr 1; funext R
        rw [PMF.map_bind]; congr 1; funext rs
        rw [← PMF.bind_pure_comp, PMF.pure_bind]
        rfl
      rw [hcomp, hres_eval pair, PMF.map_comp]
      simp only [resSupStep, vertexResample_step_eq, PMF.map_bind, PMF.bind_bind, PMF.map_comp,
        PMF.bind_map]
      congr 1; funext z
      congr 1; funext R
      simp only [Function.comp_apply, PMF.map_comp]
      rfl
    rwa [← hμG_eq]
  refine ⟨μ_clique, hclique_eval, hsupp_clq, ?_⟩
  have htri := dist_triangle μ_clique (μ_sup.map Prod.snd)
    (markovPushforward (permutedVertexResample n p hp0 hp1) (P_alg_sup.map Prod.snd))
  linarith

end CliqueSampler

end Papers.arxiv_2505_01990
