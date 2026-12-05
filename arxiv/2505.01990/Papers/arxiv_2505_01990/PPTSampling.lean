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

public import Papers.arxiv_2505_01990.PPTBasics
public import Papers.arxiv_2505_01990.VertexResampling
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Strict PPT Bernoulli, Planted Clique, and Permuted Vertex-Resampling Samplers

This module implements uniform strict polynomial-time probabilistic samplers for:
1. Approximate Bernoulli vectors (`sampleApproxBernoulliVec`) and Planted Clique graphs with
   optional planted-clique indicator support (`sampleApproxPlantedCliqueWithSupport`,
   `sampleApproxPlantedCliqueBits`).
2. Approximately uniform Fisher–Yates vertex permutations (`samplePermSwaps`, `applyPermSwapsBits`)
   with total variation distance at most $n^2 / 2^w$ from uniform on `Equiv.Perm (Fin n)`.
3. The Permuted Vertex Resampling Markov chain $M^{\mathrm{sym}}_p$ (`pptPermutedVertexResample`),
   achieving TV distance at most $(n + n^2) / 2^w$ from `permutedVertexResample n p`.

## Main definitions

* `Papers.arxiv_2505_01990.sampleApproxBernoulliVec`: strict PPT approximate Bernoulli vector.
* `Papers.arxiv_2505_01990.sampleApproxPlantedCliqueWithSupport`: strict PPT Planted Clique
  sampler returning `(xBits, gBits)`.
* `Papers.arxiv_2505_01990.pptPermutedVertexResample`: strict PPT implementation of
  $M^{\mathrm{sym}}_p$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset BigOperators Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF

/-! ### TV Distance Helpers for Kernels and Product `piFin` Distributions -/

section TVHelpers

/-- Total variation distance bound when binding the same distribution against two kernels whose
pointwise TV distance is at most `δ`. -/
theorem dist_bind_right_le {α β : Type} [Finite α] [Fintype β]
    (p : PMF α) (K₁ K₂ : α → PMF β) {δ : ℝ} (h : ∀ a, dist (K₁ a) (K₂ a) ≤ δ) :
    dist (p.bind K₁) (p.bind K₂) ≤ δ := by
  have := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm (b : β) : |((p.bind K₁) b).toReal - ((p.bind K₂) b).toReal| ≤
      ∑ a : α, (p a).toReal * |(K₁ a b).toReal - (K₂ a b).toReal| := by
    rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
      ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ b : β, |((p.bind K₁) b).toReal - ((p.bind K₂) b).toReal|) / 2
      ≤ (∑ b : β, ∑ a : α, (p a).toReal * |(K₁ a b).toReal - (K₂ a b).toReal|) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun b _ ↦ hterm b) (by norm_num)
    _ = ∑ a : α, (p a).toReal * dist (K₁ a) (K₂ a) := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
    _ ≤ ∑ a : α, (p a).toReal * δ :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = δ := by rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Total variation distance between two `PMF.piFin` product distributions on a finite type is at
most the sum of coordinatewise TV distances. -/
theorem dist_piFin_le {α : Type} [Fintype α] :
    ∀ {k : ℕ} (p q : Fin k → PMF α),
      dist (Cslib.Probability.PMF.piFin p) (Cslib.Probability.PMF.piFin q) ≤
        ∑ i : Fin k, dist (p i) (q i)
  | 0, p, q => by
    have h : p = q := funext fun i ↦ Fin.elim0 i
    subst h; simp
  | k + 1, p, q => by
    let consF (a : α) (v : Fin k → α) : Fin (k + 1) → α := Fin.cons a v
    change dist
        ((p 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ p j.succ).map (consF a))
        ((q 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ q j.succ).map (consF a)) ≤
      _
    rw [Fin.sum_univ_succ]
    have htri := dist_triangle
      ((p 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ p j.succ).map (consF a))
      ((q 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ p j.succ).map (consF a))
      ((q 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ q j.succ).map (consF a))
    have h1 := Cslib.Probability.PMF.dist_bind_le (p 0) (q 0)
      (fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ p j.succ).map (consF a))
    have h2 : dist
        ((q 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ p j.succ).map (consF a))
        ((q 0).bind fun a ↦ (Cslib.Probability.PMF.piFin fun j : Fin k ↦ q j.succ).map (consF a)) ≤
        ∑ j : Fin k, dist (p j.succ) (q j.succ) :=
      dist_bind_right_le (q 0) _ _ fun a ↦
        (Cslib.Probability.PMF.dist_map_le _ _ _).trans
          (dist_piFin_le (fun j : Fin k ↦ p j.succ) (fun j : Fin k ↦ q j.succ))
    linarith

/-- Equivalence between `iidPMF k μ` and `Cslib.Probability.PMF.iid μ k`. -/
theorem iidPMF_eq_cslib_iid {α : Type} [Fintype α] (k : ℕ) (μ : PMF α) :
    iidPMF k μ = Cslib.Probability.PMF.iid μ k := by
  ext v
  rw [Cslib.Probability.PMF.iid_apply]
  rfl

/-- Equivalence between `bernoulliPi n q` and `iidPMF n (bernoulliPMF q)`. -/
theorem bernoulliPi_eq_iidPMF (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPi n q hq0 hq1 = iidPMF n (bernoulliPMF q hq0 hq1) := by
  ext x
  change ENNReal.ofReal (Cslib.BitString.bernoulliWeight q x) =
    ∏ i : Fin n, bernoulliPMF q hq0 hq1 (x i)
  rw [Cslib.BitString.bernoulliWeight, ENNReal.ofReal_prod_of_nonneg]
  · refine prod_congr rfl fun i _ ↦ ?_
    cases x i <;> rfl
  · intro i _; split_ifs <;> linarith

/-- Reading entry `(u, v)` of `encodeGraphBits n G` returns the symmetric adjacency indicator
(`false` on the diagonal). -/
theorem encodeGraphBits_getD_fin {n : ℕ} (G : GraphBits n) (u v : Fin n) :
    (encodeGraphBits n G).getD (u.val * n + v.val) false =
      if h : u < v then G ⟨(u, v), h⟩
      else if h' : v < u then G ⟨(v, u), h'⟩
      else false := by
  rw [List.getD_eq_getElem?_getD]
  have hflat : ∀ (m : ℕ) (f : Fin m → List Bool) (_hf : ∀ a, (f a).length = n),
      ∀ (a : Fin m) (b : Fin n),
        ((List.finRange m).flatMap f)[a.val * n + b.val]? =
          some ((f a)[b.val]'(by rw [_hf a]; exact b.isLt)) := by
    intro m
    induction m with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ m ih =>
      intro f hf a b
      rw [List.finRange_succ, List.flatMap_cons]
      cases a using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hf 0]; exact b.isLt),
          List.getElem?_eq_getElem (by rw [hf 0]; exact b.isLt)]
      | succ a' =>
        simp only [Fin.val_succ, Nat.add_mul, one_mul]
        rw [List.getElem?_append_right (by rw [hf 0]; omega)]
        have hsub : a'.val * n + n + b.val - (f 0).length = a'.val * n + b.val := by
          rw [hf 0]; omega
        rw [hsub, List.flatMap_map]
        exact ih (fun x ↦ f x.succ) (fun x ↦ hf x.succ) a' b
  have h1 := hflat n (fun a ↦ (List.finRange n).map fun b ↦
      if h : a < b then G ⟨(a, b), h⟩
      else if h' : b < a then G ⟨(b, a), h'⟩
      else false) (fun _ ↦ by simp) u v
  rw [encodeGraphBits_eq_flatMap, h1]
  simp

end TVHelpers

/-! ### Approximate Bernoulli Vectors and Planted Clique Samplers -/

section ApproxBernoulliAndPlantedClique

/-- Sample a single approximate Bernoulli bit with probability `min (2 ^ w) num / 2 ^ w` using
`w` uniform random bits. -/
@[expose] noncomputable def sampleApproxBernoulliBit (w num : ℕ) : ProbComp Bool :=
  (fun x ↦ decide (x < num)) <$> Cslib.ProbComp.sampleBinaryNat w

/-- `sampleApproxBernoulliBit` is uniformly strict PPT in `(w : unary, num : binary)`. -/
theorem isPPTOn_sampleApproxBernoulliBit :
    IsPPTOn (encPair encUnary encNat) encBool
      (fun p : ℕ × ℕ ↦ sampleApproxBernoulliBit p.1 p.2) := by
  unfold sampleApproxBernoulliBit
  have h1 : IsPPTOn (encPair encUnary encNat) encNat
      (fun p : ℕ × ℕ ↦ Cslib.ProbComp.sampleBinaryNat p.1) :=
    isPPTOn_sampleBinaryNat.preprocess (ComputableInPolyTime.fst encUnary encNat)
  have hcmp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.2 < q.1.2))
      (encPair (encPair encUnary encNat) encNat) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst _ _))
  exact h1.map_with hcmp

/-- Exact law of `sampleApproxBernoulliBit w num`: `bernoulliPMF (min (2 ^ w) num / 2 ^ w)`. -/
theorem eval_sampleApproxBernoulliBit (w num : ℕ) :
    let q : ℝ := (min (2 ^ w) num : ℕ) / ((2 ^ w : ℕ) : ℝ)
    ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      ProbComp.eval (sampleApproxBernoulliBit w num) = bernoulliPMF q hq0 hq1 := by
  intro q
  have hpos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hq1 : q ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast Nat.min_le_left (2 ^ w) num)
  refine ⟨hq0, hq1, ?_⟩
  have htrue : ProbComp.eval (sampleApproxBernoulliBit w num) true = ENNReal.ofReal q := by
    rw [sampleApproxBernoulliBit, ProbComp.eval_map, Cslib.ProbComp.eval_sampleBinaryNat,
      PMF.map_comp]
    have hlt := Cslib.Probability.uniformFin_decide_lt (2 ^ w) num
    change ((PMF.uniformOfFintype (Fin (2 ^ w))).map fun i ↦ decide (i.val < num)) true = _
    rw [hlt, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  ext b
  cases b
  · have hsum1 : ProbComp.eval (sampleApproxBernoulliBit w num) false +
        ProbComp.eval (sampleApproxBernoulliBit w num) true = 1 := by
      have ht := (ProbComp.eval (sampleApproxBernoulliBit w num)).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at ht
      exact ht
    change ProbComp.eval (sampleApproxBernoulliBit w num) false = ENNReal.ofReal (1 - q)
    have h1 : ProbComp.eval (sampleApproxBernoulliBit w num) false + ENNReal.ofReal q =
        ENNReal.ofReal (1 - q) + ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one,
        ← htrue, hsum1]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp h1
  · exact htrue

/-- Sample `n` i.i.d. approximate Bernoulli bits with precision `w` and numerator `num`. -/
@[expose] noncomputable def sampleApproxBernoulliVec (n w num : ℕ) : ProbComp (List Bool) :=
  (List.range n).mapM fun _ ↦ sampleApproxBernoulliBit w num

/-- `sampleApproxBernoulliVec` is uniformly strict PPT (outputting raw `encBits`). -/
theorem isPPTOn_sampleApproxBernoulliVec :
    IsPPTOn (encPair encUnary (encPair encUnary encNat)) encBits
      (fun p : ℕ × ℕ × ℕ ↦ sampleApproxBernoulliVec p.1 p.2.1 p.2.2) := by
  unfold sampleApproxBernoulliVec
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ List.range p.1)
      (encPair encUnary (encPair encUnary encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary _)
  have hprog : IsPPTOn (encPair (encPair encUnary (encPair encUnary encNat)) encUnary) encBool
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ sampleApproxBernoulliBit q.1.2.1 q.1.2.2) :=
    isPPTOn_sampleApproxBernoulliBit.preprocess
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).comp
        (ComputableInPolyTime.fst _ _))
  have hmap : IsPPTOn (encPair encUnary (encPair encUnary encNat)) (encList encBool)
      (fun p : ℕ × ℕ × ℕ ↦ (List.range p.1).mapM fun _ ↦ sampleApproxBernoulliBit p.2.1 p.2.2) :=
    IsPPTOn.mapMWith hprog hlist
  exact (hmap.map (bits_encList_polyTime encBool).2).congr fun _ ↦ by simp

/-- Exact law of `sampleApproxBernoulliVec n w num`: `List.ofFn` applied to `bernoulliPi n q`. -/
theorem eval_sampleApproxBernoulliVec (n w num : ℕ) :
    let q : ℝ := (min (2 ^ w) num : ℕ) / ((2 ^ w : ℕ) : ℝ)
    ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      ProbComp.eval (sampleApproxBernoulliVec n w num) =
        (bernoulliPi n q hq0 hq1).map List.ofFn := by
  intro q
  obtain ⟨hq0, hq1, hbit⟩ := eval_sampleApproxBernoulliBit w num
  refine ⟨hq0, hq1, ?_⟩
  rw [sampleApproxBernoulliVec, Cslib.ProbComp.eval_mapM_range]
  simp_rw [hbit, Cslib.Probability.PMF.piFin_const, ← iidPMF_eq_cslib_iid,
    ← bernoulliPi_eq_iidPMF n hq0 hq1]
  rfl

/-- Deterministically plant a clique on vertex bits `xBits` inside graph bitstring `gBits`. -/
@[expose] def plantCliqueBits (n : ℕ) (xBits gBits : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      if u = v then false
      else gBits.getD (u * n + v) false || (xBits.getD u false && xBits.getD v false)

/-- `plantCliqueBits` is computable in polynomial time. -/
theorem plantCliqueBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool ↦ plantCliqueBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  unfold plantCliqueBits
  let encIn := encPair encUnary (encPair encBits encBits)
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encPair encBits encBits)))
    ?_
  let enc1 := encPair encIn encUnary
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp
        (ComputableInPolyTime.fst encIn encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  have hn : ComputableInPolyTime (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.1)
      enc2 encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary))
  have hx : ComputableInPolyTime (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2.1)
      enc2 encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hg : ComputableInPolyTime (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2.2)
      enc2 encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hu : ComputableInPolyTime (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.2)
      enc2 encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)
  have hv : ComputableInPolyTime (fun r : ((ℕ × List Bool × List Bool) × ℕ) × ℕ ↦ r.2)
      enc2 encUnary :=
    ComputableInPolyTime.snd enc1 encUnary
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu hn) hv
  have hgBit := ComputableInPolyTime.bitsGetDWithInput hg hidx false
  have hxu := ComputableInPolyTime.bitsGetDWithInput hx hu false
  have hxv := ComputableInPolyTime.bitsGetDWithInput hx hv false
  exact ((ComputableInPolyTime.unary_eq' hu hv).ite' (ComputableInPolyTime.const false)
    (ComputableInPolyTime.bool_or' hgBit (ComputableInPolyTime.bool_and' hxu hxv))).of_enc_eq
      fun _ ↦ by simp

/-- Helper matching row-major `List.range n` flatMap grids against `encodeGraphBits n G`. -/
private theorem flatMap_range_eq_encodeGraphBits (n : ℕ) (f : ℕ → ℕ → Bool) (G : GraphBits n)
    (hf : ∀ u v : Fin n, f u.val v.val =
      if h : u < v then G ⟨(u, v), h⟩ else if h' : v < u then G ⟨(v, u), h'⟩ else false) :
    (List.range n).flatMap (fun u ↦ (List.range n).map fun v ↦ f u v) = encodeGraphBits n G := by
  rw [encodeGraphBits_eq_flatMap]
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrange, List.flatMap_map]
  congr 1; funext u
  rw [List.map_map]
  congr 1; funext v
  exact hf u v

/-- On valid encodings `(List.ofFn x, encodeGraphBits n G)`, `plantCliqueBits` produces
`encodeGraphBits n (plantClique x G)`. -/
theorem plantCliqueBits_encodeGraphBits (n : ℕ) (x : Fin n → Bool) (G : GraphBits n) :
    plantCliqueBits n (List.ofFn x) (encodeGraphBits n G) =
      encodeGraphBits n (plantClique x G) := by
  unfold plantCliqueBits
  refine flatMap_range_eq_encodeGraphBits n _ _ fun u v ↦ ?_
  have hgetX (w : Fin n) : (List.ofFn x).getD w.val false = x w := by
    simp [List.getD_eq_getElem?_getD, w.isLt]
  rw [hgetX u, hgetX v, encodeGraphBits_getD_fin G u v]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hne : u.val ≠ v.val := Nat.ne_of_lt huv
    simp [hne, huv, plantClique_eq_or]
  · simp
  · have hne : u.val ≠ v.val := (Nat.ne_of_lt hvu).symm
    have hnot : ¬ u < v := not_lt.mpr hvu.le
    simp [hne, hnot, hvu, plantClique_eq_or, Bool.and_comm]

/-- Uniform strict PPT sampler outputting `(xBits, gBits)` where `xBits` is the planted clique
indicator vector and `gBits` is the resulting planted clique graph. -/
@[expose] noncomputable def sampleApproxPlantedCliqueWithSupport (n w num : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let x ← sampleApproxBernoulliVec n w num
  let g ← sampleErdosRenyiBits n
  return (x, plantCliqueBits n x g)

/-- Uniform strict PPT sampler for approximate Planted Clique graph bitstrings. -/
@[expose] noncomputable def sampleApproxPlantedCliqueBits (n w num : ℕ) : ProbComp (List Bool) :=
  Prod.snd <$> sampleApproxPlantedCliqueWithSupport n w num

/-- `sampleApproxPlantedCliqueWithSupport` is uniformly strict PPT. -/
theorem isPPTOn_sampleApproxPlantedCliqueWithSupport :
    IsPPTOn (encPair encUnary (encPair encUnary encNat)) (encPair encBits encBits)
      (fun p : ℕ × ℕ × ℕ ↦ sampleApproxPlantedCliqueWithSupport p.1 p.2.1 p.2.2) := by
  unfold sampleApproxPlantedCliqueWithSupport
  refine isPPTOn_sampleApproxBernoulliVec.bind_with ?_
  have hER : IsPPTOn (encPair (encPair encUnary (encPair encUnary encNat)) encBits) encBits
      (fun q : (ℕ × ℕ × ℕ) × List Bool ↦ sampleErdosRenyiBits q.1.1) :=
    isPPTOn_sampleErdosRenyiBits.preprocess
      ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _))
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × ℕ) × List Bool) × List Bool ↦
        (r.1.2, plantCliqueBits r.1.1.1 r.1.2 r.2))
      (encPair (encPair (encPair encUnary (encPair encUnary encNat)) encBits) encBits)
      (encPair encBits encBits) := by
    let hE := encPair (encPair (encPair encUnary (encPair encUnary encNat)) encBits) encBits
    have hn : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ) × List Bool) × List Bool ↦ r.1.1.1)
        hE encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hx : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ) × List Bool) × List Bool ↦ r.1.2)
        hE encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hg : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ) × List Bool) × List Bool ↦ r.2)
        hE encBits :=
      ComputableInPolyTime.snd _ _
    exact hx.prod (plantCliqueBits_polyTime.comp (hn.prod (hx.prod hg)))
  simpa only [bind_pure_comp] using hER.map_with hpost

/-- `sampleApproxPlantedCliqueBits` is uniformly strict PPT. -/
theorem isPPTOn_sampleApproxPlantedCliqueBits :
    IsPPTOn (encPair encUnary (encPair encUnary encNat)) encBits
      (fun p : ℕ × ℕ × ℕ ↦ sampleApproxPlantedCliqueBits p.1 p.2.1 p.2.2) :=
  isPPTOn_sampleApproxPlantedCliqueWithSupport.map (ComputableInPolyTime.snd encBits encBits)

/-- Exact law of `sampleApproxPlantedCliqueWithSupport n w num`. -/
theorem eval_sampleApproxPlantedCliqueWithSupport (n w num : ℕ) :
    let q : ℝ := (min (2 ^ w) num : ℕ) / ((2 ^ w : ℕ) : ℝ)
    ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      ProbComp.eval (sampleApproxPlantedCliqueWithSupport n w num) =
        ((bernoulliPi n q hq0 hq1).bind fun x ↦
            (erdosRenyi n).map fun G ↦ (x, plantClique x G)).map
          (fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2)) := by
  intro q
  obtain ⟨hq0, hq1, hvec⟩ := eval_sampleApproxBernoulliVec n w num
  refine ⟨hq0, hq1, ?_⟩
  simp only [sampleApproxPlantedCliqueWithSupport, ProbComp.eval_bind, ProbComp.eval_pure,
    hvec, eval_sampleErdosRenyiBits, PMF.bind_map, PMF.map_bind]
  congr 1; funext x
  simp only [Function.comp_apply, PMF.map_comp]
  change ((erdosRenyi n).map fun G ↦
      (List.ofFn x, plantCliqueBits n (List.ofFn x) (encodeGraphBits n G))) =
    ((erdosRenyi n).map fun G ↦ (List.ofFn x, encodeGraphBits n (plantClique x G)))
  congr 1; funext G
  rw [plantCliqueBits_encodeGraphBits]

/-- Exact law of `sampleApproxPlantedCliqueBits n w num`: `encodeGraphBits n` of
`plantedClique n (min (2 ^ w) num / 2 ^ w)`. -/
theorem eval_sampleApproxPlantedCliqueBits (n w num : ℕ) :
    let q : ℝ := (min (2 ^ w) num : ℕ) / ((2 ^ w : ℕ) : ℝ)
    ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      ProbComp.eval (sampleApproxPlantedCliqueBits n w num) =
        (plantedClique n q hq0 hq1).map (encodeGraphBits n) := by
  intro q
  obtain ⟨hq0, hq1, hsup⟩ := eval_sampleApproxPlantedCliqueWithSupport n w num
  refine ⟨hq0, hq1, ?_⟩
  rw [sampleApproxPlantedCliqueBits, ProbComp.eval_map, hsup, PMF.map_comp, plantedClique_eq_bind,
    PMF.map_bind, PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_comp, PMF.map_comp]
  rfl

end ApproxBernoulliAndPlantedClique

/-! ### Fisher–Yates Permutations and Strict PPT Permuted Vertex Resampling -/

section FisherYatesAndVertexResampling

/-- Swap two natural indices `i` and `j` on a natural number `v`. -/
@[expose] def swapNat (i j v : ℕ) : ℕ :=
  if v = i then j else if v = j then i else v

/-- Apply the inverse of the Fisher–Yates transposition sequence specified by `rs` to vertex `v`. -/
@[expose] def applyInvSwaps (n : ℕ) (rs : List ℕ) (v : ℕ) : ℕ :=
  (List.range n).foldl (fun cur i ↦ swapNat i (i + rs.getD i 0 % max 1 (n - i)) cur) v

/-- Transposition on `Fin n` if both indices are in bounds, else the identity permutation. -/
@[expose] def swapPerm (n i j : ℕ) : Equiv.Perm (Fin n) :=
  if hi : i < n then
    if hj : j < n then Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ else 1
  else 1

/-- Permutation generated by a list of Fisher–Yates swap offsets `rs`. -/
@[expose] def permOfSwapList (n : ℕ) (rs : List ℕ) : Equiv.Perm (Fin n) :=
  ((List.range n).map fun i ↦ swapPerm n i (i + rs.getD i 0 % max 1 (n - i))).prod

/-- Permutation generated by a dependent tuple of Fisher–Yates offsets `r i : Fin (n - i)`. -/
@[expose] def permOfFinSwaps (n : ℕ) (r : ∀ i : Fin n, Fin (n - i.val)) : Equiv.Perm (Fin n) :=
  ((List.finRange n).map fun i ↦
    Equiv.swap i ⟨i.val + (r i).val, by have := (r i).isLt; omega⟩).prod

/-- Embedding of `Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` fixing `0`. -/
private def embedPermSucc {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (π i).succ)
  invFun := Fin.cases 0 (fun i ↦ (π⁻¹ i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private theorem embedPermSucc_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    embedPermSucc (π₁ * π₂) = embedPermSucc π₁ * embedPermSucc π₂ := by
  ext i
  cases i using Fin.cases <;> simp [embedPermSucc]

private theorem embedPermSucc_one {n : ℕ} : embedPermSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  cases i using Fin.cases <;> simp [embedPermSucc]

private theorem embedPermSucc_swap {n : ℕ} (a b : Fin n) :
    embedPermSucc (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [embedPermSucc, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm
      (Fin.succ_ne_zero b).symm]
  | succ j =>
    simp only [embedPermSucc, Equiv.coe_fn_mk, Fin.cases_succ]
    by_cases hja : j = a
    · subst hja; simp
    · by_cases hjb : j = b
      · subst hjb; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr hja) (Fin.succ_inj.ne.mpr hjb)]

private theorem embedPermSucc_prod {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    embedPermSucc l.prod = (l.map embedPermSucc).prod := by
  induction l with
  | nil => exact embedPermSucc_one
  | cons a l ih => simp [List.prod_cons, embedPermSucc_mul, ih]

private theorem embedPermSucc_injective {n : ℕ} :
    Function.Injective (embedPermSucc (n := n)) := by
  intro π₁ π₂ heq
  apply Equiv.ext
  intro i
  have h := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i.succ) heq
  simpa [embedPermSucc] using h

private theorem prod_sub_fin_eq_factorial :
    ∀ n : ℕ, ∏ i : Fin n, (n - i.val) = n.factorial
  | 0 => by simp
  | n + 1 => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
      prod_sub_fin_eq_factorial n, Nat.factorial_succ]

/-- Fisher–Yates bijection `(∀ i : Fin n, Fin (n - i)) ≃ Equiv.Perm (Fin n)`. -/
noncomputable def permOfFinSwapsEquiv (n : ℕ) :
    (∀ i : Fin n, Fin (n - i.val)) ≃ Equiv.Perm (Fin n) := by
  have hinj : ∀ m : ℕ, Function.Injective (permOfFinSwaps m) := by
    intro m
    induction m with
    | zero => intro r₁ r₂ _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro r₁ r₂ heq
      let tailOf (r : ∀ i : Fin (m + 1), Fin (m + 1 - i.val)) : ∀ i : Fin m, Fin (m - i.val) :=
        fun i ↦ (r i.succ).cast (by simp)
      have hdecomp (r : ∀ i : Fin (m + 1), Fin (m + 1 - i.val)) :
          permOfFinSwaps (m + 1) r =
            Equiv.swap (0 : Fin (m + 1)) ⟨(r 0).val, by have := (r 0).isLt; omega⟩ *
              embedPermSucc (permOfFinSwaps m (tailOf r)) := by
        unfold permOfFinSwaps
        rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, embedPermSucc_prod,
          List.map_map]
        congr 1
        · congr 1
          ext; simp
        · congr 1
          refine List.map_congr_left fun i _ ↦ ?_
          simp only [Function.comp_apply, embedPermSucc_swap, tailOf, Fin.val_cast]
          congr 1
          ext; simp; omega
      rw [hdecomp r₁, hdecomp r₂] at heq
      have h0 : r₁ 0 = r₂ 0 := by
        have hv := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0) heq
        simp only [Equiv.Perm.mul_apply, embedPermSucc, Equiv.coe_fn_mk, Fin.cases_zero,
          Equiv.swap_apply_left] at hv
        exact Fin.ext (congrArg Fin.val hv)
      have htail : embedPermSucc (permOfFinSwaps m (tailOf r₁)) =
          embedPermSucc (permOfFinSwaps m (tailOf r₂)) := by
        have hsw : Equiv.swap (0 : Fin (m + 1)) ⟨(r₁ 0).val, by have := (r₁ 0).isLt; omega⟩ =
            Equiv.swap (0 : Fin (m + 1)) ⟨(r₂ 0).val, by have := (r₂ 0).isLt; omega⟩ := by
          simp [h0]
        rw [hsw] at heq
        exact mul_left_cancel heq
      have hr' : tailOf r₁ = tailOf r₂ := ih (embedPermSucc_injective htail)
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j =>
        have hv := congrArg Fin.val (congrFun hr' j)
        simp only [tailOf, Fin.val_cast] at hv
        exact Fin.ext hv
  have hcard : Fintype.card (∀ i : Fin n, Fin (n - i.val)) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact prod_sub_fin_eq_factorial n
  exact Equiv.ofBijective (permOfFinSwaps n)
    ((Fintype.bijective_iff_injective_and_card (permOfFinSwaps n)).mpr ⟨hinj n, hcard⟩)

/-- `applyInvSwaps n rs v` equals `((permOfSwapList n rs)⁻¹ v).val`. -/
theorem applyInvSwaps_eq_permOfSwapList_symm (n : ℕ) (rs : List ℕ) (v : Fin n) :
    applyInvSwaps n rs v.val = ((permOfSwapList n rs)⁻¹ v).val := by
  have hfold : ∀ (l : List ℕ) (_hl : ∀ i ∈ l, i < n) (w : Fin n),
      l.foldl (fun cur i ↦ swapNat i (i + rs.getD i 0 % max 1 (n - i)) cur) w.val =
        (((l.map fun i ↦ swapPerm n i (i + rs.getD i 0 % max 1 (n - i))).prod)⁻¹ w).val := by
    intro l
    induction l with
    | nil => intro _ w; simp
    | cons i l ih =>
      intro hl w
      have hi : i < n := hl i List.mem_cons_self
      set j : ℕ := i + rs.getD i 0 % max 1 (n - i)
      have hj : j < n := by
        have hmax : max 1 (n - i) = n - i := Nat.max_eq_right (by omega)
        have hlt : rs.getD i 0 % max 1 (n - i) < n - i := by
          rw [hmax]; exact Nat.mod_lt _ (Nat.sub_pos_of_lt hi)
        omega
      let w' : Fin n := swapPerm n i j w
      have hw' : swapNat i j w.val = w'.val := by
        simp only [w', swapPerm, hi, hj, ↓reduceDIte, swapNat]
        by_cases h1 : w.val = i
        · have hw : w = ⟨i, hi⟩ := Fin.ext h1
          subst hw; simp
        · by_cases h2 : w.val = j
          · have hw : w = ⟨j, hj⟩ := Fin.ext h2
            subst hw; simp [h1]
          · have hne1 : w ≠ ⟨i, hi⟩ := fun h ↦ h1 (congrArg Fin.val h)
            have hne2 : w ≠ ⟨j, hj⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hinv_swap : (swapPerm n i j)⁻¹ = swapPerm n i j := by
        simp only [swapPerm, hi, hj, ↓reduceDIte, Equiv.Perm.inv_def, Equiv.symm_swap]
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, mul_inv_rev, Equiv.Perm.mul_apply,
        j, hinv_swap]
      change l.foldl _ (swapNat i j w.val) = _
      rw [hw']
      exact ih (fun x hx ↦ hl x (List.mem_cons_of_mem i hx)) w'
  exact hfold (List.range n) (fun i hi ↦ List.mem_range.mp hi) v

/-- `applyInvSwaps` is computable in polynomial time (unary vertex index, binary offset list). -/
theorem applyInvSwaps_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ applyInvSwaps p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encNat) encUnary)) encUnary := by
  unfold applyInvSwaps
  let hIn := encPair encUnary (encPair (encList encNat) encUnary)
  let hP := encPair encUnary (encList encNat)
  have hpar : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ (p.1, p.2.1)) hIn hP :=
    (ComputableInPolyTime.fst encUnary _).prod
      ((ComputableInPolyTime.fst (encList encNat) encUnary).comp (ComputableInPolyTime.snd _ _))
  have hlist : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ List.range p.1)
      hIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary _)
  have hinit : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ p.2.2) hIn encUnary :=
    (ComputableInPolyTime.snd (encList encNat) encUnary).comp (ComputableInPolyTime.snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦
        swapNat q.2 (q.2 + q.1.1.2.getD q.2 0 % max 1 (q.1.1.1 - q.2)) q.1.2)
      (encPair (encPair hP encUnary) encUnary) encUnary := by
    let hE := encPair (encPair hP encUnary) encUnary
    have hn : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.1) hE encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst hP encUnary).comp (ComputableInPolyTime.fst _ _))
    have hrs : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        hE (encList encNat) :=
      (ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst hP encUnary).comp (ComputableInPolyTime.fst _ _))
    have hcur : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.2) hE encUnary :=
      (ComputableInPolyTime.snd hP encUnary).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.2) hE encUnary :=
      ComputableInPolyTime.snd _ _
    have hri : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 0)
        hE encNat :=
      ComputableInPolyTime.listGetDWithInput hrs hi 0
    have hsub_u : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.1 - q.2)
        hE encUnary :=
      ComputableInPolyTime.unary_sub' hn hi
    have hmod_u : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ max 1 (q.1.1.1 - q.2))
        hE encUnary :=
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hsub_u).ite'
        hsub_u (ComputableInPolyTime.const 1) |>.of_enc_eq fun q ↦ by
          congr 1
          by_cases h : 1 ≤ q.1.1.1 - q.2
          · simp [h]
          · have h0 : q.1.1.1 - q.2 ≤ 1 := by omega
            simp [h, Nat.max_eq_left h0]
    have hrem_bin : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 0 % max 1 (q.1.1.1 - q.2)) hE encNat :=
      ComputableInPolyTime.binary_mod' hri (ComputableInPolyTime.unary_to_binary.comp hmod_u)
    have hrem_u : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 0 % max 1 (q.1.1.1 - q.2)) hE encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hrem_bin hmod_u fun q ↦
        (Nat.mod_lt _ (by omega : 0 < max 1 (q.1.1.1 - q.2))).le
    have hj : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.2 + q.1.1.2.getD q.2 0 % max 1 (q.1.1.1 - q.2))
        hE encUnary :=
      ComputableInPolyTime.unary_add' hi hrem_u
    unfold swapNat
    exact ((ComputableInPolyTime.unary_eq' hcur hi).ite' hj
      ((ComputableInPolyTime.unary_eq' hcur hj).ite' hi hcur)).of_enc_eq fun _ ↦ by simp
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (step := fun par cur i ↦
      swapNat i (i + par.2.getD i 0 % max 1 (par.1 - i)) cur)
    hpar hlist hinit hstep (B := fun p ↦ (hIn p).length + 1)
    (PolyBounded.self.add (.const 1)) fun p k _ ↦ ?_
  have hle : ∀ (l : List ℕ) (_hl : ∀ i ∈ l, i < p.1) (cur : ℕ),
      cur ≤ max p.1 p.2.2 →
      l.foldl (fun cur i ↦ swapNat i (i + p.2.1.getD i 0 % max 1 (p.1 - i)) cur) cur ≤
        max p.1 p.2.2 := by
    intro l
    induction l with
    | nil => intro _ cur hc; exact hc
    | cons i l ih =>
      intro hl cur hc
      have hi : i < p.1 := hl i List.mem_cons_self
      have hmax : max 1 (p.1 - i) = p.1 - i := Nat.max_eq_right (by omega)
      have hj : i + p.2.1.getD i 0 % max 1 (p.1 - i) < p.1 := by
        rw [hmax]
        have := Nat.mod_lt (p.2.1.getD i 0) (Nat.sub_pos_of_lt hi)
        omega
      refine ih (fun x hx ↦ hl x (List.mem_cons_of_mem i hx)) _ ?_
      dsimp only [swapNat]
      split_ifs <;> omega
  have htake : ∀ i ∈ (List.range p.1).take k, i < p.1 := fun i hi ↦
    List.mem_range.mp (List.mem_of_mem_take hi)
  have hcur_le := hle ((List.range p.1).take k) htake p.2.2 (le_max_right _ _)
  have h1 := length_le_encPair_left encUnary (encPair (encList encNat) encUnary) p
  have h2 := length_le_encPair_right encUnary (encPair (encList encNat) encUnary) p
  have h3 := length_le_encPair_right (encList encNat) encUnary p.2
  simp only [hIn, encUnary_apply, List.length_replicate] at h1 h2 h3 ⊢
  omega

/-- Deterministically permute a graph bitstring according to Fisher–Yates offsets `rs`. -/
@[expose] def applyPermSwapsBits (n : ℕ) (rs : List ℕ) (gBits : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      let u' := applyInvSwaps n rs u
      let v' := applyInvSwaps n rs v
      gBits.getD (u' * n + v') false

/-- `applyPermSwapsBits` is computable in polynomial time. -/
theorem applyPermSwapsBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List Bool ↦ applyPermSwapsBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encNat) encBits)) encBits := by
  unfold applyPermSwapsBits
  let encIn := encPair encUnary (encPair (encList encNat) encBits)
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.fst encUnary (encPair (encList encNat) encBits))) ?_
  let enc1 := encPair encIn encUnary
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair (encList encNat) encBits)).comp
        (ComputableInPolyTime.fst encIn encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  have hn : ComputableInPolyTime (fun r : ((ℕ × List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1)
      enc2 encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary))
  have hrs : ComputableInPolyTime (fun r : ((ℕ × List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.2.1)
      enc2 (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hg : ComputableInPolyTime (fun r : ((ℕ × List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.2.2)
      enc2 encBits :=
    (ComputableInPolyTime.snd (encList encNat) encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hu : ComputableInPolyTime (fun r : ((ℕ × List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.2)
      enc2 encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)
  have hv : ComputableInPolyTime (fun r : ((ℕ × List ℕ × List Bool) × ℕ) × ℕ ↦ r.2)
      enc2 encUnary :=
    ComputableInPolyTime.snd enc1 encUnary
  have hu' := applyInvSwaps_polyTime.comp (hn.prod (hrs.prod hu))
  have hv' := applyInvSwaps_polyTime.comp (hn.prod (hrs.prod hv))
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu' hn) hv'
  exact ComputableInPolyTime.bitsGetDWithInput hg hidx false

/-- On `encodeGraphBits n G`, `applyPermSwapsBits n rs` computes
`encodeGraphBits n (permuteGraph (permOfSwapList n rs) G)`. -/
theorem applyPermSwapsBits_encodeGraphBits (n : ℕ) (rs : List ℕ) (G : GraphBits n) :
    applyPermSwapsBits n rs (encodeGraphBits n G) =
      encodeGraphBits n (permuteGraph (permOfSwapList n rs) G) := by
  unfold applyPermSwapsBits
  refine flatMap_range_eq_encodeGraphBits n _ _ fun u v ↦ ?_
  set π := permOfSwapList n rs
  rw [applyInvSwaps_eq_permOfSwapList_symm n rs u, applyInvSwaps_eq_permOfSwapList_symm n rs v,
    encodeGraphBits_getD_fin G (π⁻¹ u) (π⁻¹ v), Equiv.Perm.inv_def]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp only [huv, ↓reduceDIte, permuteGraph_eq_comp, permuteEdge_eq_ite]
    by_cases h1 : π.symm u < π.symm v
    · simp [h1]
    · have h2 : π.symm v < π.symm u :=
        lt_of_le_of_ne (not_lt.mp h1) (π.symm.injective.ne huv.ne.symm)
      simp [h1, h2]
  · simp
  · have hnot : ¬ u < v := not_lt.mpr hvu.le
    simp only [hnot, hvu, ↓reduceDIte, permuteGraph_eq_comp, permuteEdge_eq_ite]
    by_cases h1 : π.symm v < π.symm u
    · have h2 : ¬ π.symm u < π.symm v := not_lt.mpr h1.le
      simp [h1, h2]
    · have h2 : π.symm u < π.symm v :=
        lt_of_le_of_ne (not_lt.mp h1) (π.symm.injective.ne hvu.ne.symm)
      simp [h1, h2]

/-- Sample `n` Fisher–Yates swap offsets using `w` random bits each. -/
@[expose] noncomputable def samplePermSwaps (n w : ℕ) : ProbComp (List ℕ) :=
  (List.range n).mapM fun i ↦ Cslib.ProbComp.sampleModNat w (n - i)

/-- `samplePermSwaps` is uniformly strict PPT. -/
theorem isPPTOn_samplePermSwaps :
    IsPPTOn (encPair encUnary encUnary) (encList encNat)
      (fun p : ℕ × ℕ ↦ samplePermSwaps p.1 p.2) := by
  unfold samplePermSwaps
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hprog : IsPPTOn (encPair (encPair encUnary encUnary) encUnary) encNat
      (fun q : (ℕ × ℕ) × ℕ ↦ Cslib.ProbComp.sampleModNat q.1.2 (q.1.1 - q.2)) := by
    have hw : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
    have hmod_u : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 - q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact isPPTOn_sampleModNat hw (ComputableInPolyTime.unary_to_binary.comp hmod_u)
  exact IsPPTOn.mapMWith hprog hlist

/-- Statistical distance between `permOfSwapList n` on `samplePermSwaps n w` and the uniform
distribution on `Equiv.Perm (Fin n)` is at most `n ^ 2 / 2 ^ w`. -/
theorem dist_eval_samplePermSwaps_le (n w : ℕ) :
    dist ((ProbComp.eval (samplePermSwaps n w)).map (permOfSwapList n))
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ≤ ((n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) := by
  -- Project each coordinate `i : Fin n` into the finite type `Fin (n + 1)` via `min · n`.
  let toFinN : ℕ → Fin (n + 1) := fun x ↦ ⟨min x n, by omega⟩
  let p : Fin n → PMF (Fin (n + 1)) := fun i ↦
    (ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val))).map toFinN
  let q : Fin n → PMF (Fin (n + 1)) := fun i ↦
    have : NeZero (n - i.val) := ⟨(Nat.sub_pos_of_lt i.isLt).ne'⟩
    (PMF.uniformOfFintype (Fin (n - i.val))).map fun k ↦ ⟨k.val, by have := k.isLt; omega⟩
  let permOfFinVec : (Fin n → Fin (n + 1)) → Equiv.Perm (Fin n) :=
    fun v ↦ permOfSwapList n (List.ofFn fun i : Fin n ↦ (v i).val)
  have hLHS : (ProbComp.eval (samplePermSwaps n w)).map (permOfSwapList n) =
      (Cslib.Probability.PMF.piFin p).map permOfFinVec := by
    rw [samplePermSwaps, Cslib.ProbComp.eval_mapM_range, PMF.map_comp,
      Cslib.Probability.PMF.piFin_map, PMF.map_comp]
    have hsup : ∀ v ∈ (Cslib.Probability.PMF.piFin
          (fun i : Fin n ↦ ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val)))).support,
        (permOfSwapList n ∘ List.ofFn) v = (permOfFinVec ∘ fun w i ↦ toFinN (w i)) v := by
      intro v hv
      rw [Cslib.Probability.PMF.mem_support_piFin_iff] at hv
      have hlt (i : Fin n) : v i < n := by
        have hi := hv i
        rw [Cslib.ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hi
        obtain ⟨x, _, hvi⟩ := hi
        have hmod := Nat.mod_lt x.val (Nat.sub_pos_of_lt i.isLt)
        omega
      simp only [Function.comp_apply, permOfFinVec, toFinN]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_ofFn]
      exact (Nat.min_eq_left (hlt ⟨j, by simpa using hj⟩).le).symm
    ext π
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : Cslib.Probability.PMF.piFin
        (fun i : Fin n ↦ ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val))) v = 0
    · simp [hv]
    · have hmem := (PMF.mem_support_iff _ _).mpr hv
      rw [hsup v hmem]
  have hcoord (i : Fin n) : dist (p i) (q i) ≤ (n : ℝ) / ((2 ^ w : ℕ) : ℝ) := by
    have : NeZero (n - i.val) := ⟨(Nat.sub_pos_of_lt i.isLt).ne'⟩
    have hz := Cslib.ProbComp.dist_map_natCast_eval_sampleModNat_le w (n - i.val)
    let liftZ : ZMod (n - i.val) → Fin (n + 1) :=
      fun z ↦ ⟨z.val, by have := z.val_lt; omega⟩
    have hp_eq : p i = ((ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val))).map
        (Nat.cast : ℕ → ZMod (n - i.val))).map liftZ := by
      rw [PMF.map_comp]
      ext k
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun a ↦ ?_
      by_cases ha : ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val)) a = 0
      · simp [ha]
      · have hmem : a ∈ (ProbComp.eval (Cslib.ProbComp.sampleModNat w (n - i.val))).support :=
          (PMF.mem_support_iff _ _).mpr ha
        rw [Cslib.ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hmem
        obtain ⟨x, _, rfl⟩ := hmem
        have hlt : x.val % (n - i.val) < n - i.val := Nat.mod_lt _ (Nat.sub_pos_of_lt i.isLt)
        have hval : liftZ (x.val % (n - i.val) : ZMod (n - i.val)) =
          toFinN (x.val % (n - i.val)) := by
          apply Fin.ext
          simp only [liftZ, toFinN, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.min_eq_left (by omega : x.val % (n - i.val) ≤ n)]
        simp only [Function.comp_apply, hval]
        congr 1
    have hq_eq : q i = (PMF.uniformOfFintype (ZMod (n - i.val))).map liftZ := by
      rw [← PMF.uniformOfFintype_map_equiv (ZMod.finEquiv (n - i.val)).toEquiv, PMF.map_comp]
      dsimp only [q]
      congr 1; funext k
      apply Fin.ext
      simp only [Function.comp_apply, liftZ, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        ZMod.val_finEquiv]
    rw [hp_eq, hq_eq]
    refine (Cslib.Probability.PMF.dist_map_le _ _ _).trans (hz.trans ?_)
    have hle : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
    have hpos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
    simpa [Nat.cast_pow] using div_le_div_of_nonneg_right hle hpos.le
  have hpi := dist_piFin_le p q
  have hsum : ∑ i : Fin n, dist (p i) (q i) ≤ ((n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) := by
    calc ∑ i : Fin n, dist (p i) (q i)
        ≤ ∑ _i : Fin n, (n : ℝ) / ((2 ^ w : ℕ) : ℝ) := sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * ((n : ℝ) / ((2 ^ w : ℕ) : ℝ)) := by simp
      _ = ((n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) := by ring
  have hq_unif : (Cslib.Probability.PMF.piFin q).map permOfFinVec =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
    have : Nonempty (∀ i : Fin n, Fin (n - i.val)) :=
      ⟨fun i ↦ ⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩
    let pack : (∀ i : Fin n, Fin (n - i.val)) → (Fin n → Fin (n + 1)) :=
      fun r i ↦ ⟨(r i).val, by have := (r i).isLt; omega⟩
    have hq_eq : Cslib.Probability.PMF.piFin q =
        (PMF.uniformOfFintype (∀ i : Fin n, Fin (n - i.val))).map pack := by
      ext v
      rw [Cslib.Probability.PMF.piFin_apply, PMF.map_apply, tsum_fintype]
      by_cases hv : ∀ i : Fin n, (v i).val < n - i.val
      · let r₀ : ∀ i : Fin n, Fin (n - i.val) := fun i ↦ ⟨(v i).val, hv i⟩
        rw [Finset.sum_eq_single r₀]
        · have hpack : pack r₀ = v := funext fun i ↦ Fin.ext rfl
          simp only [hpack, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_pi,
            Fintype.card_fin, Nat.cast_prod]
          have hqi (i : Fin n) : q i (v i) = ((n - i.val : ℕ) : ℝ≥0∞)⁻¹ := by
            have : NeZero (n - i.val) := ⟨(Nat.sub_pos_of_lt i.isLt).ne'⟩
            simp only [q, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
            rw [Finset.sum_eq_single (r₀ i)]
            · have hvi : v i = ⟨(r₀ i).val, by have := (r₀ i).isLt; omega⟩ := Fin.ext rfl
              simp [hvi]
            · intro x _ hx
              have : v i ≠ ⟨x.val, by have := x.isLt; omega⟩ := fun h ↦
                hx (Fin.ext (congrArg Fin.val h).symm)
              simp [this]
            · intro h'; exact False.elim (h' (mem_univ _))
          refine ENNReal.eq_inv_of_mul_eq_one_left ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [hqi i, ENNReal.inv_mul_cancel
            (by exact_mod_cast (Nat.sub_pos_of_lt i.isLt).ne') (ENNReal.natCast_ne_top _)]
        · intro r _ hr
          have : v ≠ pack r := fun heq ↦
            hr (funext fun i ↦ Fin.ext (congrArg Fin.val (congrFun heq i)).symm)
          simp [this]
        · intro h'; exact False.elim (h' (mem_univ _))
      · push Not at hv
        obtain ⟨i₀, hi₀⟩ := hv
        have hLHS0 : q i₀ (v i₀) = 0 := by
          have : NeZero (n - i₀.val) := ⟨(Nat.sub_pos_of_lt i₀.isLt).ne'⟩
          simp only [q, PMF.map_apply, tsum_fintype]
          refine sum_eq_zero fun x _ ↦ ?_
          have hne : v i₀ ≠ ⟨x.val, by have := x.isLt; omega⟩ := fun h ↦ by
            have hval : (v i₀).val = x.val := congrArg Fin.val h
            have hxlt := x.isLt
            omega
          simp [hne]
        rw [prod_eq_zero (mem_univ i₀) hLHS0]
        symm
        refine sum_eq_zero fun r _ ↦ ?_
        have hne : v ≠ pack r := fun heq ↦ by
          have hval : (v i₀).val = (r i₀).val := congrArg Fin.val (congrFun heq i₀)
          have hrlt := (r i₀).isLt
          omega
        simp [hne]
    rw [hq_eq, PMF.map_comp]
    have hcomp : permOfFinVec ∘ pack = permOfFinSwapsEquiv n := by
      funext r
      simp only [Function.comp_apply, permOfFinVec, permOfSwapList, permOfFinSwapsEquiv,
        Equiv.ofBijective_apply, permOfFinSwaps]
      have hrange : List.range n = (List.finRange n).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hrange, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      have hget : (List.ofFn fun k : Fin n ↦ (pack r k).val).getD i.val 0 = (r i).val := by
        simp [List.getD_eq_getElem?_getD, i.isLt, pack]
      have hmax : max 1 (n - i.val) = n - i.val := Nat.max_eq_right (by omega)
      have hmod : (r i).val % max 1 (n - i.val) = (r i).val := by
        rw [hmax]; exact Nat.mod_eq_of_lt (r i).isLt
      have hj : i.val + (r i).val < n := by have := (r i).isLt; omega
      simp only [Function.comp_apply, hget, hmod, swapPerm, i.isLt, hj, ↓reduceDIte]
    rw [hcomp, PMF.uniformOfFintype_map_equiv (permOfFinSwapsEquiv n)]
  rw [hLHS, ← hq_unif]
  exact (Cslib.Probability.PMF.dist_map_le _ _ _).trans (hpi.trans hsum)

/-- Deterministically combine `gBits` and fresh `rBits` according to retention vector `zBits`. -/
@[expose] def vertexResampleBits (n : ℕ) (zBits gBits rBits : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      if zBits.getD u false && zBits.getD v false then gBits.getD (u * n + v) false
      else rBits.getD (u * n + v) false

/-- `vertexResampleBits` is computable in polynomial time. -/
theorem vertexResampleBits_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool ↦
        vertexResampleBits p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits := by
  unfold vertexResampleBits
  let encIn := encPair encUnary (encPair encBits (encPair encBits encBits))
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.fst encUnary (encPair encBits (encPair encBits encBits)))) ?_
  let enc1 := encPair encIn encUnary
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits (encPair encBits encBits))).comp
        (ComputableInPolyTime.fst encIn encUnary))) ?_
  let enc2 := encPair enc1 encUnary
  have hn : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.1) enc2 encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary))
  have hz : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2.1) enc2 encBits :=
    (ComputableInPolyTime.fst encBits _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)))
  have hg : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2.2.1) enc2 encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encBits _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst enc1 encUnary))))
  have hr : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2.2.2) enc2 encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBits _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst enc1 encUnary))))
  have hu : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.1.2) enc2 encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)
  have hv : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × List Bool) × ℕ) × ℕ ↦ r.2) enc2 encUnary :=
    ComputableInPolyTime.snd enc1 encUnary
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu hn) hv
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bitsGetDWithInput hz hu false)
    (ComputableInPolyTime.bitsGetDWithInput hz hv false)
  exact hcond.ite' (ComputableInPolyTime.bitsGetDWithInput hg hidx false)
    (ComputableInPolyTime.bitsGetDWithInput hr hidx false)

/-- On valid encodings, `vertexResampleBits` matches the semantic vertex-resampling step. -/
theorem vertexResampleBits_encodeGraphBits (n : ℕ) (z : Fin n → Bool) (G R : GraphBits n) :
    vertexResampleBits n (List.ofFn z) (encodeGraphBits n G) (encodeGraphBits n R) =
      encodeGraphBits n (fun e ↦ if z e.1.1 && z e.1.2 then G e else R e) := by
  unfold vertexResampleBits
  refine flatMap_range_eq_encodeGraphBits n _ _ fun u v ↦ ?_
  have hgetZ (w : Fin n) : (List.ofFn z).getD w.val false = z w := by
    simp [List.getD_eq_getElem?_getD, w.isLt]
  rw [hgetZ u, hgetZ v, encodeGraphBits_getD_fin G u v, encodeGraphBits_getD_fin R u v]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp [huv]
  · simp
  · have hnot : ¬ u < v := not_lt.mpr hvu.le
    simp [hnot, hvu, Bool.and_comm]

/-- Uniform strict PPT implementation of the Permuted Vertex Resampling Markov chain
$M^{\mathrm{sym}}_p$, using numerator oracle `num n w` and bit-precision schedule `wFn n`. -/
@[expose] noncomputable def pptPermutedVertexResample (num : ℕ → ℕ → ℕ) (wFn : ℕ → ℕ)
    (n : ℕ) (gBits : List Bool) : ProbComp (List Bool) := do
  let w := wFn n
  let z ← sampleApproxBernoulliVec n w (num n w)
  let r ← sampleErdosRenyiBits n
  let h := vertexResampleBits n z gBits r
  let rs ← samplePermSwaps n w
  return applyPermSwapsBits n rs h

/-- Bind characterization of `pptPermutedVertexResample`. -/
theorem pptPermutedVertexResample_eq_bind (num : ℕ → ℕ → ℕ) (wFn : ℕ → ℕ)
    (n : ℕ) (gBits : List Bool) :
    pptPermutedVertexResample num wFn n gBits =
      (do
        let w := wFn n
        let z ← sampleApproxBernoulliVec n w (num n w)
        let r ← sampleErdosRenyiBits n
        let h := vertexResampleBits n z gBits r
        let rs ← samplePermSwaps n w
        return applyPermSwapsBits n rs h) :=
  rfl

/-- `pptPermutedVertexResample` is uniformly strict PPT whenever `wFn` and `num` are. -/
theorem isPPTOn_pptPermutedVertexResample {num : ℕ → ℕ → ℕ} {wFn : ℕ → ℕ}
    (hwFn : ComputableInPolyTime wFn encUnary encUnary)
    (hnum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ num p.1 p.2)
      (encPair encUnary encUnary) encNat) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool ↦ pptPermutedVertexResample num wFn p.1 p.2) := by
  unfold pptPermutedVertexResample
  have h1 : IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool ↦ sampleApproxBernoulliVec p.1 (wFn p.1) (num p.1 (wFn p.1))) := by
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1)
        (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
    have hw : ComputableInPolyTime (fun p : ℕ × List Bool ↦ wFn p.1)
        (encPair encUnary encBits) encUnary := hwFn.comp hn
    have hnm : ComputableInPolyTime (fun p : ℕ × List Bool ↦ num p.1 (wFn p.1))
        (encPair encUnary encBits) encNat := hnum.comp (hn.prod hw)
    exact isPPTOn_sampleApproxBernoulliVec.preprocess (hn.prod (hw.prod hnm))
  refine h1.bind_with ?_
  have h2 : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun q : (ℕ × List Bool) × List Bool ↦ sampleErdosRenyiBits q.1.1) :=
    isPPTOn_sampleErdosRenyiBits.preprocess
      ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _))
  refine h2.bind_with ?_
  let hE3 := encPair (encPair (encPair encUnary encBits) encBits) encBits
  have h3 : IsPPTOn hE3 (encList encNat)
      (fun s : ((ℕ × List Bool) × List Bool) × List Bool ↦ samplePermSwaps s.1.1.1 (wFn s.1.1.1))
        := by
    have hn : ComputableInPolyTime (fun s : ((ℕ × List Bool) × List Bool) × List Bool ↦ s.1.1.1)
        hE3 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact isPPTOn_samplePermSwaps.preprocess (hn.prod (hwFn.comp hn))
  have hpost : ComputableInPolyTime
      (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦
        applyPermSwapsBits t.1.1.1.1 t.2
          (vertexResampleBits t.1.1.1.1 t.1.1.2 t.1.1.1.2 t.1.2))
      (encPair hE3 (encList encNat)) encBits := by
    let hE4 := encPair hE3 (encList encNat)
    have hn : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦ t.1.1.1.1) hE4 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hg : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦ t.1.1.1.2) hE4 encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hz : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦ t.1.1.2) hE4 encBits :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hr : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦ t.1.2) hE4 encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hrs : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List ℕ ↦ t.2) hE4 (encList encNat) :=
      ComputableInPolyTime.snd _ _
    have hh := vertexResampleBits_polyTime.comp (hn.prod (hz.prod (hg.prod hr)))
    exact applyPermSwapsBits_polyTime.comp (hn.prod (hrs.prod hh))
  simpa only [bind_pure_comp] using h3.map_with hpost

/-- Commutativity of `permuteChain` and `vertexResample` at the level of transition PMFs. -/
theorem permutedVertexResample_step_eq (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : GraphBits n) :
    (permutedVertexResample n p hp0 hp1).step G =
      ((vertexResample n p hp0 hp1).step G).bind fun H ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π H := by
  classical
  ext H₀
  have hcomm := noiseOp_permuteChain_comm_vertexResample n hp0 hp1
    (fun H ↦ if H = H₀ then (1 : ℝ) else 0)
  have hG := congrFun hcomm G
  have hstep_val (M : MarkovChain (GraphBits n)) :
      noiseOp M (fun H ↦ if H = H₀ then (1 : ℝ) else 0) G = (M.step G H₀).toReal := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, Finset.sum_eq_single H₀]
    · simp
    · intro H _ hH; simp [hH]
    · intro hm; exact False.elim (hm (mem_univ H₀))
  have hL : noiseOp (permuteChain n)
        (noiseOp (vertexResample n p hp0 hp1) (fun H ↦ if H = H₀ then (1 : ℝ) else 0)) G =
      ((permutedVertexResample n p hp0 hp1).step G H₀).toReal := by
    rw [← noiseOp_mul, ← permutedVertexResample_eq_mul, hstep_val]
  have hR : noiseOp (vertexResample n p hp0 hp1)
        (noiseOp (permuteChain n) (fun H ↦ if H = H₀ then (1 : ℝ) else 0)) G =
      (((vertexResample n p hp0 hp1 * permuteChain n).step G) H₀).toReal := by
    rw [← noiseOp_mul, hstep_val]
  rw [hL, hR] at hG
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hG

/-- Distributional accuracy of `pptPermutedVertexResample`: on any encoded graph
`encodeGraphBits n G`, its output is the encoding of a graph distribution `μ` within TV distance
`(n + n ^ 2) / 2 ^ (wFn n)` of `(permutedVertexResample n p).step G`. -/
theorem eval_pptPermutedVertexResample_approx (num : ℕ → ℕ → ℕ) (wFn : ℕ → ℕ) (n : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (happrox : |((min (2 ^ wFn n) (num n (wFn n)) : ℕ) : ℝ) / ((2 ^ wFn n : ℕ) : ℝ) - p| ≤
      1 / ((2 ^ wFn n : ℕ) : ℝ)) (G : GraphBits n) :
    ∃ μ : PMF (GraphBits n),
      ProbComp.eval (pptPermutedVertexResample num wFn n (encodeGraphBits n G)) =
        μ.map (encodeGraphBits n) ∧
      dist μ ((permutedVertexResample n p hp0 hp1).step G) ≤
        ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ) := by
  set w := wFn n
  obtain ⟨hp'0, hp'1, hvec⟩ := eval_sampleApproxBernoulliVec n w (num n w)
  set p' : ℝ := ((min (2 ^ w) (num n w) : ℕ) : ℝ) / ((2 ^ w : ℕ) : ℝ)
  let πLaw : PMF (Equiv.Perm (Fin n)) :=
    (ProbComp.eval (samplePermSwaps n w)).map (permOfSwapList n)
  let μ : PMF (GraphBits n) :=
    ((vertexResample n p' hp'0 hp'1).step G).bind fun H ↦ πLaw.map fun π ↦ permuteGraph π H
  refine ⟨μ, ?_, ?_⟩
  · -- Exact equality `eval = μ.map (encodeGraphBits n)`.
    unfold pptPermutedVertexResample
    change ProbComp.eval (do
        let z ← sampleApproxBernoulliVec n w (num n w)
        let r ← sampleErdosRenyiBits n
        let rs ← samplePermSwaps n w
        return applyPermSwapsBits n rs (vertexResampleBits n z (encodeGraphBits n G) r)) = _
    rw [ProbComp.eval_bind, hvec, PMF.bind_map]
    simp only [μ, vertexResample_step_eq, πLaw, PMF.map_bind, PMF.bind_bind]
    congr 1; funext z
    simp only [Function.comp_apply, ProbComp.eval_bind, eval_sampleErdosRenyiBits, PMF.bind_map]
    congr 1; funext R
    simp only [Function.comp_apply, ProbComp.eval_pure,
      vertexResampleBits_encodeGraphBits, PMF.map_comp]
    change ((ProbComp.eval (samplePermSwaps n w)).map fun rs ↦
        applyPermSwapsBits n rs
          (encodeGraphBits n fun e ↦ if z e.1.1 && z e.1.2 then G e else R e)) =
      ((ProbComp.eval (samplePermSwaps n w)).map fun rs ↦
        encodeGraphBits n (permuteGraph (permOfSwapList n rs)
          fun e ↦ if z e.1.1 && z e.1.2 then G e else R e))
    congr 1; funext rs
    exact applyPermSwapsBits_encodeGraphBits n rs _
  · -- TV distance bound `≤ n / 2 ^ w + n ^ 2 / 2 ^ w`.
    rw [permutedVertexResample_step_eq n hp0 hp1 G]
    have htri := dist_triangle μ
      (((vertexResample n p hp0 hp1).step G).bind fun H ↦ πLaw.map fun π ↦ permuteGraph π H)
      (((vertexResample n p hp0 hp1).step G).bind fun H ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π H)
    have h1 : dist μ
          (((vertexResample n p hp0 hp1).step G).bind fun H ↦ πLaw.map fun π ↦ permuteGraph π H) ≤
        (n : ℝ) / ((2 ^ w : ℕ) : ℝ) := by
      refine (Cslib.Probability.PMF.dist_bind_le _ _ _).trans ?_
      change dist ((bernoulliPi n p' hp'0 hp'1).bind _) ((bernoulliPi n p hp0 hp1).bind _) ≤ _
      refine (Cslib.Probability.PMF.dist_bind_le _ _ _).trans ?_
      refine (dist_bernoulliPi_le n hp'0 hp'1 hp0 hp1).trans ?_
      have := mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg n)
      rwa [mul_one_div] at this
    have h2 : dist
          (((vertexResample n p hp0 hp1).step G).bind fun H ↦ πLaw.map fun π ↦ permuteGraph π H)
          (((vertexResample n p hp0 hp1).step G).bind fun H ↦
            (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π H) ≤
        ((n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) :=
      dist_bind_right_le _ _ _ fun H ↦
        (Cslib.Probability.PMF.dist_map_le _ _ _).trans (dist_eval_samplePermSwaps_le n w)
    have hadd : (n : ℝ) / ((2 ^ w : ℕ) : ℝ) + ((n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) =
        ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ w : ℕ) : ℝ) := by ring
    linarith

end FisherYatesAndVertexResampling

end Papers.arxiv_2505_01990
