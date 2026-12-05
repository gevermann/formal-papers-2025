module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.FourRussians

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.AdditiveFFT
import Papers.arxiv_2512_01276.TrinomialMul

/-!
# Fast Explicit `d`-Wise Independent PRGs and LFSR Circuits (`arXiv:2512.01276`)

This module formalizes `Fact fact:explicit prgs for rvs` (`Prelims.tex:116-120`) with explicit
`O(t n log^2 t)` Boolean circuit size via Baby-Step Giant-Step + Cantor Additive FFT + Method of
Four Russians, together with the linear-size LFSR pairwise-independent generator used in
`prop:imp2` (`online.tex:447-487`):

- `synthesis_trinomialPolyEval_bsgs`: evaluating a fixed degree-`< d` polynomial over
  `TrinomialField k` (`N = 2 * 3^k`) in `O(√d * N * log^4 N + N * d * log^2 N / log d)` De Morgan
  gates.
- `exists_explicit_dwise_biased_prg`: explicit `d`-wise independent `2^{-r}`-biased subset PRG
  with `O(t n log^2 t)` membership circuit size for `d ≤ c * t * log(t + 2)` and `n ≤ t`.
- `exists_explicit_dwise_tuple_prg`: explicit `d`-wise independent marginally uniform tuple PRG
  with `O(t n log^2 t)` sampling circuit size for `d ≤ c * t * log(t + 2)` and `n ≤ t`.
- `exists_lfsr_pairwise_independent`: linear-size (`≤ 4 * N` gates) LFSR transition circuit
  generating `m ≤ 2^N - 1` pairwise-independent marginally uniform `N`-bit strings.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability Polynomial
open scoped BigOperators

/-! ### Baby-Step Giant-Step + Additive FFT + Four Russians for Polynomial Evaluation -/

/-- Lift an element `a : TrinomialField k` to its representative polynomial in `(ZMod 2)[X]` of
degree `< 2 * 3^k`. -/
private noncomputable def tfLiftPoly {k : ℕ} (a : TrinomialField k) : (ZMod 2)[X] :=
  ∑ i : Fin (2 * 3 ^ k), C (bitEquiv.symm (TrinomialField.equivBits k a i)) * X ^ (i : ℕ)

private theorem mk_tfLiftPoly {k : ℕ} (a : TrinomialField k) :
    AdjoinRoot.mk (trinomial k) (tfLiftPoly a) = a := by
  simp only [tfLiftPoly, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hdecomp := (TrinomialField.equivBits_symm_apply k (TrinomialField.equivBits k a)).symm
  rw [(TrinomialField.equivBits k).symm_apply_apply] at hdecomp
  conv_rhs => rw [← hdecomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TrinomialField.basis_apply, Algebra.smul_def]; rfl

private theorem coeff_tfLiftPoly_eq_zero {k : ℕ} (a : TrinomialField k) {t : ℕ}
    (ht : 2 * 3 ^ k ≤ t) : (tfLiftPoly a).coeff t = 0 := by
  simp only [tfLiftPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]

/-- Synthesize a fixed degree-`< d` polynomial `x ↦ ∑_{j < d} a j * x^j` over `TrinomialField k`
(`N = 2 * 3^k`) from the bits of `x`, using Baby-Step Giant-Step (`q = Nat.sqrt d + 1`), Cantor
Additive FFT on `V_b ⊆ TrinomialField m` (`4 * 3^k ≤ 2^b`, `b ≤ 2 * 3^m`), and Method of Four
Russians with block size `w ≥ 1`. -/
theorem synthesis_trinomialPolyEval_bsgs {N_in k m b d w : ℕ}
    (h2N : 4 * 3 ^ k ≤ 2 ^ b) (hb : b ≤ 2 * 3 ^ m) (hd : 1 ≤ d) (hw : 1 ≤ w)
    {s : Set (BooleanFunction N_in)} (a : Fin d → TrinomialField k)
    (xFn : BitString N_in → TrinomialField k) (hx : tfBitSet xFn ⊆ s) :
    let N := 2 * 3 ^ k
    let b' := 2 * 3 ^ m
    let q := Nat.sqrt d + 1
    let P := q * b'
    let B := (P + w - 1) / w
    let mulCost := 2 ^ b * (3 * b * (b + 2) * (b' * (4 * b' + 5) + 1) + 25 * b' ^ 2) + 16 * N + 1
    let fftCost := b * (b + 2) * 2 ^ b * (b' * (4 * b' + 5) + 1)
    let frCost := B * (4 * 2 ^ w + 1) + P * (4 * B + 1)
    Synthesis Boolean.interpretation s
      (tfBitSet fun x => ∑ j : Fin d, a j * (xFn x) ^ (j : ℕ))
      (3 * q * mulCost + 2 * q * fftCost + 2 ^ b * frCost + 21 * q * N + 3) := by
  classical
  intro N b' q P B mulCost fftCost frCost
  have hqq : d ≤ q * q := by
    have hlt := Nat.lt_succ_sqrt d
    dsimp only [q]
    nlinarith
  -- Pad coefficients `a` to `Fin q × Fin q`.
  let aPad (r t : Fin q) : TrinomialField k :=
    if h : r.1 * q + t.1 < d then a ⟨r.1 * q + t.1, h⟩ else 0
  -- Constants `0` and `1` in `TrinomialField k` (and `false` bit): `2` gates.
  have hconsts : Synthesis Boolean.interpretation s
      (({fun _ => false} ∪ {fun _ => true}) : Set (BooleanFunction N_in)) 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  set s0 := s ∪ ({fun _ => false} ∪ {fun _ => true})
  have htf0 : tfBitSet (fun _ : BitString N_in => (0 : TrinomialField k)) ⊆ s0 := by
    rintro _ hmem
    obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hmem
    exact Or.inr (Or.inl (by funext _; simp [tfBit_apply]; rfl))
  have htf1 : tfBitSet (fun _ : BitString N_in => (1 : TrinomialField k)) ⊆ s0 := by
    rintro _ hmem
    obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hmem
    have h1 : (1 : TrinomialField k) = TrinomialField.basis k ⟨0, by positivity⟩ := by
      rw [TrinomialField.basis_apply, pow_zero]
    by_cases hr0 : r.1 = 0
    · have hreq : r = ⟨0, by positivity⟩ := Fin.ext hr0
      subst hreq
      exact Or.inr (Or.inr (by
        funext _; simp [tfBit_apply, h1, TrinomialField.equivBits_apply]; rfl))
    · have hrne : (⟨0, by positivity⟩ : Fin (2 * 3 ^ k)) ≠ r :=
        fun h => hr0 (congrArg Fin.val h.symm)
      exact Or.inr (Or.inl (by
        funext _
        rw [tfBit_apply, h1, TrinomialField.equivBits_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hrne.symm]; rfl))
  -- Step 1: Compute baby steps `X_t = x^t` (`t ≤ q`) and giant steps `Y_r = (x^q)^r` (`r < q`).
  have hbaby : ∀ l : ℕ, Synthesis Boolean.interpretation s0
      (⋃ t : Fin (l + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) (l * mulCost) := by
    intro l
    induction l with
    | zero =>
      have hsub : (⋃ t : Fin 1, tfBitSet fun x => (xFn x) ^ (t : ℕ)) ⊆ s0 := by
        rintro g hg; obtain ⟨t, hg⟩ := Set.mem_iUnion.mp hg
        have : t = 0 := Subsingleton.elim t 0
        subst this
        simp only [Fin.val_zero, pow_zero] at hg
        exact htf1 hg
      simpa using Synthesis.of_subset hsub
    | succ l ihl =>
      have hmul := synthesis_trinomialField_mul_fast h2N hb
        (s := s0 ∪ ⋃ t : Fin (l + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ))
        (fun x => (xFn x) ^ l) xFn
        (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨Fin.last l, h⟩))
        (fun _ h => Or.inl (Or.inl (hx h)))
      have hstep := ihl.comp hmul
      refine hstep.mono Set.Subset.rfl ?_ (le_of_eq (by dsimp only [mulCost, b', N]; ring))
      rintro g hg
      obtain ⟨t, hg⟩ := Set.mem_iUnion.mp hg
      refine Fin.lastCases (motive := fun t => g ∈ tfBitSet (fun x => (xFn x) ^ (t : ℕ)) → _)
        (fun hg => Or.inr (by simpa only [Fin.val_last, pow_succ] using hg))
        (fun t' hg => Or.inl (Set.mem_iUnion.mpr ⟨t', by simpa only [Fin.val_castSucc] using hg⟩))
        t hg
  have hX_all := hbaby q
  set sX := s0 ∪ ⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)
  -- Giant steps `Y_r = ((xFn x) ^ q) ^ r` for `r < q` (`(q - 1) * mulCost ≤ q * mulCost`).
  have hgiant : ∀ l : ℕ, Synthesis Boolean.interpretation sX
      (⋃ r : Fin (l + 1), tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ)) (l * mulCost) := by
    intro l
    induction l with
    | zero =>
      have hsub : (⋃ r : Fin 1, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ)) ⊆ sX := by
        rintro g hg; obtain ⟨r, hg⟩ := Set.mem_iUnion.mp hg
        have : r = 0 := Subsingleton.elim r 0
        subst this
        simp only [Fin.val_zero, pow_zero] at hg
        exact Or.inl (htf1 hg)
      simpa using Synthesis.of_subset hsub
    | succ l ihl =>
      have hmul := synthesis_trinomialField_mul_fast h2N hb
        (s := sX ∪ ⋃ r : Fin (l + 1), tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ))
        (fun x => ((xFn x) ^ q) ^ l) (fun x => (xFn x) ^ q)
        (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨Fin.last l, h⟩))
        (fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨Fin.last q, h⟩)))
      have hstep := ihl.comp hmul
      refine hstep.mono Set.Subset.rfl ?_ (le_of_eq (by dsimp only [mulCost, b', N]; ring))
      rintro g hg
      obtain ⟨r, hg⟩ := Set.mem_iUnion.mp hg
      refine Fin.lastCases (motive := fun r => g ∈ tfBitSet (fun x => ((xFn x) ^ q) ^ (r : ℕ)) → _)
        (fun hg => Or.inr (by simpa only [Fin.val_last, pow_succ] using hg))
        (fun r' hg => Or.inl (Set.mem_iUnion.mpr ⟨r', by simpa only [Fin.val_castSucc] using hg⟩))
        r hg
  have hY_all : Synthesis Boolean.interpretation sX
      (⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ)) (q * mulCost) := by
    have h := hgiant (q - 1)
    refine h.mono Set.Subset.rfl ?_ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    rintro g hg; obtain ⟨r, hg⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨⟨r.1, by dsimp only [q] at r ⊢; omega⟩, hg⟩
  have hstep1 := hconsts.comp (hX_all.comp hY_all)
  set s1 := s ∪ (({fun _ => false} ∪ {fun _ => true}) ∪
    ((⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) ∪
      ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ)))
  -- Step 2: Forward Additive FFT of each baby step `X_t` (`t : Fin q`) on `V_b`.
  let xVec (t : Fin q) (i : Fin (2 ^ b)) (x : BitString N_in) : TrinomialField m :=
    if h : i.1 < N then bitToTF m (tfBit (fun y => (xFn y) ^ (t : ℕ)) ⟨i.1, h⟩ x) else 0
  let xEval (t : Fin q) (v : BitString b) (x : BitString N_in) : TrinomialField m :=
    (polyOfVec fun i => xVec t i x).eval (0 + subspacePt hb le_rfl v)
  have hfft_X : Synthesis Boolean.interpretation s1
      (⋃ t : Fin q, ⋃ v : BitString b, tfBitSet (xEval t v)) (q * fftCost) := by
    have h := Synthesis.iUnion (fun t : Fin q => ⋃ v : BitString b, tfBitSet (xEval t v))
      (fun _ => fftCost) fun t =>
      synthesis_additiveFFT hb le_rfl (0 : TrinomialField m) (s := s1) (xVec t) fun i _ hmem => by
        obtain ⟨r, hr⟩ := mem_tfBitSet.mp hmem
        rw [← hr]
        by_cases hlt : i.1 < N
        · by_cases hr0 : r.1 = 0
          · have heq : tfBit (xVec t i) r = tfBit (fun y => (xFn y) ^ (t : ℕ)) ⟨i.1, hlt⟩ := by
              funext x; rw [tfBit_apply]; dsimp only [xVec]
              rw [dite_eq_left hlt, equivBits_bitToTF]; simp [hr0]
            rw [heq]
            exact Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr
              ⟨t.castSucc, mem_tfBitSet.mpr ⟨⟨i.1, hlt⟩, rfl⟩⟩)))
          · have heq : tfBit (xVec t i) r = fun _ => false := by
              funext x; rw [tfBit_apply]; dsimp only [xVec]
              rw [dite_eq_left hlt, equivBits_bitToTF]; simp [hr0]
            rw [heq]; exact Or.inr (Or.inl (Or.inl rfl))
        · have heq : tfBit (xVec t i) r = fun _ => false := by
            funext x; simp [tfBit_apply, xVec, hlt]; rfl
          rw [heq]; exact Or.inr (Or.inl (Or.inl rfl))
    simpa using h
  -- Step 3: At each `v : BitString b`, apply Method of Four Russians to compute
  -- `L_eval r v x = ∑_{t < q} A_{r,t}(α_v) * xEval t v x`.
  let ι : (ZMod 2) →+* TrinomialField m := algebraMap (ZMod 2) (TrinomialField m)
  let cMat (v : BitString b) (r t : Fin q) : TrinomialField m :=
    ((tfLiftPoly (aPad r t)).map ι).eval (subspacePt hb le_rfl v)
  let lEval (r : Fin q) (v : BitString b) (x : BitString N_in) : TrinomialField m :=
    ∑ t : Fin q, cMat v r t * xEval t v x
  have hstep2 := hstep1.comp hfft_X
  set s2 := s ∪ ((({fun _ => false} ∪ {fun _ => true}) ∪
    ((⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) ∪
      ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ))) ∪
    ⋃ t : Fin q, ⋃ v : BitString b, tfBitSet (xEval t v))
  have hFR_all : Synthesis Boolean.interpretation s2
      (⋃ v : BitString b, ⋃ r : Fin q, tfBitSet (lEval r v)) (2 ^ b * frCost) := by
    have h := Synthesis.iUnion (fun v : BitString b => ⋃ r : Fin q, tfBitSet (lEval r v))
      (fun _ => frCost) fun v => by
      -- Flatten `Fin q × Fin b'` via `finProdFinEquiv : Fin q × Fin b' ≃ Fin P`.
      let inBits (idx : Fin P) : BooleanFunction N_in :=
        let p := finProdFinEquiv.symm idx
        tfBit (xEval p.1 v) p.2
      let M (outIdx inIdx : Fin P) : Bool :=
        let o := finProdFinEquiv.symm outIdx
        let i := finProdFinEquiv.symm inIdx
        TrinomialField.equivBits m (cMat v o.1 i.1 * TrinomialField.basis m i.2) o.2
      have hfr := synthesis_linearMap_fourRussians hw (s := s2) inBits
        (fun idx => Or.inr (Or.inr (Set.mem_iUnion.mpr
          ⟨(finProdFinEquiv.symm idx).1,
            Set.mem_iUnion.mpr ⟨v, mem_tfBitSet.mpr ⟨_, rfl⟩⟩⟩))) M
      refine hfr.mono Set.Subset.rfl ?_ le_rfl
      rintro g hg
      obtain ⟨r, hg⟩ := Set.mem_iUnion.mp hg
      obtain ⟨j, rfl⟩ := mem_tfBitSet.mp hg
      refine ⟨finProdFinEquiv (r, j), funext fun x => ?_⟩
      simp only [tfBit_apply, lEval, map_sum, Finset.sum_apply]
      rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdecomp : xEval t v x =
          ∑ u : Fin b', bitEquiv.symm (tfBit (xEval t v) u x) • TrinomialField.basis m u := by
        simpa [tfBit_apply] using
          TrinomialField.equivBits_symm_apply m (TrinomialField.equivBits m (xEval t v x))
      have hmul : cMat v r t * xEval t v x =
          ∑ u : Fin b', bitEquiv.symm (tfBit (xEval t v) u x) •
            (cMat v r t * TrinomialField.basis m u) := by
        conv_lhs => rw [hdecomp]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Algebra.mul_smul_comm _ _ _
      rw [hmul, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [M, inBits, Equiv.symm_apply_apply]
      cases hbit : tfBit (xEval t v) u x
      · simp [Bool.zero_eq_false]
      · simp only [bitEquiv_symm_true, one_smul]
        cases TrinomialField.equivBits m (cMat v r t * TrinomialField.basis m u) j <;> rfl
    simpa [BitString] using h
  -- Step 4: Inverse Additive FFT on each `lEval r` (`r < q`) + 4-limb reduction mod `trinomial k`.
  have hstep3 := hstep2.comp hFR_all
  set s3 := s ∪ (((({fun _ => false} ∪ {fun _ => true}) ∪
    ((⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) ∪
      ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ))) ∪
    ⋃ t : Fin q, ⋃ v : BitString b, tfBitSet (xEval t v)) ∪
    ⋃ v : BitString b, ⋃ r : Fin q, tfBitSet (lEval r v))
  let LFn (r : Fin q) (x : BitString N_in) : TrinomialField k :=
    ∑ t : Fin q, aPad r t * (xFn x) ^ (t : ℕ)
  have hinv_all : Synthesis Boolean.interpretation s3
      (⋃ r : Fin q, tfBitSet (LFn r)) (q * (fftCost + 16 * N)) := by
    have h := Synthesis.iUnion (fun r : Fin q => tfBitSet (LFn r)) (fun _ => fftCost +
      16 * N) fun r => by
      obtain ⟨lVec, hlVec_eval, hinv_r⟩ := synthesis_invAdditiveFFT hb le_rfl (0 : TrinomialField m)
        (s := s3) (fun v => lEval r v)
        (fun v _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨r, h⟩⟩)))
      let lBits (idx : Fin (4 * 3 ^ k)) : BooleanFunction N_in :=
        tfBit (lVec ⟨idx.1, idx.2.trans_le h2N⟩) ⟨0, by positivity⟩
      have hred_r := synthesis_reduceTrinomial (k := k)
        (s := s3 ∪ ⋃ i : Fin (2 ^ b), tfBitSet (lVec i)) lBits
        (fun idx => Or.inr (Set.mem_iUnion.mpr
          ⟨⟨idx.1, idx.2.trans_le h2N⟩, mem_tfBitSet.mpr ⟨⟨0, by positivity⟩, rfl⟩⟩))
      -- Verify `AdjoinRoot.mk (trinomial k) (∑ lBits idx * X^idx) = LFn r x`.
      have heq_r :
          (fun x => AdjoinRoot.mk (trinomial k)
            (∑ idx : Fin (4 * 3 ^ k), C (bitEquiv.symm (lBits idx x)) * X ^ (idx : ℕ))) =
              LFn r := by
        funext x
        let Psum : (ZMod 2)[X] :=
          ∑ t : Fin q, tfLiftPoly (aPad r t) * tfLiftPoly ((xFn x) ^ (t : ℕ))
        have hPsum_deg : ∀ idx ≥ 4 * 3 ^ k, Psum.coeff idx = 0 := by
          intro idx hidx
          simp only [Psum, finsetSum_coeff, coeff_mul]
          refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun pq hpq => ?_
          have hsum_pq : pq.1 + pq.2 = idx := Finset.mem_antidiagonal.mp hpq
          by_cases h1 : 2 * 3 ^ k ≤ pq.1
          · rw [coeff_tfLiftPoly_eq_zero _ h1, zero_mul]
          · have h2 : 2 * 3 ^ k ≤ pq.2 := by omega
            rw [coeff_tfLiftPoly_eq_zero _ h2, mul_zero]
        have hι_bit (c : Bool) : ι (bitEquiv.symm c) = bitToTF m c := by
          cases c <;> simp [ι, bitToTF_apply]
        have hlift_map (z : TrinomialField k) :
            (tfLiftPoly z).map ι =
            polyOfVec fun i : Fin (2 ^ b) =>
              if h : i.1 < N then bitToTF m (TrinomialField.equivBits k z ⟨i.1, h⟩) else 0 := by
          simp only [tfLiftPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, polyOfVec_eq_sum, hι_bit]
          trans ∑ i : Fin N, if h : i.1 < N then
              C (bitToTF m (TrinomialField.equivBits k z ⟨i.1, h⟩)) * X ^ i.1 else 0
          · exact Finset.sum_congr rfl fun i _ => by simp
          rw [Fin.sum_univ_eq_sum_range (fun t =>
            if h : t < N then C (bitToTF m (TrinomialField.equivBits k z ⟨t, h⟩)) * X ^ t else 0)]
          symm
          trans ∑ i : Fin (2 ^ b), if h : i.1 < 2 ^ b then
              C (if h' : i.1 < N then bitToTF m (TrinomialField.equivBits k z ⟨i.1, h'⟩) else 0) *
                X ^ i.1 else 0
          · exact Finset.sum_congr rfl fun i _ => by simp
          rw [Fin.sum_univ_eq_sum_range (fun t => if h : t < 2 ^ b then
            C (if h' : t < N then bitToTF m (TrinomialField.equivBits k z ⟨t, h'⟩) else 0) * X ^ t
            else 0)]
          have hN_le : N ≤ 2 ^ b := by omega
          rw [← Finset.sum_subset (Finset.range_mono hN_le)]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hlt : t < N := Finset.mem_range.mp ht
            simp [hlt, hlt.trans_le hN_le]
          · intro t ht hnot
            have hlt : t < 2 ^ b := Finset.mem_range.mp ht
            have hge : ¬ t < N := by simpa using hnot
            simp [hlt, hge]
        let targetVec (i : Fin (2 ^ b)) : TrinomialField m := ι (Psum.coeff i.1)
        have htarget_poly : polyOfVec targetVec = Psum.map ι := by
          ext t
          simp only [polyOfVec_eq_sum, targetVec, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
            coeff_map]
          by_cases ht : t < 2 ^ b
          · rw [Finset.sum_eq_single ⟨t, ht⟩]
            · simp
            · intro i _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [hPsum_deg t (by omega), map_zero]
            exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
        have hvec_eq : (fun i => lVec i x) = targetVec := by
          refine polyOfVec_eq_of_eval_subspacePt_eq hb fun v => ?_
          have h1 := hlVec_eval x v
          simp only [zero_add] at h1
          rw [h1, htarget_poly]
          simp only [Psum, Polynomial.map_sum, Polynomial.map_mul, lEval]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [hlift_map ((xFn x) ^ (t : ℕ))]
          simp [xEval, xVec, tfBit_apply]
        have hpoly_eq :
            ∑ idx : Fin (4 * 3 ^ k), C (bitEquiv.symm (lBits idx x)) * X ^ (idx : ℕ) = Psum := by
          ext t
          simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
          by_cases ht : t < 4 * 3 ^ k
          · rw [Finset.sum_eq_single ⟨t, ht⟩]
            · simp only [↓reduceIte, mul_one]
              have hval := congrFun hvec_eq ⟨t, ht.trans_le h2N⟩
              dsimp only [lBits, targetVec] at hval ⊢
              rw [tfBit_apply, hval]
              have hbt : ι (Psum.coeff t) = bitToTF m (bitEquiv (Psum.coeff t)) := by
                rw [← hι_bit, bitEquiv.symm_apply_apply]
              rw [hbt, equivBits_bitToTF]
              simp
            · intro i _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [hPsum_deg t (by omega)]
            exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
        rw [hpoly_eq]
        simp only [Psum, LFn, map_sum, map_mul, mk_tfLiftPoly]
      dsimp only at hred_r
      rw [heq_r] at hred_r
      exact hinv_r.trans hred_r
    simpa using h
  -- Step 5: Compute `Y_r * LFn r` (`q * mulCost`) and sum over `r : Fin q` (`q * 4 * N + N`).
  have hstep4 := hstep3.comp hinv_all
  set s4 := s ∪ ((((({fun _ => false} ∪ {fun _ => true}) ∪
    ((⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) ∪
      ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ))) ∪
    ⋃ t : Fin q, ⋃ v : BitString b, tfBitSet (xEval t v)) ∪
    ⋃ v : BitString b, ⋃ r : Fin q, tfBitSet (lEval r v)) ∪
    ⋃ r : Fin q, tfBitSet (LFn r))
  have hprod_YL : Synthesis Boolean.interpretation s4
      (⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ) * LFn r x) (q * mulCost) := by
    have h := Synthesis.iUnion
      (fun r : Fin q => tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ) * LFn r x)
      (fun _ => mulCost) fun r =>
      synthesis_trinomialField_mul_fast (s := s4) h2N hb
        (fun x => ((xFn x) ^ q) ^ (r : ℕ)) (LFn r)
        (fun _ h => Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, h⟩)))))))
        (fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, h⟩)))
    simpa using h
  have hstep5 := hstep4.comp hprod_YL
  set s5 := s ∪ (((((({fun _ => false} ∪ {fun _ => true}) ∪
    ((⋃ t : Fin (q + 1), tfBitSet fun x => (xFn x) ^ (t : ℕ)) ∪
      ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ))) ∪
    ⋃ t : Fin q, ⋃ v : BitString b, tfBitSet (xEval t v)) ∪
    ⋃ v : BitString b, ⋃ r : Fin q, tfBitSet (lEval r v)) ∪
    ⋃ r : Fin q, tfBitSet (LFn r)) ∪
    ⋃ r : Fin q, tfBitSet fun x => ((xFn x) ^ q) ^ (r : ℕ) * LFn r x)
  have hsum_final : Synthesis Boolean.interpretation s5
      (tfBitSet fun x => ∑ j : Fin d, a j * (xFn x) ^ (j : ℕ)) (N * (4 * q + 1)) := by
    have hpoly_bsgs (x : BitString N_in) :
        ∑ r : Fin q, ((xFn x) ^ q) ^ (r : ℕ) * LFn r x = ∑ j : Fin d, a j * (xFn x) ^ (j : ℕ) := by
      simp only [LFn, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      have hterm (p : Fin q × Fin q) :
          ((xFn x) ^ q) ^ (p.1 : ℕ) * (aPad p.1 p.2 * (xFn x) ^ (p.2 : ℕ)) =
          aPad p.1 p.2 * (xFn x) ^ (p.1.1 * q + p.2.1) := by
        rw [← pow_mul, mul_comm q p.1.1, pow_add]; ring
      simp_rw [hterm]
      have hfilter :
          ∑ p : Fin q × Fin q, aPad p.1 p.2 * (xFn x) ^ (p.1.1 * q + p.2.1) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin q × Fin q => p.1.1 * q + p.2.1 < d),
            aPad p.1 p.2 * (xFn x) ^ (p.1.1 * q + p.2.1) := by
        symm
        refine Finset.sum_filter_of_ne fun p _ hne => ?_
        by_contra hlt
        exact hne (by simp [aPad, hlt])
      rw [hfilter]
      symm
      have hq_pos : 0 < q := by dsimp only [q]; omega
      refine Finset.sum_nbij'
        (fun j : Fin d =>
          (⟨j.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr (lt_of_lt_of_le j.2 hqq)⟩,
           ⟨j.1 % q, Nat.mod_lt _ hq_pos⟩))
        (fun p : Fin q × Fin q =>
          if h : p.1.1 * q + p.2.1 < d then ⟨p.1.1 * q + p.2.1, h⟩ else ⟨0, hd⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hdm : j.1 / q * q + j.1 % q = j.1 := by rw [mul_comm, Nat.div_add_mod]
          rw [hdm]; exact j.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j _ => by
          have hdm : j.1 / q * q + j.1 % q = j.1 := by rw [mul_comm, Nat.div_add_mod]
          exact Fin.ext (by simp [hdm, j.2]))
        (fun p hp => by
          have hlt : p.1.1 * q + p.2.1 < d := (Finset.mem_filter.mp hp).2
          simp only [hlt, ↓reduceDIte]
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · dsimp only
            rw [mul_comm p.1.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt p.2.2, add_zero]
          · dsimp only
            rw [mul_comm p.1.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2])
        (fun j _ => by
          have hdm : j.1 / q * q + j.1 % q = j.1 := by rw [mul_comm, Nat.div_add_mod]
          simp [aPad, hdm, j.2])
    have h := Synthesis.family (tfBit fun x => ∑ j : Fin d, a j * (xFn x) ^ (j : ℕ))
      (fun _ => 4 * q + 1) fun idx => by
      have hs := Synthesis.sum (s := s5) (Finset.univ : Finset (Fin q))
        (fun r => tfBit (fun x => ((xFn x) ^ q) ^ (r : ℕ) * LFn r x) idx) (fun _ => 0) fun r _ =>
        Synthesis.of_mem (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, mem_tfBitSet.mpr ⟨idx, rfl⟩⟩)))
      have heq : (fun x => ∑ r : Fin q, tfBit (fun y => ((xFn y) ^ q) ^ (r : ℕ) * LFn r y) idx x) =
          tfBit (fun x => ∑ j : Fin d, a j * (xFn x) ^ (j : ℕ)) idx := by
        funext x
        simp only [tfBit_apply, ← hpoly_bsgs x, map_sum, Finset.sum_apply]
      rw [heq] at hs
      exact hs.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])
    simpa [tfBitSet_eq_range] using h
  have htot := hstep5.trans hsum_final
  refine htot.mono Set.Subset.rfl Set.Subset.rfl ?_
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hNle : N ≤ q * N := Nat.le_mul_of_pos_left N hq1
  nlinarith

/-! ### Real-valued `O(t n log^2 t)` Complexity Bound for `d`-Wise Polynomial Evaluation -/

/-- Elementary bound `(Real.log x)^4 ≤ 4096 * √x` for all `x ≥ 1`. -/
private theorem log_pow_four_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 4 ≤ 4096 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  let u := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
  have hu4 : u ^ 4 = Real.sqrt x := by
    have h1 : u ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt x)) ^ 2 := by rw [h1]
      _ = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu8 : u ^ 8 = x := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hu4]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_x : Real.log x ≤ 8 * u := by
    rw [← hu8, Real.log_pow]
    push_cast
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ 4 ≤ (8 * u) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_x 4
    _ = 4096 * u ^ 4 := by ring
    _ = 4096 * Real.sqrt x := by rw [hu4]

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem two_thirds_le_log_three : (2 / 3 : ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

/-- Universal `O(t n log^2 t)` Boolean circuit size for fixed-seed `TrinomialField` polynomial
evaluation when `1 ≤ n ≤ t`, `1 ≤ d`, `d ≤ c_d * t * log(t + 2)` (`c_d ≥ 1`), and `L ≤ n`:
evaluating `x : BitString L ↦ (polynomialHash seed (embed x))` truncated to `M ≤ 2 * 3^k` bits
has circuit complexity `≤ C_prg * c_d * t * n * (Real.log (t + 2))^2`. -/
theorem complexity_trinomialPolyEval_tnlog2t :
    ∃ C_prg : ℕ, 1 ≤ C_prg ∧
      ∀ {n t d L M c_d : ℕ}, 1 ≤ n → n ≤ t → 1 ≤ d → 1 ≤ c_d →
        ∀ (hL : L ≤ n) (hM : M ≤ 2 * 3 ^ trinomialStepAux n),
        (d : ℝ) ≤ (c_d : ℝ) * (t : ℝ) * Real.log ((t : ℝ) + 2) →
        ∀ seed : Fin d → TrinomialField (trinomialStepAux n),
          let k := trinomialStepAux n
          let evalFn : BitString L → BitString M := fun x j =>
            TrinomialField.equivBits k
              (polynomialHash seed
                (TrinomialField.embed
                  (hL.trans (le_two_mul_three_pow_trinomialStepAux n)) x))
              ⟨j.1, j.2.trans_le hM⟩
          (complexity Boolean.interpretation evalFn : ℝ) ≤
            (C_prg : ℝ) * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
  refine ⟨10 ^ 15, by norm_num, fun {n t d L M c_d} hn hnt hd hc hL hM hd_le seed => ?_⟩
  intro k evalFn
  set N := 2 * 3 ^ k
  set b := Nat.clog 2 (4 * 3 ^ k)
  set m := trinomialStepAux b
  set b' := 2 * 3 ^ m
  set q := Nat.sqrt d + 1
  set P := q * b'
  set w := max 1 (Nat.log 2 P / 2)
  set B := (P + w - 1) / w
  set mulCost := 2 ^ b * (3 * b * (b + 2) * (b' * (4 * b' + 5) + 1) + 25 * b' ^ 2) + 16 * N + 1
  set fftCost := b * (b + 2) * 2 ^ b * (b' * (4 * b' + 5) + 1)
  set frCost := B * (4 * 2 ^ w + 1) + P * (4 * B + 1)
  have h2N : 4 * 3 ^ k ≤ 2 ^ b := Nat.le_pow_clog one_lt_two (4 * 3 ^ k)
  have hb : b ≤ b' := le_two_mul_three_pow_trinomialStepAux b
  have hw : 1 ≤ w := le_max_left _ _
  -- Step 1: Synthesize the `M` output bits from `inputs L` via `synthesis_trinomialPolyEval_bsgs`.
  let xFn : BitString L → TrinomialField k :=
    fun x => TrinomialField.embed (hL.trans (le_two_mul_three_pow_trinomialStepAux n)) x
  have hconst : Synthesis Boolean.interpretation (inputs L) {fun _ => false} 1 :=
    Synthesis.const false
  have hx_avail : tfBitSet xFn ⊆ inputs L ∪ {fun _ => false} := by
    rintro _ hmem
    obtain ⟨j, rfl⟩ := mem_tfBitSet.mp hmem
    by_cases hj : j.1 < L
    · left
      refine ⟨⟨j.1, hj⟩, funext fun (x : BitString L) => ?_⟩
      rw [tfBit_apply]
      change x ⟨j.1, hj⟩ =
        TrinomialField.equivBits k
          ((TrinomialField.equivBits k).symm (BitString.zeroExtend x)) j
      rw [(TrinomialField.equivBits k).apply_symm_apply]
      simp [BitString.zeroExtend, hj]
    · right
      rw [Set.mem_singleton_iff]
      funext x
      rw [tfBit_apply]
      change TrinomialField.equivBits k
          ((TrinomialField.equivBits k).symm (BitString.zeroExtend x)) j = false
      rw [(TrinomialField.equivBits k).apply_symm_apply]
      simp [BitString.zeroExtend, hj]
  have hbsgs := synthesis_trinomialPolyEval_bsgs (N_in := L) h2N hb hd hw seed xFn hx_avail
  have hrange : Set.range (fun (j : Fin M) (x : BitString L) => evalFn x j) ⊆
      tfBitSet fun x => ∑ j : Fin d, seed j * (xFn x) ^ (j : ℕ) := by
    rintro _ ⟨j, rfl⟩
    exact mem_tfBitSet.mpr ⟨⟨j.1, j.2.trans_le hM⟩, funext fun x => by rw [tfBit_apply]; rfl⟩
  have hsyn : Synthesis Boolean.interpretation (inputs L)
      (Set.range fun (j : Fin M) (x : BitString L) => evalFn x j)
      (1 + (3 * q * mulCost + 2 * q * fftCost + 2 ^ b * frCost + 21 * q * N + 3)) :=
    (hconst.trans hbsgs).mono Set.Subset.rfl hrange le_rfl
  obtain ⟨circ, hcirc_comp, hcirc_size⟩ := hsyn.exists_circuit_outputs
  have hcomp_le : complexity Boolean.interpretation evalFn ≤
      1 + (3 * q * mulCost + 2 * q * fftCost + 2 ^ b * frCost + 21 * q * N + 3) :=
    (complexity_le_of_computes circ hcirc_comp).trans hcirc_size
  -- Step 2: Asymptotic real-valued bound `≤ 10^15 * c_d * t * n * (log (t + 2))^2`.
  have hcomp_r : (complexity Boolean.interpretation evalFn : ℝ) ≤
      (1 : ℝ) + (3 * (q : ℝ) * mulCost + 2 * (q : ℝ) * fftCost +
        ((2 ^ b : ℕ) : ℝ) * frCost + 21 * (q : ℝ) * N + 3) := by
    exact_mod_cast hcomp_le
  refine hcomp_r.trans ?_
  clear hcomp_r hcomp_le hbsgs hsyn circ hcirc_comp hcirc_size hconst hx_avail hrange xFn evalFn
    seed hM
  set Lt : ℝ := Real.log ((t : ℝ) + 2)
  have ht1 : 1 ≤ t := hn.trans hnt
  have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc_r : (1 : ℝ) ≤ c_d := by exact_mod_cast hc
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLt_ge : (2 / 3 : ℝ) ≤ Lt := by
    refine two_thirds_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hLt_pos : 0 < Lt := by linarith
  have h1_le_2Lt : (1 : ℝ) ≤ 2 * Lt := by linarith
  -- Bound `N`, `2^b`, `b`, `b'`.
  have hN_le : N ≤ 3 * n := by
    have h := two_mul_three_pow_trinomialStepAux_le n
    rwa [max_eq_left hn] at h
  have hN_ge : n ≤ N := le_two_mul_three_pow_trinomialStepAux n
  have hN_r : (N : ℝ) ≤ 3 * n := by exact_mod_cast hN_le
  have hb_ge1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero] at h2N
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  have h2b_pred_lt : 2 ^ (b - 1) < 4 * 3 ^ k := by
    by_contra hge
    push Not at hge
    have hclog : b ≤ b - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
    omega
  have h2b_le_nat : 2 ^ b ≤ 4 * N := by
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have h2b_r : ((2 ^ b : ℕ) : ℝ) ≤ 12 * n := by
    have : 2 ^ b ≤ 12 * n := by omega
    exact_mod_cast this
  have hb_r : (b : ℝ) ≤ 16 * Lt := by
    have hlt_r : ((2 ^ (b - 1) : ℕ) : ℝ) ≤ 6 * ((t : ℝ) + 2) := by
      have : 2 ^ (b - 1) ≤ 6 * t := by omega
      have : ((2 ^ (b - 1) : ℕ) : ℝ) ≤ 6 * t := by exact_mod_cast this
      linarith
    have hlog_le : Real.log ((2 ^ (b - 1) : ℕ) : ℝ) ≤ Real.log (6 * ((t : ℝ) + 2)) :=
      Real.log_le_log (by positivity) hlt_r
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      at hlog_le
    have hlog6 : Real.log 6 ≤ 3 := by
      have h68 : Real.log 6 ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h68
      push_cast at h68
      linarith [log_two_le_one]
    have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb_ge1, Nat.cast_one]
    rw [hbm1] at hlog_le
    have hmul : ((b : ℝ) - 1) * (1 / 2) ≤ ((b : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left half_le_log_two (by
        have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb_ge1
        linarith)
    linarith
  have hb'_le_nat : b' ≤ 3 * b := by
    have h := two_mul_three_pow_trinomialStepAux_le b
    rwa [max_eq_left hb_ge1] at h
  have hb'_r : (b' : ℝ) ≤ 48 * Lt := by
    have : (b' : ℝ) ≤ 3 * b := by exact_mod_cast hb'_le_nat
    linarith
  -- Bound `fftCost` and `mulCost`.
  have hinner : (b' : ℝ) * (4 * (b' : ℝ) + 5) + 1 ≤ 10000 * Lt ^ 2 := by
    have h1 : 4 * (b' : ℝ) + 5 ≤ 202 * Lt := by linarith
    have h2 : (b' : ℝ) * (4 * (b' : ℝ) + 5) ≤ (48 * Lt) * (202 * Lt) :=
      mul_le_mul hb'_r h1 (by positivity) (by positivity)
    nlinarith
  have hbb2 : (b : ℝ) * ((b : ℝ) + 2) ≤ 320 * Lt ^ 2 := by
    have h1 : (b : ℝ) + 2 ≤ 20 * Lt := by linarith
    have h2 := mul_le_mul hb_r h1 (by positivity) (by positivity)
    linarith
  have hfft_r : (fftCost : ℝ) ≤ 4 * 10 ^ 7 * n * Lt ^ 4 := by
    dsimp only [fftCost]; push_cast
    have hprod1 : (b : ℝ) * ((b : ℝ) + 2) * (2 : ℝ) ^ b ≤ (320 * Lt ^ 2) * (12 * n) :=
      mul_le_mul hbb2 (by simpa using h2b_r) (by positivity) (by positivity)
    have hprod2 : (b : ℝ) * ((b : ℝ) + 2) * (2 : ℝ) ^ b * ((b' : ℝ) * (4 * (b' : ℝ) + 5) + 1) ≤
        ((320 * Lt ^ 2) * (12 * n)) * (10000 * Lt ^ 2) :=
      mul_le_mul hprod1 hinner (by positivity) (by positivity)
    have hring : ((320 * Lt ^ 2) * (12 * (n : ℝ))) * (10000 * Lt ^ 2) =
        38400000 * n * Lt ^ 4 := by ring
    rw [hring] at hprod2
    have hnn : (0 : ℝ) ≤ (n : ℝ) * Lt ^ 4 := by positivity
    linarith
  have hmul_r : (mulCost : ℝ) ≤ 2 * 10 ^ 8 * n * Lt ^ 4 := by
    dsimp only [mulCost]; push_cast
    have hterm1 : 3 * ((b : ℝ) * ((b : ℝ) + 2)) * ((b' : ℝ) * (4 * (b' : ℝ) + 5) + 1) ≤
        3 * (320 * Lt ^ 2) * (10000 * Lt ^ 2) := by
      have := mul_le_mul hbb2 hinner (by positivity) (by positivity)
      linarith
    have hterm2 : 25 * (b' : ℝ) ^ 2 ≤ 25 * (48 * Lt) ^ 2 := by
      gcongr
    have hLt2_le : Lt ^ 2 ≤ 4 * Lt ^ 4 := by
      have h1 : (1 : ℝ) ≤ 4 * Lt ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Lt)
      linarith
    have hbracket : 3 * (b : ℝ) * ((b : ℝ) + 2) * ((b' : ℝ) * (4 * (b' : ℝ) + 5) + 1) +
        25 * (b' : ℝ) ^ 2 ≤ 10 ^ 7 * Lt ^ 4 := by
      have h1 : 3 * (320 * Lt ^ 2) * (10000 * Lt ^ 2) = 9600000 * Lt ^ 4 := by ring
      have h2 : 25 * (48 * Lt) ^ 2 = 57600 * Lt ^ 2 := by ring
      rw [h1] at hterm1; rw [h2] at hterm2
      have hnn : (0 : ℝ) ≤ Lt ^ 4 := by positivity
      linarith
    have h2b_br : (2 : ℝ) ^ b * (3 * (b : ℝ) * ((b : ℝ) + 2) * ((b' : ℝ) * (4 * (b' : ℝ) + 5) + 1)
        + 25 * (b' : ℝ) ^ 2) ≤ (12 * n) * (10 ^ 7 * Lt ^ 4) :=
      mul_le_mul (by simpa using h2b_r) hbracket (by positivity) (by positivity)
    have h16N : 16 * (N : ℝ) + 1 ≤ 10 ^ 3 * n * Lt ^ 4 := by
      have h1 : (1 : ℝ) ≤ (2 * Lt) ^ 4 := one_le_pow₀ h1_le_2Lt
      have h2 : (1 : ℝ) ≤ 16 * Lt ^ 4 := by linarith
      have h3 : (n : ℝ) ≤ 16 * n * Lt ^ 4 := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ n)
        linarith
      linarith
    linarith
  -- Bound `q` and `q * (3 * mulCost + 2 * fftCost)`.
  have hsqrt_d_nat : (Nat.sqrt d : ℝ) ≤ Real.sqrt d := by
    refine Real.le_sqrt_of_sq_le ?_
    have : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
    have : ((Nat.sqrt d : ℝ)) * (Nat.sqrt d : ℝ) ≤ d := by exact_mod_cast this
    linarith
  have hsqrt_d_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_r
  have hq_r : (q : ℝ) ≤ 2 * Real.sqrt d := by
    dsimp only [q]; push_cast; linarith
  have hsqrt_d_le : Real.sqrt d ≤ (c_d : ℝ) * Real.sqrt t * (2 * Lt) := by
    have h1 : Real.sqrt d ≤ Real.sqrt ((c_d : ℝ) * (t : ℝ) * Lt) := Real.sqrt_le_sqrt hd_le
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    have hsc : Real.sqrt c_d ≤ c_d :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hc_r]⟩
    have hsl : Real.sqrt Lt ≤ 2 * Lt :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hLt_ge]⟩
    have h2 : Real.sqrt c_d * Real.sqrt t ≤ (c_d : ℝ) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul h2 hsl (Real.sqrt_nonneg _) (by positivity))
  have hLt4_le : Lt ^ 4 ≤ 8192 * Real.sqrt t := by
    have h1 := log_pow_four_le_sqrt (x := (t : ℝ) + 2) (by linarith)
    have h2 : Real.sqrt ((t : ℝ) + 2) ≤ 2 * Real.sqrt t := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : (2 * Real.sqrt t) ^ 2 = 4 * t := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    linarith
  have hterm_bsgs : (3 * (q : ℝ) * mulCost + 2 * (q : ℝ) * fftCost) ≤
      5 * 10 ^ 13 * c_d * t * n * Lt ^ 2 := by
    have hcomb : 3 * (mulCost : ℝ) + 2 * (fftCost : ℝ) ≤ 7 * 10 ^ 8 * n * Lt ^ 4 := by linarith
    have hq_le : (q : ℝ) ≤ 4 * c_d * Real.sqrt t * Lt := by linarith
    have hprod : (q : ℝ) * (3 * (mulCost : ℝ) + 2 * (fftCost : ℝ)) ≤
        (4 * c_d * Real.sqrt t * Lt) * (7 * 10 ^ 8 * n * Lt ^ 4) :=
      mul_le_mul hq_le hcomb (by positivity) (by positivity)
    have hsqt_t : Real.sqrt t * Lt ^ 4 ≤ 8192 * t := by
      calc Real.sqrt t * Lt ^ 4 ≤ Real.sqrt t * (8192 * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hLt4_le (Real.sqrt_nonneg (t : ℝ))
        _ = 8192 * (Real.sqrt t * Real.sqrt t) := by ring
        _ = 8192 * t := by rw [Real.mul_self_sqrt (by positivity)]
    have hLt_le_sq : Lt ≤ 2 * Lt ^ 2 := by nlinarith only [h1_le_2Lt, hLt_pos]
    have hstep1 : (4 * (c_d : ℝ) * Real.sqrt t * Lt) * (7 * 10 ^ 8 * n * Lt ^ 4) =
        28 * 10 ^ 8 * c_d * n * (Real.sqrt t * Lt ^ 4) * Lt := by ring
    have hstep2 : 28 * 10 ^ 8 * (c_d : ℝ) * n * (Real.sqrt t * Lt ^ 4) * Lt ≤
        28 * 10 ^ 8 * c_d * n * (8192 * t) * (2 * Lt ^ 2) := by
      have hA : 28 * 10 ^ 8 * (c_d : ℝ) * n * (Real.sqrt t * Lt ^ 4) ≤
          28 * 10 ^ 8 * c_d * n * (8192 * t) := by
        exact mul_le_mul_of_nonneg_left hsqt_t (by positivity)
      exact mul_le_mul hA hLt_le_sq (by positivity) (by positivity)
    have hstep3 : 28 * 10 ^ 8 * (c_d : ℝ) * n * (8192 * t) * (2 * Lt ^ 2) =
        45875200000000 * c_d * t * n * Lt ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * n * Lt ^ 2 := by positivity
    linarith
  -- Bound `2^b * frCost`.
  have hq_ge2 : 2 ≤ q := by
    dsimp only [q]; have : 1 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega); omega
  have hb'_ge2 : 2 ≤ b' := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    dsimp only [b']; omega
  have hP_ge4 : 4 ≤ P := by dsimp only [P]; nlinarith only [hq_ge2, hb'_ge2]
  have hlogP_ge2 : 2 ≤ Nat.log 2 P := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hw_le_logP : w ≤ Nat.log 2 P := max_le (by omega) (Nat.div_le_self _ _)
  have h2w_le_P : 2 ^ w ≤ P :=
    (Nat.pow_le_pow_right two_pos hw_le_logP).trans (Nat.pow_log_le_self 2 (by omega))
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hfr_le_10PB : frCost ≤ 10 * P * B := by
    dsimp only [frCost]
    nlinarith only [h2w_le_P, hB_ge1, hP_ge4]
  have hP_r : (P : ℝ) ≤ 96 * Real.sqrt d * Lt := by
    dsimp only [P]; push_cast
    have := mul_le_mul hq_r hb'_r (by positivity) (by positivity)
    linarith
  have hP2_r : (P : ℝ) ^ 2 ≤ 9216 * d * Lt ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hP_r 2
    have hsd2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (by positivity)
    calc (P : ℝ) ^ 2 ≤ (96 * Real.sqrt d * Lt) ^ 2 := hsq
      _ = 9216 * (Real.sqrt d) ^ 2 * Lt ^ 2 := by ring
      _ = 9216 * d * Lt ^ 2 := by rw [hsd2]
  have hB_le_P : B ≤ P := by
    dsimp only [B]
    refine Nat.div_le_of_le_mul ?_
    by_cases hw1 : w = 1
    · rw [hw1]; omega
    · have hw2 : 2 ≤ w := by omega
      have hwp : P + w ≤ w * P := by nlinarith only [hw2, hP_ge4]
      omega
  have hPB_bound : (P : ℝ) * (B : ℝ) ≤ 2 * 10 ^ 5 * c_d * t * Lt ^ 2 := by
    by_cases hcase1 : (d : ℝ) ≤ (c_d : ℝ) * (t : ℝ)
    · have h1 : (P : ℝ) * (B : ℝ) ≤ (P : ℝ) ^ 2 := by
        have hBP : (B : ℝ) ≤ P := by exact_mod_cast hB_le_P
        have hPnn : (0 : ℝ) ≤ P := by positivity
        nlinarith only [hBP, hPnn]
      have h2 : 9216 * (d : ℝ) * Lt ^ 2 ≤ 9216 * (c_d * t) * Lt ^ 2 := by gcongr
      have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * Lt ^ 2 := by positivity
      linarith
    · by_cases hcase2 : t ≤ 256
      · have hLt_le9 : Lt ≤ 9 := by
          have h1 : (t : ℝ) + 2 ≤ (2 : ℝ) ^ 9 := by
            have : (t : ℝ) ≤ 256 := by exact_mod_cast hcase2
            norm_num; linarith
          have h2 : Lt ≤ Real.log ((2 : ℝ) ^ 9) := Real.log_le_log (by linarith) h1
          rw [Real.log_pow] at h2; push_cast at h2
          linarith [log_two_le_one]
        have h1 : (P : ℝ) * (B : ℝ) ≤ (P : ℝ) ^ 2 := by
          have hBP : (B : ℝ) ≤ P := by exact_mod_cast hB_le_P
          have hPnn : (0 : ℝ) ≤ P := by positivity
          nlinarith only [hBP, hPnn]
        have h2 : 9216 * (d : ℝ) * Lt ^ 2 ≤ 9216 * (c_d * t * Lt) * Lt ^ 2 := by gcongr
        have h3 : 9216 * ((c_d : ℝ) * t * Lt) * Lt ^ 2 ≤ 9216 * (c_d * t * 9) * Lt ^ 2 := by
          gcongr
        have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * Lt ^ 2 := by positivity
        linarith
      · push Not at hcase1 hcase2
        have ht_lt_d : t < d := by
          have : (t : ℝ) < d := lt_of_le_of_lt (by nlinarith only [hc_r, ht_r]) hcase1
          exact_mod_cast this
        have hP2_gt : 4 * t < P ^ 2 := by
          have hq2 : d < q * q := by
            dsimp only [q]
            have hlt := Nat.lt_succ_sqrt d
            nlinarith only [hlt]
          have hP2eq : P ^ 2 = (q * q) * (b' * b') := by dsimp only [P]; ring
          have hb2 : 4 ≤ b' * b' := by nlinarith only [hb'_ge2]
          nlinarith only [ht_lt_d, hq2, hP2eq, hb2]
        have hP_ge32 : 32 ≤ P := by nlinarith only [hP2_gt, hcase2]
        have hlogP_ge5 : 5 ≤ Nat.log 2 P := Nat.le_log_of_pow_le one_lt_two (by omega)
        have hw_eq : w = Nat.log 2 P / 2 := max_eq_right (by omega)
        have hlogP_le_3w : Nat.log 2 P + 1 ≤ 3 * w := by omega
        have hLt_le_6w : Lt ≤ 6 * (w : ℝ) := by
          have h1 : (t : ℝ) + 2 ≤ (P : ℝ) ^ 2 := by
            have : t + 2 ≤ P ^ 2 := by omega
            exact_mod_cast this
          have h2 : Lt ≤ Real.log ((P : ℝ) ^ 2) := Real.log_le_log (by linarith) h1
          rw [Real.log_pow] at h2; push_cast at h2
          have hP_lt : (P : ℝ) < (2 : ℝ) ^ (Nat.log 2 P + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two P
          have h3 : Real.log (P : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 P + 1)) :=
            Real.log_le_log (by positivity) hP_lt.le
          rw [Real.log_pow] at h3
          push_cast at h3
          have h4 : ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤ 3 * (w : ℝ) := by exact_mod_cast hlogP_le_3w
          push_cast at h4
          have h5 : Real.log (P : ℝ) ≤ 3 * (w : ℝ) := by
            have hlog2 := log_two_le_one
            have hnn : (0 : ℝ) ≤ (Nat.log 2 P : ℝ) + 1 := by positivity
            nlinarith only [h3, h4, hlog2, hnn]
          linarith
        have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
        have hw_le_P : w ≤ P := (hw_le_logP).trans (Nat.log_le_self 2 P)
        have hB_div : (B : ℝ) ≤ 2 * (P : ℝ) / (w : ℝ) := by
          have h1 : B * w ≤ P + w := by
            have := Nat.div_mul_le_self (P + w - 1) w
            dsimp only [B]; omega
          have h2 : (B : ℝ) * (w : ℝ) ≤ (P : ℝ) + (w : ℝ) := by exact_mod_cast h1
          have h3 : (w : ℝ) ≤ (P : ℝ) := by exact_mod_cast hw_le_P
          rw [le_div_iff₀ hw_pos]
          linarith
        have hPB_div : (P : ℝ) * (B : ℝ) ≤ 2 * (P : ℝ) ^ 2 / (w : ℝ) := by
          calc (P : ℝ) * (B : ℝ) ≤ (P : ℝ) * (2 * (P : ℝ) / (w : ℝ)) :=
                mul_le_mul_of_nonneg_left hB_div (by positivity)
            _ = 2 * (P : ℝ) ^ 2 / (w : ℝ) := by ring
        have hdiv_le : 2 * (P : ℝ) ^ 2 / (w : ℝ) ≤ 12 * (P : ℝ) ^ 2 / Lt := by
          rw [div_le_div_iff₀ hw_pos hLt_pos]
          have hsq : (0 : ℝ) ≤ (P : ℝ) ^ 2 := sq_nonneg _
          nlinarith only [hLt_le_6w, hsq]
        have hP2_cd : (P : ℝ) ^ 2 ≤ 9216 * (c_d * t * Lt) * Lt ^ 2 :=
          hP2_r.trans (by gcongr)
        have hfinal_div : 12 * (P : ℝ) ^ 2 / Lt ≤ 110592 * c_d * t * Lt ^ 2 := by
          rw [div_le_iff₀ hLt_pos]
          calc 12 * (P : ℝ) ^ 2 ≤ 12 * (9216 * (c_d * t * Lt) * Lt ^ 2) := by linarith
            _ = 110592 * c_d * t * Lt ^ 2 * Lt := by ring
        have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * Lt ^ 2 := by positivity
        linarith
  have hterm_fr : ((2 ^ b : ℕ) : ℝ) * (frCost : ℝ) ≤ 3 * 10 ^ 7 * c_d * t * n * Lt ^ 2 := by
    have h1 : (frCost : ℝ) ≤ 10 * (P : ℝ) * (B : ℝ) := by exact_mod_cast hfr_le_10PB
    have h2 : (frCost : ℝ) ≤ 2 * 10 ^ 6 * c_d * t * Lt ^ 2 := by linarith
    have h3 := mul_le_mul h2b_r h2 (by positivity) (by positivity)
    have hring : (12 * (n : ℝ)) * (2 * 10 ^ 6 * c_d * t * Lt ^ 2) =
        24 * 10 ^ 6 * c_d * t * n * Lt ^ 2 := by ring
    rw [hring] at h3
    have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * n * Lt ^ 2 := by positivity
    linarith
  -- Bound `1 + 21 * q * N + 3`.
  have hterm_rem : (1 : ℝ) + 21 * (q : ℝ) * (N : ℝ) + 3 ≤ 10 ^ 3 * c_d * t * n * Lt ^ 2 := by
    have hsqt_le_t : Real.sqrt t ≤ t :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ht_r]⟩
    have hq_le : (q : ℝ) ≤ 4 * c_d * t * Lt := by
      have : Real.sqrt d ≤ (c_d : ℝ) * t * (2 * Lt) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqt_le_t (by positivity : (0 : ℝ) ≤ c_d))
          (by positivity : (0 : ℝ) ≤ 2 * Lt)
        exact hsqrt_d_le.trans this
      linarith
    have hqN : (q : ℝ) * (N : ℝ) ≤ (4 * c_d * t * Lt) * (3 * n) :=
      mul_le_mul hq_le hN_r (by positivity) (by positivity)
    have hLt_le_sq : Lt ≤ 2 * Lt ^ 2 := by nlinarith only [h1_le_2Lt, hLt_pos]
    have hqN2 : (q : ℝ) * (N : ℝ) ≤ 24 * c_d * t * n * Lt ^ 2 := by
      have h1 : (4 * (c_d : ℝ) * t * Lt) * (3 * n) = (12 * c_d * t * n) * Lt := by ring
      have h2 := mul_le_mul_of_nonneg_left hLt_le_sq (by positivity : (0 : ℝ) ≤ 12 * c_d * t * n)
      linarith
    have h1_le_sq : (1 : ℝ) ≤ 4 * Lt ^ 2 := by nlinarith only [h1_le_2Lt]
    have h1_le_ct : (1 : ℝ) ≤ c_d * t := by nlinarith only [hc_r, ht_r]
    have h1_le_ctn : (1 : ℝ) ≤ c_d * t * n := by nlinarith only [h1_le_ct, hn_r]
    have h1_le_all : (1 : ℝ) ≤ 4 * c_d * t * n * Lt ^ 2 := by
      have h1 := mul_le_mul h1_le_ctn h1_le_sq (by positivity) (by positivity)
      linarith only [h1]
    have hnn : (0 : ℝ) ≤ (c_d : ℝ) * t * n * Lt ^ 2 := by positivity
    linarith only [hqN2, h1_le_all, hnn]
  -- Combine all terms.
  have hctn_nn : (0 : ℝ) ≤ c_d * t * n * Lt ^ 2 := by positivity
  push_cast at hterm_fr ⊢
  linarith only [hterm_bsgs, hterm_fr, hterm_rem, hctn_nn]

/-! ### Explicit `d`-Wise Independent PRGs (`Fact fact:explicit prgs for rvs`) -/

/-- Coordinate-wise postcomposition preserves `d`-wise independence. -/
private theorem isDWiseIndependent_map_postcomp {ι α β : Type*}
    [Fintype α] [Fintype β] {d : ℕ} {μ : PMF (ι → α)}
    (hμ : IsDWiseIndependent d μ) (g : α → β) :
    IsDWiseIndependent d (μ.map fun f x => g (f x)) := by
  classical
  intro S hS
  rw [PMF.map_comp]
  have hcomp : S.restrict ∘ (fun (f : ι → α) x => g (f x)) =
      (fun (y : S → α) (i : S) => g (y i)) ∘ S.restrict := rfl
  rw [hcomp, ← PMF.map_comp, hμ S hS]
  ext z
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
  have hfactor : ∀ i : S, ((μ.map fun f x => g (f x)).map fun ω => ω i.1) (z i) =
      ∑ a : α, if z i = g a then (μ.map fun ω => ω i.1) a else 0 := by
    intro i
    rw [PMF.map_comp]
    have : (fun (ω : ι → β) => ω i.1) ∘ (fun (f : ι → α) x => g (f x)) =
        g ∘ (fun f => f i.1) := rfl
    rw [this, ← PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Cslib.Probability.PMF.pi_apply]
  by_cases hzy : z = fun i : S => g (y i)
  · rw [ite_eq_left hzy]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : z i = g (y i) := congrFun hzy i
    rw [ite_eq_left hi]
  · rw [ite_eq_right hzy]
    have ⟨i, hi⟩ : ∃ i : S, z i ≠ g (y i) := by
      by_contra h
      push Not at h
      exact hzy (funext h)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **Explicit `d`-wise independent `2^{-r}`-biased subset PRG** (`Prelims.tex:116-120`):
for `1 ≤ n ≤ t`, `1 ≤ d ≤ c_d * t * log(t + 2)`, and `r ≤ n`, there is a distribution over
subsets `H ⊆ {0, 1}^n` such that `{1[x ∈ H]}_{x ∈ {0, 1}^n}` is `d`-wise independent and
`2^{-r}`-biased, and every subset `H` in its support has a membership circuit of size
`O(c_d * t * n * log^2(t + 2))`. -/
theorem exists_explicit_dwise_biased_prg :
    ∃ C_prg : ℕ, 1 ≤ C_prg ∧
      ∀ {n t d r c_d : ℕ}, 1 ≤ n → n ≤ t → 1 ≤ d → 1 ≤ c_d → r ≤ n →
        (d : ℝ) ≤ (c_d : ℝ) * (t : ℝ) * Real.log ((t : ℝ) + 2) →
        ∃ μ : PMF (BitString n → Bool),
          IsDWiseIndependent d μ ∧
          IsDeltaBiased ((2 : ℝ) ^ (-(r : ℤ))) μ ∧
          ∀ ω ∈ μ.support,
            (complexity Boolean.interpretation (single ω) : ℝ) ≤
              (C_prg : ℝ) * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
  obtain ⟨C0, hC0, hpoly_bound⟩ := complexity_trinomialPolyEval_tnlog2t
  refine ⟨C0 + 16, by omega, fun {n t d r c_d} hn hnt hd hc hr hd_le => ?_⟩
  let k := trinomialStepAux n
  have hn_k : n ≤ 2 * 3 ^ k := le_two_mul_three_pow_trinomialStepAux n
  have hr_k : r ≤ 2 * 3 ^ k := hr.trans hn_k
  let proj : TrinomialField k →+ BitString r :=
    (BitString.restrictBitsAddHom hr_k).comp (TrinomialField.equivBits k).toAddMonoidHom
  have hproj_surj : Function.Surjective proj :=
    (BitString.restrictBitsAddHom_surjective hr_k).comp (TrinomialField.equivBits k).surjective
  let evalFn (seed : Fin d → TrinomialField k) (x : BitString n) : BitString r :=
    proj (polynomialHash seed (TrinomialField.embed hn_k x))
  have hhash : IsKWiseIndependentHash d evalFn :=
    ((isKWiseIndependentHash_polynomialHash (F := TrinomialField k) d).comp
      (TrinomialField.embed hn_k).injective).comp_surjective_addMonoidHom proj hproj_surj
  let μ_bits : PMF (BitString n → BitString r) :=
    (PMF.uniformOfFintype (Fin d → TrinomialField k)).map evalFn
  obtain ⟨hbits_ind, hbits_unif⟩ := isDWiseIndependent_of_isKWiseIndependentHash hd hhash
  let isZero (y : BitString r) : Bool := decide (y = 0)
  let μ : PMF (BitString n → Bool) := μ_bits.map fun f x => isZero (f x)
  refine ⟨μ, isDWiseIndependent_map_postcomp hbits_ind isZero, ?_, ?_⟩
  · -- `2^{-r}`-biased: each coordinate equals `true` iff the uniform `r`-bit string equals `0`.
    intro x
    have hmarg : μ.map (fun ω => ω x) = (PMF.uniformOfFintype (BitString r)).map isZero := by
      have : (fun (ω : BitString n → Bool) => ω x) ∘ (fun (f : BitString n → BitString r) y =>
          isZero (f y)) = isZero ∘ (fun f => f x) := rfl
      rw [PMF.map_comp, this, ← PMF.map_comp, hbits_unif x]
    rw [hmarg, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single (0 : BitString r)]
    · simp only [isZero, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply,
        BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
        zpow_neg, zpow_natCast]
    · intro a _ hne
      simp [isZero, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Circuit size bound for every `ω ∈ μ.support`.
    intro ω hω
    obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hω
    obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
    have heval_eq : evalFn seed = fun x j =>
        TrinomialField.equivBits k
          (polynomialHash seed (TrinomialField.embed hn_k x)) ⟨j.1, j.2.trans_le hr_k⟩ := rfl
    have hbound1 := hpoly_bound hn hnt hd hc le_rfl hr_k hd_le seed
    dsimp only at hbound1
    rw [← heval_eq] at hbound1
    have hzero_comp : complexity Boolean.interpretation (single isZero) ≤ 2 * r + 1 := by
      have hsyn : Synthesis Boolean.interpretation (inputs r) {isZero} (2 * r + 1) := by
        let lits : List (BooleanFunction r × Bool) :=
          (List.finRange r).map fun i => (fun x : BitString r => x i, false)
        have h := Synthesis.all_literal (s := inputs r) (c := lits) fun l hl => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
          exact ⟨i, rfl⟩
        have hlen : lits.length = r := by simp [lits]
        have heq : (fun x : BitString r => lits.all fun l => decide (l.1 x = l.2)) = isZero := by
          funext x
          apply Bool.eq_iff_iff.mpr
          simp [lits, isZero, funext_iff, Bool.zero_eq_false]
        rw [heq, hlen] at h
        exact h
      exact hsyn.complexity_le
    have hcomp_le : complexity Boolean.interpretation (single fun x => isZero (evalFn seed x)) ≤
        complexity Boolean.interpretation (evalFn seed) +
          complexity Boolean.interpretation (single isZero) := by
      have h := complexity_comp_le (I := Boolean.interpretation) (evalFn seed) (single isZero)
      exact h
    have hcomp_r : (complexity Boolean.interpretation
        (single fun x => isZero (evalFn seed x)) : ℝ) ≤
        (complexity Boolean.interpretation (evalFn seed) : ℝ) + (2 * r + 1 : ℕ) := by
      exact_mod_cast hcomp_le.trans (Nat.add_le_add_left hzero_comp _)
    have hLt_ge : (2 / 3 : ℝ) ≤ Real.log ((t : ℝ) + 2) := by
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast hn.trans hnt
      exact two_thirds_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
    have h1_le_sq : (1 : ℝ) ≤ 4 * (Real.log ((t : ℝ) + 2)) ^ 2 := by nlinarith
    have h2r1 : ((2 * r + 1 : ℕ) : ℝ) ≤
        16 * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
      have hr_n : (r : ℝ) ≤ n := by exact_mod_cast hr
      have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast hn.trans hnt
      have hc_r : (1 : ℝ) ≤ c_d := by exact_mod_cast hc
      have hct : (1 : ℝ) ≤ c_d * t := by nlinarith
      have h1 : 2 * (r : ℝ) + 1 ≤ 4 * n := by linarith
      have h2 : 4 * (n : ℝ) ≤ 4 * c_d * t * n := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1_le_sq (by positivity : (0 : ℝ) ≤ 4 * c_d * t * n)
      push_cast
      linarith
    push_cast
    linarith

/-- **Explicit `d`-wise independent marginally uniform tuple PRG** (`Prelims.tex:116-120`):
for `1 ≤ n ≤ t`, `1 ≤ d ≤ c_d * t * log(t + 2)`, and `L ≤ n`, there is a distribution over tuples
`BitString L → BitString n` that is `d`-wise independent and marginally uniform, and every tuple
`f` in its support is generated by a Boolean circuit `Circuit Boolean.signature L n` of size
`O(c_d * t * n * log^2(t + 2))`. -/
theorem exists_explicit_dwise_tuple_prg :
    ∃ C_prg : ℕ, 1 ≤ C_prg ∧
      ∀ {n t d L c_d : ℕ}, 1 ≤ n → n ≤ t → 1 ≤ d → 1 ≤ c_d → L ≤ n →
        (d : ℝ) ≤ (c_d : ℝ) * (t : ℝ) * Real.log ((t : ℝ) + 2) →
        ∃ μ : PMF (BitString L → BitString n),
          IsDWiseIndependent d μ ∧
          IsMarginallyUniform μ ∧
          ∀ f ∈ μ.support,
            (complexity Boolean.interpretation f : ℝ) ≤
              (C_prg : ℝ) * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
  obtain ⟨C0, hC0, hpoly_bound⟩ := complexity_trinomialPolyEval_tnlog2t
  refine ⟨C0, hC0, fun {n t d L c_d} hn hnt hd hc hL hd_le => ?_⟩
  let k := trinomialStepAux n
  have hn_k : n ≤ 2 * 3 ^ k := le_two_mul_three_pow_trinomialStepAux n
  have hL_k : L ≤ 2 * 3 ^ k := hL.trans hn_k
  let proj : TrinomialField k →+ BitString n :=
    (BitString.restrictBitsAddHom hn_k).comp (TrinomialField.equivBits k).toAddMonoidHom
  have hproj_surj : Function.Surjective proj :=
    (BitString.restrictBitsAddHom_surjective hn_k).comp (TrinomialField.equivBits k).surjective
  let evalFn (seed : Fin d → TrinomialField k) (x : BitString L) : BitString n :=
    proj (polynomialHash seed (TrinomialField.embed hL_k x))
  have hhash : IsKWiseIndependentHash d evalFn :=
    ((isKWiseIndependentHash_polynomialHash (F := TrinomialField k) d).comp
      (TrinomialField.embed hL_k).injective).comp_surjective_addMonoidHom proj hproj_surj
  let μ : PMF (BitString L → BitString n) :=
    (PMF.uniformOfFintype (Fin d → TrinomialField k)).map evalFn
  obtain ⟨hind, hunif⟩ := isDWiseIndependent_of_isKWiseIndependentHash hd hhash
  refine ⟨μ, hind, hunif, fun f hf => ?_⟩
  obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  exact hpoly_bound hn hnt hd hc hL hn_k hd_le seed

/-! ### Linear-Size LFSR Pairwise-Independent Generator (`online.tex:447-487`) -/

/-- **Linear-size LFSR pairwise-independent generator**: for any `N ≥ 1` and `m ≤ 2^N - 1`, there
exists a transition function `step : BitString N → BitString N` of De Morgan circuit complexity at
most `4 * N + 1` such that under uniform `(a, b) : BitString N × BitString N`, the `m` outputs
`t ↦ (step^[t] a) ⊕ b` (`t : Fin m`) are pairwise independent and marginally uniform. -/
theorem exists_lfsr_pairwise_independent {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ 2 ^ N - 1) :
    ∃ step : BitString N → BitString N,
      complexity Boolean.interpretation step ≤ 4 * N + 1 ∧
      let gen : BitString N × BitString N → Fin m → BitString N :=
        fun ab t i => (step^[t.1] ab.1) i ^^ ab.2 i
      let μ := (PMF.uniformOfFintype (BitString N × BitString N)).map gen
      IsDWiseIndependent 2 μ ∧ IsMarginallyUniform μ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 N
  have : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ N := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 N (by omega)
  have hcardU : Fintype.card Kˣ = 2 ^ N - 1 := by rw [Fintype.card_units, hcardK]
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf α = 2 ^ N - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hα
  -- Minimal polynomial `p` of `α : K` over `ZMod 2` has degree `N` and power-basis `1, α, ...,
  -- α^{N-1}`.
  have hInt : IsIntegral (ZMod 2) (α : K) := Algebra.IsIntegral.isIntegral (α : K)
  let p : (ZMod 2)[X] := minpoly (ZMod 2) (α : K)
  have hp_monic : p.Monic := minpoly.monic hInt
  have hp_aeval : Polynomial.aeval (α : K) p = 0 := minpoly.aeval (ZMod 2) (α : K)
  let d := p.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd0
    rw [hp1, map_one] at hp_aeval
    exact one_ne_zero hp_aeval
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] K :=
    { toFun := fun c => ∑ i : Fin d, (c i) • (α : K) ^ (i : ℕ)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc_ne
    let q : (ZMod 2)[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
    have hq_coeff (j : ℕ) : q.coeff j = if h : j < d then c ⟨j, h⟩ else 0 := by
      simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hj : j < d
      · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [dite_eq_right hj]
        exact Finset.sum_eq_zero fun i _ => by simp [show j ≠ i.1 by omega]
    have hq_ne : q ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin d, c i ≠ 0 := by
        by_contra h; push Not at h; exact hc_ne (funext h)
      intro hq0
      have := congrArg (fun f : (ZMod 2)[X] => f.coeff i.1) hq0
      rw [hq_coeff, dite_eq_left i.2, coeff_zero] at this
      exact hi this
    have hq_deg : q.natDegree < d := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hq_ne]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      have hbot : (⊥ : WithBot ℕ) < (d : ℕ) := WithBot.bot_lt_coe d
      rw [Finset.sup_lt_iff hbot]
      intro i _
      refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact_mod_cast i.2
    have hq_aeval : Polynomial.aeval (α : K) q = 0 := by
      change ∑ i : Fin d, (c i) • (α : K) ^ (i : ℕ) = 0 at hc
      simpa only [q, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def] using hc
    have hdvd : p ∣ q := minpoly.dvd (ZMod 2) (α : K) hq_aeval
    have hle : d ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    omega
  -- `α ^ d` is a `ZMod 2`-linear combination of `1, α, ..., α^{d-1}` (in fact `∑ p.coeff j • α^j`).
  have hα_pow_d : (α : K) ^ d = ∑ j : Fin d, (p.coeff j.1) • (α : K) ^ (j : ℕ) := by
    have hsum := hp_aeval
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hp_monic.coeff_natDegree, map_one, one_mul] at hsum
    have h2 : ∑ i ∈ Finset.range d, algebraMap (ZMod 2) K (p.coeff i) * (α : K) ^ i =
        ∑ j : Fin d, (p.coeff j.1) • (α : K) ^ (j : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
    rw [h2] at hsum
    have hchar2 : ∀ z : K, z + z = 0 := fun z => by
      have h2K : (2 : K) = 0 := by
        have h2z0 : (2 : ZMod 2) = 0 := rfl
        have h := (congrArg (algebraMap (ZMod 2) K) h2z0).trans (map_zero _)
        simpa only [map_ofNat] using h
      have h2z : (2 : K) * z = 0 := by rw [h2K, zero_mul]
      rw [two_mul] at h2z
      exact h2z
    have hsub := congrArg (· + ∑ j : Fin d, (p.coeff j.1) • (α : K) ^ (j : ℕ)) hsum
    simp only [zero_add] at hsub
    rw [add_assoc, add_comm ((α : K) ^ d), ← add_assoc, hchar2, zero_add] at hsub
    exact hsub
  have hmul_shift (c : Fin d → ZMod 2) :
      (α : K) * φ c = φ (fun j =>
        (if h : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ else 0) +
          c ⟨d - 1, by omega⟩ * p.coeff j.1) := by
    change (α : K) * ∑ i : Fin d, (c i) • (α : K) ^ (i : ℕ) =
      ∑ j : Fin d, ((if h : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ else 0) +
        c ⟨d - 1, by omega⟩ * p.coeff j.1) • (α : K) ^ (j : ℕ)
    rw [Finset.mul_sum]
    have hsplit : ∑ i : Fin d, (α : K) * ((c i) • (α : K) ^ (i : ℕ)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 + 1 < d),
          (c i) • (α : K) ^ (i.1 + 1)) +
        (c ⟨d - 1, by omega⟩) • (α : K) ^ d := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.1 + 1 < d)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.mul_smul_comm, pow_succ']
      · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
        · rw [Algebra.mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hd_pos]
        · intro i hi hne
          have hge := (Finset.mem_filter.mp hi).2
          have hi_lt : i.1 < d := i.2
          exact (hne (Fin.ext (by dsimp only; omega))).elim
        · intro h
          exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)).elim
    rw [hsplit, hα_pow_d, Finset.smul_sum]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul]
    congr 1
    have hrhs : ∑ j : Fin d,
        (if h : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ else 0) • (α : K) ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => 0 < j.1),
          (if h : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ else 0) • (α : K) ^ (j : ℕ) := by
      symm
      refine Finset.sum_filter_of_ne fun j _ hne => ?_
      by_contra h0
      exact hne (by rw [dite_eq_right h0, zero_smul])
    rw [hrhs]
    refine Finset.sum_nbij'
      (fun i => if h : i.1 + 1 < d then ⟨i.1 + 1, h⟩ else ⟨0, hd_pos⟩)
      (fun j => ⟨j.1 - 1, by omega⟩)
      (fun i hi => by
        have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hlt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun j hj => by
        have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        have hj_lt : j.1 < d := j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun i hi => by
        have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hlt]
        exact Fin.ext (by simp))
      (fun j hj => by
        have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        have hj_lt : j.1 < d := j.2
        have hlt : j.1 - 1 + 1 < d := by omega
        rw [dite_eq_left hlt]
        exact Fin.ext (by dsimp only; omega))
      (fun i hi => by
        have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hlt]
        dsimp only
        rw [dite_eq_left (by omega : 0 < i.1 + 1)]
        simp)
  have hφ_surj : Function.Surjective φ := by
    have hmul_mem : ∀ x ∈ LinearMap.range φ, (α : K) * x ∈ LinearMap.range φ := by
      rintro _ ⟨c, rfl⟩
      exact ⟨_, (hmul_shift c).symm⟩
    have hpow_mem : ∀ k : ℕ, (α : K) ^ k ∈ LinearMap.range φ := by
      intro k
      induction k with
      | zero =>
        refine ⟨Pi.single (M := fun _ : Fin d => ZMod 2) ⟨0, hd_pos⟩ (1 : ZMod 2), ?_⟩
        rw [pow_zero]
        change ∑ i : Fin d,
          Pi.single (M := fun _ : Fin d => ZMod 2) ⟨0, hd_pos⟩ (1 : ZMod 2) i •
            (α : K) ^ (i : ℕ) = 1
        rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ k ih =>
        rw [pow_succ']
        exact hmul_mem _ ih
    intro x
    by_cases hx : x = 0
    · subst hx; exact ⟨0, map_zero φ⟩
    · let u : Kˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hα u)
      have hpos : 0 < orderOf α := orderOf_pos α
      have hz : α ^ k = α ^ (k % (orderOf α : ℤ)).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))]
        exact zpow_eq_zpow_iff_modEq.mpr (Int.ModEq.symm (Int.mod_modEq k _))
      have hxu : x = (α : K) ^ (k % (orderOf α : ℤ)).toNat := by
        have := congrArg Units.val (hk.symm.trans hz)
        simpa [u] using this
      rw [hxu]
      exact hpow_mem _
  have hd_eq_N : d = N := by
    have hcard_eq := Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, hcardK] at hcard_eq
    exact Nat.pow_right_injective (by decide : 1 < 2) hcard_eq
  -- Build the additive equivalence `eBits : K ≃+ BitString N`.
  let eLin : (Fin N → ZMod 2) ≃ₗ[ZMod 2] K :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hd_eq_N)).trans
      (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  let eBits : K ≃+ BitString N :=
    eLin.symm.toAddEquiv.trans
      { toFun := fun v i => bitEquiv (v i)
        invFun := fun v i => bitEquiv.symm (v i)
        left_inv := fun v => funext fun i => bitEquiv.symm_apply_apply (v i)
        right_inv := fun v => funext fun i => bitEquiv.apply_symm_apply (v i)
        map_add' := fun u v => funext fun i => map_add bitEquiv (u i) (v i) }
  let step : BitString N → BitString N := fun v => eBits ((α : K) * eBits.symm v)
  -- Explicit coordinate formula for `step` (companion-matrix LFSR shift).
  have hstep_coord (v : BitString N) (j : Fin N) :
      step v j =
        ((if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else false) ^^
         (if bitEquiv (p.coeff j.1) then v ⟨N - 1, by omega⟩ else false)) := by
    let c : Fin d → ZMod 2 := fun i => bitEquiv.symm (v ⟨i.1, by omega⟩)
    let c' : Fin d → ZMod 2 := fun i =>
      (if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else 0) +
        c ⟨d - 1, by omega⟩ * p.coeff i.1
    have hesymm : eBits.symm v = φ c := by
      change eLin (fun i : Fin N => bitEquiv.symm (v i)) = φ c
      rfl
    have hmul_eq : (α : K) * φ c = φ c' := hmul_shift c
    have hestep : eBits ((α : K) * eBits.symm v) j = bitEquiv (c' ⟨j.1, by omega⟩) := by
      rw [hesymm, hmul_eq]
      have hφ_eq : φ c' = eLin (fun i : Fin N => c' ⟨i.1, by omega⟩) := rfl
      rw [hφ_eq]
      change bitEquiv (eLin.symm (eLin (fun i : Fin N => c' ⟨i.1, by omega⟩)) j) = _
      rw [eLin.symm_apply_apply]
    change eBits ((α : K) * eBits.symm v) j = _
    rw [hestep]
    simp only [c', map_add, map_mul, Bool.add_eq_xor, Bool.mul_eq_and]
    congr 1
    · by_cases hj : 0 < j.1
      · simp [hj, c]
      · simp [hj, Bool.zero_eq_false]
    · simp only [c, bitEquiv.apply_symm_apply]
      cases bitEquiv (p.coeff j.1)
      · simp
      · simp only [Bool.and_true, ↓reduceIte]
        exact congrArg v (Fin.ext (by dsimp only; omega))
  -- Synthesize all `N` coordinates of `step` using at most `4 * N + 1` De Morgan gates.
  have hstep_comp : complexity Boolean.interpretation step ≤ 4 * N + 1 := by
    have hfalse : Synthesis Boolean.interpretation (inputs N) {fun _ => false} 1 :=
      Synthesis.const false
    have hfam : Synthesis Boolean.interpretation (inputs N ∪ {fun _ => false})
        (Set.range fun j : Fin N => fun v : BitString N => step v j) (4 * N) := by
      have h := Synthesis.family (s := inputs N ∪ {fun _ => false})
        (fun j : Fin N => fun v : BitString N => step v j) (fun _ => 4) fun j => by
        let f1 : BooleanFunction N :=
          if h : 0 < j.1 then fun v => v ⟨j.1 - 1, by omega⟩ else fun _ => false
        let f2 : BooleanFunction N :=
          if bitEquiv (p.coeff j.1) then fun v => v ⟨N - 1, by omega⟩ else fun _ => false
        have hf1 : f1 ∈ inputs N ∪ {fun _ => false} := by
          by_cases h : 0 < j.1
          · exact Or.inl ⟨⟨j.1 - 1, by omega⟩, by simp [f1, h]⟩
          · exact Or.inr (by simp [f1, h])
        have hf2 : f2 ∈ inputs N ∪ {fun _ => false} := by
          by_cases h : bitEquiv (p.coeff j.1)
          · exact Or.inl ⟨⟨N - 1, by omega⟩, by simp [f2, h]⟩
          · exact Or.inr (by simp [f2, h])
        have hxor := Synthesis.xor (s := inputs N ∪ {fun _ => false})
          (Synthesis.of_mem hf1) (Synthesis.of_mem hf2)
        have heq : (fun v => f1 v ^^ f2 v) = fun v => step v j := by
          funext v
          rw [hstep_coord v j]
          by_cases h1 : 0 < j.1 <;> by_cases h2 : bitEquiv (p.coeff j.1) = true <;>
            simp [f1, f2, h1, h2]
        rw [heq] at hxor
        exact hxor
      simpa [mul_comm] using h
    obtain ⟨circ, hcomp, hsize⟩ := (hfalse.trans hfam).exists_circuit_outputs
    exact (complexity_le_of_computes circ hcomp).trans (by omega)
  refine ⟨step, hstep_comp, ?_⟩
  -- Prove `step^[t] (eBits a) = eBits (α^t * a)` and deduce pairwise independence from
  -- `polynomialHash 2`.
  have hstep_iter : ∀ (t : ℕ) (v : BitString N),
      step^[t] v = eBits ((α : K) ^ t * eBits.symm v) := by
    intro t
    induction t with
    | zero => intro v; simp
    | succ t ih =>
      intro v
      rw [Function.iterate_succ_apply', ih v]
      simp only [step, AddEquiv.symm_apply_apply, pow_succ', mul_assoc]
  have hpow_inj : Function.Injective (fun t : Fin m => (α : K) ^ t.1) := by
    intro t₁ t₂ heq
    wlog hle : t₁.1 ≤ t₂.1 generalizing t₁ t₂
    · exact (this heq.symm (by omega)).symm
    have hu : α ^ t₁.1 = α ^ t₂.1 := Units.ext (by simpa using heq)
    have hdiff : α ^ (t₂.1 - t₁.1) = 1 := by
      have hmul : α ^ (t₂.1 - t₁.1) * α ^ t₁.1 = 1 * α ^ t₁.1 := by
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hu]
      exact mul_right_cancel hmul
    have hdvd : orderOf α ∣ t₂.1 - t₁.1 := orderOf_dvd_of_pow_eq_one hdiff
    by_cases h0 : t₂.1 - t₁.1 = 0
    · exact Fin.ext (by omega)
    · have hge := Nat.le_of_dvd (by omega) hdvd
      omega
  let seedEquiv : (BitString N × BitString N) ≃ (Fin 2 → K) :=
    { toFun := fun ab i => if i.1 = 0 then eBits.symm ab.2 else eBits.symm ab.1
      invFun := fun c => (eBits (c ⟨1, by decide⟩), eBits (c ⟨0, by decide⟩))
      left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun c => funext fun i => by fin_cases i <;> simp }
  have hhash2 : IsKWiseIndependentHash 2
      (fun (ab : BitString N × BitString N) (t : Fin m) =>
        eBits (polynomialHash (seedEquiv ab) ((α : K) ^ t.1))) :=
    (((isKWiseIndependentHash_polynomialHash (F := K) 2).comp hpow_inj).map_equiv
      eBits.toEquiv).comp_seedEquiv seedEquiv
  have hgen_eq :
      (fun (ab : BitString N × BitString N) (t : Fin m) (i : Fin N) =>
        (step^[t.1] ab.1) i ^^ ab.2 i) =
      fun ab t => eBits (polynomialHash (seedEquiv ab) ((α : K) ^ t.1)) := by
    funext ⟨a, b⟩ t
    have hpoly : polynomialHash (seedEquiv (a, b)) ((α : K) ^ t.1) =
        eBits.symm b + (α : K) ^ t.1 * eBits.symm a := by
      simp [polynomialHash, Fin.sum_univ_two, seedEquiv, mul_comm]
    rw [hpoly, map_add, AddEquiv.apply_symm_apply, hstep_iter]
    funext i
    simp [Pi.add_apply, Bool.add_eq_xor, Bool.xor_comm]
  rw [hgen_eq]
  exact isDWiseIndependent_of_isKWiseIndependentHash (by decide : 1 ≤ 2) hhash2

end Papers.arxiv_2512_01276
