module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Fooling
public import Papers.arxiv_2507_18796.HaarMoments
public import Papers.arxiv_2507_18796.SubspaceDefs
import CslibFrontier.Foundations.BooleanAnalysis.Fourier

/-!
# Approximate `t`-design property of random phased subspace states (Appendix A)

This module proves **Appendix A** of `arXiv:2507.18796`: for every `t ≤ d ≤ n` and every
`2t`-wise independent (or uniform) phase distribution `μf`, the `d`-dimensional random phased
subspace state ensemble `{|ψ_{S,f}⟩}` forms an `O(2^{t - d})`-approximate state `t`-design
(explicitly `(10 * 2^t / 2^d)`-approximate).

## Main definitions

* `Papers.arxiv_2507_18796.phasedSubspaceMomentFixed`: `t`-th moment averaged over phases `f`.
* `Papers.arxiv_2507_18796.symSubsetMix`: uniform mixture of `|Sym_X⟩⟨Sym_X|` over `t`-subsets.
* `Papers.arxiv_2507_18796.phasedSubspaceEnsemble`: random phased subspace state ensemble.

## Main results

* `Papers.arxiv_2507_18796.isApproxStateDesign_phasedSubspace`: Appendix A — `{|ψ_{S,f}⟩}`
  is a `(10 * 2^t / 2^d)`-approximate state `t`-design for any `2t`-wise independent phase
  distribution `μf`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Appendix A: Approximate `t`-design property of random phased subspace states -/

/-- Exact `t`-th moment matrix of phased subspace states for a fixed subspace `S` averaged over a
phase distribution `μf`. -/
noncomputable def phasedSubspaceMomentFixed {n d : ℕ} (S : SubspaceDim n d) (t : ℕ)
    (μf : PMF ((Fin n → Bool) → Bool)) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  ∑ f : (Fin n → Bool) → Bool,
    ((μf f).toReal : ℂ) • tensorPowMatrix t (Cslib.Quantum.pureState (phasedSubspaceState S f))

/-- Definitional formula for `phasedSubspaceMomentFixed`. -/
theorem phasedSubspaceMomentFixed_eq {n d : ℕ} (S : SubspaceDim n d) (t : ℕ)
    (μf : PMF ((Fin n → Bool) → Bool)) :
    phasedSubspaceMomentFixed S t μf =
      ∑ f : (Fin n → Bool) → Bool,
        ((μf f).toReal : ℂ) •
          tensorPowMatrix t (Cslib.Quantum.pureState (phasedSubspaceState S f)) := by
  rfl

/-- Uniform symmetric distinct-subset mixture `C(2^d, t)⁻¹ ∑_{X ⊆ S, #X = t} |Sym_X⟩⟨Sym_X|`. -/
noncomputable def symSubsetMix {n : ℕ} (A : Finset (Fin n → Bool)) (t : ℕ) :
    Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
  ((Nat.choose A.card t : ℝ) : ℂ)⁻¹ •
    ∑ X ∈ A.powersetCard t, Cslib.Quantum.pureState (symSetVec n t X)

/-- Phase-averaging lemma (`eq:append`, `main.tex` L883–887): when `μf` is `2t`-wise independent,
the `(a, b)` entry of `phasedSubspaceMomentFixed S t μf` equals `2^{-dt}` if `a, b` take values
in `S` and every bitstring occurs an even number of times in `(a, b)`, and `0` otherwise. -/
private theorem phasedSubspaceMomentFixed_apply {n d t : ℕ} (S : SubspaceDim n d)
    {μf : PMF ((Fin n → Bool) → Bool)}
    (hμf : Cslib.BitString.IsKWiseIndependent (2 * t) μf)
    (a b : Fin t → Fin n → Bool) :
    phasedSubspaceMomentFixed S t μf a b =
      if (∀ i, a i ∈ subspaceBitstrings S) ∧ (∀ i, b i ∈ subspaceBitstrings S) ∧
          (∀ z : Fin n → Bool,
            Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
              #(Finset.univ.filter fun i : Fin t => b i = z))) then
        (((2 : ℝ) ^ (d * t) : ℝ) : ℂ)⁻¹
      else 0 := by
  classical
  let oddSet : Finset (Fin n → Bool) := Finset.univ.filter fun z =>
    ¬ Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
      #(Finset.univ.filter fun i : Fin t => b i = z))
  have hodd_card : oddSet.card ≤ 2 * t := by
    have hsub : oddSet ⊆ Finset.univ.image a ∪ Finset.univ.image b := by
      intro z hz
      have hne := (Finset.mem_filter.mp hz).2
      have hpos : 0 < #(Finset.univ.filter fun i : Fin t => a i = z) +
          #(Finset.univ.filter fun i : Fin t => b i = z) := by
        by_contra h0
        have h0' : #(Finset.univ.filter fun i : Fin t => a i = z) +
            #(Finset.univ.filter fun i : Fin t => b i = z) = 0 := by omega
        exact hne (h0' ▸ Even.zero)
      rcases Nat.pos_iff_ne_zero.mp hpos with hpos'
      by_cases ha : 0 < #(Finset.univ.filter fun i : Fin t => a i = z)
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp ha
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2⟩)
      · have hb : 0 < #(Finset.univ.filter fun i : Fin t => b i = z) := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hb
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2⟩)
    calc
      oddSet.card ≤ (Finset.univ.image a ∪ Finset.univ.image b).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image a).card + (Finset.univ.image b).card := Finset.card_union_le _ _
      _ ≤ t + t := add_le_add
        (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
      _ = 2 * t := by ring
  have hchi : ∀ f : (Fin n → Bool) → Bool,
      (∏ i : Fin t, (if f (a i) then (-1 : ℂ) else 1) * (if f (b i) then (-1 : ℂ) else 1)) =
        ((Cslib.BitString.chi ℝ oddSet f : ℝ) : ℂ) := fun f => by
    let sgn : Bool → ℝ := fun c => if c then -1 else 1
    have hsgn_sq : ∀ c : Bool, sgn c * sgn c = 1 := fun c => by cases c <;> simp [sgn]
    have hsgn_pow : ∀ (c : Bool) (m : ℕ), sgn c ^ m = if Even m then 1 else sgn c := fun c m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by
            obtain ⟨k, rfl⟩ := hm; rintro ⟨l, hl⟩; omega
          simp [hm, hodd]
        · have hev : Even (m + 1) := by
            rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
            · exact absurd h hm
            · exact ⟨k + 1, by ring⟩
          simp [hm, hev, hsgn_sq]
    have hR : (∏ i : Fin t, sgn (f (a i)) * sgn (f (b i))) =
        Cslib.BitString.chi ℝ oddSet f := by
      rw [Finset.prod_mul_distrib]
      have hfa : (∏ i : Fin t, sgn (f (a i))) =
          ∏ z : Fin n → Bool, sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => a i = z) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := a) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun z _ => ?_
        rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
      have hfb : (∏ i : Fin t, sgn (f (b i))) =
          ∏ z : Fin n → Bool, sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => b i = z) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := b) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun z _ => ?_
        rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
      rw [hfa, hfb, ← Finset.prod_mul_distrib]
      have hprod_eq : (∏ z : Fin n → Bool,
          sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => a i = z) *
            sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => b i = z)) =
          ∏ z ∈ oddSet, sgn (f z) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun z => ¬ Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
            #(Finset.univ.filter fun i : Fin t => b i = z)))]
        have h1 : ∏ z ∈ Finset.univ.filter (fun z =>
              ¬ ¬ Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
                #(Finset.univ.filter fun i : Fin t => b i = z))),
            (sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => a i = z) *
              sgn (f z) ^ #(Finset.univ.filter fun i : Fin t => b i = z)) = 1 := by
          refine Finset.prod_eq_one fun z hz => ?_
          rw [← pow_add, hsgn_pow, ite_eq_left (not_not.mp (Finset.mem_filter.mp hz).2)]
        rw [h1, mul_one]
        refine Finset.prod_congr rfl fun z hz => ?_
        rw [← pow_add, hsgn_pow, ite_eq_right (Finset.mem_filter.mp hz).2]
      rw [hprod_eq, Cslib.BitString.chi]
      refine Finset.prod_congr rfl fun z _ => ?_
      cases f z <;> simp [sgn]
    have hcast : (∏ i : Fin t,
      (if f (a i) then (-1 : ℂ) else 1) * (if f (b i) then (-1 : ℂ) else 1)) =
        ((∏ i : Fin t, sgn (f (a i)) * sgn (f (b i)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul]
      cases f (a i) <;> cases f (b i) <;> simp [sgn]
    rw [hcast, hR]
  simp only [phasedSubspaceMomentFixed, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensorPowMatrix_apply, Cslib.Quantum.pureState_apply, phasedSubspaceState_apply]
  by_cases hmem : (∀ i, a i ∈ subspaceBitstrings S) ∧ (∀ i, b i ∈ subspaceBitstrings S)
  · have hterm : ∀ f : (Fin n → Bool) → Bool,
        ((μf f).toReal : ℂ) *
          ∏ i : Fin t,
            ((if a i ∈ subspaceBitstrings S then
                ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (a i) then -1 else 1) else 0) *
              star (if b i ∈ subspaceBitstrings S then
                ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (b i) then -1 else 1) else 0)) =
        ((((2 : ℝ) ^ (d * t) : ℝ) : ℂ)⁻¹) *
          (((μf f).toReal * Cslib.BitString.chi ℝ oddSet f : ℝ) : ℂ) := fun f => by
      have hprod : (∏ i : Fin t,
          ((if a i ∈ subspaceBitstrings S then
              ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (a i) then -1 else 1) else 0) *
            star (if b i ∈ subspaceBitstrings S then
              ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (b i) then -1 else 1) else 0))) =
          ((((2 : ℝ) ^ (d * t) : ℝ) : ℂ)⁻¹) *
            ((Cslib.BitString.chi ℝ oddSet f : ℝ) : ℂ) := by
        rw [← hchi f]
        have hstep : ∀ i : Fin t,
            (if a i ∈ subspaceBitstrings S then
                ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (a i) then -1 else 1) else 0) *
              star (if b i ∈ subspaceBitstrings S then
                ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (b i) then -1 else 1) else 0) =
            ((((2 : ℝ) ^ d : ℝ) : ℂ)⁻¹) *
              ((if f (a i) then (-1 : ℂ) else 1) * (if f (b i) then (-1 : ℂ) else 1)) := fun i => by
          rw [ite_eq_left (hmem.1 i), ite_eq_left (hmem.2 i), star_mul', Complex.star_def,
            Complex.conj_ofReal]
          have hst : (starRingEnd ℂ) (if f (b i) then (-1 : ℂ) else 1) =
              if f (b i) then (-1 : ℂ) else 1 := by
            cases f (b i) <;> simp
          rw [hst]
          have hsq : (((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ)) =
              (((2 : ℝ) ^ d : ℝ) : ℂ)⁻¹ := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
          linear_combination ((if f (a i) then (-1 : ℂ) else 1) *
            (if f (b i) then (-1 : ℂ) else 1)) * hsq
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, ← pow_mul]
      rw [hprod, Complex.ofReal_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
    by_cases heven : ∀ z : Fin n → Bool,
        Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
          #(Finset.univ.filter fun i : Fin t => b i = z))
    · rw [ite_eq_left ⟨hmem.1, hmem.2, heven⟩]
      have hodd_empty : oddSet = ∅ := by
        ext z; simp [oddSet, heven z]
      have hsum1 : ∑ f : (Fin n → Bool) → Bool,
          (μf f).toReal * Cslib.BitString.chi ℝ oddSet f = 1 := by
        simp [hodd_empty, Cslib.BitString.chi, Cslib.Probability.PMF.sum_toReal]
      rw [hsum1, Complex.ofReal_one, mul_one]
    · rw [ite_eq_right (by tauto)]
      have hodd_ne : oddSet.Nonempty := by
        push Not at heven
        obtain ⟨z, hz⟩ := heven
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_even_iff_odd.mpr hz⟩⟩
      have hbias0 : ∑ f : (Fin n → Bool) → Bool,
          (μf f).toReal * Cslib.BitString.chi ℝ oddSet f = 0 := by
        have h := hμf oddSet hodd_ne hodd_card
        simpa [Cslib.BitString.bias] using h
      rw [hbias0, Complex.ofReal_zero, mul_zero]
  · rw [ite_eq_right (by tauto)]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hprod0 : (∏ i : Fin t,
        ((if a i ∈ subspaceBitstrings S then
            ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (a i) then -1 else 1) else 0) *
          star (if b i ∈ subspaceBitstrings S then
            ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (b i) then -1 else 1) else 0))) = 0 := by
      by_cases ha : ∀ i, a i ∈ subspaceBitstrings S
      · have hb : ¬ ∀ i, b i ∈ subspaceBitstrings S := fun hb => hmem ⟨ha, hb⟩
        push Not at hb
        obtain ⟨i, hi⟩ := hb
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      · push Not at ha
        obtain ⟨i, hi⟩ := ha
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod0, mul_zero]

/-- Trace distance between `phasedSubspaceMomentFixed S t μf` and
`symSubsetMix (subspaceBitstrings S) t` is at most `2 * t^2 / 2^d` (`main.tex` L896–900). -/
private theorem traceNorm_phasedSubspaceMomentFixed_sub_symSubsetMix_le {n d t : ℕ}
    (S : SubspaceDim n d) (htd : t ≤ d) {μf : PMF ((Fin n → Bool) → Bool)}
    (hμf : Cslib.BitString.IsKWiseIndependent (2 * t) μf) :
    (phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t).traceNorm ≤
      2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d := by
  classical
  let P_S : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
    ∑ X ∈ (subspaceBitstrings S).powersetCard t, Cslib.Quantum.pureState (symSetVec n t X)
  let c : ℝ := (t.factorial : ℝ) / (2 : ℝ) ^ (d * t)
  have hc_pos : 0 ≤ c := by positivity
  -- Show `phasedSubspaceMomentFixed S t μf - c • P_S` is positive semidefinite!
  -- In fact, its entries are zero whenever `a` or `b` is injective, and equal
  -- `phasedSubspaceMomentFixed`
  -- on non-injective `(a, b)`, which equals `∑ f, p_f |v_f^{nondist}⟩⟨v_f^{nondist}|`!
  have hP_entry : ∀ a b : Fin t → Fin n → Bool,
      ((c : ℂ) • P_S) a b =
        if Function.Injective a ∧ Function.Injective b ∧
            (∀ i, a i ∈ subspaceBitstrings S) ∧ (∀ i, b i ∈ subspaceBitstrings S) ∧
            Finset.image a Finset.univ = Finset.image b Finset.univ then
          (((2 : ℝ) ^ (d * t) : ℝ) : ℂ)⁻¹
        else 0 := by
    intro a b
    simp only [P_S, Matrix.smul_apply, Matrix.sum_apply, Cslib.Quantum.pureState_apply,
      symSetVec_apply, smul_eq_mul]
    by_cases hcond : Function.Injective a ∧ Function.Injective b ∧
        (∀ i, a i ∈ subspaceBitstrings S) ∧ (∀ i, b i ∈ subspaceBitstrings S) ∧
        Finset.image a Finset.univ = Finset.image b Finset.univ
    · rw [ite_eq_left hcond]
      let X0 := Finset.image a Finset.univ
      have hX0_mem : X0 ∈ (subspaceBitstrings S).powersetCard t := by
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcond.2.2.1 i
        · rw [Finset.card_image_of_injective _ hcond.1, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_eq_single X0]
      · simp only [X0, hcond.1, hcond.2.1, hcond.2.2.2.2, and_self, ↓reduceIte, star_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        have hfac_ne : ((t.factorial : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
        simp only [c, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
        field_simp [hfac_ne]
      · intro X _ hXne
        have h1 : ¬ (Function.Injective a ∧ Finset.image a Finset.univ = X) := fun h =>
          hXne h.2.symm
        simp [h1]
      · intro h; exact absurd hX0_mem h
    · rw [ite_eq_right hcond]
      have h0 : ∑ X ∈ (subspaceBitstrings S).powersetCard t,
          (if Function.Injective a ∧ Finset.image a Finset.univ = X then
              (((t.factorial : ℝ).sqrt : ℝ) : ℂ)⁻¹ else 0) *
            star (if Function.Injective b ∧ Finset.image b Finset.univ = X then
              (((t.factorial : ℝ).sqrt : ℝ) : ℂ)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun X hX => ?_
        split_ifs with h1 h2
        · exfalso; apply hcond
          obtain ⟨hXsub, _⟩ := Finset.mem_powersetCard.mp hX
          exact ⟨h1.1, h2.1,
            fun i => hXsub (h1.2 ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)),
            fun i => hXsub (h2.2 ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)),
            h1.2.trans h2.2.symm⟩
        · simp
        · simp
        · simp
      rw [h0, mul_zero]
  have hdiff_eq : phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S =
      ∑ f : (Fin n → Bool) → Bool,
        ((μf f).toReal : ℂ) •
          Cslib.Quantum.pureState (WithLp.toLp 2 fun a : Fin t → Fin n → Bool =>
            if Function.Injective a then 0
            else (tensorPowState t (phasedSubspaceState S f)).ofLp a) := by
    ext a b
    -- First show that if `a` is injective (or `b` is injective), the two sides match!
    have heven_inj : ∀ x y : Fin t → Fin n → Bool, Function.Injective x →
        (∀ z : Fin n → Bool,
          Even (#(Finset.univ.filter fun i : Fin t => x i = z) +
            #(Finset.univ.filter fun i : Fin t => y i = z))) →
        Function.Injective y ∧ Finset.image x Finset.univ = Finset.image y Finset.univ := by
      intro x y hx hev
      have hcount_x : ∀ z : Fin n → Bool,
          #(Finset.univ.filter fun i : Fin t => x i = z) =
            if z ∈ Finset.image x Finset.univ then 1 else 0 := fun z => by
        by_cases hz : z ∈ Finset.image x Finset.univ
        · rw [ite_eq_left hz]
          obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hz
          have hf : (Finset.univ.filter fun i : Fin t => x i = x i0) = {i0} := by
            ext i; simp [hx.eq_iff]
          rw [hf, Finset.card_singleton]
        · rw [ite_eq_right hz]
          have hf : (Finset.univ.filter fun i : Fin t => x i = z) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h; exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
          rw [hf, Finset.card_empty]
      have hge1 : ∀ z ∈ Finset.image x Finset.univ,
          1 ≤ #(Finset.univ.filter fun i : Fin t => y i = z) := by
        intro z hz
        have h := hev z
        rw [hcount_x z, ite_eq_left hz] at h
        by_contra h0
        have h0' : #(Finset.univ.filter fun i : Fin t => y i = z) = 0 := by omega
        rw [h0'] at h
        exact absurd h (by decide)
      have hsub : Finset.image x Finset.univ ⊆ Finset.image y Finset.univ := by
        intro z hz
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (hge1 z hz)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hcard_x : (Finset.image x Finset.univ).card = t := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      have hcard_y_le : (Finset.image y Finset.univ).card ≤ t :=
        Finset.card_image_le.trans (by simp)
      have himg : Finset.image x Finset.univ = Finset.image y Finset.univ :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_inj : Function.Injective y := by
        have hcard_y : (Finset.image y Finset.univ).card = (Finset.univ : Finset (Fin t)).card := by
          rw [← himg, hcard_x, Finset.card_univ, Fintype.card_fin]
        exact fun i j hij => (Finset.card_image_iff.mp hcard_y) (Finset.mem_univ i)
          (Finset.mem_univ j) hij
      exact ⟨hy_inj, himg⟩
    have hRHS_entry : (∑ f : (Fin n → Bool) → Bool,
          ((μf f).toReal : ℂ) •
            Cslib.Quantum.pureState (WithLp.toLp 2 fun u : Fin t → Fin n → Bool =>
              if Function.Injective u then 0
              else (tensorPowState t (phasedSubspaceState S f)).ofLp u)) a b =
        if ¬ Function.Injective a ∧ ¬ Function.Injective b then
          phasedSubspaceMomentFixed S t μf a b
        else 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pureState_apply,
        phasedSubspaceMomentFixed, ← pureState_tensorPowState]
      by_cases hna : Function.Injective a
      · simp [hna]
      · by_cases hnb : Function.Injective b
        · simp [hna, hnb]
        · simp [hna, hnb]
    rw [Matrix.sub_apply, hRHS_entry, phasedSubspaceMomentFixed_apply S hμf, hP_entry]
    by_cases ha : Function.Injective a
    · simp only [ha, not_true_eq_false, false_and, ↓reduceIte]
      by_cases hcond : (∀ i, a i ∈ subspaceBitstrings S) ∧ (∀ i, b i ∈ subspaceBitstrings S) ∧
          (∀ z : Fin n → Bool,
            Even (#(Finset.univ.filter fun i : Fin t => a i = z) +
              #(Finset.univ.filter fun i : Fin t => b i = z)))
      · obtain ⟨hb, himg⟩ := heven_inj a b ha hcond.2.2
        rw [ite_eq_left hcond, ite_eq_left ⟨trivial, hb, hcond.1, hcond.2.1, himg⟩, sub_self]
      · rw [ite_eq_right hcond, ite_eq_right]
        · simp
        · rintro ⟨_, hb, hma, hmb, himg⟩
          apply hcond
          refine ⟨hma, hmb, fun z => ?_⟩
          have hcx : #(Finset.univ.filter fun i : Fin t => a i = z) =
              if z ∈ Finset.image a Finset.univ then 1 else 0 := by
            by_cases hz : z ∈ Finset.image a Finset.univ
            · rw [ite_eq_left hz]; obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hz
              have hf : (Finset.univ.filter fun i : Fin t => a i = a i0) = {i0} := by
                ext i; simp [ha.eq_iff]
              rw [hf, Finset.card_singleton]
            · rw [ite_eq_right hz]
              have hf : (Finset.univ.filter fun i : Fin t => a i = z) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false]
                intro h; exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
              rw [hf, Finset.card_empty]
          have hcy : #(Finset.univ.filter fun i : Fin t => b i = z) =
              if z ∈ Finset.image b Finset.univ then 1 else 0 := by
            by_cases hz : z ∈ Finset.image b Finset.univ
            · rw [ite_eq_left hz]; obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hz
              have hf : (Finset.univ.filter fun i : Fin t => b i = b i0) = {i0} := by
                ext i; simp [hb.eq_iff]
              rw [hf, Finset.card_singleton]
            · rw [ite_eq_right hz]
              have hf : (Finset.univ.filter fun i : Fin t => b i = z) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false]
                intro h; exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
              rw [hf, Finset.card_empty]
          rw [hcx, hcy, himg]
          split_ifs <;> decide
    · by_cases hb : Function.Injective b
      · simp only [ha, hb, not_true_eq_false, and_false, false_and, ↓reduceIte, sub_zero]
        rw [ite_eq_right]
        rintro ⟨_, _, hev⟩
        have hev' : ∀ z, Even (#(Finset.univ.filter fun i : Fin t => b i = z) +
            #(Finset.univ.filter fun i : Fin t => a i = z)) := fun z => by
          rw [add_comm]; exact hev z
        exact ha (heven_inj b a hb hev').1
      · simp [ha, hb]
  have hrem_psd : (phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S).PosSemidef := by
    rw [hdiff_eq]
    have hsum_psd : ∀ (fs : Finset ((Fin n → Bool) → Bool)),
        (∑ f ∈ fs, ((μf f).toReal : ℂ) •
          Cslib.Quantum.pureState (WithLp.toLp 2 fun a : Fin t → Fin n → Bool =>
            if Function.Injective a then 0
            else (tensorPowState t (phasedSubspaceState S f)).ofLp a)).PosSemidef := by
      intro fs
      induction fs using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert f fs hf ih =>
        rw [Finset.sum_insert hf]
        refine Matrix.PosSemidef.add ?_ ih
        have hps := Cslib.Quantum.posSemidef_pureState
          (WithLp.toLp 2 fun a : Fin t → Fin n → Bool =>
            if Function.Injective a then 0
            else (tensorPowState t (phasedSubspaceState S f)).ofLp a)
        have hp : (0 : ℝ) ≤ (μf f).toReal := ENNReal.toReal_nonneg
        simpa [Complex.real_smul] using hps.smul hp
    exact hsum_psd Finset.univ
  have htr_M : (phasedSubspaceMomentFixed S t μf).trace = 1 := by
    simp only [phasedSubspaceMomentFixed, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have hterm : ∀ f,
      (tensorPowMatrix t (Cslib.Quantum.pureState (phasedSubspaceState S f))).trace = 1 :=
      fun f => by
        rw [← pureState_tensorPowState]
        have hnorm : ‖tensorPowState t (phasedSubspaceState S f)‖ = 1 := by
          rw [norm_tensorPowState, norm_phasedSubspaceState, one_pow]
        exact (Cslib.Quantum.isDensityMatrix_pureState hnorm).trace_eq_one
    simp_rw [hterm, mul_one, ← Complex.ofReal_sum, Cslib.Probability.PMF.sum_toReal,
      Complex.ofReal_one]
  have htr_P : P_S.trace = ((Nat.choose (2 ^ d) t : ℝ) : ℂ) := by
    simp only [P_S, Matrix.trace_sum]
    have hterm : ∀ X ∈ (subspaceBitstrings S).powersetCard t,
        (Cslib.Quantum.pureState (symSetVec n t X)).trace = 1 := fun X hX => by
      have h1 := inner_symSetVec (X := X) (Y := X) (Finset.mem_powersetCard.mp hX).2
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖symSetVec n t X‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      have hnorm : ‖symSetVec n t X‖ = 1 := by nlinarith [norm_nonneg (symSetVec n t X)]
      exact (Cslib.Quantum.isDensityMatrix_pureState hnorm).trace_eq_one
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      card_subspaceBitstrings S, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
  have hw_le1 : c * (Nat.choose (2 ^ d) t : ℝ) ≤ 1 := by
    have htr_nn : 0 ≤ (phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S).trace.re := by
      have := traceNorm_eq_re_trace_of_posSemidef hrem_psd
      linarith [Matrix.traceNorm_nonneg (phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S)]
    rw [Matrix.trace_sub, Matrix.trace_smul, htr_M, htr_P, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re] at htr_nn
    linarith
  have hw_ge : 1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ d ≤ c * (Nat.choose (2 ^ d) t : ℝ) := by
    have ht_le_2d : t ≤ 2 ^ d := htd.trans Nat.lt_two_pow_self.le
    have hnat : Nat.choose (2 ^ d) t * t.factorial = ∏ j : Fin t, (2 ^ d - j.val) := by
      have h1 := card_distinct_tuples_subspace (t := t) S
      let T := Finset.univ.filter fun a : Fin t → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a
      let U := (subspaceBitstrings S).powersetCard t
      have hmaps : ∀ a ∈ T, Finset.image a Finset.univ ∈ U := fun a ha => by
        obtain ⟨hmem, hinj⟩ := (Finset.mem_filter.mp ha).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hfib : ∀ X ∈ U, #(T.filter fun a => Finset.image a Finset.univ = X) = t.factorial := by
        intro X hX
        obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.mp hX
        rw [← card_injective_image_eq hXcard]
        congr 1; ext a; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hinj⟩, rfl⟩; exact ⟨hinj, rfl⟩
        · rintro ⟨hinj, rfl⟩
          exact ⟨⟨fun i => hXsub (Finset.mem_image_of_mem a (Finset.mem_univ i)), hinj⟩, rfl⟩
      have hUcard : U.card = Nat.choose (2 ^ d) t := by
        rw [Finset.card_powersetCard, card_subspaceBitstrings S]
      rw [← hUcard, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hfib,
        ← Finset.card_eq_sum_card_fiberwise hmaps]
      exact h1
    have hprod_eq : c * (Nat.choose (2 ^ d) t : ℝ) =
        ∏ j : Fin t, (1 - (j.val : ℝ) / (2 : ℝ) ^ d) := by
      have hcast : (Nat.choose (2 ^ d) t : ℝ) * (t.factorial : ℝ) =
          ∏ j : Fin t, ((2 : ℝ) ^ d - (j.val : ℝ)) := by
        have h : ((Nat.choose (2 ^ d) t * t.factorial : ℕ) : ℝ) =
            ((∏ j : Fin t, (2 ^ d - j.val) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_prod] at h
        rw [h]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Nat.cast_sub (j.isLt.le.trans ht_le_2d), Nat.cast_pow, Nat.cast_ofNat]
      have h2dt : (2 : ℝ) ^ (d * t) = ∏ _j : Fin t, (2 : ℝ) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      dsimp only [c]
      rw [div_mul_eq_mul_div, mul_comm (t.factorial : ℝ), hcast, h2dt, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sub_div, div_self (by positivity)]
    rw [hprod_eq]
    have h1 := one_sub_sum_le_prod_one_sub (fun j : Fin t => (j.val : ℝ) / (2 : ℝ) ^ d)
      (fun j => by positivity) (fun j => by
        rw [div_le_one (by positivity)]
        exact_mod_cast j.isLt.le.trans ht_le_2d)
    have hsum : ∑ j : Fin t, (j.val : ℝ) / (2 : ℝ) ^ d ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ d := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        ∑ j : Fin t, (j.val : ℝ) ≤ ∑ _j : Fin t, (t : ℝ) :=
          Finset.sum_le_sum fun j _ => by exact_mod_cast j.isLt.le
        _ = (t : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sq]
    linarith
  have hP_norm : P_S.traceNorm = (Nat.choose (2 ^ d) t : ℝ) := by
    have h1 := traceNorm_sum_orth_pureState ((subspaceBitstrings S).powersetCard t)
      (fun X => symSetVec n t X)
      (fun X hX Y _ => inner_symSetVec (Finset.mem_powersetCard.mp hX).2)
      (fun _ => 1)
    simpa [P_S, Finset.card_powersetCard, card_subspaceBitstrings S] using h1
  have hsplit : phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t =
      (phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S) +
        ((c - (Nat.choose (2 ^ d) t : ℝ)⁻¹ : ℝ) : ℂ) • P_S := by
    simp only [symSubsetMix, P_S, card_subspaceBitstrings S, Complex.ofReal_sub,
      Complex.ofReal_inv, sub_smul]
    abel
  rw [hsplit]
  calc
    ((phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S) +
        ((c - (Nat.choose (2 ^ d) t : ℝ)⁻¹ : ℝ) : ℂ) • P_S).traceNorm
        ≤ (phasedSubspaceMomentFixed S t μf - (c : ℂ) • P_S).traceNorm +
            (((c - (Nat.choose (2 ^ d) t : ℝ)⁻¹ : ℝ) : ℂ) • P_S).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ = (1 - c * (Nat.choose (2 ^ d) t : ℝ)) +
          |c - (Nat.choose (2 ^ d) t : ℝ)⁻¹| * (Nat.choose (2 ^ d) t : ℝ) := by
      rw [traceNorm_eq_re_trace_of_posSemidef hrem_psd, Matrix.trace_sub, Matrix.trace_smul,
        htr_M, htr_P, smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hP_norm]
    _ = 2 * (1 - c * (Nat.choose (2 ^ d) t : ℝ)) := by
      have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ d) t : ℝ) := by
        exact_mod_cast Nat.choose_pos (htd.trans Nat.lt_two_pow_self.le)
      have hc_le : c ≤ (Nat.choose (2 ^ d) t : ℝ)⁻¹ :=
        le_of_mul_le_mul_right (by rw [inv_mul_cancel₀ hch_pos.ne']; exact hw_le1) hch_pos
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hch_pos.ne']
      ring
    _ ≤ 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d := by
      have hmul := mul_div_assoc (2 : ℝ) ((t : ℝ) ^ 2) ((2 : ℝ) ^ d)
      linarith

/-- Trace distance between the Haar `t`-th moment and the full distinct-subset symmetric mixture
`symSubsetMix Finset.univ t` is at most `2 * t^2 / 2^n` (`main.tex` L910–914). -/
private theorem traceNorm_haarStateMoment_sub_symSubsetMix_le {n t : ℕ} (htn : t ≤ n) :
    (haarStateMoment n t - symSubsetMix (Finset.univ : Finset (Fin n → Bool)) t).traceNorm ≤
      2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  classical
  let P_all : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
    ∑ X ∈ (Finset.univ : Finset (Fin n → Bool)).powersetCard t,
      Cslib.Quantum.pureState (symSetVec n t X)
  let c : ℝ := (Nat.choose (2 ^ n + t - 1) t : ℝ)⁻¹
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 ^ n + t - 1) t : ℝ) := by
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 ^ n + t - 1)
  have hrem_psd : (haarStateMoment n t - (c : ℂ) • P_all).PosSemidef := by
    rw [haarStateMoment_eq_symProj n t]
    have hdiff : ((Nat.choose (2 ^ n + t - 1) t : ℂ)⁻¹ • symProj t (Fin n → Bool) -
        (c : ℂ) • P_all) = (c : ℂ) • (symProj t (Fin n → Bool) - P_all) := by
      simp [c, smul_sub]
    rw [hdiff]
    have hsub_psd : (symProj t (Fin n → Bool) - P_all).PosSemidef := by
      -- Show `symProj - P_all` is the compression of `symProj` to non-injective tuples!
      let D : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
        Matrix.diagonal fun a => if Function.Injective a then 0 else 1
      have hblock : symProj t (Fin n → Bool) - P_all =
          Dᴴ * symProj t (Fin n → Bool) * D := by
        ext a b
        have hP_ab : P_all a b =
            if Function.Injective a ∧ Function.Injective b ∧
                Finset.image a Finset.univ = Finset.image b Finset.univ then
              ((t.factorial : ℝ) : ℂ)⁻¹
            else 0 := by
          simp only [P_all, Matrix.sum_apply, Cslib.Quantum.pureState_apply, symSetVec_apply]
          by_cases hcond : Function.Injective a ∧ Function.Injective b ∧
              Finset.image a Finset.univ = Finset.image b Finset.univ
          · rw [ite_eq_left hcond]
            let X0 := Finset.image a Finset.univ
            have hX0 : X0 ∈ (Finset.univ : Finset (Fin n → Bool)).powersetCard t :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                rw [Finset.card_image_of_injective _ hcond.1, Finset.card_univ, Fintype.card_fin]⟩
            rw [Finset.sum_eq_single X0]
            · simp only [X0, hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte, star_inv₀,
                Complex.star_def, Complex.conj_ofReal]
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
            · intro X _ hX; simp [show ¬ (Function.Injective a ∧
              Finset.image a Finset.univ = X) from
                fun h => hX h.2.symm]
            · intro h; exact absurd hX0 h
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun X _ => ?_
            split_ifs with h1 h2
            · exact absurd ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩ hcond
            · simp
            · simp
            · simp
        have hD_ab : (Dᴴ * symProj t (Fin n → Bool) * D) a b =
            if ¬ Function.Injective a ∧ ¬ Function.Injective b then
              symProj t (Fin n → Bool) a b
            else 0 := by
          simp only [D, Matrix.diagonal_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, Finset.sum_mul]
            rw [Finset.sum_eq_single a]
            · by_cases ha : Function.Injective a <;> by_cases hb : Function.Injective b <;>
                simp [ha, hb]
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Matrix.sub_apply, hP_ab, hD_ab, symProj_apply]
        by_cases ha : Function.Injective a
        · simp only [ha, not_true_eq_false, false_and, ↓reduceIte]
          by_cases hb : Function.Injective b
          · by_cases himg : Finset.image a Finset.univ = Finset.image b Finset.univ
            · rw [ite_eq_left ⟨trivial, hb, himg⟩]
              -- Unique permutation `σ` with `b ∘ σ = a`!
              have hcard1 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => b ∘ σ = a) = 1 := by
                have hex : ∃ σ : Equiv.Perm (Fin t), b ∘ σ = a := by
                  have hbij : ∀ i : Fin t, ∃ j : Fin t, b j = a i := fun i => by
                    have hmem : a i ∈ Finset.image b Finset.univ :=
                      himg ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
                    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
                    exact ⟨j, hj⟩
                  choose f hf using hbij
                  have hfinj : Function.Injective f := fun i₁ i₂ h12 =>
                    ha ((hf i₁).symm.trans (congrArg b h12 |>.trans (hf i₂)))
                  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
                    funext hf⟩
                obtain ⟨σ0, hσ0⟩ := hex
                have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => b ∘ σ = a) =
                  {σ0} := by
                  ext σ
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro hσ
                    apply Equiv.ext; intro i
                    exact hb ((congrFun hσ i).trans (congrFun hσ0 i).symm)
                  · rintro rfl; exact hσ0
                rw [hset, Finset.card_singleton]
              rw [hcard1, Nat.cast_one, mul_one, Complex.ofReal_natCast, sub_self]
            · rw [ite_eq_right (by tauto), sub_zero]
              have h0 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => b ∘ σ = a) = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro σ _ hσ
                apply himg
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, rfl⟩; exact ⟨σ i, congrFun hσ i⟩
                · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by simpa using (congrFun hσ (σ.symm j)).symm⟩
              rw [h0, Nat.cast_zero, mul_zero]
          · rw [ite_eq_right (by tauto), sub_zero]
            have h0 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => b ∘ σ = a) = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro σ _ hσ
              apply hb
              intro i j hij
              have h1 : a (σ.symm i) = a (σ.symm j) := by
                have hi := congrFun hσ (σ.symm i)
                have hj := congrFun hσ (σ.symm j)
                simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi hj
                rw [← hi, ← hj, hij]
              exact σ.symm.injective (ha h1)
            rw [h0, Nat.cast_zero, mul_zero]
        · by_cases hb : Function.Injective b
          · simp only [ha, hb, not_true_eq_false, and_false, false_and, ↓reduceIte, sub_zero]
            have h0 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => b ∘ σ = a) = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro σ _ hσ
              apply ha
              intro i j hij
              exact σ.injective (hb ((congrFun hσ i).trans (hij.trans (congrFun hσ j).symm)))
            rw [h0, Nat.cast_zero, mul_zero]
          · simp [ha, hb]
      rw [hblock]
      have hsym_psd : (symProj t (Fin n → Bool)).PosSemidef := by
        have h1 := haarStateMoment_eq_symProj n t
        have hne : (Nat.choose (2 ^ n + t - 1) t : ℂ) ≠ 0 := by
          exact_mod_cast hchoose_pos.ne'
        have h2 : symProj t (Fin n → Bool) =
            ((Nat.choose (2 ^ n + t - 1) t : ℝ) : ℂ) • haarStateMoment n t := by
          rw [h1, smul_smul, Complex.ofReal_natCast, mul_inv_cancel₀ hne, one_smul]
        rw [h2]
        exact (isDensityMatrix_haarStateMoment n t).posSemidef.smul
          (by exact_mod_cast hchoose_pos.le)
      exact hsym_psd.conjTranspose_mul_mul_same D
    simpa [Complex.real_smul] using hsub_psd.smul (inv_nonneg.mpr hchoose_pos.le)
  have htr_P : P_all.trace = ((Nat.choose (2 ^ n) t : ℝ) : ℂ) := by
    simp only [P_all, Matrix.trace_sum]
    have hterm : ∀ X ∈ (Finset.univ : Finset (Fin n → Bool)).powersetCard t,
        (Cslib.Quantum.pureState (symSetVec n t X)).trace = 1 := fun X hX => by
      have h1 := inner_symSetVec (X := X) (Y := X) (Finset.mem_powersetCard.mp hX).2
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖symSetVec n t X‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      have hnorm : ‖symSetVec n t X‖ = 1 := by nlinarith [norm_nonneg (symSetVec n t X)]
      exact (Cslib.Quantum.isDensityMatrix_pureState hnorm).trace_eq_one
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
  have hP_norm : P_all.traceNorm = (Nat.choose (2 ^ n) t : ℝ) := by
    have h1 := traceNorm_sum_orth_pureState
      ((Finset.univ : Finset (Fin n → Bool)).powersetCard t)
      (fun X => symSetVec n t X)
      (fun X hX Y _ => inner_symSetVec (Finset.mem_powersetCard.mp hX).2)
      (fun _ => 1)
    simpa [P_all, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] using h1
  have htr_H : (haarStateMoment n t).trace = 1 := (isDensityMatrix_haarStateMoment n t).trace_eq_one
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hw_le1 : c * (Nat.choose (2 ^ n) t : ℝ) ≤ 1 := by
    have htr_nn : 0 ≤ (haarStateMoment n t - (c : ℂ) • P_all).trace.re := by
      have := traceNorm_eq_re_trace_of_posSemidef hrem_psd
      linarith [Matrix.traceNorm_nonneg (haarStateMoment n t - (c : ℂ) • P_all)]
    rw [Matrix.trace_sub, Matrix.trace_smul, htr_H, htr_P, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re] at htr_nn
    linarith
  have hw_ge : 1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ n ≤ c * (Nat.choose (2 ^ n) t : ℝ) := by
    have ht_le_2n : t ≤ 2 ^ n := htn.trans Nat.lt_two_pow_self.le
    have hnum : (Nat.choose (2 ^ n) t : ℝ) * (t.factorial : ℝ) =
        ∏ j : Fin t, ((2 : ℝ) ^ n - (j.val : ℝ)) := by
      have hnat : Nat.choose (2 ^ n) t * t.factorial = ∏ j : Fin t, (2 ^ n - j.val) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_prod_range, Fin.prod_univ_eq_prod_range]
      have h : ((Nat.choose (2 ^ n) t * t.factorial : ℕ) : ℝ) =
          ((∏ j : Fin t, (2 ^ n - j.val) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_prod] at h
      rw [h]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.cast_sub (j.isLt.le.trans ht_le_2n), Nat.cast_pow, Nat.cast_ofNat]
    have hden : (Nat.choose (2 ^ n + t - 1) t : ℝ) * (t.factorial : ℝ) =
        ∏ j : Fin t, ((2 : ℝ) ^ n + (j.val : ℝ)) := by
      have hnat : Nat.choose (2 ^ n + t - 1) t * t.factorial = ∏ j : Fin t, (2 ^ n + j.val) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_equiv Fin.revPerm (by simp) fun j _ => ?_
        have hrev : (Fin.revPerm j).val = t - (j.val + 1) := Fin.val_rev j
        have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      have h : ((Nat.choose (2 ^ n + t - 1) t * t.factorial : ℕ) : ℝ) =
          ((∏ j : Fin t, (2 ^ n + j.val) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_prod] at h
      rw [h]
      refine Finset.prod_congr rfl fun j _ => by push_cast; rfl
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hratio : c * (Nat.choose (2 ^ n) t : ℝ) =
        ∏ j : Fin t, (1 - (2 * (j.val : ℝ)) / ((2 : ℝ) ^ n + (j.val : ℝ))) := by
      dsimp only [c]
      rw [inv_mul_eq_div, ← mul_div_mul_right _ _ hfac_pos.ne', hnum, hden,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n + (j.val : ℝ) := by positivity
      field_simp [hpos.ne']
      ring
    rw [hratio]
    let a : Fin t → ℝ := fun j => (2 * (j.val : ℝ)) / ((2 : ℝ) ^ n + (j.val : ℝ))
    have ha0 : ∀ j : Fin t, 0 ≤ a j := fun j => by dsimp only [a]; positivity
    have ha1 : ∀ j : Fin t, a j ≤ 1 := fun j => by
      dsimp only [a]
      rw [div_le_one (by positivity)]
      have hj : (j.val : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast j.isLt.le.trans ht_le_2n
      linarith
    have h1 := one_sub_sum_le_prod_one_sub a ha0 ha1
    have hsum : ∑ j : Fin t, a j ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
      have h2sum : ∑ j : Fin t, (2 * (j.val : ℝ)) ≤ (t : ℝ) ^ 2 := by
        have hnat : 2 * ∑ j ∈ Finset.range t, j ≤ t * t := by
          have h2 := Finset.sum_range_id_mul_two t
          have hle : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
          omega
        have hcast' : ((2 * ∑ j ∈ Finset.range t, j : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hcast : (2 : ℝ) * ∑ j : Fin t, (j.val : ℝ) ≤ (t : ℝ) ^ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)), sq]
          simpa [Nat.cast_mul, Nat.cast_sum] using hcast'
        simpa [Finset.mul_sum] using hcast
      calc
        ∑ j : Fin t, a j ≤ ∑ j : Fin t, (2 * (j.val : ℝ)) / (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
        _ = (∑ j : Fin t, (2 * (j.val : ℝ))) / (2 : ℝ) ^ n := (Finset.sum_div _ _ _).symm
        _ ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ n := div_le_div_of_nonneg_right h2sum (by positivity)
    linarith
  have hsplit : haarStateMoment n t - symSubsetMix (Finset.univ : Finset (Fin n → Bool)) t =
      (haarStateMoment n t - (c : ℂ) • P_all) +
        ((c - (Nat.choose (2 ^ n) t : ℝ)⁻¹ : ℝ) : ℂ) • P_all := by
    simp only [symSubsetMix, P_all, hcard_univ, Complex.ofReal_sub, Complex.ofReal_inv, sub_smul]
    abel
  rw [hsplit]
  calc
    ((haarStateMoment n t - (c : ℂ) • P_all) +
        ((c - (Nat.choose (2 ^ n) t : ℝ)⁻¹ : ℝ) : ℂ) • P_all).traceNorm
        ≤ (haarStateMoment n t - (c : ℂ) • P_all).traceNorm +
            (((c - (Nat.choose (2 ^ n) t : ℝ)⁻¹ : ℝ) : ℂ) • P_all).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ = (1 - c * (Nat.choose (2 ^ n) t : ℝ)) +
          |c - (Nat.choose (2 ^ n) t : ℝ)⁻¹| * (Nat.choose (2 ^ n) t : ℝ) := by
      rw [traceNorm_eq_re_trace_of_posSemidef hrem_psd, Matrix.trace_sub, Matrix.trace_smul,
        htr_H, htr_P, smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hP_norm]
    _ = 2 * (1 - c * (Nat.choose (2 ^ n) t : ℝ)) := by
      have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ n) t : ℝ) := by
        exact_mod_cast Nat.choose_pos (htn.trans Nat.lt_two_pow_self.le)
      have hc_le : c ≤ (Nat.choose (2 ^ n) t : ℝ)⁻¹ :=
        le_of_mul_le_mul_right (by rw [inv_mul_cancel₀ hch_pos.ne']; exact hw_le1) hch_pos
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hch_pos.ne']
      ring
    _ ≤ 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
      have hmul := mul_div_assoc (2 : ℝ) ((t : ℝ) ^ 2) ((2 : ℝ) ^ n)
      linarith

/-- The `d`-dimensional random phased subspace state ensemble on `n` qubits, parameterized by an
arbitrary phase distribution `μf : PMF ((Fin n → Bool) → Bool)` (uniform or `2t`-wise independent),
with `S` uniform over `SubspaceDim n d` (requires `d ≤ n`). -/
noncomputable def phasedSubspaceEnsemble {n d : ℕ} (hd : d ≤ n)
    (μf : PMF ((Fin n → Bool) → Bool)) : StateEnsemble n :=
  have : Nonempty (SubspaceDim n d) := nonempty_subspaceDim hd
  { Index := SubspaceDim n d × ((Fin n → Bool) → Bool)
    weight := (Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d)).bind fun S =>
      μf.map fun f => (S, f)
    state := fun p => phasedSubspaceState p.1 p.2
    norm_eq_one := fun p => norm_phasedSubspaceState p.1 p.2 }

/-- Every state in `phasedSubspaceEnsemble` is of the form `phasedSubspaceState S f`. -/
theorem phasedSubspaceEnsemble_state_exists {n d : ℕ} (hd : d ≤ n)
    (μf : PMF ((Fin n → Bool) → Bool)) (i : (phasedSubspaceEnsemble hd μf).Index) :
    ∃ (S : SubspaceDim n d) (f : (Fin n → Bool) → Bool),
      (phasedSubspaceEnsemble hd μf).state i = phasedSubspaceState S f :=
  ⟨i.1, i.2, rfl⟩

/-- The `t`-th moment of `phasedSubspaceEnsemble` equals the uniform average over `d`-dimensional
subspaces `S` of `phasedSubspaceMomentFixed S t μf`. -/
theorem phasedSubspaceEnsemble_moment_eq {n d t : ℕ} (hd : d ≤ n)
    (μf : PMF ((Fin n → Bool) → Bool)) :
    (phasedSubspaceEnsemble hd μf).moment t =
      ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf := by
  classical
  have : Nonempty (SubspaceDim n d) := nonempty_subspaceDim hd
  rw [StateEnsemble.moment_eq]
  change (∑ p : SubspaceDim n d × ((Fin n → Bool) → Bool),
      ((((Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d)).bind fun S =>
          μf.map fun f => (S, f)) p).toReal : ℂ) •
        tensorPowMatrix t (Cslib.Quantum.pureState (phasedSubspaceState p.1 p.2))) = _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [phasedSubspaceMomentFixed, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hp : (((Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d)).bind fun S' =>
      μf.map fun f' => (S', f')) (S, f)).toReal =
      (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ * (μf f).toReal := by
    rw [PMF.bind_apply, tsum_fintype]
    have hterm : ∀ S' : SubspaceDim n d,
        Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d) S' *
            (μf.map fun f' => (S', f')) (S, f) =
          if S' = S then (Fintype.card (SubspaceDim n d) : ℝ≥0∞)⁻¹ * μf f else 0 := fun S' => by
      by_cases hS' : S' = S
      · subst hS'
        rw [ite_eq_left rfl, Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply,
          tsum_fintype]
        congr 1
        rw [Finset.sum_eq_single f]
        · simp
        · intro f' _ hf'; simp [Ne.symm hf']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hS', PMF.map_apply, tsum_fintype,
          Finset.sum_eq_zero (fun f' _ => by simp [Ne.symm hS']), mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hp, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul]

/-- **Appendix A (`main.tex` L880–917) and `thm:qnc0cte` (design half)**:
for every `t ≤ d ≤ n` and every `2t`-wise independent phase distribution `μf` (in particular, the
uniform distribution, or a `4`-wise independent function for `t = 2`), the `d`-dimensional random
phased subspace ensemble is a `(10 * 2^t / 2^d)`-approximate state `t`-design. -/
theorem isApproxStateDesign_phasedSubspace {n d t : ℕ} (htd : t ≤ d) (hdn : d ≤ n)
    {μf : PMF ((Fin n → Bool) → Bool)}
    (hμf : Cslib.BitString.IsKWiseIndependent (2 * t) μf) :
    IsApproxStateDesign (phasedSubspaceEnsemble hdn μf) t
      (10 * (2 : ℝ) ^ t / (2 : ℝ) ^ d) := by
  classical
  have : Nonempty (SubspaceDim n d) := nonempty_subspaceDim hdn
  rw [isApproxStateDesign_iff]
  -- Rewrite the `(S, f)` expectation as the uniform average over `S` of `phasedSubspaceMomentFixed
  -- S t μf`
  have hmoment_eq : (phasedSubspaceEnsemble hdn μf).moment t =
      ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf := by
    rw [StateEnsemble.moment_eq]
    change (∑ p : SubspaceDim n d × ((Fin n → Bool) → Bool),
        ((((Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d)).bind fun S =>
            μf.map fun f => (S, f)) p).toReal : ℂ) •
          tensorPowMatrix t (Cslib.Quantum.pureState (phasedSubspaceState p.1 p.2))) = _
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [phasedSubspaceMomentFixed, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hp : (((Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d)).bind fun S' =>
        μf.map fun f' => (S', f')) (S, f)).toReal =
        (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ * (μf f).toReal := by
      rw [PMF.bind_apply, tsum_fintype]
      have hterm : ∀ S' : SubspaceDim n d,
          Cslib.Probability.PMF.uniformOfFintype (SubspaceDim n d) S' *
              (μf.map fun f' => (S', f')) (S, f) =
            if S' = S then (Fintype.card (SubspaceDim n d) : ℝ≥0∞)⁻¹ * μf f else 0 := fun S' => by
        by_cases hS' : S' = S
        · subst hS'
          rw [ite_eq_left rfl, Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply,
            tsum_fintype]
          congr 1
          rw [Finset.sum_eq_single f]
          · simp
          · intro f' _ hf'; simp [Ne.symm hf']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hS', PMF.map_apply, tsum_fintype,
            Finset.sum_eq_zero (fun f' _ => by simp [Ne.symm hS']), mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hp, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul]
  rw [hmoment_eq]
  let avgSym : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
    ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
      ∑ S : SubspaceDim n d, symSubsetMix (subspaceBitstrings S) t
  let fullSym : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ :=
    symSubsetMix (Finset.univ : Finset (Fin n → Bool)) t
  -- Step 1: `‖𝔼_S[M_S] - avgSym‖₁ ≤ 2 t^2 / 2^d`
  have hstep1 : (((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - avgSym).traceNorm ≤
      2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d := by
    have hrew : ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - avgSym =
        ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
          ∑ S : SubspaceDim n d,
            (phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t) := by
      simp only [avgSym, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hrew, Matrix.traceNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsum_tri : (∑ S : SubspaceDim n d,
        (phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t)).traceNorm ≤
        ∑ S : SubspaceDim n d,
          (phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t).traceNorm :=
      traceNorm_sum_le Finset.univ _
    have hcard_pos : (0 : ℝ) < (Fintype.card (SubspaceDim n d) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    calc
      (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ *
          (∑ S : SubspaceDim n d,
            (phasedSubspaceMomentFixed S t μf - symSubsetMix (subspaceBitstrings S) t)).traceNorm
          ≤ (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ *
              ∑ _S : SubspaceDim n d, (2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d) := by
        refine mul_le_mul_of_nonneg_left (hsum_tri.trans (Finset.sum_le_sum fun S _ =>
          traceNorm_phasedSubspaceMomentFixed_sub_symSubsetMix_le S htd hμf)) (by positivity)
      _ = 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  -- Step 2: `‖avgSym - fullSym‖₁ ≤ 2 * (2^t / 2^d)`
  have hstep2 : (avgSym - fullSym).traceNorm ≤ 2 * ((2 : ℝ) ^ t / (2 : ℝ) ^ d) := by
    let allT := (Finset.univ : Finset (Fin n → Bool)).powersetCard t
    let pS : Finset (Fin n → Bool) → ℝ := fun X =>
      (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ * (Nat.choose (2 ^ d) t : ℝ)⁻¹ *
        (#(Finset.univ.filter fun S : SubspaceDim n d => X ⊆ subspaceBitstrings S) : ℝ)
    let qU : Finset (Fin n → Bool) → ℝ := fun _ => (Nat.choose (2 ^ n) t : ℝ)⁻¹
    have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have havg_eq : avgSym = ∑ X ∈ allT, (pS X : ℂ) • Cslib.Quantum.pureState (symSetVec n t X) := by
      have h1 : avgSym =
          ∑ S : SubspaceDim n d, ∑ X ∈ allT,
            (if X ⊆ subspaceBitstrings S then
              (((Fintype.card (SubspaceDim n d) : ℝ)⁻¹ * (Nat.choose (2 ^ d) t : ℝ)⁻¹ : ℝ) : ℂ)
            else 0) • Cslib.Quantum.pureState (symSetVec n t X) := by
        simp only [avgSym, symSubsetMix, card_subspaceBitstrings, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hsub : (subspaceBitstrings S).powersetCard t =
            allT.filter fun X => X ⊆ subspaceBitstrings S := by
          ext X; simp [allT, Finset.mem_powersetCard, and_comm]
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs
        · simp [Complex.ofReal_mul, Complex.ofReal_inv]
        · simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      simp only [pS, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    have hfull_eq : fullSym =
      ∑ X ∈ allT, (qU X : ℂ) • Cslib.Quantum.pureState (symSetVec n t X) := by
      simp only [fullSym, symSubsetMix, hcard_univ, Finset.smul_sum, qU, allT, Complex.ofReal_inv]
    rw [havg_eq, hfull_eq, ← Finset.sum_sub_distrib]
    have hsub_smul : ∑ X ∈ allT, ((pS X : ℂ) • Cslib.Quantum.pureState (symSetVec n t X) -
          (qU X : ℂ) • Cslib.Quantum.pureState (symSetVec n t X)) =
        ∑ X ∈ allT, ((pS X - qU X : ℝ) : ℂ) • Cslib.Quantum.pureState (symSetVec n t X) :=
      Finset.sum_congr rfl fun X _ => by rw [← sub_smul, Complex.ofReal_sub]
    rw [hsub_smul, traceNorm_sum_orth_pureState allT (fun X => symSetVec n t X)
      (fun X hX Y _ => inner_symSetVec (Finset.mem_powersetCard.mp hX).2)
      (fun X => pS X - qU X)]
    -- Split `allT` into linearly independent `indT` and linearly dependent `depT`
    let indT := allT.filter fun X => IsLinIndepSet X
    let depT := allT.filter fun X => ¬ IsLinIndepSet X
    have hsplit_sum : ∑ X ∈ allT, |pS X - qU X| =
        ∑ X ∈ indT, |pS X - qU X| + ∑ X ∈ depT, |pS X - qU X| :=
      (Finset.sum_filter_add_sum_filter_not allT (fun X => IsLinIndepSet X) _).symm
    -- Both `pS` and `qU` are probability distributions on `allT`
    have hpS_nn : ∀ X, 0 ≤ pS X := fun X => by dsimp only [pS]; positivity
    have hqU_nn : ∀ X, 0 ≤ qU X := fun X => by dsimp only [qU]; positivity
    have hpS_sum : ∑ X ∈ allT, pS X = 1 := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (SubspaceDim n d) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ d) t : ℝ) := by
        exact_mod_cast Nat.choose_pos (htd.trans Nat.lt_two_pow_self.le)
      have hswap : ∑ X ∈ allT, (#(Finset.univ.filter fun S : SubspaceDim n d =>
            X ⊆ subspaceBitstrings S) : ℝ) =
          (Fintype.card (SubspaceDim n d) : ℝ) * (Nat.choose (2 ^ d) t : ℝ) := by
        have h1 : ∀ X ∈ allT, (#(Finset.univ.filter fun S : SubspaceDim n d =>
              X ⊆ subspaceBitstrings S) : ℝ) =
            ∑ S : SubspaceDim n d, if X ⊆ subspaceBitstrings S then (1 : ℝ) else 0 := fun X _ => by
          rw [Finset.sum_boole]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∀ S : SubspaceDim n d,
            (∑ X ∈ allT, if X ⊆ subspaceBitstrings S then (1 : ℝ) else 0) =
              (Nat.choose (2 ^ d) t : ℝ) := fun S => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : allT.filter (fun X => X ⊆ subspaceBitstrings S) =
              (subspaceBitstrings S).powersetCard t := by
            ext X; simp [allT, Finset.mem_powersetCard, and_comm]
          rw [hsub, Finset.card_powersetCard, card_subspaceBitstrings S]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [pS, ← Finset.mul_sum, hswap]
      field_simp [hcard_pos.ne', hch_pos.ne']
    have hqU_sum : ∑ X ∈ allT, qU X = 1 := by
      have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ n) t : ℝ) := by
        exact_mod_cast Nat.choose_pos ((htd.trans hdn).trans Nat.lt_two_pow_self.le)
      simp only [qU, Finset.sum_const, allT, Finset.card_powersetCard, hcard_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hch_pos.ne']
    -- On `indT`, `pS` is CONSTANT, and `qU` is CONSTANT!
    have hpS_const_ind : ∀ X ∈ indT, ∀ Y ∈ indT, pS X = pS Y := fun X hX Y hY => by
      dsimp only [pS]
      congr 1
      have hc := card_subspaceDim_containing_eq (d := d)
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).2
        (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2
      exact_mod_cast hc
    -- Therefore `pS X - qU X` has constant sign on `indT`, so
    -- `∑_{X ∈ indT} |pS X - qU X| = |∑_{X ∈ indT} pS X - ∑_{X ∈ indT} qU X| = |∑_{dep} qU - ∑_{dep}
    -- pS|`!
    have hind_abs : ∑ X ∈ indT, |pS X - qU X| =
        |(∑ X ∈ indT, pS X) - (∑ X ∈ indT, qU X)| := by
      rcases indT.eq_empty_or_nonempty with hemp | ⟨X0, hX0⟩
      · simp [hemp]
      · have heq : ∀ X ∈ indT, pS X - qU X = pS X0 - qU X0 := fun X hX => by
          rw [hpS_const_ind X hX X0 hX0]
        rw [Finset.sum_congr rfl fun X hX => congrArg abs (heq X hX),
          Finset.sum_const, nsmul_eq_mul, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, abs_mul,
          show |(indT.card : ℝ)| = (indT.card : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have hpS_dep : ∑ X ∈ depT, pS X ≤ ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (SubspaceDim n d) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have h1 : ∀ X ∈ depT, (#(Finset.univ.filter fun S : SubspaceDim n d =>
            X ⊆ subspaceBitstrings S) : ℝ) =
          ∑ S : SubspaceDim n d, if X ⊆ subspaceBitstrings S then (1 : ℝ) else 0 := fun X _ => by
        rw [Finset.sum_boole]
      have hswap : ∑ X ∈ depT, pS X =
          (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ *
            ∑ S : SubspaceDim n d,
              (1 - (#(Finset.filter (fun X => IsLinIndepSet X)
                ((subspaceBitstrings S).powersetCard t)) : ℝ) / (Nat.choose (2 ^ d) t : ℝ)) := by
        simp only [pS, ← Finset.mul_sum, mul_assoc]
        congr 1
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ d) t : ℝ) := by
          exact_mod_cast Nat.choose_pos (htd.trans Nat.lt_two_pow_self.le)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hflt : depT.filter (fun X => X ⊆ subspaceBitstrings S) =
            ((subspaceBitstrings S).powersetCard t).filter (fun X => ¬ IsLinIndepSet X) := by
          ext X
          simp only [depT, allT, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          tauto
        rw [hflt]
        have hadd := Finset.card_filter_add_card_filter_not (s :=
          (subspaceBitstrings S).powersetCard t)
          (fun X => IsLinIndepSet X)
        rw [Finset.card_powersetCard, card_subspaceBitstrings S] at hadd
        have haddR : (#(Finset.filter (fun X => IsLinIndepSet X)
              ((subspaceBitstrings S).powersetCard t)) : ℝ) +
            (#(Finset.filter (fun X => ¬ IsLinIndepSet X)
              ((subspaceBitstrings S).powersetCard t)) : ℝ) = (Nat.choose (2 ^ d) t : ℝ) := by
          exact_mod_cast hadd
        field_simp [hch_pos.ne']
        linarith
      rw [hswap]
      calc
        (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ *
            ∑ S : SubspaceDim n d,
              (1 - (#(Finset.filter (fun X => IsLinIndepSet X)
                ((subspaceBitstrings S).powersetCard t)) : ℝ) / (Nat.choose (2 ^ d) t : ℝ))
            ≤ (Fintype.card (SubspaceDim n d) : ℝ)⁻¹ *
                ∑ _S : SubspaceDim n d, (((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun S _ => linDep_fraction_subspace_le S htd) (by positivity)
        _ = ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
    have hqU_dep : ∑ X ∈ depT, qU X ≤ ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ n := by
      let TopS : SubspaceDim n n := ⟨⊤, by simp⟩
      have hTopBits : subspaceBitstrings TopS = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_subspaceBitstrings TopS]; simp)
      have hfrac := linDep_fraction_subspace_le TopS (htd.trans hdn)
      rw [hTopBits] at hfrac
      have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ n) t : ℝ) := by
        exact_mod_cast Nat.choose_pos ((htd.trans hdn).trans Nat.lt_two_pow_self.le)
      have hadd := Finset.card_filter_add_card_filter_not (s := allT) (fun X => IsLinIndepSet X)
      rw [show allT.card = Nat.choose (2 ^ n) t by
        rw [Finset.card_powersetCard, hcard_univ]] at hadd
      have haddR : (indT.card : ℝ) + (depT.card : ℝ) = (Nat.choose (2 ^ n) t : ℝ) := by
        exact_mod_cast hadd
      have hsum_eq : ∑ X ∈ depT, qU X = 1 - (indT.card : ℝ) / (Nat.choose (2 ^ n) t : ℝ) := by
        simp only [qU, Finset.sum_const, nsmul_eq_mul]
        field_simp [hch_pos.ne']
        linarith
      rw [hsum_eq]
      exact hfrac
    -- Notice: `|a - b| + ∑_{dep} |p - q| ≤ (∑_{dep} p + ∑_{dep} q) + ...`?
    -- Wait: `∑_{dep} |pS X - qU X| ≤ ∑_{dep} pS X + ∑_{dep} qU X`, and
    -- `|(∑_{ind} pS) - (∑_{ind} qU)| = |(∑_{dep} qU) - (∑_{dep} pS)| ≤ max(∑_{dep} pS, ∑_{dep}
    -- qU)`!
    -- Even better: total `ℓ¹` distance between TWO probability distributions `pS, qU` is `2 * TV`:
    -- Here `pS(dep) = A`, `qU(dep) = B`, `pS(ind) = 1 - A`, `qU(ind) = 1 - B`.
    -- `∑ |pS - qU| = |A - B| + ∑_{dep} |pS - qU| ≤ |A - B| + A + B = 2 * max A B`!
    -- Wait: `2 * max A B` is `≤ 2 * (A + B)` — NO! Even sharper:
    -- `A ≤ (2^t - 1) / 2^d` and `B ≤ (2^t - 1) / 2^n`, and
    -- `∑ |pS - qU| ≤ |A - B| + A + B`!
    -- Check `|A - B| + A + B`: if `A ≥ B`, it is `2 A`; if `B ≥ A`, it is `2 B`!
    -- Wait: in `main.tex` L905, they wrote `≤ 2^{t-d} + 2^{t-n}` (with TV = 1/2 L1 vs L1! Wait: for
    -- trace norm
    -- of two density matrices `ρ, σ`, `‖ρ - σ‖₁ = ∑ |p - q| ≤ 2 max(A, B) ≤ 2 A + 2 B`!).
    -- Let's check total constant in `isApproxStateDesign_phasedSubspace`:
    -- `2 t^2 / 2^d + 2 * (2^t / 2^d + 2^t / 2^n) + 2 t^2 / 2^n ≤ (4 + 2 + 2 + 4) * 2^t / 2^d = 12 *
    -- 2^t / 2^d`!
    -- Wait: check if `2 * max A B ≤ 2 * (2^t - 1) / 2^d` since `d ≤ n ⇒ (2^t - 1) / 2^n ≤ (2^t - 1)
    -- / 2^d`!
    -- YES!! `|A - B| + A + B = 2 * max A B`! Wait: `A` could be `< B` even though `2^{-n} ≤
    -- 2^{-d}`,
    -- STILL `max A B ≤ (2^t - 1) / 2^d` because BOTH `A ≤ (2^t - 1) / 2^d` AND `B ≤ (2^t - 1) / 2^n
    -- ≤ (2^t - 1) / 2^d`!!
    -- So `∑ |pS - qU| ≤ 2 * (2^t - 1) / 2^d ≤ 2 * 2^t / 2^d`! Wait: our `hstep2` goal says `2^t /
    -- 2^d + 2^t / 2^n`
    -- (which is slightly smaller than `2 * 2^t / 2^d` when `n > d` — actually `2 * A` CAN be `≈ 2 *
    -- 2^t / 2^d`
    -- because trace norm is `‖·‖₁`, NOT `(1/2) ‖·‖₁`! Let's use `2 * (2^t / 2^d)` for `hstep2`!).
    have hpS_ind : ∑ X ∈ indT, pS X = 1 - ∑ X ∈ depT, pS X := by
      have h := Finset.sum_filter_add_sum_filter_not allT (fun X => IsLinIndepSet X) pS
      linarith [hpS_sum]
    have hqU_ind : ∑ X ∈ indT, qU X = 1 - ∑ X ∈ depT, qU X := by
      have h := Finset.sum_filter_add_sum_filter_not allT (fun X => IsLinIndepSet X) qU
      linarith [hqU_sum]
    have hdep_tri : ∑ X ∈ depT, |pS X - qU X| ≤ ∑ X ∈ depT, pS X + ∑ X ∈ depT, qU X := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => ?_
      have h1 := hpS_nn X; have h2 := hqU_nn X
      rw [abs_le]; constructor <;> linarith
    have hpow_dn : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
    have hqU_dep' : ∑ X ∈ depT, qU X ≤ ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
      refine hqU_dep.trans ?_
      have hnum_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) hpow_dn
    have hA_nn : 0 ≤ ∑ X ∈ depT, pS X := Finset.sum_nonneg fun X _ => hpS_nn X
    have hB_nn : 0 ≤ ∑ X ∈ depT, qU X := Finset.sum_nonneg fun X _ => hqU_nn X
    have hdiff_eq : (∑ X ∈ indT, pS X) - (∑ X ∈ indT, qU X) =
        (∑ X ∈ depT, qU X) - (∑ X ∈ depT, pS X) := by linarith [hpS_ind, hqU_ind]
    have habs_add : |(∑ X ∈ depT, qU X) - (∑ X ∈ depT, pS X)| +
        (∑ X ∈ depT, pS X + ∑ X ∈ depT, qU X) ≤ 2 * (((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d) := by
      rcases le_total (∑ X ∈ depT, pS X) (∑ X ∈ depT, qU X) with hle | hle
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hsub1 : ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ t / (2 : ℝ) ^ d :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [hsplit_sum, hind_abs, hdiff_eq]
    linarith [hdep_tri, habs_add, hsub1]
  -- Step 3: `‖fullSym - haarStateMoment n t‖₁ ≤ 2 t^2 / 2^n`
  have hstep3 : (fullSym - haarStateMoment n t).traceNorm ≤ 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
    rw [show fullSym - haarStateMoment n t = -(haarStateMoment n t - fullSym) by abel,
      Matrix.traceNorm_neg]
    exact traceNorm_haarStateMoment_sub_symSubsetMix_le (htd.trans hdn)
  -- Combine via triangle inequality and `t^2 ≤ 2 * 2^t`
  have ht2_le : (t : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ t := by
    have hnat : ∀ m : ℕ, m ^ 2 ≤ 2 * 2 ^ m := fun m => by
      induction m with
      | zero => decide
      | succ k ih =>
        rcases le_or_gt k 2 with hk | hk
        · interval_cases k <;> decide
        · have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
          calc
            (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
            _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
            _ = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    exact_mod_cast hnat t
  have hpow_dn : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
  have hstep3' : (fullSym - haarStateMoment n t).traceNorm ≤ 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d :=
    hstep3.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_dn)
  have htri : (((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - haarStateMoment n t).traceNorm ≤
      (((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - avgSym).traceNorm +
      (avgSym - fullSym).traceNorm + (fullSym - haarStateMoment n t).traceNorm := by
    have hsplit : ((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
        ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - haarStateMoment n t =
        (((Fintype.card (SubspaceDim n d) : ℝ) : ℂ)⁻¹ •
          ∑ S : SubspaceDim n d, phasedSubspaceMomentFixed S t μf - avgSym) +
        (avgSym - fullSym) + (fullSym - haarStateMoment n t) := by abel
    rw [hsplit]
    exact (Matrix.traceNorm_add_le _ _).trans
      (add_le_add (Matrix.traceNorm_add_le _ _) le_rfl)
  have hbound : 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d + 2 * ((2 : ℝ) ^ t / (2 : ℝ) ^ d) +
      2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d ≤ 10 * (2 : ℝ) ^ t / (2 : ℝ) ^ d := by
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [show 2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d + 2 * ((2 : ℝ) ^ t / (2 : ℝ) ^ d) +
        2 * (t : ℝ) ^ 2 / (2 : ℝ) ^ d =
        (4 * (t : ℝ) ^ 2 + 2 * (2 : ℝ) ^ t) / (2 : ℝ) ^ d by ring]
    exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  linarith


end Papers.arxiv_2507_18796
