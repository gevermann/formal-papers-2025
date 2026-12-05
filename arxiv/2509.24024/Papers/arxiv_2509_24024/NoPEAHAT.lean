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

public import Papers.arxiv_2509_24024.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_24024.MaskingAndSMAT
import Papers.arxiv_2509_24024.NoPEAHATForward

/-!
# Theorem 5 & Proposition 4: NoPE-AHAT, Uniform NoPE-AHAT, and SMAT (`main.tex:678-681`, `741-744`)

This module proves the converse of Theorem 5 and derives both the complete Theorem 5
characterization and Proposition 4 via Proposition 2 (`AHAT[U] ⊆ SMAT`):

- `permInv_and_semialgebraic_subset_nope_ahatU`: Every permutation-invariant language with
  semialgebraic Parikh image over a finite alphabet `α` is recognized by a *uniform* unmasked
  NoPE-AHAT (`InNoPE_AHAT_U`).
- `permInv_and_semialgebraic_subset_nope_ahat`: Converse of Theorem 5 (`main.tex:678-681`).
- `nope_ahat_iff_permInv_and_semialgebraic`: **Theorem 5 (`main.tex:678-681`, `th:nope-ahat`)** —
  `InNoPE_AHAT L ↔ IsPermutationInvariant L ∧ HasSemialgebraicParikh L`.
- `permInv_and_semialgebraic_subset_nope_smat` and `permInv_and_semialgebraic_subset_smat`:
  **Proposition 4 (`main.tex:741-744`)** — permutation-invariant languages with semialgebraic
  Parikh images are recognized by unmasked NoPE softmax transformers (`InNoPE_SMAT`), hence by
  `SMAT` (`InSMAT`), via Proposition 2 (`nope_ahatU_subset_nope_smat` / `ahatU_subset_smat`).
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### `ℚ`-basis zero-set squaring for real polynomials on `ℕ^α` -/

private lemma exists_intSquare_poly {α : Type*} (p : MvPolynomial α ℝ) :
    ∃ Q : MvPolynomial α ℝ,
      ∀ v : α → ℕ,
        (MvPolynomial.eval (fun a => (v a : ℝ)) p = 0 →
          MvPolynomial.eval (fun a => (v a : ℝ)) Q = 0) ∧
        (MvPolynomial.eval (fun a => (v a : ℝ)) p ≠ 0 →
          1 ≤ MvPolynomial.eval (fun a => (v a : ℝ)) Q) := by
  classical
  let S : Finset ℝ := p.support.image p.coeff
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  have hfin : Module.Finite ℚ V := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let _ : Module.Finite ℚ V := hfin
  let r := Module.finrank ℚ V
  let b : Module.Basis (Fin r) ℚ V := Module.finBasis ℚ V
  let coeffQ (j : Fin r) (d : α →₀ ℕ) : ℚ :=
    if h : d ∈ p.support then
      b.repr ⟨p.coeff d, Submodule.subset_span (Finset.mem_image_of_mem p.coeff h)⟩ j
    else 0
  have hcoeff_eq : ∀ d ∈ p.support,
      p.coeff d = ∑ j : Fin r, ((coeffQ j d : ℚ) : ℝ) * (b j : ℝ) := by
    intro d hd
    have hsum := congrArg Subtype.val
      (b.sum_repr ⟨p.coeff d, Submodule.subset_span (Finset.mem_image_of_mem p.coeff hd)⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def] at hsum
    have hhd : d ∈ p.support := hd
    simp only [coeffQ, hhd, ↓reduceDIte]
    exact hsum.symm
  let M : ℕ := ∏ j : Fin r, ∏ d ∈ p.support, (coeffQ j d).den
  have hM_pos : 0 < M :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun d _ => (coeffQ j d).pos
  have hden_dvd : ∀ (j : Fin r) (d : α →₀ ℕ), d ∈ p.support → (coeffQ j d).den ∣ M := by
    intro j d hd
    have h1 : (coeffQ j d).den ∣ ∏ d' ∈ p.support, (coeffQ j d').den :=
      Finset.dvd_prod_of_mem _ hd
    have h2 : (∏ d' ∈ p.support, (coeffQ j d').den) ∣ M :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact dvd_trans h1 h2
  let z (j : Fin r) (d : α →₀ ℕ) : ℤ :=
    (coeffQ j d).num * ((M / (coeffQ j d).den : ℕ) : ℤ)
  have hz_eq : ∀ (j : Fin r) (d : α →₀ ℕ), d ∈ p.support →
      ((z j d : ℤ) : ℝ) = (M : ℝ) * ((coeffQ j d : ℚ) : ℝ) := by
    intro j d hd
    have hden_ne : ((coeffQ j d).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (coeffQ j d).den_nz
    have hmul : ((M / (coeffQ j d).den : ℕ) : ℝ) * ((coeffQ j d).den : ℝ) = (M : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hden_dvd j d hd)
    have hrat : ((coeffQ j d : ℚ) : ℝ) = ((coeffQ j d).num : ℝ) / ((coeffQ j d).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (coeffQ j d)).symm
    simp only [z, Int.cast_mul, Int.cast_natCast, hrat]
    field_simp [hden_ne]
    rw [mul_assoc, hmul, mul_comm]
  let qInt (j : Fin r) : MvPolynomial α ℤ :=
    ∑ d ∈ p.support, MvPolynomial.monomial d (z j d)
  let Q : MvPolynomial α ℝ :=
    ∑ j : Fin r, (MvPolynomial.map (Int.castRingHom ℝ) (qInt j)) ^ 2
  refine ⟨Q, fun v => ?_⟩
  let valZ (j : Fin r) : ℤ := MvPolynomial.eval (fun a => (v a : ℤ)) (qInt j)
  have hvalZ_cast : ∀ j : Fin r,
      ((valZ j : ℤ) : ℝ) =
        ∑ d ∈ p.support, ((z j d : ℤ) : ℝ) * ∏ i ∈ d.support, (v i : ℝ) ^ d i := by
    intro j
    simp only [valZ, qInt, map_sum, MvPolynomial.eval_monomial, Finsupp.prod, Int.cast_sum,
      Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  have hQ_eval : MvPolynomial.eval (fun a => (v a : ℝ)) Q =
      ∑ j : Fin r, ((valZ j : ℤ) : ℝ) ^ 2 := by
    simp only [Q, map_sum, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [MvPolynomial.eval_map, hvalZ_cast j]
    simp only [qInt, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finsupp.prod, eq_intCast]
  have hp_scaled : (M : ℝ) * MvPolynomial.eval (fun a => (v a : ℝ)) p =
      ∑ j : Fin r, ((valZ j : ℤ) : ℝ) * (b j : ℝ) := by
    rw [MvPolynomial.eval_eq, Finset.mul_sum]
    have hstep :
        (∑ d ∈ p.support, (M : ℝ) * (p.coeff d * ∏ i ∈ d.support, (v i : ℝ) ^ d i)) =
          ∑ d ∈ p.support, ∑ j : Fin r,
            (((z j d : ℤ) : ℝ) * ∏ i ∈ d.support, (v i : ℝ) ^ d i) * (b j : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hcoeff_eq d hd, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz_eq j d hd]
      ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hvalZ_cast j]
  have hzero_iff : MvPolynomial.eval (fun a => (v a : ℝ)) p = 0 ↔ ∀ j : Fin r, valZ j = 0 := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hlin : (∑ j : Fin r, ((valZ j : ℤ) : ℚ) • b j) = 0 ↔ ∀ j : Fin r, valZ j = 0 := by
      constructor
      · intro h0 j
        have hj := Fintype.linearIndependent_iff.mp b.linearIndependent
          (fun j => ((valZ j : ℤ) : ℚ)) h0 j
        exact_mod_cast hj
      · intro hall
        exact Finset.sum_eq_zero fun j _ => by simp [hall j]
    constructor
    · intro hp0
      apply hlin.mp
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def, Rat.cast_intCast,
        Submodule.coe_zero, ← hp_scaled, hp0, mul_zero]
    · intro hall
      have h0 : (M : ℝ) * MvPolynomial.eval (fun a => (v a : ℝ)) p = 0 := by
        rw [hp_scaled]
        exact Finset.sum_eq_zero fun j _ => by simp [hall j]
      exact (mul_eq_zero.mp h0).resolve_left hM_ne
  constructor
  · intro hp0
    rw [hQ_eval]
    exact Finset.sum_eq_zero fun j _ => by simp [hzero_iff.mp hp0 j]
  · intro hpne
    have hex : ∃ j₀ : Fin r, valZ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpne (hzero_iff.mpr hall)
    obtain ⟨j₀, hj₀⟩ := hex
    rw [hQ_eval]
    have hsq1 : (1 : ℝ) ≤ ((valZ j₀ : ℤ) : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |valZ j₀| := Int.one_le_abs hj₀
      have hsqZ : (1 : ℤ) ≤ (valZ j₀) ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ habs
      exact_mod_cast hsqZ
    calc
      (1 : ℝ) ≤ ((valZ j₀ : ℤ) : ℝ) ^ 2 := hsq1
      _ ≤ ∑ j : Fin r, ((valZ j : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin r => ((valZ j : ℤ) : ℝ) ^ 2)
          (fun j _ => sq_nonneg ((valZ j : ℤ) : ℝ)) (Finset.mem_univ j₀)

/-! ### Uniform unmasked NoPE-AHAT builder (`UParikhStack`) -/

private noncomputable def uParikhEm {α : Type*} [Fintype α] (tok : Option α) :
    Fin (1 + Fintype.card (Option α)) → ℝ :=
  Fin.addCases (fun _ => 1)
    (fun j => if Fintype.equivFin (Option α) tok = j then 1 else 0)

private noncomputable def uParikhInput {α : Type*} [Fintype α] (w : List α) :
    Fin (w.length + 1) → Fin (1 + Fintype.card (Option α)) → ℝ :=
  fun i => uParikhEm (tokOf w i)

private noncomputable def xTok {α : Type*} [DecidableEq α] (w : List α) (t : Option α) : ℝ :=
  tokMult (parikhR w) t / ((w.length + 1 : ℕ) : ℝ)

private lemma xTok_nonneg {α : Type*} [DecidableEq α] (w : List α) (t : Option α) :
    0 ≤ xTok w t := by
  unfold xTok
  refine div_nonneg ?_ (by positivity)
  cases t with
  | none => simp [tokMult_none]
  | some a => simp [tokMult_some, parikhR_eq_cast]

private lemma xTok_le_one {α : Type*} [DecidableEq α] (w : List α) (t : Option α) :
    xTok w t ≤ 1 := by
  unfold xTok
  rw [div_le_one (by positivity), ← card_filter_tokOf w t]
  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)

private structure UParikhStack (α : Type*) [Fintype α] (d : ℕ) where
  stack : LayerStack (1 + Fintype.card (Option α)) d
  all_unmasked : stack.AllMode .unmasked
  all_uniform : stack.AllUniform
  baseIdx : Fin (1 + Fintype.card (Option α)) → Fin d
  preserves_base : ∀ (w : List α) (i : Fin (w.length + 1))
      (c : Fin (1 + Fintype.card (Option α))),
    stack.eval aha (uParikhInput w) i (baseIdx c) = uParikhInput w i c

private noncomputable def UParikhStack.out {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (w : List α) (i : Fin (w.length + 1)) : Fin d → ℝ :=
  S.stack.eval aha (uParikhInput w) i

private def UParikhStack.init (α : Type*) [Fintype α] :
    UParikhStack α (1 + Fintype.card (Option α)) where
  stack := LayerStack.nil _
  all_unmasked := by simp [LayerStack.allMode_nil]
  all_uniform := by simp [LayerStack.allUniform_nil]
  baseIdx := id
  preserves_base := fun _ _ _ => rfl

private def UParikhStack.appendPL {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (f : PiecewiseLinear d 1) : UParikhStack α (d + 1) :=
  let lay : AttentionLayer d (d + 1) :=
    { A := PiecewiseLinear.zero d d
      B := PiecewiseLinear.zero d d
      C := (fst d d).prod (f.comp (fst d d)) }
  { stack := S.stack.snoc lay .unmasked
    all_unmasked := by simp [LayerStack.allMode_snoc, S.all_unmasked]
    all_uniform := by
      simp only [LayerStack.allUniform_snoc]
      exact ⟨S.all_uniform, ⟨0, fun _ _ => by simp [lay, AttentionLayer.score_eq_dot]⟩⟩
    baseIdx := fun c => Fin.castAdd 1 (S.baseIdx c)
    preserves_base := fun w i c => by
      simp only [LayerStack.eval_snoc, AttentionLayer.eval_unmasked, lay, eval_prod, eval_fst,
        fstVec_appendVec, appendVec_castAdd]
      exact S.preserves_base w i c }

private lemma UParikhStack.out_appendPL_old {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (f : PiecewiseLinear d 1) (w : List α) (i : Fin (w.length + 1))
    (c : Fin d) :
    (S.appendPL f).out w i (Fin.castAdd 1 c) = S.out w i c := by
  simp [appendPL, out, AttentionLayer.eval_unmasked]

private lemma UParikhStack.out_appendPL_new {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (f : PiecewiseLinear d 1) (w : List α) (i : Fin (w.length + 1)) :
    (S.appendPL f).out w i (Fin.natAdd d 0) = f.eval (S.out w i) 0 := by
  simp [appendPL, out, AttentionLayer.eval_unmasked]

private def UParikhStack.appendUnifAvg {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (c : Fin d) : UParikhStack α (d + 1) :=
  let lay : AttentionLayer d (d + 1) :=
    { A := PiecewiseLinear.zero d d
      B := PiecewiseLinear.zero d d
      C := (fst d d).prod ((proj c).comp (snd d d)) }
  { stack := S.stack.snoc lay .unmasked
    all_unmasked := by simp [LayerStack.allMode_snoc, S.all_unmasked]
    all_uniform := by
      simp only [LayerStack.allUniform_snoc]
      exact ⟨S.all_uniform, ⟨0, fun _ _ => by simp [lay, AttentionLayer.score_eq_dot]⟩⟩
    baseIdx := fun k => Fin.castAdd 1 (S.baseIdx k)
    preserves_base := fun w i k => by
      simp only [LayerStack.eval_snoc, AttentionLayer.eval_unmasked, lay, eval_prod, eval_fst,
        fstVec_appendVec, appendVec_castAdd]
      exact S.preserves_base w i k }

private lemma UParikhStack.out_appendUnifAvg_old {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (c : Fin d) (w : List α) (i : Fin (w.length + 1)) (k : Fin d) :
    (S.appendUnifAvg c).out w i (Fin.castAdd 1 k) = S.out w i k := by
  simp [appendUnifAvg, out, AttentionLayer.eval_unmasked]

private lemma UParikhStack.out_appendUnifAvg_new {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (c : Fin d) (w : List α) (i : Fin (w.length + 1)) :
    (S.appendUnifAvg c).out w i (Fin.natAdd d 0) =
      (∑ j : Fin (w.length + 1), S.out w j c) / ((w.length + 1 : ℕ) : ℝ) := by
  simp only [appendUnifAvg, out, LayerStack.eval_snoc, AttentionLayer.eval_unmasked, eval_prod,
    appendVec_natAdd, eval_comp, eval_proj, eval_snd, sndVec_appendVec]
  have hsc : (fun j : Fin (w.length + 1) =>
      ({ A := PiecewiseLinear.zero d d
         B := PiecewiseLinear.zero d d
         C := (fst d d).prod ((proj c).comp (snd d d)) } : AttentionLayer d (d + 1)).score
        (S.stack.eval aha (uParikhInput w) i) (S.stack.eval aha (uParikhInput w) j)) =
      (fun _ => (0 : ℝ)) := by
    funext _; simp [AttentionLayer.score_eq_dot]
  rw [hsc]
  simp only [aha_const]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def UParikhStack.appendMulTok {α : Type*} [Fintype α]
    {d : ℕ} (S : UParikhStack α d) (c : Fin d) (t : Option α) : UParikhStack α (d + 1 + 1) :=
  let tIdx : Fin d := S.baseIdx (Fin.natAdd 1 (Fintype.equivFin (Option α) t))
  let prodPL : PiecewiseLinear d 1 :=
    (((proj c).add (proj tIdx)).add (PiecewiseLinear.const (fun _ => -1))).reluAll
  (S.appendPL prodPL).appendUnifAvg (Fin.natAdd d 0)

private lemma UParikhStack.out_appendMulTok_old {α : Type*} [Fintype α] {d : ℕ}
    (S : UParikhStack α d) (c : Fin d) (t : Option α) (w : List α) (i : Fin (w.length + 1))
    (k : Fin d) :
    (S.appendMulTok c t).out w i (Fin.castAdd 1 (Fin.castAdd 1 k)) = S.out w i k := by
  simp [appendMulTok, out_appendUnifAvg_old, out_appendPL_old]

private lemma UParikhStack.out_appendMulTok_new {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (S : UParikhStack α d) (c : Fin d) (t : Option α) (val : List α → ℝ)
    (hval : ∀ w i, S.out w i c = val w)
    (h01 : ∀ w, 0 ≤ val w ∧ val w ≤ 1)
    (w : List α) (i : Fin (w.length + 1)) :
    (S.appendMulTok c t).out w i (Fin.natAdd (d + 1) 0) = val w * xTok w t := by
  simp only [appendMulTok, out_appendUnifAvg_new, out_appendPL_new, eval_reluAll, eval_add,
    eval_proj, eval_const]
  have hterm : ∀ j : Fin (w.length + 1),
      max 0 (S.out w j c + S.out w j (S.baseIdx (Fin.natAdd 1 (Fintype.equivFin (Option α) t))) +
        -1) = if tokOf w j = t then val w else 0 := by
    intro j
    rw [hval w j, show S.out w j (S.baseIdx _) = _ from S.preserves_base w j _]
    simp only [uParikhInput, uParikhEm, Fin.addCases_right]
    have hbounds := h01 w
    by_cases htok : tokOf w j = t
    · subst htok
      simp only [↓reduceIte]
      have : val w + 1 + -1 = val w := by ring
      rw [this, max_eq_right hbounds.1]
    · have hne : Fintype.equivFin (Option α) (tokOf w j) ≠ Fintype.equivFin (Option α) t :=
        fun h => htok ((Fintype.equivFin (Option α)).injective h)
      simp only [hne, ↓reduceIte, htok]
      exact max_eq_left (by linarith)
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_tokOf w t]
  unfold xTok
  ring

private noncomputable def UParikhStack.appendMonomialAux {α : Type*} [Fintype α] :
    (l : List (Option α)) → {d : ℕ} → UParikhStack α d → Fin d →
      Σ d' : ℕ, UParikhStack α d' × (Fin d → Fin d') × Fin d'
  | [], d, S, c => ⟨d, S, id, c⟩
  | t :: ts, d, S, c =>
    let S1 := S.appendMulTok c t
    let res := appendMonomialAux ts S1 (Fin.natAdd (d + 1) 0)
    ⟨res.1, res.2.1, fun k => res.2.2.1 (Fin.castAdd 1 (Fin.castAdd 1 k)), res.2.2.2⟩

private lemma UParikhStack.appendMonomialAux_spec {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (Option α)) :
    ∀ {d : ℕ} (S : UParikhStack α d) (c : Fin d) (val : List α → ℝ),
      (∀ w i, S.out w i c = val w) →
      (∀ w, 0 ≤ val w ∧ val w ≤ 1) →
      let res := S.appendMonomialAux l c
      (∀ w i k, res.2.1.out w i (res.2.2.1 k) = S.out w i k) ∧
      (∀ w i, res.2.1.out w i res.2.2.2 = val w * (l.map (xTok w)).prod) := by
  induction l with
  | nil =>
    intro d S c val hval _
    exact ⟨fun _ _ _ => rfl, fun w i => by simp [appendMonomialAux, hval w i]⟩
  | cons t ts ih =>
    intro d S c val hval h01
    let S1 := S.appendMulTok c t
    let val1 : List α → ℝ := fun w => val w * xTok w t
    have hval1 : ∀ w i, S1.out w i (Fin.natAdd (d + 1) 0) = val1 w :=
      fun w i => S.out_appendMulTok_new c t val hval h01 w i
    have h01_1 : ∀ w, 0 ≤ val1 w ∧ val1 w ≤ 1 := fun w =>
      ⟨mul_nonneg (h01 w).1 (xTok_nonneg w t),
        (mul_le_mul_of_nonneg_right (h01 w).2 (xTok_nonneg w t)).trans
          (by linarith [xTok_le_one w t])⟩
    obtain ⟨hold, hnew⟩ := ih S1 (Fin.natAdd (d + 1) 0) val1 hval1 h01_1
    refine ⟨fun w i k => ?_, fun w i => ?_⟩
    · simp only [appendMonomialAux]
      rw [hold w i (Fin.castAdd 1 (Fin.castAdd 1 k)), S.out_appendMulTok_old c t w i k]
    · simp only [appendMonomialAux, List.map_cons, List.prod_cons]
      rw [hnew w i]
      simp only [val1, mul_assoc]

private noncomputable def UParikhStack.appendMonomial {α : Type*} [Fintype α]
    {d : ℕ} (S : UParikhStack α d) (l : List (Option α)) :
    Σ d' : ℕ, UParikhStack α d' × (Fin d → Fin d') × Fin d' :=
  S.appendMonomialAux l (S.baseIdx (Fin.castAdd _ 0))

private lemma UParikhStack.appendMonomial_spec {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (S : UParikhStack α d) (l : List (Option α)) :
    let res := S.appendMonomial l
    (∀ w i k, res.2.1.out w i (res.2.2.1 k) = S.out w i k) ∧
    (∀ w i, res.2.1.out w i res.2.2.2 = (l.map (xTok w)).prod) := by
  have h1 : ∀ w i, S.out w i (S.baseIdx (Fin.castAdd _ 0)) = (1 : ℝ) := fun w i => by
    change S.stack.eval aha (uParikhInput w) i (S.baseIdx (Fin.castAdd _ 0)) = 1
    rw [S.preserves_base w i]
    simp [uParikhInput, uParikhEm]
  obtain ⟨hold, hnew⟩ := S.appendMonomialAux_spec l (S.baseIdx (Fin.castAdd _ 0))
    (fun _ => 1) h1 (fun _ => ⟨zero_le_one, le_refl 1⟩)
  exact ⟨hold, fun w i => by simpa [appendMonomial] using hnew w i⟩

private noncomputable def monomList {α : Type*}
    (D : ℕ) (s : α →₀ ℕ) : List (Option α) :=
  (s.support.toList.flatMap fun a => List.replicate (s a) (some a)) ++
    List.replicate (D - s.sum (fun _ k => k)) none

private lemma prod_monomList {α : Type*} [DecidableEq α] (D : ℕ) (s : α →₀ ℕ)
    (hs : s.sum (fun _ k => k) ≤ D) (w : List α) :
    ((monomList D s).map (xTok w)).prod =
      (∏ a ∈ s.support, (parikhR w a) ^ (s a)) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
  have hflat : ∀ (l : List α), l.Nodup →
      ((l.flatMap fun a => List.replicate (s a) (some a)).map (xTok w)).prod =
        ∏ a ∈ l.toFinset, (xTok w (some a)) ^ (s a) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.toFinset_cons]
      rw [Finset.prod_insert (by simp [ha]), ih ht]
  have h1 : ((s.support.toList.flatMap fun a => List.replicate (s a) (some a)).map (xTok w)).prod =
      (∏ a ∈ s.support, (parikhR w a) ^ (s a)) /
        ((w.length + 1 : ℕ) : ℝ) ^ (s.sum fun _ k => k) := by
    rw [hflat _ (Finset.nodup_toList _), Finset.toList_toFinset]
    simp only [xTok, tokMult_some, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  have h2 : ((List.replicate (D - s.sum fun _ k => k) none).map (xTok w)).prod =
      (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ (D - s.sum fun _ k => k) := by
    simp [xTok, tokMult_none]
  simp only [monomList, List.map_append, List.prod_append, h1, h2]
  rw [div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hs]

private noncomputable def UParikhStack.appendMonomList {α : Type*} [Fintype α] :
    (ls : List (List (Option α))) → {_d : ℕ} → UParikhStack α _d →
      Σ d' : ℕ, UParikhStack α d' × (Fin _d → Fin d') × (Fin ls.length → Fin d')
  | [], d, S => ⟨d, S, id, Fin.elim0⟩
  | l :: ls, _d, S =>
    let r1 := S.appendMonomial l
    let r2 := r1.2.1.appendMonomList ls
    ⟨r2.1, r2.2.1,
      fun k => r2.2.2.1 (r1.2.2.1 k),
      Fin.cases (r2.2.2.1 r1.2.2.2) r2.2.2.2⟩

private lemma UParikhStack.appendMonomList_spec {α : Type*} [Fintype α] [DecidableEq α]
    (ls : List (List (Option α))) :
    ∀ {d : ℕ} (S : UParikhStack α d),
      let res := S.appendMonomList ls
      (∀ w i k, res.2.1.out w i (res.2.2.1 k) = S.out w i k) ∧
      (∀ w i (j : Fin ls.length), res.2.1.out w i (res.2.2.2 j) = ((ls[j]).map (xTok w)).prod) := by
  induction ls with
  | nil =>
    intro d S
    exact ⟨fun _ _ _ => rfl, fun _ _ j => Fin.elim0 j⟩
  | cons l ls ih =>
    intro d S
    obtain ⟨h1_old, h1_new⟩ := S.appendMonomial_spec l
    obtain ⟨h2_old, h2_new⟩ := ih (S.appendMonomial l).2.1
    refine ⟨fun w i k => ?_, fun w i j => ?_⟩
    · simp only [appendMonomList]
      rw [h2_old w i, h1_old w i k]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [appendMonomList, Fin.cases_zero]
        rw [h2_old w i, h1_new w i]
        rfl
      · simp only [appendMonomList, Fin.cases_succ]
        exact h2_new w i j'

private lemma sum_fin_toList_eq_sum_finset {β : Type*} (s : Finset β) (f : β → ℝ) :
    (∑ j : Fin s.toList.length, f s.toList[j]) = ∑ x ∈ s, f x := by
  have h1 : ∀ l : List β, (∑ j : Fin l.length, f l[j]) = (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons]
      change (∑ j : Fin (t.length + 1), f (a :: t)[j]) = f a + (t.map f).sum
      rw [Fin.sum_univ_succ]
      change f a + (∑ j : Fin t.length, f t[j]) = f a + (t.map f).sum
      rw [ih]
  rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private noncomputable def UParikhStack.appendHomogPoly {α : Type*} [Fintype α]
    {d : ℕ} (S : UParikhStack α d) (D : ℕ) (p : MvPolynomial α ℝ) :
    Σ d' : ℕ, UParikhStack α d' × (Fin d → Fin d') × Fin d' :=
  let supList : List (α →₀ ℕ) := p.support.toList
  let r1 := S.appendMonomList (supList.map (monomList D))
  let linPL : PiecewiseLinear r1.1 1 :=
    ofLinear (fun _ k =>
      ∑ j : Fin (supList.map (monomList D)).length,
        if r1.2.2.2 j = k then
          p.coeff (supList[j.val]'(by simpa using j.isLt))
        else 0)
  let S2 := r1.2.1.appendPL linPL
  ⟨r1.1 + 1, S2, fun k => Fin.castAdd 1 (r1.2.2.1 k), Fin.natAdd r1.1 0⟩

private lemma UParikhStack.appendHomogPoly_spec {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (S : UParikhStack α d) (D : ℕ) (p : MvPolynomial α ℝ) (hdeg : p.totalDegree ≤ D) :
    let res := S.appendHomogPoly D p
    (∀ w i k, res.2.1.out w i (res.2.2.1 k) = S.out w i k) ∧
    (∀ w i, res.2.1.out w i res.2.2.2 =
      MvPolynomial.eval (parikhR w) p / ((w.length + 1 : ℕ) : ℝ) ^ D) := by
  let supList : List (α →₀ ℕ) := p.support.toList
  let ls := supList.map (monomList D)
  obtain ⟨h1_old, h1_new⟩ := S.appendMonomList_spec ls
  refine ⟨fun w i k => ?_, fun w i => ?_⟩
  · simp only [appendHomogPoly]
    rw [UParikhStack.out_appendPL_old, h1_old w i k]
  · simp only [appendHomogPoly, UParikhStack.out_appendPL_new, eval_ofLinear]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum :
        (∑ j : Fin ls.length, ∑ k : Fin (S.appendMonomList ls).1,
          (if (S.appendMonomList ls).2.2.2 j = k then
            p.coeff (supList[j.val]'(by simpa [ls] using j.isLt))
          else 0) * (S.appendMonomList ls).2.1.out w i k) =
        ∑ j : Fin supList.length,
          p.coeff supList[j] * (((monomList D supList[j]).map (xTok w)).prod) := by
      let e : Fin supList.length ≃ Fin ls.length := finCongr (by simp [ls])
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h1_new w i (e j)]
      have hej : ls[e j] = monomList D supList[j] := by simp [e, ls]
      rw [hej]
      rfl
    rw [hsum]
    have hterm : ∀ j : Fin supList.length,
        p.coeff supList[j] * ((monomList D supList[j]).map (xTok w)).prod =
          (p.coeff supList[j] * ∏ a ∈ (supList[j]).support, (parikhR w a) ^ (supList[j] a)) /
            ((w.length + 1 : ℕ) : ℝ) ^ D := by
      intro j
      have hmem : supList[j] ∈ p.support := Finset.mem_toList.mp (List.getElem_mem j.isLt)
      have hsle : (supList[j]).sum (fun _ k => k) ≤ D :=
        (MvPolynomial.le_totalDegree hmem).trans hdeg
      rw [prod_monomList D supList[j] hsle w]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_div, MvPolynomial.eval_eq]
    congr 1
    exact sum_fin_toList_eq_sum_finset p.support
      (fun s => p.coeff s * ∏ a ∈ s.support, (parikhR w a) ^ (s a))

private noncomputable def UParikhStack.appendPolyFamily {α : Type*} [Fintype α]
    (D : ℕ) : {m : ℕ} → (Fin m → MvPolynomial α ℝ) → {d : ℕ} → UParikhStack α d →
      Σ d' : ℕ, UParikhStack α d' × (Fin d → Fin d') × (Fin m → Fin d')
  | 0, _, _, S => ⟨_, S, id, Fin.elim0⟩
  | _ + 1, ps, _, S =>
    let r1 := S.appendHomogPoly D (ps 0)
    let r2 := r1.2.1.appendPolyFamily D (fun j => ps j.succ)
    ⟨r2.1, r2.2.1,
      fun k => r2.2.2.1 (r1.2.2.1 k),
      Fin.cases (r2.2.2.1 r1.2.2.2) r2.2.2.2⟩

private lemma UParikhStack.appendPolyFamily_spec {α : Type*} [Fintype α] [DecidableEq α]
    (D : ℕ) : ∀ {m : ℕ} (ps : Fin m → MvPolynomial α ℝ)
      (_hdeg : ∀ k, (ps k).totalDegree ≤ D) {d : ℕ} (S : UParikhStack α d),
      let res := S.appendPolyFamily D ps
      (∀ w i k, res.2.1.out w i (res.2.2.1 k) = S.out w i k) ∧
      (∀ w i (k : Fin m), res.2.1.out w i (res.2.2.2 k) =
        MvPolynomial.eval (parikhR w) (ps k) / ((w.length + 1 : ℕ) : ℝ) ^ D) := by
  intro m
  induction m with
  | zero =>
    intro _ _ d S
    exact ⟨fun _ _ _ => rfl, fun _ _ k => Fin.elim0 k⟩
  | succ m ih =>
    intro ps hdeg d S
    obtain ⟨h1_old, h1_new⟩ := S.appendHomogPoly_spec D (ps 0) (hdeg 0)
    obtain ⟨h2_old, h2_new⟩ := ih (fun j => ps j.succ) (fun j => hdeg j.succ)
      (S.appendHomogPoly D (ps 0)).2.1
    refine ⟨fun w i k => ?_, fun w i k => ?_⟩
    · simp only [appendPolyFamily]
      rw [h2_old w i, h1_old w i k]
    · refine Fin.cases ?_ (fun k' => ?_) k
      · simp only [appendPolyFamily, Fin.cases_zero]
        rw [h2_old w i, h1_new w i]
      · simp only [appendPolyFamily, Fin.cases_succ]
        exact h2_new w i k'

private def signEquiv : Fin 3 ≃ SignType where
  toFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .neg
    | ⟨2, _⟩ => .pos
  invFun
    | .zero => 0
    | .neg => 1
    | .pos => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv s := by cases s <;> rfl

private lemma eval_foldr_minPL_pos {d : ℕ} {ι : Type*} (l : List ι)
    (f : ι → PiecewiseLinear d 1) (x : Fin d → ℝ) :
    0 < (l.foldr (fun a acc => (f a).minPL acc) (PiecewiseLinear.const (fun _ => 1))).eval x 0 ↔
      ∀ a ∈ l, 0 < (f a).eval x 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, eval_minPL, lt_min_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma eval_foldr_maxPL_pos {d : ℕ} {ι : Type*} (l : List ι)
    (f : ι → PiecewiseLinear d 1) (x : Fin d → ℝ) :
    0 < (l.foldr (fun a acc => (f a).maxPL acc) (PiecewiseLinear.const (fun _ => -1))).eval x 0 ↔
      ∃ a ∈ l, 0 < (f a).eval x 0 := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, eval_const, List.not_mem_nil, false_and, exists_false, iff_false]
    norm_num
  | cons a t ih =>
    simp only [List.foldr_cons, eval_maxPL, lt_max_iff, ih, List.mem_cons, exists_eq_or_imp]

/-- **Uniform converse of Theorem 5 (`main.tex:678-681`, `741-744`)**: Every permutation-invariant
language with semialgebraic Parikh image over a finite alphabet `α` is recognized by a *uniform*
unmasked NoPE-AHAT (`InNoPE_AHAT_U`). -/
theorem permInv_and_semialgebraic_subset_nope_ahatU {α : Type*} [Finite α] [DecidableEq α]
    {L : Language α} (hperm : IsPermutationInvariant L) (hsa : HasSemialgebraicParikh L) :
    InNoPE_AHAT_U L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨S, hS_sa, hS_iff⟩ := hsa
  obtain ⟨m, p, Φ, rfl⟩ := hS_sa.exists_eq_setOf_sign_eval
  have hQ_ex : ∀ k : Fin m, ∃ Q : MvPolynomial α ℝ,
      ∀ v : α → ℕ,
        (MvPolynomial.eval (fun a => (v a : ℝ)) (p k) = 0 →
          MvPolynomial.eval (fun a => (v a : ℝ)) Q = 0) ∧
        (MvPolynomial.eval (fun a => (v a : ℝ)) (p k) ≠ 0 →
          1 ≤ MvPolynomial.eval (fun a => (v a : ℝ)) Q) :=
    fun k => exists_intSquare_poly (p k)
  choose Q hQ using hQ_ex
  let degFn : Fin m → ℕ := fun k => max (p k).totalDegree (Q k).totalDegree
  let D : ℕ := Finset.univ.sup degFn
  have hp_deg : ∀ k : Fin m, (p k).totalDegree ≤ D := fun k =>
    (le_max_left _ _).trans (Finset.le_sup (f := degFn) (Finset.mem_univ k))
  have hQ_deg : ∀ k : Fin m, (Q k).totalDegree ≤ D := fun k =>
    (le_max_right _ _).trans (Finset.le_sup (f := degFn) (Finset.mem_univ k))
  let S0 := UParikhStack.init α
  let rNone := S0.appendMonomial (List.replicate D none)
  let rP := rNone.2.1.appendPolyFamily D p
  let rQ := rP.2.1.appendPolyFamily D Q
  let d := rQ.1
  let S3 := rQ.2.1
  let idxNone : Fin d := rQ.2.2.1 (rP.2.2.1 rNone.2.2.2)
  let idxP : Fin m → Fin d := fun k => rQ.2.2.1 (rP.2.2.2 k)
  let idxQ : Fin m → Fin d := rQ.2.2.2
  have hNone_out : ∀ w i, S3.out w i idxNone = (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
    intro w i
    have h1 := (S0.appendMonomial_spec (List.replicate D none)).2 w i
    have h2 := (rNone.2.1.appendPolyFamily_spec D p hp_deg).1 w i rNone.2.2.2
    have h3 := (rP.2.1.appendPolyFamily_spec D Q hQ_deg).1 w i (rP.2.2.1 rNone.2.2.2)
    change rQ.2.1.out w i (rQ.2.2.1 (rP.2.2.1 rNone.2.2.2)) = _
    rw [h3, h2, h1]
    simp [xTok, tokMult_none]
  have hP_out : ∀ w i (k : Fin m),
      S3.out w i (idxP k) = MvPolynomial.eval (parikhR w) (p k) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
    intro w i k
    have h2 := (rNone.2.1.appendPolyFamily_spec D p hp_deg).2 w i k
    have h3 := (rP.2.1.appendPolyFamily_spec D Q hQ_deg).1 w i (rP.2.2.2 k)
    change rQ.2.1.out w i (rQ.2.2.1 (rP.2.2.2 k)) = _
    rw [h3, h2]
  have hQ_out : ∀ w i (k : Fin m),
      S3.out w i (idxQ k) = MvPolynomial.eval (parikhR w) (Q k) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
    intro w i k
    exact (rP.2.1.appendPolyFamily_spec D Q hQ_deg).2 w i k
  let atomPL (k : Fin m) : SignType → PiecewiseLinear d 1
    | .pos => proj (idxP k)
    | .neg => (proj (idxP k)).smul (-1)
    | .zero => ((proj idxNone).smul (1 / 2)).add ((proj (idxQ k)).smul (-1))
  have hsign_pos : ∀ x : ℝ, SignType.sign x = .pos ↔ 0 < x := fun x =>
    sign_eq_one_iff
  have hsign_neg : ∀ x : ℝ, SignType.sign x = .neg ↔ x < 0 := fun x =>
    sign_eq_neg_one_iff
  have hsign_zero : ∀ x : ℝ, SignType.sign x = .zero ↔ x = 0 := fun x =>
    sign_eq_zero_iff
  have hatom_pos : ∀ w i (k : Fin m) (sg : SignType),
      0 < (atomPL k sg).eval (S3.out w i) 0 ↔
        SignType.sign (MvPolynomial.eval (parikhR w) (p k)) = sg := by
    intro w i k sg
    have hpow : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) ^ D := by positivity
    cases sg with
    | pos =>
      simp only [atomPL, eval_proj, hP_out w i k, div_pos_iff_of_pos_right hpow, hsign_pos]
    | neg =>
      simp only [atomPL, eval_smul, eval_proj, hP_out w i k, neg_one_mul,
        Left.neg_pos_iff, div_neg_iff, hpow, not_lt_of_gt hpow, and_true, and_false, hsign_neg,
        false_or]
    | zero =>
      simp only [atomPL, eval_add, eval_smul, eval_proj, hNone_out w i, hQ_out w i k,
        neg_one_mul, hsign_zero]
      have heq : (1 / 2 : ℝ) * (1 / ((w.length + 1 : ℕ) : ℝ) ^ D) +
          -(MvPolynomial.eval (parikhR w) (Q k) / ((w.length + 1 : ℕ) : ℝ) ^ D) =
          (1 / 2 - MvPolynomial.eval (parikhR w) (Q k)) / ((w.length + 1 : ℕ) : ℝ) ^ D := by ring
      rw [heq, div_pos_iff_of_pos_right hpow]
      have hQv : (MvPolynomial.eval (parikhR w) (p k) = 0 →
            MvPolynomial.eval (parikhR w) (Q k) = 0) ∧
          (MvPolynomial.eval (parikhR w) (p k) ≠ 0 →
            1 ≤ MvPolynomial.eval (parikhR w) (Q k)) :=
        hQ k (parikh w)
      constructor
      · intro hlt
        by_contra hne
        linarith [hQv.2 hne]
      · intro h0
        rw [hQv.1 h0]
        norm_num
  let conjPL (τ : Fin m → Fin 3) : PiecewiseLinear d 1 :=
    (List.finRange m).foldr (fun k acc => (atomPL k (signEquiv (τ k))).minPL acc)
      (PiecewiseLinear.const (fun _ => 1))
  let accList : List (Fin m → Fin 3) :=
    (Finset.univ.filter fun τ : Fin m → Fin 3 => Φ (signEquiv ∘ τ)).toList
  let disjPL : PiecewiseLinear d 1 :=
    accList.foldr (fun τ acc => (conjPL τ).maxPL acc)
      (PiecewiseLinear.const (fun _ => -1))
  let S4 := S3.appendPL disjPL
  let T : Transformer α (1 + Fintype.card (Option α)) (d + 1) :=
    { layers := S4.stack
      tokenEm := uParikhEm
      pe := noPE _
      acceptVec := fun j => if j = Fin.natAdd d 0 then 1 else 0 }
  refine ⟨1 + Fintype.card (Option α), d + 1, T, S4.all_unmasked, S4.all_uniform, rfl, ?_⟩
  ext w
  have hin : T.inputSeq w = uParikhInput w := by
    funext i c
    simp [T, Transformer.inputSeq_eq_add, uParikhInput, noPE_eq_zero, tokOf_eq_ite]
  have hdot : dot T.acceptVec (T.eval aha w (Fin.last w.length)) =
      disjPL.eval (S3.out w (Fin.last w.length)) 0 := by
    simp only [Transformer.eval_eq_layers, hin, dot_eq_sum, T, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact S3.out_appendPL_new disjPL w (Fin.last w.length)
  change 0 < dot T.acceptVec (T.eval aha w (Fin.last w.length)) ↔ w ∈ L
  rw [hdot, eval_foldr_maxPL_pos]
  have hΦ_iff : (∃ τ ∈ accList, 0 < (conjPL τ).eval (S3.out w (Fin.last w.length)) 0) ↔
      Φ (fun k => SignType.sign (MvPolynomial.eval (parikhR w) (p k))) := by
    constructor
    · rintro ⟨τ, hτ, hpos⟩
      have hΦτ : Φ (signEquiv ∘ τ) := (Finset.mem_filter.mp (Finset.mem_toList.mp hτ)).2
      have hall := (eval_foldr_minPL_pos (List.finRange m) _ _).mp hpos
      have heq : (fun k => SignType.sign (MvPolynomial.eval (parikhR w) (p k))) =
          signEquiv ∘ τ := by
        funext k
        exact (hatom_pos w (Fin.last w.length) k (signEquiv (τ k))).mp
          (hall k (List.mem_finRange k))
      rw [heq]
      exact hΦτ
    · intro hΦ
      let τ : Fin m → Fin 3 :=
        fun k => signEquiv.symm (SignType.sign (MvPolynomial.eval (parikhR w) (p k)))
      have hcomp : signEquiv ∘ τ =
          fun k => SignType.sign (MvPolynomial.eval (parikhR w) (p k)) := by
        funext k; simp [τ]
      refine ⟨τ, Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hcomp]; exact hΦ⟩), ?_⟩
      refine (eval_foldr_minPL_pos (List.finRange m) _ _).mpr fun k _ => ?_
      exact (hatom_pos w (Fin.last w.length) k (signEquiv (τ k))).mpr (by simp [τ])
  rw [hΦ_iff]
  have hpar_iff : parikh w ∈ parikhImage L ↔ w ∈ L := by
    constructor
    · rintro ⟨w', hw'L, hw'par⟩
      exact (hperm w' w (parikh_perm_iff.mp hw'par)).mp hw'L
    · intro hwL
      exact ⟨w, hwL, rfl⟩
  rw [← hpar_iff, hS_iff (parikh w)]
  rfl

/-- **Converse of Theorem 5 (`main.tex:678-681`)**: Every permutation-invariant language with
semialgebraic Parikh image over a finite alphabet `α` is recognized by an unmasked NoPE-AHAT. -/
theorem permInv_and_semialgebraic_subset_nope_ahat {α : Type*} [Finite α] [DecidableEq α]
    {L : Language α} (hperm : IsPermutationInvariant L) (hsa : HasSemialgebraicParikh L) :
    InNoPE_AHAT L := by
  obtain ⟨d, s, T, hmode, _, hpe, hL⟩ := permInv_and_semialgebraic_subset_nope_ahatU hperm hsa
  exact ⟨d, s, T, hmode, hpe, hL⟩

/-- **Theorem 5 (`main.tex:678-681`, `th:nope-ahat`)**: Over any finite alphabet `α`, an unmasked
NoPE-AHAT recognizes a language `L` if and only if `L` is permutation-invariant and has a
semialgebraic Parikh image. -/
theorem nope_ahat_iff_permInv_and_semialgebraic {α : Type*} [Finite α] [DecidableEq α]
    (L : Language α) :
    InNoPE_AHAT L ↔ IsPermutationInvariant L ∧ HasSemialgebraicParikh L :=
  ⟨nope_ahat_imp_permInv_and_semialgebraic,
    fun ⟨hperm, hsa⟩ => permInv_and_semialgebraic_subset_nope_ahat hperm hsa⟩

/-- **NoPE strengthening of Proposition 4 (`main.tex:741-744`)**: Every permutation-invariant
language with semialgebraic Parikh image is recognized by an unmasked NoPE softmax transformer
(`InNoPE_SMAT`), proved via Proposition 2 (`nope_ahatU_subset_nope_smat`). -/
theorem permInv_and_semialgebraic_subset_nope_smat {α : Type*} [Finite α] [DecidableEq α]
    {L : Language α} (hperm : IsPermutationInvariant L) (hsa : HasSemialgebraicParikh L) :
    InNoPE_SMAT L :=
  nope_ahatU_subset_nope_smat (permInv_and_semialgebraic_subset_nope_ahatU hperm hsa)

/-- **Proposition 4 (`main.tex:741-744`)**: Every permutation-invariant language with semialgebraic
Parikh image is recognized by a softmax attention transformer (`SMAT`). -/
theorem permInv_and_semialgebraic_subset_smat {α : Type*} [Finite α] [DecidableEq α]
    {L : Language α} (hperm : IsPermutationInvariant L) (hsa : HasSemialgebraicParikh L) :
    InSMAT L := by
  obtain ⟨d, s, T, _, hU, _, hL⟩ := permInv_and_semialgebraic_subset_nope_ahatU hperm hsa
  exact ahatU_subset_smat ⟨d, s, T, hU, hL⟩

end Papers.arxiv_2509_24024
