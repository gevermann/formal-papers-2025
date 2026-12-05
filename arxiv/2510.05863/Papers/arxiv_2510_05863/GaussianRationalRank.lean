module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05863.CantorObservables

import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Computable Complex Span Dimension via Gaussian-Rational Row Reduction

This module implements exact Gauss–Jordan row reduction over the Gaussian rationals
$\mathbb{Q}[i]$ (`ℚ × ℚ`) and proves that the complex dimension (`Module.finrank ℂ`) of the
subspace of $\mathbb{C}^W$ spanned by any computably indexed finite list of Gaussian-rational
vectors is computable, providing the linear-algebraic engine for Section 4 (Theorem 2, Part 2) of
Caravelli–Delvenne (`arXiv:2510.05863v1`).

## Main declarations

- `Papers.arxiv_2510_05863.toComplexVec`, `Papers.arxiv_2510_05863.toComplexVec_def`,
  `Papers.arxiv_2510_05863.toComplexVec_apply`: embeds a Gaussian-rational list `List (ℚ × ℚ)`
  into `Fin W → ℂ`.
- `Papers.arxiv_2510_05863.computable_finrank_span_toComplexVec_indexed`: computability of the
  complex span dimension of `toComplexVec (W k)` over `(List.range (len k)).map (vec k)`.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 4 (Theorem 2,
  computability of the dimension of the cyclic Koopman subspace).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05863

open scoped BigOperators
open Computability Function

private def encNat {α : Type*} [Primcodable α] (a : α) : ℕ :=
  @Encodable.encode α Primcodable.toEncodable a

private def decNat (α : Type*) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (@Encodable.decode α Primcodable.toEncodable n).getD default

private lemma computable_encNat {α : Type*} [Primcodable α] : Computable (@encNat α _) :=
  Computable.encode

private lemma computable_decNat (α : Type*) [Primcodable α] [Inhabited α] :
    Computable (decNat α) :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const default)).to_comp

@[simp] private lemma decNat_encNat {α : Type*} [Primcodable α] [Inhabited α] (a : α) :
    decNat α (encNat a) = a := by
  simp [decNat, encNat]

attribute [irreducible] encNat decNat

private lemma computable_natPair : Computable₂ Nat.pair :=
  Primrec₂.natPair.to_comp


private lemma computable_nat_foldl_range {σ : Type*} [Primcodable σ]
    {len : ℕ → ℕ} {init : ℕ → σ} {step : ℕ → σ → ℕ → σ}
    (hlen : Computable len) (hinit : Computable init)
    (hstep : Computable fun p : ℕ × (ℕ × σ) ↦ step p.1 p.2.2 p.2.1) :
    Computable fun a : ℕ ↦ (List.range (len a)).foldl (step a) (init a) := by
  have hrec : Computable fun a : ℕ ↦
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) (len a) :=
    Computable.nat_rec hlen hinit hstep.to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) n =
        (List.range n).foldl (step a) (init a) from this (len a)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private lemma computable_nat_list_foldl {f : ℕ → List ℕ} {init : ℕ → ℕ}
    {step : ℕ × (ℕ × ℕ) → ℕ} (hf : Computable f) (hinit : Computable init)
    (hstep : Computable step) :
    Computable fun a : ℕ ↦ (f a).foldl (fun acc b ↦ step (a, (acc, b))) (init a) := by
  have hopt := Computable.option_casesOn (α := ℕ × (ℕ × ℕ))
    (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hstep.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd))).to₂
  have hrec := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (hinit.comp Computable.fst)
    (hopt.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
  refine (hrec.comp (Computable.pair Computable.id (Computable.list_length.comp hf))).of_eq
    fun a ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (init a) (fun k acc ↦ Option.casesOn (f a)[k]? acc fun b ↦ step (a, (acc, b))) k =
        ((f a).take k).foldl (fun acc b ↦ step (a, (acc, b))) (init a) by
    simpa using this (f a).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (f a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]


section GaussJordanGQ

private lemma computable_gaussRatSub : Computable₂ ((· - ·) : (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ) :=
  Computable₂.mk ((Computable.pair
    (computable_rat_sub.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
    (computable_rat_sub.comp (Computable.snd.comp Computable.fst)
      (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl)

private def gaussRatInv (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 / gaussRatNormSq z, -z.2 / gaussRatNormSq z)

private lemma computable_gaussRatInv : Computable gaussRatInv :=
  (Computable.pair
    (computable_rat_div.comp Computable.fst computable_gaussRatNormSq)
    (computable_rat_div.comp (computable_rat_neg.comp Computable.snd)
      computable_gaussRatNormSq)).of_eq fun _ ↦ rfl

private lemma gaussRatNormSq_ne_zero_of_ne_zero {z : ℚ × ℚ} (hz : z ≠ 0) :
    gaussRatNormSq z ≠ 0 := by
  intro h0
  rw [gaussRatNormSq_def] at h0
  have h1 : z.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1)
  have h2 : z.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2)
  exact hz (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma gaussRatMul_inv_cancel {z : ℚ × ℚ} (hz : z ≠ 0) :
    gaussRatMul (gaussRatInv z) z = (1, 0) := by
  have hN := gaussRatNormSq_ne_zero_of_ne_zero hz
  apply Prod.ext
  · dsimp only [gaussRatInv]
    rw [gaussRatMul_def, gaussRatNormSq_def] at *
    field_simp [hN]; ring
  · dsimp only [gaussRatInv]
    rw [gaussRatMul_def]; ring

private lemma gaussRatMul_one_zero_right (z : ℚ × ℚ) : gaussRatMul z (1, 0) = z := by
  ext <;> simp [gaussRatMul_def]

/-- Embeds a Gaussian-rational list `v : List (ℚ × ℚ)` into `Fin W → ℂ`, padding indices beyond
`v.length` with `0`. -/
noncomputable def toComplexVec (W : ℕ) (v : List (ℚ × ℚ)) : Fin W → ℂ :=
  fun j ↦ gaussRatToComplex (v.getD j.val 0)

/-- Definitional formula for `toComplexVec`. -/
theorem toComplexVec_def (W : ℕ) (v : List (ℚ × ℚ)) :
    toComplexVec W v = fun j ↦ gaussRatToComplex (v.getD j.val 0) := by rfl

/-- Coordinatewise evaluation of `toComplexVec`. -/
@[simp, grind =]
theorem toComplexVec_apply (W : ℕ) (v : List (ℚ × ℚ)) (j : Fin W) :
    toComplexVec W v j = gaussRatToComplex (v.getD j.val 0) := by rfl

private def gqVecSub (W : ℕ) (u v : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (List.range W).map fun j ↦ u.getD j 0 - v.getD j 0

private def gqVecSmul (W : ℕ) (c : ℚ × ℚ) (v : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (List.range W).map fun j ↦ gaussRatMul c (v.getD j 0)

private lemma getD_gqVecSub {W j : ℕ} (hj : j < W) (u v : List (ℚ × ℚ)) :
    (gqVecSub W u v).getD j 0 = u.getD j 0 - v.getD j 0 := by
  dsimp only [gqVecSub]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private lemma getD_gqVecSmul {W j : ℕ} (hj : j < W) (c : ℚ × ℚ) (v : List (ℚ × ℚ)) :
    (gqVecSmul W c v).getD j 0 = gaussRatMul c (v.getD j 0) := by
  dsimp only [gqVecSmul]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private lemma toComplexVec_gqVecSub (W : ℕ) (u v : List (ℚ × ℚ)) :
    toComplexVec W (gqVecSub W u v) = toComplexVec W u - toComplexVec W v := by
  funext j; dsimp only [toComplexVec, Pi.sub_apply]
  rw [getD_gqVecSub j.isLt, gaussRatToComplex_sub]

private lemma toComplexVec_gqVecSmul (W : ℕ) (c : ℚ × ℚ) (v : List (ℚ × ℚ)) :
    toComplexVec W (gqVecSmul W c v) = gaussRatToComplex c • toComplexVec W v := by
  funext j; dsimp only [toComplexVec, Pi.smul_apply]
  rw [getD_gqVecSmul j.isLt, gaussRatToComplex_mul, smul_eq_mul]

private lemma toComplexVec_eq_zero_iff (W : ℕ) (v : List (ℚ × ℚ)) :
    toComplexVec W v = 0 ↔ ∀ j < W, v.getD j 0 = 0 := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have hj0 := congrFun h ⟨j, hj⟩
    dsimp only [toComplexVec, Pi.zero_apply] at hj0
    rwa [← gaussRatToComplex_zero, gaussRatToComplex_eq_iff] at hj0
  · dsimp only [toComplexVec, Pi.zero_apply]; rw [h j.val j.isLt, gaussRatToComplex_zero]

private lemma computable_gqVecSubCode :
    Computable fun c : ℕ ↦
      encNat (gqVecSub c.unpair.1
        (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.1)
        (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.2)) := by
  have hrange : Computable fun c : ℕ ↦ List.range c.unpair.1 :=
    Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.unpair)
  have hu : Computable fun p : ℕ × ℕ ↦
      (decNat (List (ℚ × ℚ)) p.1.unpair.2.unpair.1).getD p.2 0 :=
    (Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
      ((computable_decNat (List (ℚ × ℚ))).comp (Computable.fst.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))))
      Computable.snd
  have hv : Computable fun p : ℕ × ℕ ↦
      (decNat (List (ℚ × ℚ)) p.1.unpair.2.unpair.2).getD p.2 0 :=
    (Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
      ((computable_decNat (List (ℚ × ℚ))).comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))))
      Computable.snd
  exact computable_encNat.comp (Computable.list_map hrange (computable_gaussRatSub.comp hu hv).to₂)

private lemma computable_gqVecSmulCode :
    Computable fun c : ℕ ↦
      encNat (gqVecSmul c.unpair.1
        (decNat (ℚ × ℚ) c.unpair.2.unpair.1)
        (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.2)) := by
  have hrange : Computable fun c : ℕ ↦ List.range c.unpair.1 :=
    Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.unpair)
  have hz : Computable fun p : ℕ × ℕ ↦ decNat (ℚ × ℚ) p.1.unpair.2.unpair.1 :=
    (computable_decNat (ℚ × ℚ)).comp (Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.fst))))
  have hv : Computable fun p : ℕ × ℕ ↦
      (decNat (List (ℚ × ℚ)) p.1.unpair.2.unpair.2).getD p.2 0 :=
    (Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
      ((computable_decNat (List (ℚ × ℚ))).comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))))
      Computable.snd
  exact computable_encNat.comp (Computable.list_map hrange (computable_gaussRatMul.comp hz hv).to₂)

private def IsRREF (W : ℕ) (B : List (ℕ × List (ℚ × ℚ))) : Prop :=
  (∀ p ∈ B, p.1 < W ∧ p.2.getD p.1 0 = (1, 0)) ∧
    B.Pairwise (fun p q ↦ p.2.getD q.1 0 = 0 ∧ q.2.getD p.1 0 = 0)

private noncomputable def rrefSpan (W : ℕ) (B : List (ℕ × List (ℚ × ℚ))) :
    Submodule ℂ (Fin W → ℂ) :=
  Submodule.span ℂ ((fun p : ℕ × List (ℚ × ℚ) ↦ toComplexVec W p.2) '' {p | p ∈ B})

private def encRow (p : ℕ × List (ℚ × ℚ)) : ℕ := Nat.pair p.1 (encNat p.2)
private def decRow (m : ℕ) : ℕ × List (ℚ × ℚ) := (m.unpair.1, decNat (List (ℚ × ℚ)) m.unpair.2)
@[simp] private lemma decRow_encRow (p : ℕ × List (ℚ × ℚ)) : decRow (encRow p) = p := by
  simp [decRow, encRow]

private def encBasis (B : List (ℕ × List (ℚ × ℚ))) : ℕ := encNat (B.map encRow)
private def decBasis (c : ℕ) : List (ℕ × List (ℚ × ℚ)) := (decNat (List ℕ) c).map decRow
@[simp] private lemma decBasis_encBasis (B : List (ℕ × List (ℚ × ℚ))) :
    decBasis (encBasis B) = B := by simp [decBasis, encBasis, List.map_map, Function.comp_def]

private def rrefReduceStep (W : ℕ) (u : List (ℚ × ℚ)) (p : ℕ × List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  gqVecSub W u (gqVecSmul W (u.getD p.1 0) p.2)

private lemma computable_rrefReduceStepCode :
    Computable fun c : ℕ ↦ encNat (rrefReduceStep c.unpair.1
      (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.1) (decRow c.unpair.2.unpair.2)) := by
  have hW : Computable fun c : ℕ ↦ c.unpair.1 := Computable.fst.comp Computable.unpair
  have hu_code : Computable fun c : ℕ ↦ c.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  have hp_raw : Computable fun c : ℕ ↦ c.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  have hcoeff_code := computable_encNat.comp ((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
    ((computable_decNat (List (ℚ × ℚ))).comp hu_code)
    (Computable.fst.comp (Computable.unpair.comp hp_raw)))
  have hp2_code := computable_encNat.comp ((computable_decNat (List (ℚ × ℚ))).comp
    (Computable.snd.comp (Computable.unpair.comp hp_raw)))
  have hsmul_code := computable_gqVecSmulCode.comp
    (computable_natPair.comp hW (computable_natPair.comp hcoeff_code hp2_code))
  exact (computable_gqVecSubCode.comp
    (computable_natPair.comp hW (computable_natPair.comp hu_code hsmul_code))).of_eq fun c ↦ by
    simp [rrefReduceStep, decRow]

private def rrefReduce (W : ℕ) : List (ℕ × List (ℚ × ℚ)) → List (ℚ × ℚ) → List (ℚ × ℚ)
  | [], v => v
  | p :: B, v => rrefReduceStep W (rrefReduce W B v) p

private lemma rrefReduce_eq_foldl_reverse (W : ℕ) (B : List (ℕ × List (ℚ × ℚ)))
    (v : List (ℚ × ℚ)) : rrefReduce W B v = B.reverse.foldl (rrefReduceStep W) v := by
  induction B with | nil => rfl | cons p B ih => simp [rrefReduce, ih]

private lemma computable_rrefReduceCode :
    Computable fun c : ℕ ↦ encNat (rrefReduce c.unpair.1
      (decBasis c.unpair.2.unpair.1) (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.2)) := by
  have hraw_rev : Computable fun c : ℕ ↦ (decNat (List ℕ) c.unpair.2.unpair.1).reverse :=
    Primrec.list_reverse.to_comp.comp ((computable_decNat (List ℕ)).comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
  have hinit : Computable fun c : ℕ ↦ encNat (decNat (List (ℚ × ℚ)) c.unpair.2.unpair.2) :=
    computable_encNat.comp ((computable_decNat (List (ℚ × ℚ))).comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
  have hstep : Computable fun r : ℕ × (ℕ × ℕ) ↦
      encNat (rrefReduceStep r.1.unpair.1 (decNat (List (ℚ × ℚ)) r.2.1) (decRow r.2.2)) :=
    (computable_rrefReduceStepCode.comp (computable_natPair.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.fst))
      (computable_natPair.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ by simp only [Nat.unpair_pair]
  refine (computable_nat_list_foldl hraw_rev hinit hstep).of_eq fun c ↦ ?_
  rw [rrefReduce_eq_foldl_reverse]; dsimp only [decBasis]; rw [← List.map_reverse]
  suffices ∀ (l : List ℕ) (v : List (ℚ × ℚ)),
      l.foldl (fun acc m ↦ encNat (rrefReduceStep c.unpair.1
        (decNat (List (ℚ × ℚ)) acc) (decRow m))) (encNat v) =
        encNat ((l.map decRow).foldl (rrefReduceStep c.unpair.1) v) from this _ _
  intro l; induction l with | nil => intro _; rfl | cons m l ih => intro _; simp [ih]

private lemma rrefReduce_getD_pivot {W : ℕ} {B : List (ℕ × List (ℚ × ℚ))} (hB : IsRREF W B)
    (v : List (ℚ × ℚ)) : ∀ q ∈ B, (rrefReduce W B v).getD q.1 0 = 0 := by
  induction B with
  | nil => intro _ hq; cases hq
  | cons p B ih =>
    have hp : p.1 < W ∧ p.2.getD p.1 0 = (1, 0) := hB.1 p List.mem_cons_self
    have hB' : IsRREF W B :=
      ⟨fun q hq ↦ hB.1 q (List.mem_cons_of_mem p hq), (List.pairwise_cons.mp hB.2).2⟩
    have horth := (List.pairwise_cons.mp hB.2).1
    intro q hq
    have hqW : q.1 < W := (hB.1 q hq).1
    dsimp only [rrefReduce, rrefReduceStep]
    rw [getD_gqVecSub hqW, getD_gqVecSmul hqW]
    rcases List.mem_cons.mp hq with rfl | hqB
    · rw [hp.2, gaussRatMul_one_zero_right, sub_self]
    · rw [ih hB' q hqB, (horth q hqB).1, gaussRatMul_zero_right, sub_self]

private lemma toComplexVec_rrefReduce_sub_mem_span (W : ℕ) (B : List (ℕ × List (ℚ × ℚ)))
    (v : List (ℚ × ℚ)) :
    toComplexVec W (rrefReduce W B v) - toComplexVec W v ∈ rrefSpan W B := by
  induction B with
  | nil => simp [rrefReduce, rrefSpan]
  | cons p B ih =>
    dsimp only [rrefReduce, rrefReduceStep]
    set u := rrefReduce W B v
    have hmono : rrefSpan W B ≤ rrefSpan W (p :: B) :=
      Submodule.span_mono (Set.image_mono fun _ hq ↦ List.mem_cons_of_mem p hq)
    have hp_mem : toComplexVec W p.2 ∈ rrefSpan W (p :: B) :=
      Submodule.subset_span ⟨p, List.mem_cons_self, rfl⟩
    rw [toComplexVec_gqVecSub, toComplexVec_gqVecSmul,
      show toComplexVec W u - gaussRatToComplex (u.getD p.1 0) • toComplexVec W p.2 -
          toComplexVec W v =
        (toComplexVec W u - toComplexVec W v) -
          gaussRatToComplex (u.getD p.1 0) • toComplexVec W p.2 by abel]
    exact Submodule.sub_mem _ (hmono ih) (Submodule.smul_mem _ _ hp_mem)

private def firstNonzeroCol (W : ℕ) (u : List (ℚ × ℚ)) : Option ℕ :=
  (List.range W).foldl
    (fun acc j ↦ Option.casesOn acc (bif decide (u.getD j 0 = 0) then none else some j) some)
    none

private lemma computable_firstNonzeroColCode :
    Computable fun c : ℕ ↦ firstNonzeroCol c.unpair.1 (decNat (List (ℚ × ℚ)) c.unpair.2) := by
  have hstep : Computable fun r : ℕ × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ Option ℕ) r.2.2
        (bif decide ((decNat (List (ℚ × ℚ)) r.1.unpair.2).getD r.2.1 0 = 0) then none
          else some r.2.1) some := by
    have htest : Computable fun r : ℕ × (ℕ × Option ℕ) ↦
        decide ((decNat (List (ℚ × ℚ)) r.1.unpair.2).getD r.2.1 0 = 0) :=
      Primrec.eq.decide.to_comp.comp
        ((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
          ((computable_decNat (List (ℚ × ℚ))).comp
            (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
          (Computable.fst.comp Computable.snd))
        (Computable.const (0 : ℚ × ℚ))
    exact Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (Computable.cond htest (Computable.const (none : Option ℕ))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd)))
      (Computable.option_some.comp Computable.snd).to₂
  exact computable_nat_foldl_range (Computable.fst.comp Computable.unpair)
    (Computable.const (none : Option ℕ)) hstep

private lemma firstNonzeroCol_eq_none_iff (W : ℕ) (u : List (ℚ × ℚ)) :
    firstNonzeroCol W u = none ↔ ∀ j < W, u.getD j 0 = 0 := by
  dsimp only [firstNonzeroCol]
  induction W with
  | zero => simp
  | succ W ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hfold : (List.range W).foldl
        (fun acc j ↦ Option.casesOn acc (bif decide (u.getD j 0 = 0) then none else some j) some)
        none with
    | none =>
      have hall := ih.mp hfold
      dsimp only
      by_cases hW : u.getD W 0 = 0
      · rw [decide_eq_true hW]; simp only [Bool.cond_true, true_iff]
        intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hall j hlt
        · exact hW
      · rw [decide_eq_false hW]; simp only [Bool.cond_false, reduceCtorEq, false_iff]
        exact fun hall' ↦ hW (hall' W (Nat.lt_succ_self W))
    | some c =>
      simp only [reduceCtorEq, false_iff]
      exact fun hall' ↦ Option.some_ne_none c
        (hfold.symm.trans (ih.mpr fun j hj ↦ hall' j (Nat.lt_succ_of_lt hj)))

private lemma firstNonzeroCol_eq_some_spec {W c : ℕ} {u : List (ℚ × ℚ)}
    (h : firstNonzeroCol W u = some c) : c < W ∧ u.getD c 0 ≠ 0 := by
  dsimp only [firstNonzeroCol] at h
  induction W with
  | zero => simp at h
  | succ W ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hfold : (List.range W).foldl
        (fun acc j ↦ Option.casesOn acc (bif decide (u.getD j 0 = 0) then none else some j) some)
        none with
    | none =>
      rw [hfold] at h; dsimp only at h
      by_cases hW : u.getD W 0 = 0
      · rw [decide_eq_true hW] at h; simp at h
      · rw [decide_eq_false hW] at h
        simp only [Bool.cond_false, Option.some.injEq] at h
        subst h; exact ⟨Nat.lt_succ_self _, hW⟩
    | some c' =>
      rw [hfold] at h; dsimp only at h
      injection h with heq; subst heq
      obtain ⟨hlt, hne⟩ := ih hfold
      exact ⟨Nat.lt_succ_of_lt hlt, hne⟩

private def gqRowElim (W c : ℕ) (r : List (ℚ × ℚ)) (p : ℕ × List (ℚ × ℚ)) :
    ℕ × List (ℚ × ℚ) :=
  (p.1, gqVecSub W p.2 (gqVecSmul W (p.2.getD c 0) r))

private lemma computable_gqRowElimCode :
    Computable fun m : ℕ ↦
      encRow (gqRowElim m.unpair.1.unpair.1 m.unpair.1.unpair.2.unpair.1
        (decNat (List (ℚ × ℚ)) m.unpair.1.unpair.2.unpair.2)
        (decRow m.unpair.2)) := by
  have hm1 : Computable fun m : ℕ ↦ m.unpair.1 := Computable.fst.comp Computable.unpair
  have hW : Computable fun m : ℕ ↦ m.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hm1)
  have hm12 : Computable fun m : ℕ ↦ m.unpair.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hm1)
  have hcol : Computable fun m : ℕ ↦ m.unpair.1.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hm12)
  have hr_code : Computable fun m : ℕ ↦ m.unpair.1.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hm12)
  have hp_raw : Computable fun m : ℕ ↦ m.unpair.2 := Computable.snd.comp Computable.unpair
  have hp2 : Computable fun m : ℕ ↦ decNat (List (ℚ × ℚ)) m.unpair.2.unpair.2 :=
    (computable_decNat (List (ℚ × ℚ))).comp (Computable.snd.comp (Computable.unpair.comp hp_raw))
  have hpc_code : Computable fun m : ℕ ↦
      encNat ((decNat (List (ℚ × ℚ)) m.unpair.2.unpair.2).getD
        m.unpair.1.unpair.2.unpair.1 0) :=
    computable_encNat.comp ((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp hp2 hcol)
  have hp2_code : Computable fun m : ℕ ↦
      encNat (decNat (List (ℚ × ℚ)) m.unpair.2.unpair.2) :=
    computable_encNat.comp hp2
  have hsmul_code := computable_gqVecSmulCode.comp
    (computable_natPair.comp hW (computable_natPair.comp hpc_code hr_code))
  have hsub_code := computable_gqVecSubCode.comp
    (computable_natPair.comp hW (computable_natPair.comp hp2_code hsmul_code))
  exact (computable_natPair.comp (Computable.fst.comp (Computable.unpair.comp hp_raw))
    hsub_code).of_eq fun m ↦ by simp [gqRowElim, encRow, decRow]

private def rrefInsert (W : ℕ) (B : List (ℕ × List (ℚ × ℚ))) (v : List (ℚ × ℚ)) :
    List (ℕ × List (ℚ × ℚ)) :=
  let u := rrefReduce W B v
  Option.casesOn (firstNonzeroCol W u) B fun c ↦
    let r := gqVecSmul W (gaussRatInv (u.getD c 0)) u
    (c, r) :: B.map (gqRowElim W c r)

private lemma computable_rrefInsertCode :
    Computable fun q : ℕ ↦
      encBasis (rrefInsert q.unpair.1
        (decBasis q.unpair.2.unpair.1)
        (decNat (List (ℚ × ℚ)) q.unpair.2.unpair.2)) := by
  have hW : Computable fun q : ℕ ↦ q.unpair.1 := Computable.fst.comp Computable.unpair
  have hB_raw : Computable fun q : ℕ ↦ decNat (List ℕ) q.unpair.2.unpair.1 :=
    (computable_decNat (List ℕ)).comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
  have hrow_norm : Computable fun m : ℕ ↦ encRow (decRow m) :=
    (computable_natPair.comp (Computable.fst.comp Computable.unpair)
      (computable_encNat.comp ((computable_decNat (List (ℚ × ℚ))).comp
        (Computable.snd.comp Computable.unpair)))).of_eq fun _ ↦ rfl
  have hB_code : Computable fun q : ℕ ↦ encBasis (decBasis q.unpair.2.unpair.1) :=
    (computable_encNat.comp
      (Computable.list_map hB_raw (hrow_norm.comp Computable.snd).to₂)).of_eq fun _ ↦ by
      simp [encBasis, decBasis, List.map_map, Function.comp_def]
  have hu_code := computable_rrefReduceCode
  have hcol : Computable fun q : ℕ ↦
      firstNonzeroCol q.unpair.1
        (rrefReduce q.unpair.1 (decBasis q.unpair.2.unpair.1)
          (decNat (List (ℚ × ℚ)) q.unpair.2.unpair.2)) :=
    (computable_firstNonzeroColCode.comp (computable_natPair.comp hW hu_code)).of_eq fun _ ↦ by
      simp only [Nat.unpair_pair, decNat_encNat]
  have hsome : Computable fun s : ℕ × ℕ ↦
      let u := rrefReduce s.1.unpair.1 (decBasis s.1.unpair.2.unpair.1)
        (decNat (List (ℚ × ℚ)) s.1.unpair.2.unpair.2)
      let r := gqVecSmul s.1.unpair.1 (gaussRatInv (u.getD s.2 0)) u
      encBasis ((s.2, r) ::
        (decBasis s.1.unpair.2.unpair.1).map (gqRowElim s.1.unpair.1 s.2 r)) := by
    have hW_s : Computable fun s : ℕ × ℕ ↦ s.1.unpair.1 := hW.comp Computable.fst
    have hu_code_s := hu_code.comp (@Computable.fst ℕ ℕ _ _)
    have hu_s := (computable_decNat (List (ℚ × ℚ))).comp hu_code_s
    have hinv_code_s := computable_encNat.comp (computable_gaussRatInv.comp
      ((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp hu_s Computable.snd))
    have hr_code_s := computable_gqVecSmulCode.comp
      (computable_natPair.comp hW_s (computable_natPair.comp hinv_code_s hu_code_s))
    have hhead_row_s := computable_natPair.comp Computable.snd hr_code_s
    have hhdr_s := computable_natPair.comp hW_s
      (computable_natPair.comp Computable.snd hr_code_s)
    have hmap_s := Computable.list_map (hB_raw.comp Computable.fst)
      (computable_gqRowElimCode.comp
        (computable_natPair.comp (hhdr_s.comp Computable.fst) Computable.snd)).to₂
    exact (computable_encNat.comp
      (Computable.list_cons.comp hhead_row_s hmap_s)).of_eq fun s ↦ by
      simp [encBasis, decBasis, encRow, List.map_map, Function.comp_def]
  exact (Computable.option_casesOn hcol hB_code hsome.to₂).of_eq fun q ↦ by
    dsimp only [rrefInsert]
    cases firstNonzeroCol q.unpair.1 _ <;> rfl

private lemma rrefInsert_spec {W : ℕ} {B : List (ℕ × List (ℚ × ℚ))} (hB : IsRREF W B)
    (v : List (ℚ × ℚ)) :
    IsRREF W (rrefInsert W B v) ∧
      rrefSpan W (rrefInsert W B v) =
        rrefSpan W B ⊔ Submodule.span ℂ {toComplexVec W v} := by
  dsimp only [rrefInsert]
  set u := rrefReduce W B v
  have hu_piv := rrefReduce_getD_pivot hB v
  have hu_sub := toComplexVec_rrefReduce_sub_mem_span W B v
  cases hcol : firstNonzeroCol W u with
  | none =>
    dsimp only
    have hu_zero : toComplexVec W u = 0 :=
      (toComplexVec_eq_zero_iff W u).mpr ((firstNonzeroCol_eq_none_iff W u).mp hcol)
    rw [hu_zero, zero_sub] at hu_sub
    have hv_mem : toComplexVec W v ∈ rrefSpan W B := by
      simpa using Submodule.neg_mem _ hu_sub
    refine ⟨hB, (sup_eq_left.mpr ?_).symm⟩
    rwa [Submodule.span_singleton_le_iff_mem]
  | some c =>
    dsimp only
    obtain ⟨hcW, huc_ne⟩ := firstNonzeroCol_eq_some_spec hcol
    set r := gqVecSmul W (gaussRatInv (u.getD c 0)) u
    have hrc : r.getD c 0 = (1, 0) := by
      rw [getD_gqVecSmul hcW, gaussRatMul_inv_cancel huc_ne]
    have hr_piv : ∀ p ∈ B, r.getD p.1 0 = 0 := fun p hp ↦ by
      rw [getD_gqVecSmul (hB.1 p hp).1, hu_piv p hp, gaussRatMul_zero_right]
    have hupd_c : ∀ p ∈ B, (gqRowElim W c r p).2.getD c 0 = 0 := fun p _ ↦ by
      dsimp only [gqRowElim]
      rw [getD_gqVecSub hcW, getD_gqVecSmul hcW, hrc, gaussRatMul_one_zero_right, sub_self]
    have hupd_self : ∀ p ∈ B, (gqRowElim W c r p).2.getD p.1 0 = (1, 0) := fun p hp ↦ by
      dsimp only [gqRowElim]
      rw [getD_gqVecSub (hB.1 p hp).1, getD_gqVecSmul (hB.1 p hp).1, hr_piv p hp,
        gaussRatMul_zero_right, sub_zero, (hB.1 p hp).2]
    have hupd_orth : ∀ {p q : ℕ × List (ℚ × ℚ)}, q ∈ B → p.2.getD q.1 0 = 0 →
        (gqRowElim W c r p).2.getD (gqRowElim W c r q).1 0 = 0 := fun {p q} hq hpq ↦ by
      dsimp only [gqRowElim]
      rw [getD_gqVecSub (hB.1 q hq).1, getD_gqVecSmul (hB.1 q hq).1, hr_piv q hq,
        gaussRatMul_zero_right, sub_zero, hpq]
    have hrref_new : IsRREF W ((c, r) :: B.map (gqRowElim W c r)) := by
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_map
        · exact ⟨hcW, hrc⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx_map
          exact ⟨(hB.1 p hp).1, hupd_self p hp⟩
      · intro x hx_map
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx_map
        exact ⟨hr_piv p hp, hupd_c p hp⟩
      · rw [List.pairwise_map]
        exact List.pairwise_iff_forall_sublist.mpr fun {p q} hsub ↦ by
          have hpB : p ∈ B := hsub.subset List.mem_cons_self
          have hqB : q ∈ B := hsub.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpq := List.pairwise_iff_forall_sublist.mp hB.2 hsub
          exact ⟨hupd_orth hqB hpq.1, hupd_orth hpB hpq.2⟩
    have hB_le : rrefSpan W B ≤ rrefSpan W ((c, r) :: B.map (gqRowElim W c r)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩; dsimp only
      have hr_in : toComplexVec W r ∈ rrefSpan W ((c, r) :: B.map (gqRowElim W c r)) :=
        Submodule.subset_span ⟨(c, r), List.mem_cons_self, rfl⟩
      have hupd_in :
          toComplexVec W (gqRowElim W c r p).2 ∈
            rrefSpan W ((c, r) :: B.map (gqRowElim W c r)) :=
        Submodule.subset_span ⟨gqRowElim W c r p,
          List.mem_cons_of_mem _ (List.mem_map_of_mem hp), rfl⟩
      rw [show toComplexVec W p.2 =
          toComplexVec W (gqRowElim W c r p).2 +
            gaussRatToComplex (p.2.getD c 0) • toComplexVec W r by
        dsimp only [gqRowElim]; rw [toComplexVec_gqVecSub, toComplexVec_gqVecSmul, sub_add_cancel]]
      exact Submodule.add_mem _ hupd_in (Submodule.smul_mem _ _ hr_in)
    refine ⟨hrref_new, le_antisymm ?_ (sup_le hB_le ?_)⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      have hu_mem : toComplexVec W u ∈ rrefSpan W B ⊔ Submodule.span ℂ {toComplexVec W v} := by
        rw [show toComplexVec W u = (toComplexVec W u - toComplexVec W v) + toComplexVec W v by
          abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hu_sub)
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      have hr_mem : toComplexVec W r ∈ rrefSpan W B ⊔ Submodule.span ℂ {toComplexVec W v} := by
        dsimp only [r]; rw [toComplexVec_gqVecSmul]; exact Submodule.smul_mem _ _ hu_mem
      rcases List.mem_cons.mp hx with rfl | hx_map
      · exact hr_mem
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx_map
        dsimp only [gqRowElim]; rw [toComplexVec_gqVecSub, toComplexVec_gqVecSmul]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_left (Submodule.subset_span ⟨p, hp, rfl⟩))
          (Submodule.smul_mem _ _ hr_mem)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hu_eq : toComplexVec W u = gaussRatToComplex (u.getD c 0) • toComplexVec W r := by
        dsimp only [r]
        rw [toComplexVec_gqVecSmul, smul_smul, mul_comm, ← gaussRatToComplex_mul,
          gaussRatMul_inv_cancel huc_ne, gaussRatToComplex_one_zero, one_smul]
      have hr_in : toComplexVec W r ∈ rrefSpan W ((c, r) :: B.map (gqRowElim W c r)) :=
        Submodule.subset_span ⟨(c, r), List.mem_cons_self, rfl⟩
      have hu_in : toComplexVec W u ∈ rrefSpan W ((c, r) :: B.map (gqRowElim W c r)) := by
        rw [hu_eq]; exact Submodule.smul_mem _ _ hr_in
      rw [show toComplexVec W v = toComplexVec W u - (toComplexVec W u - toComplexVec W v) by
        abel]
      exact Submodule.sub_mem _ hu_in (hB_le hu_sub)

private def rrefBuild (W : ℕ) (vs : List (List (ℚ × ℚ))) : List (ℕ × List (ℚ × ℚ)) :=
  vs.foldl (rrefInsert W) []

private lemma computable_rrefBuildFromCodes :
    Computable fun p : ℕ × List ℕ ↦
      (rrefBuild p.1 (p.2.map (decNat (List (ℚ × ℚ))))).length := by
  have hf : Computable fun c : ℕ ↦ decNat (List ℕ) c.unpair.2 :=
    (computable_decNat (List ℕ)).comp (Computable.snd.comp Computable.unpair)
  have hinit : Computable fun _ : ℕ ↦ encBasis [] :=
    Computable.const (encBasis [])
  have hstep : Computable fun r : ℕ × (ℕ × ℕ) ↦
      encBasis (rrefInsert r.1.unpair.1
        (decBasis r.2.1) (decNat (List (ℚ × ℚ)) r.2.2)) :=
    (computable_rrefInsertCode.comp (computable_natPair.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.fst))
      (computable_natPair.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ by simp only [Nat.unpair_pair]
  have hfold := computable_nat_list_foldl hf hinit hstep
  have hpack : Computable fun p : ℕ × List ℕ ↦ Nat.pair p.1 (encNat p.2) :=
    computable_natPair.comp Computable.fst (computable_encNat.comp Computable.snd)
  refine (Computable.list_length.comp
    ((computable_decNat (List ℕ)).comp (hfold.comp hpack))).of_eq fun ⟨W, cs⟩ ↦ ?_
  dsimp only [rrefBuild]
  simp only [Nat.unpair_pair, decNat_encNat]
  suffices ∀ (l : List ℕ) (B : List (ℕ × List (ℚ × ℚ))),
      l.foldl (fun acc vc ↦
        encBasis (rrefInsert W (decBasis acc) (decNat (List (ℚ × ℚ)) vc))) (encBasis B) =
        encBasis ((l.map (decNat (List (ℚ × ℚ)))).foldl (rrefInsert W) B) by
    rw [this cs []]; simp [encBasis]
  intro l; induction l with | nil => intro _; rfl | cons vc l ih => intro _; simp [ih]

private lemma rrefBuild_spec (W : ℕ) (vs : List (List (ℚ × ℚ))) :
    IsRREF W (rrefBuild W vs) ∧
      rrefSpan W (rrefBuild W vs) =
        Submodule.span ℂ ((toComplexVec W) '' {v | v ∈ vs}) := by
  suffices ∀ B : List (ℕ × List (ℚ × ℚ)), IsRREF W B →
      IsRREF W (vs.foldl (rrefInsert W) B) ∧
        rrefSpan W (vs.foldl (rrefInsert W) B) =
          rrefSpan W B ⊔ Submodule.span ℂ ((toComplexVec W) '' {v | v ∈ vs}) by
    have h0 : IsRREF W [] := ⟨(fun _ hp ↦ nomatch hp), List.Pairwise.nil⟩
    obtain ⟨hrref, hspan⟩ := this [] h0
    have hbot : rrefSpan W [] = ⊥ := by simp [rrefSpan]
    rw [hbot, bot_sup_eq] at hspan
    exact ⟨hrref, hspan⟩
  induction vs with
  | nil => intro B hB; simp [hB]
  | cons v vs ih =>
    intro B hB; dsimp only [List.foldl_cons]
    obtain ⟨hB1, hspan1⟩ := rrefInsert_spec hB v
    obtain ⟨hB2, hspan2⟩ := ih (rrefInsert W B v) hB1
    refine ⟨hB2, ?_⟩
    rw [hspan2, hspan1, sup_assoc]
    congr 1
    have hset : {u | u ∈ v :: vs} = insert v {u | u ∈ vs} := by ext u; simp
    rw [hset, Set.image_insert_eq, Submodule.span_insert]

private lemma finrank_rrefSpan_of_isRREF {W : ℕ} {B : List (ℕ × List (ℚ × ℚ))}
    (hB : IsRREF W B) : Module.finrank ℂ (rrefSpan W B) = B.length := by
  let f : Fin B.length → (Fin W → ℂ) := fun j ↦ toComplexVec W B[j.val].2
  have hrange : Set.range f = (fun p : ℕ × List (ℚ × ℚ) ↦ toComplexVec W p.2) '' {p | p ∈ B} := by
    ext w
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ⟨B[j.val], List.getElem_mem _, rfl⟩, fun ⟨p, hp, hp'⟩ ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨j, hj⟩, hp'⟩
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum i
    have hi_mem : B[i.val] ∈ B := List.getElem_mem _
    let ci : Fin W := ⟨B[i.val].1, (hB.1 B[i.val] hi_mem).1⟩
    have hev : (∑ j : Fin B.length, g j • f j) ci = 0 := by rw [hsum]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
    have hsingle : (∑ j : Fin B.length, g j * f j ci) = g i := by
      rw [Finset.sum_eq_single i]
      · dsimp only [f, toComplexVec, ci]
        rw [(hB.1 B[i.val] hi_mem).2, gaussRatToComplex_one_zero, mul_one]
      · intro j _ hji
        have hzero_entry : B[j.val].2.getD B[i.val].1 0 = 0 := by
          rcases lt_trichotomy j.val i.val with hlt | heq | hgt
          · exact (List.pairwise_iff_getElem.mp hB.2 j.val i.val j.isLt i.isLt hlt).1
          · exact absurd (Fin.ext heq) hji
          · exact (List.pairwise_iff_getElem.mp hB.2 i.val j.val i.isLt j.isLt hgt).2
        dsimp only [f, toComplexVec, ci]
        rw [hzero_entry, gaussRatToComplex_zero, mul_zero]
      · exact fun hi_not ↦ absurd (Finset.mem_univ i) hi_not
    rwa [hsingle] at hev
  rw [rrefSpan, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_toComplexVec (W : ℕ) (vs : List (List (ℚ × ℚ))) :
    Module.finrank ℂ (Submodule.span ℂ ((toComplexVec W) '' {v | v ∈ vs})) =
      (rrefBuild W vs).length := by
  obtain ⟨hrref, hspan⟩ := rrefBuild_spec W vs
  rw [← hspan, finrank_rrefSpan_of_isRREF hrref]


/-- For computably varying ambient dimension `W : ℕ → ℕ`, list length `len : ℕ → ℕ`, and
Gaussian-rational row vectors `vec : ℕ → ℕ → List (ℚ × ℚ)`, the complex dimension of the span
of `{ toComplexVec (W k) (vec k i) | i < len k }` in `Fin (W k) → ℂ` is computable in `k`. -/
theorem computable_finrank_span_toComplexVec_indexed {W len : ℕ → ℕ}
    {vec : ℕ → ℕ → List (ℚ × ℚ)} (hW : Computable W) (hlen : Computable len)
    (hvec : Computable₂ vec) :
    Computable fun k : ℕ ↦
      Module.finrank ℂ (Submodule.span ℂ
        ((toComplexVec (W k)) '' {v | v ∈ (List.range (len k)).map (vec k)})) := by
  let vecCodes : ℕ → List ℕ := fun k ↦
    (List.range (len k)).map fun i ↦ encNat (vec k i)
  have hcodes : Computable vecCodes :=
    Computable.list_map (Primrec.list_range.to_comp.comp hlen)
      (computable_encNat.comp (hvec.comp Computable.fst Computable.snd)).to₂
  have hlen_rref : Computable fun k : ℕ ↦
      (rrefBuild (W k) ((List.range (len k)).map (vec k))).length :=
    (computable_rrefBuildFromCodes.comp (Computable.pair hW hcodes)).of_eq fun k ↦ by
      simp [vecCodes, List.map_map, Function.comp_def]
  exact hlen_rref.of_eq fun k ↦ (finrank_span_toComplexVec (W k) _).symm

end GaussJordanGQ

end Papers.arxiv_2510_05863
