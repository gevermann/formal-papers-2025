module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
public import Papers.arxiv_2503_09983.ScalarNP

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Factorization.Basic
import Papers.arxiv_2503_09983.BinaryPolyTime

/-!
# NP-Completeness of Scalar Multiplicative Knapsack and Subset-Sum Problems

This module formalizes the prime-encoding polynomial-time reduction from
`canonicalExactThreeCoverLanguage` ($\mathbf{X3C}$) and the $\mathrm{NP}$-completeness results
for the scalar multiplicative knapsack and subset-product problems over $(\mathbb{N}_+, \cdot)$
from Section 3 of Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems*
(`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- `x3cToPNatMul`, `polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulKP`,
  `polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupKP`,
  `polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSSP`,
  `polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupSSP`,
  `pnatMulKP_isNPHard`, `pnatMulKP_isNPComplete`, `pnatMulSemigroupKP_isNPHard`,
  `pnatMulSemigroupKP_isNPComplete`, `pnatMulSSP_isNPHard`, `pnatMulSSP_isNPComplete`,
  `pnatMulSemigroupSSP_isNPHard`, and `pnatMulSemigroupSSP_isNPComplete`.

## Source correspondence

- Section 3 (`\label{Lemma23}`,
  lines 537–613).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pbinMul {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
end LocalCombinators

/-! ### Prime-Encoding Reduction from $\mathbf{X3C}$ & Multiplicative $\mathrm{NP}$-Completeness -/

/-- Prime product weight `p_{a₁} * p_{a₂} * p_{a₃}` assigned to an `ExactThreeCoverTriple`. -/
noncomputable def x3cWeightPNat (t : ExactThreeCoverTriple) : ℕ+ :=
  ⟨Nat.nth Nat.Prime t.a₁ * Nat.nth Nat.Prime t.a₂ * Nat.nth Nat.Prime t.a₃, by
    have h1 := (Nat.prime_nth_prime t.a₁).pos
    have h2 := (Nat.prime_nth_prime t.a₂).pos
    have h3 := (Nat.prime_nth_prime t.a₃).pos
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3⟩

lemma x3cWeightPNat_val (t : ExactThreeCoverTriple) :
    (x3cWeightPNat t : ℕ) =
      Nat.nth Nat.Prime t.a₁ * Nat.nth Nat.Prime t.a₂ * Nat.nth Nat.Prime t.a₃ := rfl

/-- Prime product target `∏_{i < n} p_i` over `n` elements. -/
noncomputable def x3cTargetPNat (n : ℕ) : ℕ+ :=
  ⟨∏ i ∈ Finset.range n, Nat.nth Nat.Prime i,
    Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos⟩

lemma x3cTargetPNat_val (n : ℕ) :
    (x3cTargetPNat n : ℕ) = ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := rfl

/-- Prime-encoding Karp reduction from `canonicalExactThreeCoverLanguage` to `pnatMulKP`,
`pnatMulSemigroupKP`, `pnatMulSSP`, and `pnatMulSemigroupSSP`. Maps canonical zero-element
instances to `⟨[1], 1⟩` (a trivial yes-instance in all four multiplicative languages),
nonempty canonical instances to the prime-encoded instance, and non-canonical inputs to the fixed
no-instance `⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩`. -/
noncomputable def x3cToPNatMul (I : ExactThreeCoverInstance) : TropInst ℕ+ :=
  if I.IsCanonical then
    if I.numElts = 0 then ⟨[1], 1⟩
    else ⟨I.triples.map x3cWeightPNat, x3cTargetPNat I.numElts⟩
  else
    ⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩

lemma x3cToPNatMul_def (I : ExactThreeCoverInstance) :
    x3cToPNatMul I =
      if I.IsCanonical then
        if I.numElts = 0 then ⟨[1], 1⟩
        else ⟨I.triples.map x3cWeightPNat, x3cTargetPNat I.numElts⟩
      else ⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩ := rfl

private lemma x3c_zero_numElts_mem_iff (I : ExactThreeCoverInstance)
    (hcan : I.IsCanonical) (h0 : I.numElts = 0) :
    I ∈ canonicalExactThreeCoverLanguage := by
  refine ⟨hcan, ∅, Finset.empty_subset _, fun x ↦ ?_⟩
  exact absurd x.isLt (by omega)

private lemma x3cTargetPNat_lt_two_pow (n : ℕ) :
    (x3cTargetPNat n : ℕ) < 2 ^ (10 * n ^ 2 + 5 * n + 1) := by
  rw [x3cTargetPNat_val]
  have hbound : ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ≤ (16 * (n + 2) ^ 2) ^ n := by
    calc ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
        ≤ ∏ _ ∈ Finset.range n, (16 * (n + 2) ^ 2) :=
          Finset.prod_le_prod fun i hi ↦ by
            have hin : i < n := Finset.mem_range.mp hi
            have h1 := nth_prime_le_sixteen_mul_sq i
            have h2 : (i + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            nlinarith
      _ = (16 * (n + 2) ^ 2) ^ n := by simp
  have hlt_pow2 : ∀ k, k + 2 ≤ 2 ^ (k + 1) := fun k ↦ by
    induction k with | zero => decide | succ k ih =>
      rw [pow_succ']; have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); omega
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hsq : 16 * (n + 2) ^ 2 < 2 ^ (10 * n + 5) := by
      have hsq2 : (n + 2) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left (hlt_pow2 n) 2
      rw [← pow_mul] at hsq2
      have hmul : 16 * (n + 2) ^ 2 ≤ 2 ^ (2 * n + 6) := by
        calc 16 * (n + 2) ^ 2 ≤ 16 * 2 ^ ((n + 1) * 2) := Nat.mul_le_mul_left 16 hsq2
          _ = 2 ^ 4 * 2 ^ (2 * n + 2) := by ring_nf
          _ = 2 ^ (2 * n + 6) := by rw [← pow_add]; congr 1; omega
      exact hmul.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hlt_pow := Nat.pow_lt_pow_left hsq hn0
    rw [← pow_mul] at hlt_pow
    have hle_exp : (10 * n + 5) * n ≤ 10 * n ^ 2 + 5 * n + 1 := by nlinarith
    exact hbound.trans_lt (hlt_pow.trans_le (Nat.pow_le_pow_right (by decide) hle_exp))

private noncomputable def prodPrimeStep (q : (ExactThreeCoverInstance × ℕ) × ℕ) : ℕ :=
  q.2 * Nat.nth Nat.Prime q.1.2

private lemma computableInPolyTime_x3cToPNatMul :
    ComputableInPolyTime encodeExactThreeCover encodeBinPNatInst x3cToPNatMul := by
  have hcan := computableInPolyTime_isCanonical_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hn := computableInPolyTime_numElts_exactThreeCover
  have hn0 := peq hn (pconst 0)
  let encJ := encodeProdList encodeExactThreeCover unaryUnit
  have hp1 : ComputableInPolyTime encJ encodeBinaryNat
      (fun p ↦ Nat.nth Nat.Prime (tripleA1 p.1 p.2)) :=
    computableInPolyTime_tripleA1.comp computableInPolyTime_nthPrime_bin
  have hp2 : ComputableInPolyTime encJ encodeBinaryNat
      (fun p ↦ Nat.nth Nat.Prime (tripleA2 p.1 p.2)) :=
    computableInPolyTime_tripleA2.comp computableInPolyTime_nthPrime_bin
  have hp3 : ComputableInPolyTime encJ encodeBinaryNat
      (fun p ↦ Nat.nth Nat.Prime (tripleA3 p.1 p.2)) :=
    computableInPolyTime_tripleA3.comp computableInPolyTime_nthPrime_bin
  have hwGen := pbinMul (pbinMul hp1 hp2) hp3
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) encodeBinaryNat)
      encodeBinaryNat prodPrimeStep :=
    pbinMul psnd ((pfst.comp psnd).comp computableInPolyTime_nthPrime_bin)
  have hinv : ∀ (I : ExactThreeCoverInstance) k, iterNat prodPrimeStep (fun _ ↦ 1) I k =
      ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := fun I k ↦ by
    induction k with
    | zero => rw [iterNat_zero]; simp
    | succ k ih => rw [iterNat_succ, ih, prodPrimeStep, Finset.prod_range_succ]
  have htGen : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ (x3cTargetPNat I.numElts : ℕ)) := by
    refine (computableInPolyTime_iterNat hn (pconst 1) hstep
      (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 1)
      fun I k hk ↦ ?_).of_eq fun I ↦ by rw [hinv I I.numElts, x3cTargetPNat_val]
    rw [hinv I k, ← x3cTargetPNat_val]
    have hL := le_length_encodeExactThreeCover I
    have hkL : k ≤ (encodeExactThreeCover I).length := hk.trans hL
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    exact (x3cTargetPNat_lt_two_pow k).trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
  let wFn : ExactThreeCoverInstance × ℕ → ℕ+ := fun p ↦
    ⟨Nat.nth Nat.Prime (tripleA1 p.1 p.2) * Nat.nth Nat.Prime (tripleA2 p.1 p.2) *
      Nat.nth Nat.Prime (tripleA3 p.1 p.2),
      Nat.mul_pos (Nat.mul_pos (Nat.prime_nth_prime _).pos (Nat.prime_nth_prime _).pos)
        (Nat.prime_nth_prime _).pos⟩
  have hmain : ComputableInPolyTime encodeExactThreeCover encodeBinPNatInst
      (fun I ↦ ⟨I.triples.map x3cWeightPNat, x3cTargetPNat I.numElts⟩) :=
    (computableInPolyTime_mkBinPNatInst (w := wFn) hm hwGen htGen).of_eq fun I ↦ by
      refine TropInst.ext ?_ rfl
      refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
      have hj : j < I.triples.length := by simpa using h2
      rw [List.getElem_map, List.getElem_range, List.getElem_map, ← PNat.coe_inj]
      simp [wFn, x3cWeightPNat_val, hj]
  have hfull := ComputableInPolyTime.ite hcan
    (ComputableInPolyTime.ite hn0 (pconst ⟨[1], 1⟩) hmain)
    (pconst ⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩)
  exact hfull.of_eq fun I ↦ by
    dsimp only [x3cToPNatMul]
    by_cases h1 : I.IsCanonical
    · by_cases h2 : I.numElts = 0
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (decide_eq_true h1),
          ite_eq_left (decide_eq_true h2)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (decide_eq_true h1),
          ite_eq_right (by rw [decide_eq_false h2]; decide)]
    · rw [ite_eq_right h1, ite_eq_right (by rw [decide_eq_false h1]; decide)]

private lemma factorization_x3cWeightPNat {I : ExactThreeCoverInstance}
    (hI : I.IsWellFormed) {t : ExactThreeCoverTriple} (ht : t ∈ I.triples) (k : ℕ) :
    (x3cWeightPNat t : ℕ).factorization (Nat.nth Nat.Prime k) =
      if hk : k < I.numElts then if ⟨k, hk⟩ ∈ t.toFinset I.numElts then 1 else 0 else 0 := by
  have hwf := hI.2 t ht
  rw [x3cWeightPNat_val]
  have hp1 := Nat.prime_nth_prime t.a₁
  have hp2 := Nat.prime_nth_prime t.a₂
  have hp3 := Nat.prime_nth_prime t.a₃
  have hinj : ∀ a b, Nat.nth Nat.Prime a = Nat.nth Nat.Prime b ↔ a = b := fun a b ↦
    ⟨fun h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h, congrArg _⟩
  have hne12 : t.a₁ ≠ t.a₂ := Nat.ne_of_lt hwf.1
  have hne23 : t.a₂ ≠ t.a₃ := Nat.ne_of_lt hwf.2.1
  have hne13 : t.a₁ ≠ t.a₃ := by have := hwf.1; have := hwf.2.1; omega
  rw [Nat.factorization_mul (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero,
    Nat.factorization_mul hp1.ne_zero hp2.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
    hp1.factorization, hp2.factorization, hp3.factorization, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [hinj]
  by_cases hk : k < I.numElts
  · simp only [hk, ↓reduceDIte, ExactThreeCoverTriple.mem_toFinset_iff]
    by_cases h1 : t.a₁ = k <;> by_cases h2 : t.a₂ = k <;> by_cases h3 : t.a₃ = k <;>
      simp [h1, h2, h3] <;> omega
  · simp only [hk, ↓reduceDIte]
    have h1 : t.a₁ ≠ k := fun h ↦ hk (h ▸ hwf.a₁_lt)
    have h2 : t.a₂ ≠ k := fun h ↦ hk (h ▸ hwf.a₂_lt)
    have h3 : t.a₃ ≠ k := fun h ↦ hk (h ▸ hwf.a₃_lt)
    simp [h1, h2, h3]

private lemma factorization_x3cWeightPNat_of_nonNth (t : ExactThreeCoverTriple) {p : ℕ}
    (hp : ¬ ∃ k, Nat.nth Nat.Prime k = p) :
    (x3cWeightPNat t : ℕ).factorization p = 0 := by
  rw [x3cWeightPNat_val]
  have hp1 := Nat.prime_nth_prime t.a₁
  have hp2 := Nat.prime_nth_prime t.a₂
  have hp3 := Nat.prime_nth_prime t.a₃
  rw [Nat.factorization_mul (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero,
    Nat.factorization_mul hp1.ne_zero hp2.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
    hp1.factorization, hp2.factorization, hp3.factorization, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [show Nat.nth Nat.Prime t.a₁ ≠ p from fun h ↦ hp ⟨t.a₁, h⟩,
    show Nat.nth Nat.Prime t.a₂ ≠ p from fun h ↦ hp ⟨t.a₂, h⟩,
    show Nat.nth Nat.Prime t.a₃ ≠ p from fun h ↦ hp ⟨t.a₃, h⟩, ↓reduceIte, add_zero]

private lemma factorization_x3cTargetPNat (n k : ℕ) :
    (x3cTargetPNat n : ℕ).factorization (Nat.nth Nat.Prime k) = if k < n then 1 else 0 := by
  rw [x3cTargetPNat_val, Nat.factorization_prod (fun i _ ↦ (Nat.prime_nth_prime i).ne_zero),
    Finset.sum_apply']
  have hterm : ∀ i, ((Nat.nth Nat.Prime i).factorization (Nat.nth Nat.Prime k)) =
      if i = k then 1 else 0 := fun i ↦ by
    rw [(Nat.prime_nth_prime i).factorization, Finsupp.single_apply]
    have hinj : Nat.nth Nat.Prime i = Nat.nth Nat.Prime k ↔ i = k :=
      ⟨fun h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h, congrArg _⟩
    simp only [hinj]
  simp_rw [hterm]
  by_cases hkn : k < n
  · simp [hkn, Finset.mem_range.mpr hkn]
  · simp [hkn]

private lemma prod_list_eq_prod_range {L : List ℕ} :
    L.prod = ∏ j ∈ Finset.range L.length, L.getD j 1 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Finset.prod_range_succ', ih, mul_comm]
    rfl

private lemma factorization_zipWith_pow_eq {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    (exps : List ℕ) (hlen : exps.length = I.triples.length) (k : ℕ) (hk : k < I.numElts) :
    (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
        (I.triples.map x3cWeightPNat) exps).prod.factorization (Nat.nth Nat.Prime k) =
      ∑ j ∈ Finset.range I.triples.length,
        if hjt : j < I.triples.length then
          if ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
        else 0 := by
  let L := List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) (I.triples.map x3cWeightPNat) exps
  have hLlen : L.length = I.triples.length := by simp [L, hlen]
  have hprod_fin : L.prod = ∏ j ∈ Finset.range I.triples.length, L.getD j 1 := by
    rw [← hLlen]; exact prod_list_eq_prod_range
  rw [hprod_fin, Nat.factorization_prod fun j _ ↦ by
    by_cases hj : j < L.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hj' : j < I.triples.length := by omega
      simp [L, List.getElem_zipWith, (x3cWeightPNat _).pos.ne']
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ j)]]
  rw [Finset.sum_apply']
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j < I.triples.length := Finset.mem_range.mp hj
  have hjL : j < L.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
  simp only [L, List.getElem_zipWith, List.getElem_map, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul,
    factorization_x3cWeightPNat hI (List.getElem_mem hjt) k, hk, ↓reduceDIte, hjt]
  split_ifs <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < exps.length)]

private lemma mem_zipWith_pow_ne_zero {ws : List ℕ+} {exps : List ℕ} {z : ℕ}
    (hz : z ∈ List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws exps) : z ≠ 0 := by
  induction ws generalizing exps with
  | nil => simp at hz
  | cons w ws ih =>
    cases exps with
    | nil => simp at hz
    | cons x xs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact pow_ne_zero _ w.pos.ne'
      · exact ih hrest

private lemma mem_zipWith_pow_factorization_eq_zero {p : ℕ} {ws : List ℕ+} {exps : List ℕ}
    (hf : ∀ w ∈ ws, ∀ x, ((w : ℕ) ^ x).factorization p = 0)
    {z : ℕ} (hz : z ∈ List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws exps) :
    z.factorization p = 0 := by
  induction ws generalizing exps with
  | nil => simp at hz
  | cons w ws ih =>
    cases exps with
    | nil => simp at hz
    | cons x xs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact hf w List.mem_cons_self x
      · exact ih (fun u hu ↦ hf u (List.mem_cons_of_mem _ hu)) hrest

private lemma prod_factorization_eq_zero_of_forall {p : ℕ} {L : List ℕ}
    (hne0 : ∀ z ∈ L, z ≠ 0) (hf0 : ∀ z ∈ L, z.factorization p = 0) :
    L.prod.factorization p = 0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha0 : a ≠ 0 := hne0 a List.mem_cons_self
    have hl0 : l.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ hne0 0 (List.mem_cons_of_mem _ h0) rfl
    rw [List.prod_cons, Nat.factorization_mul ha0 hl0, Finsupp.add_apply,
      hf0 a List.mem_cons_self, zero_add,
      ih (fun z hz ↦ hne0 z (List.mem_cons_of_mem _ hz))
         (fun z hz ↦ hf0 z (List.mem_cons_of_mem _ hz))]

/-- Exact membership characterization of `x3cToPNatMul I` across all four scalar multiplicative
knapsack and subset-product languages. -/
theorem mem_x3cToPNatMul_spec (I : ExactThreeCoverInstance) :
    (x3cToPNatMul I ∈ pnatMulKP ↔ I ∈ canonicalExactThreeCoverLanguage) ∧
      (x3cToPNatMul I ∈ pnatMulSemigroupKP ↔ I ∈ canonicalExactThreeCoverLanguage) ∧
      (x3cToPNatMul I ∈ pnatMulSSP ↔ I ∈ canonicalExactThreeCoverLanguage) ∧
      (x3cToPNatMul I ∈ pnatMulSemigroupSSP ↔ I ∈ canonicalExactThreeCoverLanguage) := by
  have hno_kp : (⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩ : TropInst ℕ+) ∉ pnatMulKP := by
    rw [mem_pnatMulKP_iff]; rintro ⟨exps, hlen, hprod⟩
    cases exps with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | cons _ _ => simp at hlen
      | nil =>
        have hprod' : 2 ^ x = 3 := by simpa using hprod
        have h2 := congrArg (·.factorization 2) hprod'
        rw [Nat.Prime.factorization_pow Nat.prime_two,
          (show (3 : ℕ).Prime by decide).factorization] at h2
        have hx0 : x = 0 := by simpa using h2
        subst hx0; norm_num at hprod'
  by_cases hcan : I.IsCanonical
  · by_cases h0 : I.numElts = 0
    · have heq : x3cToPNatMul I = ⟨[1], 1⟩ := by
        rw [x3cToPNatMul_def, ite_eq_left hcan, ite_eq_left h0]
      have hx3c : I ∈ canonicalExactThreeCoverLanguage := x3c_zero_numElts_mem_iff I hcan h0
      have h1_skp : (⟨[1], 1⟩ : TropInst ℕ+) ∈ pnatMulSemigroupKP := by
        rw [mem_pnatMulSemigroupKP_iff]; exact ⟨[1], rfl, by simp⟩
      have h1_sssp : (⟨[1], 1⟩ : TropInst ℕ+) ∈ pnatMulSemigroupSSP := by
        rw [mem_pnatMulSemigroupSSP_iff]; exact ⟨[1], rfl, by simp, by simp⟩
      have h1_kp : (⟨[1], 1⟩ : TropInst ℕ+) ∈ pnatMulKP := by
        rw [mem_pnatMulKP_iff]; exact ⟨[1], rfl, by simp⟩
      have h1_ssp : (⟨[1], 1⟩ : TropInst ℕ+) ∈ pnatMulSSP := by
        rw [mem_pnatMulSSP_iff]; exact ⟨[1], rfl, by simp, by simp⟩
      rw [heq]
      exact ⟨⟨fun _ ↦ hx3c, fun _ ↦ h1_kp⟩, ⟨fun _ ↦ hx3c, fun _ ↦ h1_skp⟩,
        ⟨fun _ ↦ hx3c, fun _ ↦ h1_ssp⟩, ⟨fun _ ↦ hx3c, fun _ ↦ h1_sssp⟩⟩
    · have hwf := hcan.1
      have hn0 : 0 < I.numElts := Nat.pos_of_ne_zero h0
      have heq : x3cToPNatMul I = ⟨I.triples.map x3cWeightPNat, x3cTargetPNat I.numElts⟩ := by
        rw [x3cToPNatMul_def, ite_eq_left hcan, ite_eq_right h0]
      have ht2 : 2 ≤ (x3cToPNatMul I).target.val := by
        rw [heq]; dsimp only; rw [x3cTargetPNat_val]
        have h1 : Nat.nth Nat.Prime 0 ∣ ∏ i ∈ Finset.range I.numElts, Nat.nth Nat.Prime i :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn0)
        have hpos : 0 < ∏ i ∈ Finset.range I.numElts, Nat.nth Nat.Prime i :=
          Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos
        have hle := Nat.le_of_dvd hpos h1
        have h2 := (Nat.prime_nth_prime 0).two_le
        omega
      have hkp_ssp : x3cToPNatMul I ∈ pnatMulKP ↔ x3cToPNatMul I ∈ pnatMulSSP := by
        rw [heq, mem_pnatMulKP_iff, mem_pnatMulSSP_iff]; dsimp only
        refine ⟨fun ⟨exps, hlen, hprod⟩ ↦ ⟨exps, hlen, fun x hx ↦ ?_, hprod⟩,
          fun ⟨exps, hlen, _, hprod⟩ ↦ ⟨exps, hlen, hprod⟩⟩
        obtain ⟨j, hjx, rfl⟩ := List.getElem_of_mem hx
        have hjt : j < I.triples.length := by simpa using hlen.symm.trans_gt hjx
        have htj_wf := hwf.2 (I.triples[j]'hjt) (List.getElem_mem hjt)
        let k := (I.triples[j]'hjt).a₁
        have hk : k < I.numElts := htj_wf.a₁_lt
        have hmemk : ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts :=
          ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
        have hfac := congrArg (·.factorization (Nat.nth Nat.Prime k)) hprod
        rw [factorization_zipWith_pow_eq hwf exps (by simpa using hlen) k hk,
          factorization_x3cTargetPNat, ite_eq_left hk] at hfac
        have hle := Finset.single_le_sum (f := fun j' ↦
            if hjt' : j' < I.triples.length then
              if ⟨k, hk⟩ ∈ (I.triples[j']'hjt').toFinset I.numElts then exps.getD j' 0 else 0
            else 0)
          (fun j' _ ↦ by split_ifs <;> omega) (Finset.mem_range.mpr hjt)
        simp only [hjt, ↓reduceDIte, hmemk, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjx, Option.getD_some] at hle
        change _ = 1 at hfac
        rw [← hfac]
        exact hle
      have hssp_x3c : x3cToPNatMul I ∈ pnatMulSSP ↔ I ∈ canonicalExactThreeCoverLanguage := by
        rw [heq, mem_pnatMulSSP_iff, mem_canonicalExactThreeCoverLanguage_iff]; dsimp only
        constructor
        · rintro ⟨exps, hlen, h01, hprod⟩
          refine ⟨hcan, (Finset.filter (fun j ↦ exps.getD j 0 = 1)
            (Finset.range I.triples.length)).image
              (fun j ↦ if hj : j < I.triples.length then (I.triples[j]'hj).toFinset I.numElts
                else ∅), ?_, fun x ↦ ?_⟩
          · intro S hS; rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
            have hjt : j < I.triples.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            simp only [hjt, ↓reduceDIte]
            exact ExactThreeCoverInstance.mem_collection_iff.mpr
              ⟨I.triples[j]'hjt, List.getElem_mem hjt, rfl⟩
          · have hfac := congrArg (·.factorization (Nat.nth Nat.Prime x.1)) hprod
            rw [factorization_zipWith_pow_eq hwf exps (by simpa using hlen) x.1 x.2,
              factorization_x3cTargetPNat, ite_eq_left x.2] at hfac
            have hsum1 : ∑ j ∈ Finset.range I.triples.length,
                (if hjt : j < I.triples.length then
                  if x ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
                else 0) =
                ((Finset.range I.triples.length).filter fun j ↦
                  if hjt : j < I.triples.length then
                    exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
                  else False).card := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjt : j < I.triples.length := Finset.mem_range.mp hj
              have hjx : j < exps.length := by simp only [List.length_map] at hlen; omega
              have hx1 : exps[j]'hjx ≤ 1 := h01 _ (List.getElem_mem hjx)
              have hget : exps.getD j 0 = exps[j]'hjx := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx]
              simp only [hjt, ↓reduceDIte]
              by_cases hmem : x ∈ (I.triples[j]'hjt).toFinset I.numElts
              · have hval : exps[j]'hjx = 0 ∨ exps[j]'hjx = 1 := by omega
                rcases hval with hzero | hone
                · rw [ite_eq_left hmem, hget, hzero]; rfl
                · rw [ite_eq_left hmem, hget, hone, ite_eq_left ⟨rfl, hmem⟩]
              · simp [hmem]
            rw [hsum1, Finset.card_eq_one] at hfac
            rcases hfac with ⟨j₀, hj₀⟩
            have hj₀_mem : j₀ ∈ (Finset.range I.triples.length).filter fun j ↦
                if hjt : j < I.triples.length then
                  exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
                else False := by rw [hj₀]; exact Finset.mem_singleton_self j₀
            rcases Finset.mem_filter.mp hj₀_mem with ⟨hj₀r, hj₀p⟩
            have hj₀t : j₀ < I.triples.length := Finset.mem_range.mp hj₀r
            simp only [hj₀t, ↓reduceDIte] at hj₀p
            refine ⟨(I.triples[j₀]'hj₀t).toFinset I.numElts, ⟨Finset.mem_image.mpr ⟨j₀,
              Finset.mem_filter.mpr ⟨hj₀r, hj₀p.1⟩, by simp [hj₀t]⟩, hj₀p.2⟩, ?_⟩
            rintro S ⟨hSC, hxS⟩
            rcases Finset.mem_image.mp hSC with ⟨j₁, hj₁f, rfl⟩
            rcases Finset.mem_filter.mp hj₁f with ⟨hj₁r, hj₁p⟩
            have hj₁t : j₁ < I.triples.length := Finset.mem_range.mp hj₁r
            simp only [hj₁t, ↓reduceDIte] at hxS ⊢
            have hj₁_eq : j₁ = j₀ := by
              have hmem1 : j₁ ∈ (Finset.range I.triples.length).filter fun j ↦
                  if hjt : j < I.triples.length then
                    exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
                  else False :=
                Finset.mem_filter.mpr ⟨hj₁r, by simp only [hj₁t, ↓reduceDIte]; exact ⟨hj₁p, hxS⟩⟩
              rw [hj₀] at hmem1; exact Finset.mem_singleton.mp hmem1
            subst hj₁_eq; rfl
        · rintro ⟨_, C, hsub, huniq⟩
          let exps : List ℕ := (List.range I.triples.length).map fun j ↦
            if hjt : j < I.triples.length then
              if (I.triples[j]'hjt).toFinset I.numElts ∈ C then 1 else 0
            else 0
          refine ⟨exps, by simp [exps], fun z hz ↦ ?_, ?_⟩
          · simp only [exps, List.mem_map, List.mem_range] at hz
            rcases hz with ⟨j, _, rfl⟩
            split_ifs <;> omega
          · have hlen_e : exps.length = I.triples.length := by simp [exps]
            have hprod_ne0 : (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
                (I.triples.map x3cWeightPNat) exps).prod ≠ 0 :=
              List.prod_ne_zero fun h0m ↦ mem_zipWith_pow_ne_zero h0m rfl
            refine Nat.eq_of_factorization_eq hprod_ne0 (x3cTargetPNat I.numElts).pos.ne' fun p ↦ ?_
            by_cases hp : ∃ k, Nat.nth Nat.Prime k = p
            · rcases hp with ⟨k, rfl⟩
              by_cases hk : k < I.numElts
              · rw [factorization_zipWith_pow_eq hwf exps hlen_e k hk,
                  factorization_x3cTargetPNat, ite_eq_left hk]
                obtain ⟨S, ⟨hSC, hkS⟩, hSuniq⟩ := huniq ⟨k, hk⟩
                rcases ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC) with ⟨t, ht, rfl⟩
                obtain ⟨j₀, hj₀t, rfl⟩ := List.getElem_of_mem ht
                have hj₀e : exps.getD j₀ 0 = 1 := by
                  simp [exps, List.getD_eq_getElem?_getD, hj₀t, hSC]
                have hsum_eq : ∑ j ∈ Finset.range I.triples.length,
                    (if hjt : j < I.triples.length then
                      if ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
                    else 0) =
                    ∑ j ∈ Finset.range I.triples.length, if j = j₀ then 1 else 0 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjt : j < I.triples.length := Finset.mem_range.mp hj
                  by_cases hjj₀ : j = j₀
                  · subst hjj₀; simp only [hj₀t, ↓reduceDIte, hkS, hj₀e, ↓reduceIte]
                  · simp only [hjt, ↓reduceDIte, hjj₀, ↓reduceIte]
                    by_cases hkj : ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts
                    · rw [ite_eq_left hkj]
                      by_cases hjC : (I.triples[j]'hjt).toFinset I.numElts ∈ C
                      · exfalso
                        have hSeq : (I.triples[j]'hjt).toFinset I.numElts =
                            (I.triples[j₀]'hj₀t).toFinset I.numElts :=
                          hSuniq _ ⟨hjC, hkj⟩
                        have hteq := ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts
                          (hwf.2 _ (List.getElem_mem hjt)) (hwf.2 _ (List.getElem_mem hj₀t)) hSeq
                        exact hjj₀ ((List.Nodup.getElem_inj_iff hcan.nodup_triples).mp hteq)
                      · simp [exps, List.getD_eq_getElem?_getD, hjt, hjC]
                    · simp [hkj]
                rw [hsum_eq]; simp [hj₀t]
              · rw [factorization_x3cTargetPNat, ite_eq_right hk]
                refine prod_factorization_eq_zero_of_forall
                  (fun _ hz ↦ mem_zipWith_pow_ne_zero hz) ?_
                intro z hz
                exact mem_zipWith_pow_factorization_eq_zero (fun w hw x ↦ by
                  rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
                  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                    factorization_x3cWeightPNat hwf ht k, dite_eq_right hk, mul_zero]) hz
            · have ht0 : (x3cTargetPNat I.numElts : ℕ).factorization p = 0 := by
                rw [x3cTargetPNat_val,
                  Nat.factorization_prod fun i _ ↦ (Nat.prime_nth_prime i).ne_zero,
                  Finset.sum_apply']
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                rw [(Nat.prime_nth_prime i).factorization, Finsupp.single_apply,
                  ite_eq_right fun h ↦ hp ⟨i, h⟩]
              rw [ht0]
              refine prod_factorization_eq_zero_of_forall
                (fun _ hz ↦ mem_zipWith_pow_ne_zero hz) ?_
              intro z hz
              exact mem_zipWith_pow_factorization_eq_zero (fun w hw x ↦ by
                rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  factorization_x3cWeightPNat_of_nonNth t hp, mul_zero]) hz
      have hkp : x3cToPNatMul I ∈ pnatMulKP ↔ I ∈ canonicalExactThreeCoverLanguage :=
        hkp_ssp.trans hssp_x3c
      have hskp : x3cToPNatMul I ∈ pnatMulSemigroupKP ↔ I ∈ canonicalExactThreeCoverLanguage :=
        (mem_pnatMulSemigroupKP_iff_pnatMulKP_of_two_le ht2).trans hkp
      have hsssp : x3cToPNatMul I ∈ pnatMulSemigroupSSP ↔ I ∈ canonicalExactThreeCoverLanguage :=
        (mem_pnatMulSemigroupSSP_iff_pnatMulSSP_of_two_le ht2).trans hssp_x3c
      exact ⟨hkp, hskp, hssp_x3c, hsssp⟩
  · have heq : x3cToPNatMul I = ⟨[⟨2, by decide⟩], ⟨3, by decide⟩⟩ := by
      rw [x3cToPNatMul_def, ite_eq_right hcan]
    have hnot : I ∉ canonicalExactThreeCoverLanguage := fun h ↦ hcan h.1
    have hssp_sub_kp : ∀ {J : TropInst ℕ+}, J ∈ pnatMulSSP → J ∈ pnatMulKP := by
      intro J h
      rcases mem_pnatMulSSP_iff.mp h with ⟨e, hl, _, hp⟩
      exact mem_pnatMulKP_iff.mpr ⟨e, hl, hp⟩
    have hskp_sub_kp : ∀ {J : TropInst ℕ+}, J ∈ pnatMulSemigroupKP → J ∈ pnatMulKP := by
      intro J h
      rcases mem_pnatMulSemigroupKP_iff.mp h with ⟨e, hl, hev⟩
      exact mem_pnatMulKP_iff.mpr
        ⟨e, hl, ((evalSubprod_pnatMul_iff_prod hl).mp hev).2⟩
    have hsssp_sub_ssp : ∀ {J : TropInst ℕ+}, J ∈ pnatMulSemigroupSSP → J ∈ pnatMulSSP := by
      intro J h
      rcases mem_pnatMulSemigroupSSP_iff.mp h with ⟨e, hl, h01, hev⟩
      exact mem_pnatMulSSP_iff.mpr
        ⟨e, hl, h01, ((evalSubprod_pnatMul_iff_prod hl).mp hev).2⟩
    rw [heq]
    exact ⟨⟨fun h ↦ (hno_kp h).elim, fun h ↦ (hnot h).elim⟩,
      ⟨fun h ↦ (hno_kp (hskp_sub_kp h)).elim, fun h ↦ (hnot h).elim⟩,
      ⟨fun h ↦ (hno_kp (hssp_sub_kp h)).elim, fun h ↦ (hnot h).elim⟩,
      ⟨fun h ↦ (hno_kp (hssp_sub_kp (hsssp_sub_ssp h))).elim, fun h ↦ (hnot h).elim⟩⟩

/-- Polynomial-time many-one reduction from `canonicalExactThreeCoverLanguage` to `pnatMulKP`. -/
theorem polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulKP :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinPNatInst
      canonicalExactThreeCoverLanguage pnatMulKP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPNatMul, computableInPolyTime_x3cToPNatMul, fun I ↦ (mem_x3cToPNatMul_spec I).1.symm⟩

/-- Polynomial-time many-one reduction from `canonicalExactThreeCoverLanguage` to
`pnatMulSemigroupKP`. -/
theorem polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupKP :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinPNatInst
      canonicalExactThreeCoverLanguage pnatMulSemigroupKP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPNatMul, computableInPolyTime_x3cToPNatMul, fun I ↦ (mem_x3cToPNatMul_spec I).2.1.symm⟩

/-- Polynomial-time many-one reduction from `canonicalExactThreeCoverLanguage` to `pnatMulSSP`. -/
theorem polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSSP :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinPNatInst
      canonicalExactThreeCoverLanguage pnatMulSSP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPNatMul, computableInPolyTime_x3cToPNatMul, fun I ↦ (mem_x3cToPNatMul_spec I).2.2.1.symm⟩

/-- Polynomial-time many-one reduction from `canonicalExactThreeCoverLanguage` to
`pnatMulSemigroupSSP`. -/
theorem polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupSSP :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinPNatInst
      canonicalExactThreeCoverLanguage pnatMulSemigroupSSP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPNatMul, computableInPolyTime_x3cToPNatMul, fun I ↦ (mem_x3cToPNatMul_spec I).2.2.2.symm⟩

/-- `pnatMulKP` is $\mathrm{NP}$-hard under `encodeBinPNatInst`. -/
theorem pnatMulKP_isNPHard : IsNPHard encodeBinPNatInst pnatMulKP :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulKP)

/-- `pnatMulKP` is $\mathrm{NP}$-complete under `encodeBinPNatInst`. -/
theorem pnatMulKP_isNPComplete : IsNPComplete encodeBinPNatInst pnatMulKP :=
  isNPComplete_iff.mpr ⟨pnatMulKP_inNP, pnatMulKP_isNPHard⟩

/-- `pnatMulSemigroupKP` is $\mathrm{NP}$-hard under `encodeBinPNatInst`. -/
theorem pnatMulSemigroupKP_isNPHard : IsNPHard encodeBinPNatInst pnatMulSemigroupKP :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupKP)

/-- `pnatMulSemigroupKP` is $\mathrm{NP}$-complete under `encodeBinPNatInst`. -/
theorem pnatMulSemigroupKP_isNPComplete : IsNPComplete encodeBinPNatInst pnatMulSemigroupKP :=
  isNPComplete_iff.mpr ⟨pnatMulSemigroupKP_inNP, pnatMulSemigroupKP_isNPHard⟩

/-- `pnatMulSSP` is $\mathrm{NP}$-hard under `encodeBinPNatInst`. -/
theorem pnatMulSSP_isNPHard : IsNPHard encodeBinPNatInst pnatMulSSP :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSSP)

/-- `pnatMulSSP` is $\mathrm{NP}$-complete under `encodeBinPNatInst`. -/
theorem pnatMulSSP_isNPComplete : IsNPComplete encodeBinPNatInst pnatMulSSP :=
  isNPComplete_iff.mpr ⟨pnatMulSSP_inNP, pnatMulSSP_isNPHard⟩

/-- `pnatMulSemigroupSSP` is $\mathrm{NP}$-hard under `encodeBinPNatInst`. -/
theorem pnatMulSemigroupSSP_isNPHard : IsNPHard encodeBinPNatInst pnatMulSemigroupSSP :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupSSP)

/-- `pnatMulSemigroupSSP` is $\mathrm{NP}$-complete under `encodeBinPNatInst`. -/
theorem pnatMulSemigroupSSP_isNPComplete : IsNPComplete encodeBinPNatInst pnatMulSemigroupSSP :=
  isNPComplete_iff.mpr ⟨pnatMulSemigroupSSP_inNP, pnatMulSemigroupSSP_isNPHard⟩

end Papers.arxiv_2503_09983
