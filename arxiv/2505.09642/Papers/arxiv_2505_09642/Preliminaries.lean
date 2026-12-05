module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Mezzini, Fernando Cuartero Gomez,
   Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L.
   Pelayo, "Experimental algorithms for the dualization problem", arXiv:2505.09642,
   https://arxiv.org/abs/2505.09642. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import PaperLib.Combinatorics.Hypergraph.Dualization
public import Papers.arxiv_2505_09642.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries and Algorithm Dual

This module formalizes the Boolean-function preliminaries and Algorithm Dual from Section 2 of
*Experimental algorithms for the dualization problem* (`arXiv:2505.09642`) under standard Lean
axioms, reusing `Cslib.majority`, `Cslib.BitString.IsBalanced`, `Cslib.BitString.equivFin`, and
`PaperLib`'s `Finset.fkDualize`:

- **Proposition 1** (`prop:intersection`, `main.tex:86-91`): `prop_intersection` — necessary
  pairwise-intersection condition `e ∩ t ≠ ∅` for mutually dual positive Boolean functions.
- **Lemma 2** (`less_than_2`, `main.tex:95-97`): `lemma_less_than_2`, `lemma_less_than_2_fin` —
  if `F` satisfies pairwise intersection, then `f(x) + f(x̄) ≤ 1` for all `x`.
- **Lemma 3** (`balanced`, `main.tex:99-101`): `lemma_balanced` — every self-dual Boolean function
  is balanced (`Cslib.BitString.IsBalanced`, with `2^(n-1)` zeros and `2^(n-1)` ones).
- **Lemma 4** (`self-dual`, `main.tex:103-105`): `lemma_self_dual` — under pairwise intersection,
  `f` is self-dual iff `∑_{x=0}^{2^n-1} f(x) = 2^{n-1}`.
- **Lemma 5** (`number_of_implicants`, `main.tex:108-111`): `majorityDNF`,
  `evalPosDNF_majorityDNF`, `lemma_number_of_implicants` — for odd `n` (in particular `n > 4`
  odd), the `⌈n/2⌉`-subset positive DNF represents `Cslib.majority n`, is self-dual, is its own
  PIDNF, and has `n.choose ⌈n/2⌉` terms.
- **Algorithm 1** (`alg:algoritm_dual`, `main.tex:126-138`): `algorithmDualSum`, `algorithmDual`,
  `algorithmDual_eq_true_iff_isSelfDual` — exact half-domain sum algorithm for self-duality
  testing.
- **Fredman–Khachiyan Algorithm B recall** (`main.tex:77`): `fredman_khachiyan_dualize_correct`
  and `fredman_khachiyan_dualize_calls_le` directly recalling `Finset.fkDualize` from
  `PaperLib.Combinatorics.Hypergraph.Dualization`.
-/

public section

namespace Papers.arxiv_2505_09642

open Cslib Finset

section IntersectionAndDuality

variable {V : Type*} [DecidableEq V]

/-- Necessary intersection condition for any two positive DNF representations of mutually dual
Boolean functions (`main.tex:86-91`, Proposition `prop:intersection`). -/
theorem prop_intersection_of_evalPosDNF {F G : Finset (Finset V)}
    (hdual : AreMutuallyDual (evalPosDNF F) (evalPosDNF G)) :
    Finset.AreMutuallyIntersecting F G := by
  rw [Finset.areMutuallyIntersecting_iff]
  intro e he t ht
  let x : V → Bool := fun i ↦ decide (i ∈ e)
  have hfx : evalPosDNF F x = true := by
    rw [evalPosDNF_eq_true_iff]
    exact ⟨e, he, fun i hi ↦ by simp [x, hi]⟩
  have hgx : evalPosDNF G (complVec x) = false := by
    have h := hdual.apply x
    rw [hfx] at h
    cases hg : evalPosDNF G (complVec x)
    · rfl
    · simp [hg] at h
  obtain ⟨j, hjt, hjfalse⟩ := (evalPosDNF_eq_false_iff G (complVec x)).mp hgx t ht
  have hje : j ∈ e := by
    simp only [complVec_apply, Bool.not_eq_false', x, decide_eq_true_eq] at hjfalse
    exact hjfalse
  exact ⟨j, Finset.mem_inter.mpr ⟨hje, hjt⟩⟩

/-- **Proposition 1 (`prop:intersection`, `main.tex:86-91`)**: Necessary condition for two positive
Boolean functions `f` and `g` expressed in their PIDNFs `F` and `G` to be mutually dual is that
`e ∩ t ≠ ∅` for every `e ∈ F` and `t ∈ G`. -/
theorem prop_intersection {F G : Finset (Finset V)} {f g : (V → Bool) → Bool}
    (hF : IsPIDNF F f) (hG : IsPIDNF G g) (hdual : AreMutuallyDual f g) :
    Finset.AreMutuallyIntersecting F G :=
  prop_intersection_of_evalPosDNF (hF.eval_eq.symm ▸ hG.eval_eq.symm ▸ hdual)

/-- **Lemma 2 (`less_than_2`, `main.tex:95-97`)**: If `F` satisfies the pairwise intersection
condition `e ∩ t ≠ ∅` for all `e, t ∈ F`, then `f(x) + f(x̄) ≤ 1` for every Boolean vector `x`. -/
theorem lemma_less_than_2 {F : Finset (Finset V)}
    (hinter : Finset.AreMutuallyIntersecting F F) (x : V → Bool) :
    (evalPosDNF F x).toNat + (evalPosDNF F (complVec x)).toNat ≤ 1 := by
  by_cases hx : evalPosDNF F x = true
  · have hcx : evalPosDNF F (complVec x) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨e, heF, hex⟩ := (evalPosDNF_eq_true_iff F x).mp hx
      obtain ⟨t, htF, htx⟩ := (evalPosDNF_eq_true_iff F (complVec x)).mp htrue
      obtain ⟨i, hi⟩ := (Finset.areMutuallyIntersecting_iff.mp hinter) e heF t htF
      obtain ⟨hie, hit⟩ := Finset.mem_inter.mp hi
      have h1 : x i = true := hex i hie
      have h2 : !x i = true := htx i hit
      simp [h1] at h2
    simp [hx, hcx]
  · have hxf : evalPosDNF F x = false := Bool.eq_false_iff.mpr hx
    cases evalPosDNF F (complVec x) <;> simp [hxf]

/-- Decimal-indexed form of **Lemma 2 (`less_than_2`, `main.tex:95-97`)**: for every
`0 ≤ x < 2^n`, `f(x) + f(2^n - x - 1) ≤ 1`. -/
theorem lemma_less_than_2_fin {n : ℕ} {F : Finset (Finset (Fin n))}
    (hinter : Finset.AreMutuallyIntersecting F F) (x : Fin (2 ^ n)) :
    (evalPosDNF F ((BitString.equivFin n).symm x)).toNat +
      (evalPosDNF F ((BitString.equivFin n).symm
        ⟨2 ^ n - (x : ℕ) - 1, by omega⟩)).toNat ≤ 1 := by
  let v : BitString n := (BitString.equivFin n).symm x
  have hcomp : (BitString.equivFin n).symm ⟨2 ^ n - (x : ℕ) - 1, by omega⟩ = complVec v := by
    apply (BitString.equivFin n).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply, val_equivFin_complVec]
    simp [v]
  rw [hcomp]
  exact lemma_less_than_2 hinter v

end IntersectionAndDuality

section BalancedAndSelfDual

/-- No Boolean function on an empty variable set (`n = 0`) can be self-dual. -/
theorem one_le_of_isSelfDual {n : ℕ} {f : BooleanFunction n} (hself : IsSelfDual f) :
    1 ≤ n := by
  by_contra h0
  have hn : n = 0 := by omega
  subst hn
  let x₀ : BitString 0 := fun i ↦ Fin.elim0 i
  have hcx : complVec x₀ = x₀ := by funext i; exact Fin.elim0 i
  have h := hself.apply x₀
  rw [hcx] at h
  cases hx : f x₀ <;> simp [hx] at h

/-- **Lemma 3 (`balanced`, `main.tex:99-101`, general finite domain)**: Every self-dual Boolean
function `f : (V → Bool) → Bool` has equally many `0`-inputs and `1`-inputs (`IsBalanced f`). -/
theorem lemma_balanced_general {V : Type*} [Fintype V] [DecidableEq V] {f : (V → Bool) → Bool}
    (hself : IsSelfDual f) :
    BitString.IsBalanced f ∧
      (Finset.univ.filter fun x : V → Bool ↦ f x = false).card =
        (Finset.univ.filter fun x : V → Bool ↦ f x = true).card := by
  have hcard :
      (Finset.univ.filter fun x : V → Bool ↦ f x = false).card =
        (Finset.univ.filter fun x : V → Bool ↦ f x = true).card := by
    refine Finset.card_bij (fun x _ ↦ complVec x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h := hself.apply x
      rw [hx] at h
      cases hcx : f (complVec x) <;> simp [hcx] at h ⊢
    · intro x₁ _ x₂ _ heq
      have := congrArg complVec heq
      simpa using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨complVec y, ?_, complVec_complVec y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hself.apply (complVec y)
      rw [complVec_complVec, hy] at h
      simpa using h
  exact ⟨BitString.isBalanced_iff_card_filter.mpr hcard, hcard⟩

/-- **Lemma 3 (`balanced`, `main.tex:99-101`)**: Every self-dual Boolean function `f` on `n`
variables is balanced, taking value `0` on `2^{n-1}` inputs and `1` on `2^{n-1}` inputs. -/
theorem lemma_balanced {n : ℕ} {f : BooleanFunction n} (hself : IsSelfDual f) :
    BitString.IsBalanced f ∧
      (Finset.univ.filter fun x : BitString n ↦ f x = false).card = 2 ^ (n - 1) ∧
      (Finset.univ.filter fun x : BitString n ↦ f x = true).card = 2 ^ (n - 1) := by
  have hn : 1 ≤ n := one_le_of_isSelfDual hself
  obtain ⟨hbal, hcard⟩ := lemma_balanced_general hself
  have htot : (Finset.univ.filter fun x : BitString n ↦ f x = false).card +
      (Finset.univ.filter fun x : BitString n ↦ f x = true).card = 2 ^ n := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : BitString n ↦ f x = false)
        (Finset.univ.filter fun x : BitString n ↦ f x = true) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1] at hx2
      simp at hx2
    have hunion :
        (Finset.univ.filter fun x : BitString n ↦ f x = false) ∪
          (Finset.univ.filter fun x : BitString n ↦ f x = true) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases f x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, BitString.card]
  have hcard' : (Finset.univ.filter fun x : BitString n ↦ f x = false).card =
      (Finset.univ.filter fun x : BitString n ↦ f x = true).card := by
    convert hcard
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  refine ⟨hbal, by omega, by omega⟩

/-- Sum of `f(x)` over all `x : V → Bool` equals the number of inputs with `f x = true`. -/
theorem sum_toNat_eq_card_filter_true {V : Type*} [Fintype V] [DecidableEq V]
    (f : (V → Bool) → Bool) :
    ∑ x : V → Bool, (f x).toNat = (Finset.univ.filter fun x : V → Bool ↦ f x = true).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases f x <;> simp

/-- Sum of `f(x) + f(x̄)` over the full Boolean cube equals `2 * ∑ x, f(x)`. -/
theorem sum_add_complVec {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → Bool) :
    ∑ x : V → Bool, ((f x).toNat + (f (complVec x)).toNat) =
      2 * ∑ x : V → Bool, (f x).toNat := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  simpa using Equiv.sum_comp (complVecEquiv V) (fun x ↦ (f x).toNat)

/-- **Lemma 4 (`self-dual`, `main.tex:103-105`, general finite domain)**: Under pairwise
intersection, `evalPosDNF F` is self-dual iff `2 * ∑ x, f(x) = 2^{|V|}`. -/
theorem lemma_self_dual_general {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hinter : Finset.AreMutuallyIntersecting F F) :
    IsSelfDual (evalPosDNF F) ↔
      2 * ∑ x : V → Bool, (evalPosDNF F x).toNat = 2 ^ Fintype.card V := by
  let f := evalPosDNF F
  have hle : ∀ x : V → Bool, (f x).toNat + (f (complVec x)).toNat ≤ 1 :=
    lemma_less_than_2 hinter
  have hsum_eq : ∑ x : V → Bool, ((f x).toNat + (f (complVec x)).toNat) =
      2 * ∑ x : V → Bool, (f x).toNat := sum_add_complVec f
  have hcard_univ : (Finset.univ : Finset (V → Bool)).card = 2 ^ Fintype.card V := by
    simp [Fintype.card_pi]
  constructor
  · intro hself
    rw [← hsum_eq]
    have h1 : ∀ x : V → Bool, (f x).toNat + (f (complVec x)).toNat = 1 := by
      intro x
      have hx := hself.apply x
      cases hfx : evalPosDNF F x <;> cases hfcx : evalPosDNF F (complVec x) <;>
        simp_all [f]
    simp [h1, hcard_univ]
  · intro hsum
    rw [isSelfDual_iff]
    intro x
    have hsum1 : ∑ y : V → Bool, ((f y).toNat + (f (complVec y)).toNat) =
        ∑ _y : V → Bool, (1 : ℕ) := by
      rw [hsum_eq, hsum]
      simp [hcard_univ]
    have hall : ∀ y ∈ (Finset.univ : Finset (V → Bool)),
        (f y).toNat + (f (complVec y)).toNat = 1 :=
      (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hle y)).mp hsum1
    have hx1 := hall x (Finset.mem_univ x)
    cases hfx : evalPosDNF F x <;> cases hfcx : evalPosDNF F (complVec x) <;>
      simp_all [f]

/-- **Lemma 4 (`self-dual`, `main.tex:103-105`)**: Let `f` be a positive Boolean function
expressed in its PIDNF `F` satisfying pairwise intersection (`eq:intersect`). Then `f` is
self-dual if and only if `∑_{x=0}^{2^n-1} f(x) = 2^{n-1}`. -/
theorem lemma_self_dual {n : ℕ} {F : Finset (Finset (Fin n))} {f : BooleanFunction n}
    (hF : IsPIDNF F f) (hinter : Finset.AreMutuallyIntersecting F F) :
    IsSelfDual f ↔
      ∑ x : Fin (2 ^ n), (f ((BitString.equivFin n).symm x)).toNat = 2 ^ (n - 1) := by
  rw [← hF.eval_eq]
  have heq_sum : ∑ x : Fin (2 ^ n), (evalPosDNF F ((BitString.equivFin n).symm x)).toNat =
      ∑ x : Fin n → Bool, (evalPosDNF F x).toNat := by
    convert Equiv.sum_comp (BitString.equivFin n).symm (fun x ↦ (evalPosDNF F x).toNat)
  rw [heq_sum, lemma_self_dual_general hinter, Fintype.card_fin]
  cases n with
  | zero =>
    have hFempty : F = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro heF
      have he0 : e = ∅ := Finset.eq_empty_of_isEmpty e
      subst he0
      obtain ⟨i, hi⟩ := (Finset.areMutuallyIntersecting_iff.mp hinter) ∅ heF ∅ heF
      simp at hi
    subst hFempty
    simp
  | succ k =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    simp only [Nat.add_sub_cancel, hpow]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

end BalancedAndSelfDual

section MajorityFunction

/-- The positive DNF `Φ` consisting of all subsets of `{0, …, n - 1}` of cardinality `⌈n/2⌉`
(for odd `n`, `⌈n/2⌉ = (n + 1) / 2`, `main.tex:108-111`). -/
@[expose] def majorityDNF (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard ((n + 1) / 2) Finset.univ

/-- Membership in `majorityDNF n`. -/
theorem mem_majorityDNF_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ majorityDNF n ↔ e.card = (n + 1) / 2 := by
  simp [majorityDNF, Finset.mem_powersetCard]

/-- Cardinality of `majorityDNF n` equals `n.choose ((n + 1) / 2)` (`main.tex:110`). -/
theorem card_majorityDNF (n : ℕ) : (majorityDNF n).card = n.choose ((n + 1) / 2) := by
  simp [majorityDNF, Finset.card_powersetCard]

/-- `majorityDNF n` is always irredundant (a Sperner antichain). -/
theorem isIrredundantPosDNF_majorityDNF (n : ℕ) : IsIrredundantPosDNF (majorityDNF n) := by
  rw [isIrredundantPosDNF_iff_isAntichain]
  intro e₁ he₁ e₂ he₂ hne hsub
  have hc₁ : e₁.card = (n + 1) / 2 := (mem_majorityDNF_iff.mp he₁)
  have hc₂ : e₂.card = (n + 1) / 2 := (mem_majorityDNF_iff.mp he₂)
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- `majorityDNF n` evaluates to the canonical upstream `Cslib.majority n` function! -/
theorem evalPosDNF_majorityDNF (n : ℕ) : evalPosDNF (majorityDNF n) = Cslib.majority n := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [evalPosDNF_eq_true_iff_exists_subset, Cslib.majority_eq_true_iff]
  have hcard_supp : (BitString.supportEquiv x).card = BitString.weight x := by
    rw [BitString.weight_eq_sum_toNat, BitString.supportEquiv_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  rw [← hcard_supp]
  constructor
  · rintro ⟨e, he, hsub⟩
    have hc : e.card = (n + 1) / 2 := mem_majorityDNF_iff.mp he
    rw [← hc]
    exact Finset.card_le_card hsub
  · intro hle
    obtain ⟨e, hsub, hc⟩ := Finset.exists_subset_card_eq hle
    exact ⟨e, mem_majorityDNF_iff.mpr hc, hsub⟩

/-- **Lemma 5 (`number_of_implicants`, `main.tex:108-111`)**: For every odd `n` (in particular
every odd `n > 4`), the Boolean function expressed by `majorityDNF n` is self-dual,
`majorityDNF n` is its PIDNF representation, and it has `n.choose ((n + 1) / 2)` terms. -/
theorem lemma_number_of_implicants {n : ℕ} (hn : Odd n) :
    IsSelfDual (evalPosDNF (majorityDNF n)) ∧
      IsPIDNF (majorityDNF n) (evalPosDNF (majorityDNF n)) ∧
      (majorityDNF n).card = n.choose ((n + 1) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨?_, (isPIDNF_iff _ _).mpr ⟨rfl, isIrredundantPosDNF_majorityDNF (2 * m + 1)⟩,
    card_majorityDNF (2 * m + 1)⟩
  rw [evalPosDNF_majorityDNF, isSelfDual_iff]
  intro x
  have h1 := Cslib.strictMajority_not x
  have h2 := congrFun (Cslib.majority_eq_strictMajority m) (fun i ↦ !x i)
  have h' : Cslib.majority (2 * m + 1) (complVec x) = !Cslib.majority (2 * m + 1) x := by
    have hfun : complVec x = fun i ↦ !x i := funext (complVec_apply x)
    rw [hfun, h2, h1]
  rw [h', Bool.not_not]

/-- `majorityDNF n` satisfies the pairwise intersection property for every odd `n`. -/
theorem areMutuallyIntersecting_majorityDNF {n : ℕ} (hn : Odd n) :
    Finset.AreMutuallyIntersecting (majorityDNF n) (majorityDNF n) :=
  prop_intersection_of_evalPosDNF (lemma_number_of_implicants hn).1.areMutuallyDual

end MajorityFunction

section AlgorithmDual

/-- Step 1 sum of **Algorithm 1 (`alg:algoritm_dual`, `main.tex:126-138`)**:
`S = ∑_{x = 0}^{2^{n-1} - 1} [f(x) + f(x̄)]`. -/
def algorithmDualSum {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ k : Fin (2 ^ (n - 1)),
    let x : BitString n :=
      (BitString.equivFin n).symm
        ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1))⟩
    ((evalPosDNF F x).toNat + (evalPosDNF F (complVec x)).toNat)

/-- **Algorithm 1 (`alg:algoritm_dual`, `main.tex:126-138`)**: returns `true` iff
`algorithmDualSum F = 2^{n-1}`. -/
def algorithmDual {n : ℕ} (F : Finset (Finset (Fin n))) : Bool :=
  decide (algorithmDualSum F = 2 ^ (n - 1))

/-- The half-domain paired sum in Algorithm Dual equals the full sum over `{0, …, 2^n - 1}`. -/
theorem algorithmDualSum_eq_full_sum {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 1 ≤ n) :
    algorithmDualSum F =
      ∑ x : Fin (2 ^ n), (evalPosDNF F ((BitString.equivFin n).symm x)).toNat := by
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_two]
  have hsplit : ∀ g : Fin (2 ^ n) → ℕ,
      ∑ k : Fin (2 ^ (n - 1)),
          (g ⟨k.val, by omega⟩ + g ⟨2 ^ n - 1 - k.val, by omega⟩) =
        ∑ j : Fin (2 ^ n), g j := by
    intro g
    rw [Finset.sum_add_distrib]
    have hlow : (Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.val < 2 ^ (n - 1)).sum g =
        ∑ k : Fin (2 ^ (n - 1)), g ⟨k.val, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (⟨k.val, by omega⟩ : Fin (2 ^ n))) ?_ ?_ ?_ ?_
      · intro k _
        simp [k.isLt]
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hhigh : (Finset.univ.filter fun j : Fin (2 ^ n) ↦ ¬ j.val < 2 ^ (n - 1)).sum g =
        ∑ k : Fin (2 ^ (n - 1)), g ⟨2 ^ n - 1 - k.val, by omega⟩ := by
      symm
      refine Finset.sum_bij
        (fun k _ ↦ (⟨2 ^ n - 1 - k.val, by omega⟩ : Fin (2 ^ n))) ?_ ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro k₁ _ k₂ _ heq
        have hv : 2 ^ n - 1 - k₁.val = 2 ^ n - 1 - k₂.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        refine ⟨⟨2 ^ n - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only
        omega
      · intro _ _; rfl
    rw [← hlow, ← hhigh, Finset.sum_filter_add_sum_filter_not]
  let g : Fin (2 ^ n) → ℕ := fun j ↦ (evalPosDNF F ((BitString.equivFin n).symm j)).toNat
  rw [← hsplit g]
  unfold algorithmDualSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [g]
  congr 1
  have hcomp : complVec ((BitString.equivFin n).symm ⟨k.val, by omega⟩) =
      (BitString.equivFin n).symm ⟨2 ^ n - 1 - k.val, by omega⟩ := by
    apply (BitString.equivFin n).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply, val_equivFin_complVec, Equiv.apply_symm_apply]
    dsimp only
    omega
  rw [hcomp]

/-- Correctness of **Algorithm 1 (`alg:algoritm_dual`, `main.tex:126-138`)**: for any positive
Boolean function `f` with PIDNF `F` satisfying pairwise intersection (`eq:intersect`) on `n ≥ 1`
variables, `algorithmDual F = true` iff `f` is self-dual. -/
theorem algorithmDual_eq_true_iff_isSelfDual {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : BooleanFunction n} (hn : 1 ≤ n) (hF : IsPIDNF F f)
    (hinter : Finset.AreMutuallyIntersecting F F) :
    algorithmDual F = true ↔ IsSelfDual f := by
  rw [algorithmDual, decide_eq_true_eq, algorithmDualSum_eq_full_sum F hn,
    lemma_self_dual hF hinter, hF.eval_eq]

end AlgorithmDual

section FredmanKhachiyanRecall

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Direct 1:1 recall of Fredman–Khachiyan Algorithm B (`Finset.fkDualize` in
`PaperLib.Combinatorics.Hypergraph.Dualization`, cited at `main.tex:77`): `(Finset.fkDualize F).1`
is the unique PIDNF of the dual Boolean function `dualFn (evalPosDNF F)`. -/
theorem fredman_khachiyan_dualize_correct (F : Finset (Finset V)) :
    IsPIDNF (Finset.fkDualize F).1 (dualFn (evalPosDNF F)) ∧
      AreMutuallyDual (evalPosDNF F) (evalPosDNF (Finset.fkDualize F).1) := by
  rw [Finset.fkDualize_fst]
  refine ⟨(isPIDNF_iff _ _).mpr ⟨(dualFn_evalPosDNF F).symm,
      (isIrredundantPosDNF_iff_isAntichain _).mpr (Finset.isAntichain_transversalDual F)⟩, ?_⟩
  rw [areMutuallyDual_iff_eq_dualFn, dualFn_evalPosDNF]

/-- Direct 1:1 recall of the Fredman–Khachiyan quasi-polynomial recursive-call bound
(`Finset.fkDualize_calls_le`, `main.tex:77`). -/
theorem fredman_khachiyan_dualize_calls_le (F : Finset (Finset V)) :
    (Finset.fkDualize F).2 ≤
      (F.transversalDual.card + 1) * Finset.fkBound (F.card * F.transversalDual.card) :=
  Finset.fkDualize_calls_le F

end FredmanKhachiyanRecall

end Papers.arxiv_2505_09642
