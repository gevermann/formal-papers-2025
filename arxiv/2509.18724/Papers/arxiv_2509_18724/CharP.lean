module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.Defs

import Mathlib.Algebra.CharP.Algebra

/-!
# Semigroup Rings of Prime Characteristic and the Erdős–Burgess Connection

Section 4 (group-complexity characterization at line 703 and
–) and the Erdős–Burgess connection of Guoqing Wang, "Semigroup rings and algebraically
independent sequences with respect to idempotents in commutative semigroups" (`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.withOneAddHom`, `Papers.arxiv_2509_18724.withOneRingHom`: canonical
  embedding of `S` into `Additive (WithOne (Multiplicative S))` and the induced non-unital ring
  embedding `AddMonoidAlgebra R S →ₙ+* AddMonoidAlgebra R (Additive (WithOne (Multiplicative S)))`.
* `Papers.arxiv_2509_18724.factorization_sub_idemp_of_two_le`,
  `Papers.arxiv_2509_18724.factorization_sub_idemp_withOne`,
  `Papers.arxiv_2509_18724.factorization_k_one_counterexample`: factorization of
  $X^s - X^{e(s)}$ over $R[S]$ (for $k \ge 2$) and $R[S^1]$ (for $k \ge 1$), together with a
  counterexample for $k = 1$ in $R[S]$.
* `Papers.arxiv_2509_18724.isPeriodic_closure_singleton`,
  `Papers.arxiv_2509_18724.finsetProd_const_sub_idemp_eq_zero`,
  `Papers.arxiv_2509_18724.finsetProd_const_sub_idemp_eq_zero_of_isPeriodic`: prime-power
  nilpotency $(X^b - X^{e(b)})^{\rho(b)} = 0$ in $R[S]$ for any periodic element $b$ of an
  arbitrary commutative semigroup $S$ when $\mathrm{char}(R) = p$ and $\mathcal{P}(b)$ is a
  $p$-power (with specialization to globally periodic semigroups).
* `Papers.arxiv_2509_18724.finsetProd_single_sub_single`,
  `Papers.arxiv_2509_18724.stabIn_inter_subsums_nonempty_of_prod_eq_zero`: general product
  expansion and stabilizer-subsum intersection from vanishing products.
* `Papers.arxiv_2509_18724.charP_prod_sub_idemp_eq_zero`,
  `Papers.arxiv_2509_18724.charP_algZeroSumConst_le_genIdempComplexity_sub_one`: main
  prime-characteristic vanishing and upper-bound theorems $d(S, R) \le \Lambda(S) - 1$.
* `Papers.arxiv_2509_18724.coeff_prod_sub_idemp_ne_zero_of_disjoint`: nonvanishing of the
  coefficient at $\sum e(s_i)$ over an integral domain when
  $\mathrm{St}(e) \cap \Sigma(T) = \emptyset$.
* `Papers.arxiv_2509_18724.isAlgZeroSumFree_of_isIdempotentSumFree`,
  `Papers.arxiv_2509_18724.erdosBurgessConstant_le_enatAlgZeroSumConst_add_one`: bound
  $I(S) \le d(S, R) + 1$ for periodic commutative semigroups satisfying
  $\mathrm{St}(e) \subseteq E(S)$ for every $e \in E(S)$.
* `Papers.arxiv_2509_18724.genIdempComplexity_congr`,
  `Papers.arxiv_2509_18724.genIdempComplexity_le_invariantFactorDavenportBound`,
  `Papers.arxiv_2509_18724.genIdempComplexity_eq_invariantFactorDavenportBound_iff`: invariance
  of $\Lambda(S)$ and group-complexity bound $\Lambda(G) \le d^*(G) + 1$ (equality iff $p$-group).

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`): Section 4
group-complexity characterization (line 703), ,
, ,
, , and .

## Formalization notes

* : the source states the factorization
  $X^s - X^{e(s)} = \sum_{i=1}^k \beta_i (X^{a_i} - X^{e(a_i)})$ with $\beta_i \in R[S]$ for all
  $k \ge 1$ (and applies it to generating elements in the proof of ).
  Because $R[S]$ need not be unital when $S$ lacks an identity, the claim fails at $k = 1$ in
  general (witnessed by `factorization_k_one_counterexample` on $C_{2;1}$ over
  $\mathbb{Z}/2\mathbb{Z}$).
  It holds in $R[S]$ for all $k \ge 2$ (`factorization_sub_idemp_of_two_le`) and in the unital
  adjoined-identity algebra $R[S^1]$ for all $k \ge 1$ (`factorization_sub_idemp_withOne`), leaving
   unaffected.
* : formalized for any periodic element $b$ (with
  `Finite ↥(AddSubsemigroup.closure ({b} : Set S))`) in an arbitrary commutative semigroup $S$
  (`finsetProd_const_sub_idemp_eq_zero`), together with its specialization
  `finsetProd_const_sub_idemp_eq_zero_of_isPeriodic` for globally periodic semigroups.
*  makes the standard ring-nontriviality assumption `[Nontrivial R]`
  explicit.
*  inherits periodicity of $S$ from the standing domain of
  $d(S, R)$. Testing the coefficient of $\sum s_i$ rather than
  $\sum e(s_i)$ establishes the inequality for every periodic commutative semigroup and every
  commutative unitary ring $R$, including when $d(S, R) = \infty$.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma isIdempotentElem_finsetSum_idemp_charP {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {m : ℕ} (hm : 0 < m) (T : Fin m → S) :
    IsIdempotentElem (Multiplicative.ofAdd
      (finsetSum Finset.univ (univ_nonempty_of_pos hm)
        (fun i ↦ AddSemigroup.idemp hP (T i)))) := by
  rw [← idemp_finsetSum]
  exact AddSemigroup.isIdempotentElem_idemp hP _

section WithOneEmbedding

/-- Canonical embedding of an additive semigroup `S` into the additive monoid
`Additive (WithOne (Multiplicative S))`. -/
def withOneAddHom (S : Type*) [AddSemigroup S] :
    S →ₙ+ Additive (WithOne (Multiplicative S)) where
  toFun x := Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x))
  map_add' _ _ := rfl

/-- Definitional unfolding of `withOneAddHom`. -/
lemma withOneAddHom_def (S : Type*) [AddSemigroup S] (x : S) :
    withOneAddHom S x = Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)) := rfl

@[simp, grind =] theorem withOneAddHom_apply (S : Type*) [AddSemigroup S] (x : S) :
    withOneAddHom S x = Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)) := rfl

/-- `withOneAddHom` is injective. -/
theorem withOneAddHom_injective (S : Type*) [AddSemigroup S] :
    Function.Injective (withOneAddHom S) := fun _ _ h ↦
  Multiplicative.ofAdd.injective (WithOne.coe_inj.mp (Additive.ofMul.injective h))

/-- Canonical injective non-unital ring embedding
`AddMonoidAlgebra R S →ₙ+* AddMonoidAlgebra R (Additive (WithOne (Multiplicative S)))`. -/
noncomputable def withOneRingHom (R S : Type*) [Semiring R] [AddSemigroup S] :
    AddMonoidAlgebra R S →ₙ+* AddMonoidAlgebra R (Additive (WithOne (Multiplicative S))) :=
  AddMonoidAlgebra.mapDomainNonUnitalRingHom R (withOneAddHom S)

/-- Definitional unfolding of `withOneRingHom`. -/
lemma withOneRingHom_def (R S : Type*) [Semiring R] [AddSemigroup S] :
    withOneRingHom R S = AddMonoidAlgebra.mapDomainNonUnitalRingHom R (withOneAddHom S) := rfl

@[simp] theorem withOneRingHom_single (R S : Type*) [Semiring R] [AddSemigroup S]
    (x : S) (r : R) :
    withOneRingHom R S (AddMonoidAlgebra.single x r) =
      AddMonoidAlgebra.single (withOneAddHom S x) r := by
  simp [withOneRingHom_def]

/-- `withOneRingHom` is injective. -/
theorem withOneRingHom_injective (R S : Type*) [Semiring R] [AddSemigroup S] :
    Function.Injective (withOneRingHom R S) :=
  AddMonoidAlgebra.mapDomain_injective (withOneAddHom_injective S)

private lemma nsmul_withOneAddHom {S : Type*} [AddSemigroup S] (n : ℕ+) (x : S) :
    (n : ℕ) • withOneAddHom S x = withOneAddHom S (AddSemigroup.posNsmul n x) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul, ih, AddSemigroup.posNsmul_succ, map_add]

end WithOneEmbedding

section Factorization

private lemma single_add_sub_idemp {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] (x y : S) :
    AddMonoidAlgebra.single (x + y) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (x + y)) (1 : R) =
      AddMonoidAlgebra.single y (1 : R) *
          (AddMonoidAlgebra.single x (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP x) (1 : R)) +
        AddMonoidAlgebra.single (AddSemigroup.idemp hP x) (1 : R) *
          (AddMonoidAlgebra.single y (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP y) (1 : R)) := by
  rw [AddSemigroup.idemp_add, mul_sub, mul_sub,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
    add_comm y x, add_comm y (AddSemigroup.idemp hP x), sub_add_sub_cancel]

private lemma finsetSum_univ_two {S : Type*} [AddCommSemigroup S] (a : Fin 2 → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos Nat.zero_lt_two) a = a 0 + a 1 := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
  rw [coe_finsetSum, Fin.prod_univ_two, ofAdd_add, WithOne.coe_mul]

private lemma finsetSum_univ_castSucc {S : Type*} [AddCommSemigroup S] {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos n)) a =
      finsetSum Finset.univ (univ_nonempty_of_pos hn) (fun i ↦ a i.castSucc) +
        a (Fin.last n) := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
  rw [coe_finsetSum, Fin.prod_univ_castSucc, ofAdd_add, WithOne.coe_mul, coe_finsetSum]

/-- Factorization of $X^s - X^{e(s)}$ in $R[S]$ for sums of length $k \ge 2$ in a periodic
commutative semigroup $S$ over a commutative ring $R$. -/
theorem factorization_sub_idemp_of_two_le {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) (a : Fin k → S) :
    let s := finsetSum Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_two hk⟩⟩) a
    ∃ β : Fin k → AddMonoidAlgebra R S,
      AddMonoidAlgebra.single s (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP s) (1 : R) =
        ∑ i : Fin k, β i * (AddMonoidAlgebra.single (a i) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (a i)) (1 : R)) := by
  have hmain : ∀ m : ℕ, ∀ a : Fin (m + 2) → S,
      let s := finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos (m + 1))) a
      ∃ β : Fin (m + 2) → AddMonoidAlgebra R S,
        AddMonoidAlgebra.single s (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP s) (1 : R) =
          ∑ i : Fin (m + 2), β i * (AddMonoidAlgebra.single (a i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (a i)) (1 : R)) := by
    intro m
    induction m with
    | zero =>
      intro a
      dsimp only
      rw [finsetSum_univ_two]
      refine ⟨Fin.cases (AddMonoidAlgebra.single (a 1) (1 : R))
        (fun _ ↦ AddMonoidAlgebra.single (AddSemigroup.idemp hP (a 0)) (1 : R)), ?_⟩
      rw [Fin.sum_univ_two]
      exact single_add_sub_idemp hP R (a 0) (a 1)
    | succ m ih =>
      intro a
      dsimp only
      let a' : Fin (m + 2) → S := fun i ↦ a i.castSucc
      let s' := finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos (m + 1))) a'
      obtain ⟨β', hβ'⟩ := ih a'
      let x := a (Fin.last (m + 2))
      refine ⟨Fin.snoc (fun i ↦ AddMonoidAlgebra.single x (1 : R) * β' i)
        (AddMonoidAlgebra.single (AddSemigroup.idemp hP s') (1 : R)), ?_⟩
      rw [finsetSum_univ_castSucc (Nat.succ_pos (m + 1)) a, single_add_sub_idemp hP R s' x, hβ',
        Finset.mul_sum]
      rw [Fin.sum_univ_castSucc (n := m + 2)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, a', s', x, mul_assoc]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  exact hmain m a

/-- Factorization of the image of $X^s - X^{e(s)}$ in the unital algebra $R[S^1]$
(`AddMonoidAlgebra R (Additive (WithOne (Multiplicative S)))`) for all nonempty sums ($k \ge 1$). -/
theorem factorization_sub_idemp_withOne {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k)
    (a : Fin k → S) :
    let s := finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) a
    ∃ β : Fin k → AddMonoidAlgebra R (Additive (WithOne (Multiplicative S))),
      withOneRingHom R S (AddMonoidAlgebra.single s (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP s) (1 : R)) =
        ∑ i : Fin k, β i * withOneRingHom R S (AddMonoidAlgebra.single (a i) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (a i)) (1 : R)) := by
  by_cases hk1 : k = 1
  · subst hk1
    dsimp only
    have hs : finsetSum Finset.univ (univ_nonempty_of_pos Nat.zero_lt_one) a = a 0 := by
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
      simp only [hu, finsetSum_singleton]
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Fin.sum_univ_one, one_mul, hs]
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨β₀, hβ₀⟩ := factorization_sub_idemp_of_two_le hP R hk2 a
    refine ⟨fun i ↦ withOneRingHom R S (β₀ i), ?_⟩
    have hmap := congrArg (withOneRingHom R S) hβ₀
    simpa only [map_sum, map_mul] using hmap

/-- Sharpness counterexample at $k = 1$ for factorization in the non-unital semigroup algebra
$R[S]$: in `Additive (Semigroup.FinMonogenic 2 1)` over `ZMod 2`, $X^g - X^{e(g)}$ cannot be
factored as $\beta (X^g - X^{e(g)})$ with $\beta \in (\mathbb{Z}/2\mathbb{Z})[S]$. -/
theorem factorization_k_one_counterexample :
    let S := Additive (Semigroup.FinMonogenic 2 1)
    let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
    let a : Fin 1 → S := fun _ ↦ Additive.ofMul Semigroup.FinMonogenic.gen
    let s := finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.zero_lt_one⟩⟩) a
    (¬ ∃ β : AddMonoidAlgebra (ZMod 2) S,
      AddMonoidAlgebra.single (a 0) (1 : ZMod 2) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (a 0)) (1 : ZMod 2) =
        β * (AddMonoidAlgebra.single (a 0) (1 : ZMod 2) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (a 0)) (1 : ZMod 2))) ∧
    (¬ ∃ β : Fin 1 → AddMonoidAlgebra (ZMod 2) S,
      AddMonoidAlgebra.single s (1 : ZMod 2) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP s) (1 : ZMod 2) =
        ∑ i : Fin 1, β i * (AddMonoidAlgebra.single (a i) (1 : ZMod 2) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (a i)) (1 : ZMod 2))) := by
  intro S hP a s
  have hnot_add : ∀ u v : S, u + v ≠ a 0 := by
    intro u v heq
    have hv := congrArg (fun z : S ↦ z.toMul.val.1) heq
    change Semigroup.finMonogenicClamp 2 1 (u.toMul.val.1 + v.toMul.val.1 + 1) = 0 at hv
    have hu2 : u.toMul.val.1 < 2 := by simpa using u.toMul.val.2
    have hv2 : v.toMul.val.1 < 2 := by simpa using v.toMul.val.2
    generalize u.toMul.val.1 = i at hu2 hv; generalize v.toMul.val.1 = j at hv2 hv
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact absurd hv (by decide)
  have hid_ne : AddSemigroup.idemp hP (a 0) ≠ a 0 := fun heq ↦
    hnot_add (a 0) (a 0) ((AddSemigroup.idemp_eq_self_iff hP (a 0)).mp heq).eq
  have hcoeff_mul_zero : ∀ β f : AddMonoidAlgebra (ZMod 2) S, (β * f).coeff (a 0) = 0 := by
    intro β f; classical rw [AddMonoidAlgebra.coeff_mul]
    exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hnot_add u v]
  have hsingle_fail :
      ¬ ∃ β : AddMonoidAlgebra (ZMod 2) S,
        AddMonoidAlgebra.single (a 0) (1 : ZMod 2) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (a 0)) (1 : ZMod 2) =
          β * (AddMonoidAlgebra.single (a 0) (1 : ZMod 2) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (a 0)) (1 : ZMod 2)) := by
    rintro ⟨β, hβ⟩
    have hc := congrArg (fun x : AddMonoidAlgebra (ZMod 2) S ↦ x.coeff (a 0)) hβ
    rw [hcoeff_mul_zero] at hc
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hc
    rw [Finsupp.single_eq_of_ne hid_ne.symm, sub_zero] at hc; exact one_ne_zero hc
  refine ⟨hsingle_fail, ?_⟩
  rintro ⟨β, hβ⟩
  have hs : s = a 0 := by
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    simp only [s, hu, finsetSum_singleton]
  rw [hs, Fin.sum_univ_one] at hβ; exact hsingle_fail ⟨β 0, hβ⟩

end Factorization

section NilpotencyAndExpansion

private lemma pow_sub_of_mul_eq {A : Type*} [CommRing A] {u v : A}
    (hvv : v * v = v) (huv : u * v = v) :
    ∀ k : ℕ, 1 ≤ k → u ^ k * v = v ∧ (u - v) ^ k = u ^ k - v
  | 0, hk => absurd hk (by omega)
  | 1, _ => ⟨by rw [pow_one, huv], by rw [pow_one, pow_one]⟩
  | k + 2, _ => by
    obtain ⟨ih1, ih2⟩ := pow_sub_of_mul_eq hvv huv (k + 1) (by omega)
    have hmul : u ^ (k + 2) * v = v := by
      rw [pow_succ, mul_assoc, huv, ih1]
    refine ⟨hmul, ?_⟩
    rw [pow_succ _ (k + 1), ih2, sub_mul, mul_sub, mul_sub, hvv, ih1, mul_comm v u, huv,
      ← pow_succ]
    abel

/-- The cyclic subsemigroup `AddSubsemigroup.closure {b}` generated by a periodic element `b`
of an additive semigroup `S` is periodic. -/
theorem isPeriodic_closure_singleton {S : Type*} [AddSemigroup S] {b : S}
    (hb : Finite ↥(AddSubsemigroup.closure ({b} : Set S))) :
    Semigroup.IsPeriodic (Multiplicative ↥(AddSubsemigroup.closure ({b} : Set S))) :=
  let _ : Finite ↥(AddSubsemigroup.closure ({b} : Set S)) := hb
  Semigroup.IsPeriodic.of_finite _

/-- Prime-power nilpotency in characteristic $p$ for globally periodic commutative semigroups:
if $\mathrm{char}(R) = p$ with $p$ prime and the monogenic period of $b$ is a $p$-power, then
$(X^b - X^{e(b)})^{\rho(b)} = 0$ in $R[S]$. -/
theorem finsetProd_const_sub_idemp_eq_zero_of_isPeriodic {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {p : ℕ} (hp : p.Prime) (R : Type*)
    [CommRing R] [CharP R p] (b : S)
    (ht : ∃ t : ℕ, (AddSemigroup.monogenicPeriod hP b : ℕ) = p ^ t) :
    finsetProd (Finset.univ : Finset (Fin (AddSemigroup.idempExp hP b : ℕ)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, (AddSemigroup.idempExp hP b).pos⟩⟩)
        (fun _ ↦ AddMonoidAlgebra.single b (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP b) (1 : R)) = 0 := by
  let M := Additive (WithOne (Multiplicative S))
  apply withOneRingHom_injective R S
  rw [map_zero, map_finsetProd, finsetProd_eq_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hinj0 : Function.Injective (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := M)) :=
    fun r₁ r₂ h ↦ by
      have hc := congrArg (fun x : AddMonoidAlgebra R M ↦ x.coeff 0) h
      simpa [AddMonoidAlgebra.coeff_single] using hc
  have hchar : CharP (AddMonoidAlgebra R M) p := charP_of_injective_ringHom hinj0 p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := ht
  obtain ⟨n, hn⟩ := AddSemigroup.monogenicPeriod_dvd_idempExp hP b
  have hn_pos : 0 < n := by
    have hpos := (AddSemigroup.idempExp hP b).pos
    rw [hn] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  let nP : ℕ+ := ⟨n, hn_pos⟩
  let q := AddSemigroup.monogenicPeriod hP b
  have hqn : q * nP = AddSemigroup.idempExp hP b := PNat.eq (by
    rw [PNat.mul_coe]; exact hn.symm)
  have hqt : (q : ℕ) = p ^ t := ht
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have he_nsmul : (p ^ t) • withOneAddHom S (AddSemigroup.idemp hP b) =
      withOneAddHom S (AddSemigroup.idemp hP b) := by
    have he_idem : IsIdempotentElem (Multiplicative.ofAdd (AddSemigroup.idemp hP b)) :=
      AddSemigroup.isIdempotentElem_idemp hP b
    rw [← hqt, nsmul_withOneAddHom, AddSemigroup.posNsmul_eq_of_isIdempotentElem he_idem q]
  let u : AddMonoidAlgebra R M :=
    AddMonoidAlgebra.single (withOneAddHom S (AddSemigroup.posNsmul q b)) (1 : R)
  let v : AddMonoidAlgebra R M :=
    AddMonoidAlgebra.single (withOneAddHom S (AddSemigroup.idemp hP b)) (1 : R)
  have hvv : v * v = v := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← map_add, AddSemigroup.idemp_add_self]
  have huv : u * v = v := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← map_add]
    have hq_add : AddSemigroup.posNsmul q b + AddSemigroup.idemp hP b =
        AddSemigroup.idemp hP b := by
      rw [AddSemigroup.idemp_def, ← AddSemigroup.posNsmul_add, add_comm, AddSemigroup.posNsmul_def,
        AddSemigroup.posNsmul_def]
      simpa only [one_mul] using congrArg Multiplicative.toAdd
        (Semigroup.ppow_add_mul_eq_of_le (AddSemigroup.hasIndexPeriod_monogenicIndex_period hP b).1
          (AddSemigroup.monogenicIndex_le_idempExp hP b) 1)
    rw [hq_add]
  have hun : u ^ n = v := by
    rw [AddMonoidAlgebra.single_pow, one_pow, show n = (nP : ℕ) from rfl,
      nsmul_withOneAddHom nP, ← AddSemigroup.posNsmul_mul, hqn, ← AddSemigroup.idemp_def]
  rw [hn, hqt, pow_mul, map_sub, withOneRingHom_single, withOneRingHom_single,
    sub_pow_char_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow,
    he_nsmul, ← hqt, nsmul_withOneAddHom]
  change (u - v) ^ n = 0
  rw [(pow_sub_of_mul_eq hvv huv n hn_pos).2, hun, sub_self]

/-- Prime-power nilpotency in characteristic $p$: in an arbitrary commutative semigroup $S$, for
any periodic element $b$ (`Finite ↥(AddSubsemigroup.closure ({b} : Set S))`) whose period
$\mathcal{P}(b)$ is a $p$-power, $(X^b - X^{e(b)})^{\rho(b)} = 0$ in $R[S]$. -/
theorem finsetProd_const_sub_idemp_eq_zero {S : Type*} [AddCommSemigroup S]
    {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R] [CharP R p] (b : S)
    (hb : Finite ↥(AddSubsemigroup.closure ({b} : Set S)))
    (ht : ∃ t : ℕ,
      (AddSemigroup.monogenicPeriod (isPeriodic_closure_singleton hb)
        ⟨b, AddSubsemigroup.subset_closure rfl⟩ : ℕ) = p ^ t) :
    finsetProd
        (Finset.univ : Finset (Fin (AddSemigroup.idempExp (isPeriodic_closure_singleton hb)
          ⟨b, AddSubsemigroup.subset_closure rfl⟩ : ℕ)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0,
          (AddSemigroup.idempExp (isPeriodic_closure_singleton hb)
            ⟨b, AddSubsemigroup.subset_closure rfl⟩).pos⟩⟩)
        (fun _ ↦ AddMonoidAlgebra.single b (1 : R) -
          AddMonoidAlgebra.single
            ((AddSemigroup.idemp (isPeriodic_closure_singleton hb)
              ⟨b, AddSubsemigroup.subset_closure rfl⟩ :
                ↥(AddSubsemigroup.closure ({b} : Set S))) : S)
            (1 : R)) = 0 := by
  let W := AddSubsemigroup.closure ({b} : Set S)
  let bW : ↥W := ⟨b, AddSubsemigroup.subset_closure rfl⟩
  let ι : ↥W →ₙ+ S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have hzero := congrArg (AddMonoidAlgebra.mapDomainNonUnitalRingHom R ι)
    (finsetProd_const_sub_idemp_eq_zero_of_isPeriodic (isPeriodic_closure_singleton hb) hp R bW ht)
  have hterm : (AddMonoidAlgebra.mapDomainNonUnitalRingHom R ι)
      (AddMonoidAlgebra.single bW (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp (isPeriodic_closure_singleton hb) bW)
          (1 : R)) =
      AddMonoidAlgebra.single b (1 : R) -
        AddMonoidAlgebra.single
          ((AddSemigroup.idemp (isPeriodic_closure_singleton hb)
            ⟨b, AddSubsemigroup.subset_closure rfl⟩ : ↥W) : S) (1 : R) := by
    rw [map_sub, AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply,
      AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  rw [map_zero, map_finsetProd] at hzero
  exact (finsetProd_congr _ _ rfl fun _ _ ↦ hterm).symm.trans hzero

example :
    let b : ℤ × ZMod 2 := (0, 1)
    have hb : Finite ↥(AddSubsemigroup.closure ({b} : Set (ℤ × ZMod 2))) := by
      have hfst : ∀ x ∈ AddSubsemigroup.closure ({b} : Set (ℤ × ZMod 2)), x.1 = 0 := by
        intro x hx; induction hx using AddSubsemigroup.closure_induction with
        | mem y hy => rw [Set.mem_singleton_iff.mp hy]
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      refine Finite.of_injective
        (fun x : ↥(AddSubsemigroup.closure ({b} : Set (ℤ × ZMod 2))) ↦ x.1.2)
        fun x y hxy ↦ Subtype.ext (Prod.ext ((hfst x.1 x.2).trans (hfst y.1 y.2).symm) hxy)
    ¬ Semigroup.IsPeriodic (Multiplicative (ℤ × ZMod 2)) ∧
      finsetProd
          (Finset.univ : Finset (Fin (AddSemigroup.idempExp (isPeriodic_closure_singleton hb)
            ⟨b, AddSubsemigroup.subset_closure rfl⟩ : ℕ)))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0,
            (AddSemigroup.idempExp (isPeriodic_closure_singleton hb)
              ⟨b, AddSubsemigroup.subset_closure rfl⟩).pos⟩⟩)
          (fun _ ↦ AddMonoidAlgebra.single b (1 : ZMod 2) -
            AddMonoidAlgebra.single
              ((AddSemigroup.idemp (isPeriodic_closure_singleton hb)
                ⟨b, AddSubsemigroup.subset_closure rfl⟩ :
                  ↥(AddSubsemigroup.closure ({b} : Set (ℤ × ZMod 2)))) : ℤ × ZMod 2)
              (1 : ZMod 2)) = 0 := by
  intro b hb
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hmr := AddSemigroup.posNsmul_monogenicIndex_add_period hP ((1 : ℤ), (0 : ZMod 2))
    have hfst := congrArg Prod.fst hmr
    simp only [AddSemigroup.posNsmul_eq_nsmul, PNat.add_coe, nsmul_eq_mul, Prod.fst_mul,
      Prod.fst_natCast, mul_one] at hfst
    have hr := (AddSemigroup.monogenicPeriod hP ((1 : ℤ), (0 : ZMod 2))).pos
    omega
  · let W := AddSubsemigroup.closure ({b} : Set (ℤ × ZMod 2))
    let bW : ↥W := ⟨b, AddSubsemigroup.subset_closure rfl⟩
    have hhip : Semigroup.HasIndexPeriod (Multiplicative.ofAdd bW) 1 2 := by
      rw [Semigroup.hasIndexPeriod_iff]
      refine ⟨Subtype.ext (by decide), fun _ _ _ ↦ one_le, fun r' hr' ↦ ?_⟩
      by_contra! hlt
      have hlt' : (r' : ℕ) < 2 := (PNat.coe_lt_coe _ _).mpr hlt
      have hr1 : r' = 1 := PNat.eq (by have := r'.pos; rw [PNat.one_coe]; omega)
      subst hr1
      have hsnd := congrArg (fun z : Multiplicative ↥W ↦ (Multiplicative.toAdd z).1.2) hr'
      exact absurd hsnd (by decide)
    have hper : AddSemigroup.monogenicPeriod (isPeriodic_closure_singleton hb) bW = 2 :=
      (AddSemigroup.monogenicIndex_period_eq_of_hasIndexPeriod _ hhip).2
    exact finsetProd_const_sub_idemp_eq_zero Nat.prime_two (ZMod 2) b hb ⟨1, by rw [hper]; norm_num⟩

/-- General expansion formula for $\prod_{i=0}^{m-1} (X^{T_i} - a_i X^{e_i})$ in $R[S]$. -/
theorem finsetProd_single_sub_single {S R : Type*} [AddCommSemigroup S] [CommRing R] {m : ℕ}
    (hm : 0 < m) (T e : Fin m → S) (a : Fin m → R) :
    finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) - AddMonoidAlgebra.single (e i) (a i)) =
      ∑ I : Finset (Fin m),
        AddMonoidAlgebra.single
          (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ if i ∈ I then e i else T i))
          ((-1 : R) ^ I.card * ∏ i ∈ I, a i) := by
  classical
  apply withOneRingHom_injective R S
  rw [map_finsetProd, finsetProd_eq_prod, map_sum]
  simp only [map_sub, withOneRingHom_single]
  have hrew : ∀ i : Fin m,
      AddMonoidAlgebra.single (withOneAddHom S (T i)) (1 : R) -
          AddMonoidAlgebra.single (withOneAddHom S (e i)) (a i) =
        AddMonoidAlgebra.single (withOneAddHom S (e i)) (-a i) +
          AddMonoidAlgebra.single (withOneAddHom S (T i)) (1 : R) := fun i ↦ by
    rw [AddMonoidAlgebra.single_neg, sub_eq_neg_add]
  simp_rw [hrew, Fintype.prod_add]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, Finset.prod_const_one, mul_one, Finset.prod_neg]
  congr 1
  rw [AddCommSemigroup.map_finsetSum, finsetSum_eq_sum]
  have hcompl : ∑ i : Fin m, withOneAddHom S (if i ∈ I then e i else T i) =
      ∑ i ∈ I, withOneAddHom S (e i) + ∑ i ∈ Iᶜ, withOneAddHom S (T i) := by
    rw [← Finset.sum_add_sum_compl I (fun i ↦ withOneAddHom S (if i ∈ I then e i else T i))]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
  exact hcompl.symm

private lemma sdiff_nonempty_of_ne_univ {m : ℕ} {I : Finset (Fin m)} (h : I ≠ Finset.univ) :
    (Finset.univ \ I).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hJe ↦
    h (Finset.eq_univ_of_forall fun i ↦
      (Finset.sdiff_eq_empty_iff_subset.mp hJe) (Finset.mem_univ i))

private lemma finsetSum_univ_sdiff {S : Type*} [AddCommSemigroup S] {m : ℕ} (hm : 0 < m)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hJ : (Finset.univ \ I).Nonempty) (f : Fin m → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) f =
      finsetSum I hI f + finsetSum (Finset.univ \ I) hJ f := by
  have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ I)
  exact (finsetSum_congr (univ_nonempty_of_pos hm) _ hunion.symm fun _ _ ↦ rfl).trans
    (finsetSum_union_of_disjoint hI hJ disjoint_sdiff_self_right f)

private lemma finsetSum_sdiff_mem_stabIn_of_ite_eq {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {m : ℕ} (hm : 0 < m) (T : Fin m → S)
    {I : Finset (Fin m)} (hIne : I ≠ Finset.univ)
    (heq : finsetSum Finset.univ (univ_nonempty_of_pos hm)
        (fun i ↦ if i ∈ I then AddSemigroup.idemp hP (T i) else T i) =
      finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ AddSemigroup.idemp hP (T i))) :
    ∃ hJ : (Finset.univ \ I).Nonempty,
      finsetSum (Finset.univ \ I) hJ T ∈
        stabIn S {(finsetSum Finset.univ (univ_nonempty_of_pos hm)
          (fun i ↦ AddSemigroup.idemp hP (T i)))} := by
  let J := Finset.univ \ I; have hJ : J.Nonempty := sdiff_nonempty_of_ne_univ hIne
  refine ⟨hJ, ?_⟩
  let e := finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ AddSemigroup.idemp hP (T i))
  change finsetSum J hJ T ∈ stabIn S {e}; rw [mem_stabIn_iff]; rintro _ rfl
  rw [Set.mem_singleton_iff]
  have he_idem : e + e = e := (isIdempotentElem_finsetSum_idemp_charP hP hm T).eq
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have hsum : finsetSum J hJ T = e :=
      (finsetSum_congr hJ (univ_nonempty_of_pos hm) Finset.sdiff_empty fun i _ ↦ by simp).trans
        heq
    rw [hsum, he_idem]
  · have hsplit : e = finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + finsetSum J hJ T := by
      dsimp only [e]; rw [← heq, finsetSum_univ_sdiff hm hI hJ]
      congr 1
      · exact finsetSum_congr hI hI rfl fun i hi ↦ by simp [hi]
      · exact finsetSum_congr hJ hJ rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
    have he_split : e = finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
        finsetSum J hJ (fun i ↦ AddSemigroup.idemp hP (T i)) :=
      finsetSum_univ_sdiff hm hI hJ (fun i ↦ AddSemigroup.idemp hP (T i))
    have hI_idem : finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
        finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) =
        finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) := by
      have hId := AddSemigroup.isIdempotentElem_idemp hP (finsetSum I hI T)
      rwa [idemp_finsetSum hP I hI T] at hId
    have hIe : finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + e = e := by
      calc finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + e
          = (finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
              finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i))) +
              finsetSum J hJ (fun i ↦ AddSemigroup.idemp hP (T i)) := by rw [he_split, add_assoc]
        _ = e := by rw [hI_idem, ← he_split]
    calc finsetSum J hJ T + e
        = finsetSum J hJ T + (finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + e) := by
          rw [hIe]
      _ = (finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + finsetSum J hJ T) + e := by
          ac_rfl
      _ = e := by rw [← hsplit, he_idem]

/-- If $\prod_{i=0}^{m-1} (X^{T_i} - X^{e(T_i)}) = 0$ in $R[S]$ over a nontrivial commutative
ring $R$, then some nonempty subsum of $T$ stabilizes $e = \sum_{i=0}^{m-1} e(T_i)$. -/
theorem stabIn_inter_subsums_nonempty_of_prod_eq_zero {S R : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 0 < m) (T : Fin m → S)
    (hprod : finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (1 : R)) = 0) :
    ∃ I : Finset (Fin m), ∃ hI : I.Nonempty,
      finsetSum I hI T ∈ stabIn S {(finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ AddSemigroup.idemp hP (T i)))} := by
  classical
  let e := finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ AddSemigroup.idemp hP (T i))
  rw [finsetProd_single_sub_single hm T (fun i ↦ AddSemigroup.idemp hP (T i)) (fun _ ↦ 1)] at hprod
  have hcoeff := congrArg (fun x : AddMonoidAlgebra R S ↦ x.coeff e) hprod
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
    Finset.prod_const_one, mul_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hex : ∃ I : Finset (Fin m), I ≠ Finset.univ ∧
      finsetSum Finset.univ (univ_nonempty_of_pos hm)
        (fun i ↦ if i ∈ I then AddSemigroup.idemp hP (T i) else T i) = e := by
    by_contra! hnone
    have hsum : ∑ I : Finset (Fin m),
        Finsupp.single (finsetSum Finset.univ (univ_nonempty_of_pos hm)
          (fun i ↦ if i ∈ I then AddSemigroup.idemp hP (T i) else T i)) ((-1 : R) ^ I.card) e =
        (-1 : R) ^ m := by
      rw [Finset.sum_eq_single Finset.univ]
      · have h_eq : finsetSum Finset.univ (univ_nonempty_of_pos hm)
            (fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
              AddSemigroup.idemp hP (T i) else T i) = e :=
          finsetSum_congr _ _ rfl fun i _ ↦ by simp
        rw [h_eq, Finsupp.single_eq_same, Finset.card_univ, Fintype.card_fin]
      · intro I _ hIne
        exact Finsupp.single_eq_of_ne' (hnone I hIne)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at hcoeff
    have h1 : (1 : R) = 0 := by
      have hm2 := congrArg ((-1 : R) ^ m * ·) hcoeff
      rwa [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_zero] at hm2
    exact one_ne_zero h1
  obtain ⟨I, hIne, heq⟩ := hex
  obtain ⟨hJ, hmem⟩ := finsetSum_sdiff_mem_stabIn_of_ite_eq hP hm T hIne heq
  exact ⟨Finset.univ \ I, hJ, hmem⟩

end NilpotencyAndExpansion

section MainTheorem

private lemma mem_span_withOne_sub_idemp {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R]
    {A : Finset S} (hA : AddSubsemigroup.closure (A : Set S) = ⊤) (x : S) :
    ∃ c : ↥A → AddMonoidAlgebra R (Additive (WithOne (Multiplicative S))),
      withOneRingHom R S (AddMonoidAlgebra.single x (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP x) (1 : R)) =
        ∑ a : ↥A, c a * withOneRingHom R S (AddMonoidAlgebra.single a.1 (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP a.1) (1 : R)) := by
  classical
  let M := Additive (WithOne (Multiplicative S))
  let f : S → AddMonoidAlgebra R M := fun y ↦
    withOneRingHom R S (AddMonoidAlgebra.single y (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp hP y) (1 : R))
  have hx : x ∈ AddSubsemigroup.closure (A : Set S) := hA ▸ AddSubsemigroup.mem_top x
  change ∃ c : ↥A → AddMonoidAlgebra R M, f x = ∑ a : ↥A, c a * f a.1
  induction hx using AddSubsemigroup.closure_induction with
  | mem y hy =>
    refine ⟨fun a ↦ if a.1 = y then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · intro a _ hne
      have hne1 : a.1 ≠ y := fun h ↦ hne (Subtype.ext h)
      simp [hne1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | add y z _ _ ihy ihz =>
    obtain ⟨cy, hcy⟩ := ihy
    obtain ⟨cz, hcz⟩ := ihz
    have h2 : f (y + z) =
        AddMonoidAlgebra.single (withOneAddHom S z) (1 : R) * f y +
          AddMonoidAlgebra.single (withOneAddHom S (AddSemigroup.idemp hP y)) (1 : R) * f z := by
      have hmul := congrArg (withOneRingHom R S) (single_add_sub_idemp hP R y z)
      simpa only [f, map_add, map_mul, withOneRingHom_single] using hmul
    refine ⟨fun a ↦ AddMonoidAlgebra.single (withOneAddHom S z) (1 : R) * cy a +
        AddMonoidAlgebra.single (withOneAddHom S (AddSemigroup.idemp hP y)) (1 : R) * cz a, ?_⟩
    rw [h2, hcy, hcz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma nontrivial_of_prime_charP {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R]
    [CharP R p] : Nontrivial R :=
  ⟨⟨1, 0, fun h10 ↦ by
    have h1 := (CharP.cast_eq_zero_iff R p 1).mp (by simpa using h10)
    exact hp.ne_one (Nat.dvd_one.mp h1)⟩⟩

/-- **Main Prime-Characteristic Vanishing Theorem**: if $S$ is a finite commutative semigroup whose
exponent is a power of a prime $p$, and $R$ is a commutative unitary ring of characteristic $p$,
then for every sequence $T$ over $S$ of length $\ell \ge \Lambda(S)$,
$\prod_{i=0}^{\ell-1} (X^{T_i} - X^{e(T_i)}) = 0$ in $R[S]$ and some nonempty subsum of $T$
stabilizes $\sum_{i=0}^{\ell-1} e(T_i)$. -/
theorem charP_prod_sub_idemp_eq_zero {p : ℕ} (hp : p.Prime) {S : Type*} [AddCommSemigroup S]
    [Fintype S] (hP : Semigroup.IsPeriodic (Multiplicative S))
    (hexp : ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) (R : Type*) [CommRing R]
    [CharP R p] {ℓ : ℕ} (hℓ : genIdempComplexity S hP ≤ ℓ) (T : Fin ℓ → S) :
    let hpos : 0 < ℓ := lt_of_lt_of_le (one_le_genIdempComplexity S hP) hℓ
    finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
        (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (1 : R)) = 0 ∧
      ∃ I : Finset (Fin ℓ), ∃ hI : I.Nonempty,
        finsetSum I hI T ∈ stabIn S {(finsetSum Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
          (fun i ↦ AddSemigroup.idemp hP (T i)))} := by
  classical
  have hpos : 0 < ℓ := lt_of_lt_of_le (one_le_genIdempComplexity S hP) hℓ
  have hprod0 : finsetProd Finset.univ (univ_nonempty_of_pos hpos)
      (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (1 : R)) = 0 := by
    let M := Additive (WithOne (Multiplicative S))
    apply withOneRingHom_injective R S
    rw [map_zero, map_finsetProd, finsetProd_eq_prod]
    obtain ⟨A, hA_top, hA_card⟩ := exists_finset_closure_eq_top_genIdempComplexity S hP
    let f : S → AddMonoidAlgebra R M := fun y ↦
      withOneRingHom R S (AddMonoidAlgebra.single y (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP y) (1 : R))
    choose c hc using fun i : Fin ℓ ↦ mem_span_withOne_sub_idemp hP R hA_top (T i)
    have hprod_sum : (∏ i : Fin ℓ, f (T i)) =
        ∑ φ : Fin ℓ → ↥A, (∏ i : Fin ℓ, c i (φ i)) * ∏ i : Fin ℓ, f (φ i).1 := by
      calc (∏ i : Fin ℓ, f (T i))
          = ∏ i : Fin ℓ, ∑ a : ↥A, c i a * f a.1 := Finset.prod_congr rfl fun i _ ↦ hc i
        _ = ∑ φ : Fin ℓ → ↥A, ∏ i : Fin ℓ, (c i (φ i) * f (φ i).1) := Fintype.prod_sum _
        _ = ∑ φ : Fin ℓ → ↥A, (∏ i : Fin ℓ, c i (φ i)) * ∏ i : Fin ℓ, f (φ i).1 :=
            Finset.sum_congr rfl fun φ _ ↦ Finset.prod_mul_distrib
    change (∏ i : Fin ℓ, f (T i)) = 0; rw [hprod_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    let t : ↥A → ℕ := fun a ↦ (Finset.univ.filter (fun i : Fin ℓ ↦ φ i = a)).card
    have hfib : (∏ i : Fin ℓ, f (φ i).1) = ∏ a : ↥A, f a.1 ^ t a := by
      rw [← Finset.prod_fiberwise' Finset.univ φ (fun a : ↥A ↦ f a.1)]
      exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_const _
    have hsum_t : ∑ a : ↥A, t a = ℓ := by
      simpa [t] using (Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
        (t := (Finset.univ : Finset ↥A)) fun i _ ↦ Finset.mem_univ (φ i)).symm
    have hex_ge : ∃ b : ↥A, (AddSemigroup.idempExp hP b.1 : ℕ) ≤ t b := by
      by_contra! hlt
      have hsum_le : ∑ a : ↥A, t a ≤ ∑ a : ↥A, ((AddSemigroup.idempExp hP a.1 : ℕ) - 1) :=
        Finset.sum_le_sum fun a _ ↦ by
          have := hlt a; have := (AddSemigroup.idempExp hP a.1).pos; omega
      have hsum_A : ∑ a : ↥A, ((AddSemigroup.idempExp hP a.1 : ℕ) - 1) =
          ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1) :=
        Finset.sum_coe_sort A (fun a ↦ ((AddSemigroup.idempExp hP a : ℕ) - 1))
      omega
    obtain ⟨b, hb⟩ := hex_ge; obtain ⟨texp, htexp⟩ := hexp
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp
      (htexp ▸ AddSemigroup.monogenicPeriod_dvd_exponent hP b.1)
    have hpow0 : f b.1 ^ (AddSemigroup.idempExp hP b.1 : ℕ) = 0 := by
      have hzero := congrArg (withOneRingHom R S)
        (finsetProd_const_sub_idemp_eq_zero_of_isPeriodic hP hp R b.1 ⟨s, hs⟩)
      simpa only [f, map_zero, map_finsetProd, finsetProd_eq_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] using hzero
    have hpow_t : f b.1 ^ t b = 0 := by rw [← Nat.add_sub_of_le hb, pow_add, hpow0, zero_mul]
    rw [hfib, Finset.prod_eq_zero (Finset.mem_univ b) hpow_t, mul_zero]
  have : Nontrivial R := nontrivial_of_prime_charP hp R
  exact ⟨hprod0, stabIn_inter_subsums_nonempty_of_prod_eq_zero hP hpos T hprod0⟩

/-- **Main Prime-Characteristic Bound**: if $S$ is a finite commutative semigroup whose exponent is
a power of a prime $p$, and $R$ is a commutative unitary ring of characteristic $p$, then
$d(S, R) \le \Lambda(S) - 1$ (in $\mathbb{N}\infty$ and $\mathbb{N}$, with $d(S, R) < \infty$). -/
theorem charP_algZeroSumConst_le_genIdempComplexity_sub_one {p : ℕ} (hp : p.Prime) {S : Type*}
    [AddCommSemigroup S] [Fintype S] (hP : Semigroup.IsPeriodic (Multiplicative S))
    (hexp : ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) (R : Type*) [CommRing R]
    [CharP R p] :
    enatAlgZeroSumConst S R hP ≤ ((genIdempComplexity S hP - 1 : ℕ) : ℕ∞) ∧
      algZeroSumConst S R hP ≤ genIdempComplexity S hP - 1 ∧
      enatAlgZeroSumConst S R hP < ⊤ := by
  have : Nontrivial R := nontrivial_of_prime_charP hp R
  have hle : enatAlgZeroSumConst S R hP ≤ ((genIdempComplexity S hP - 1 : ℕ) : ℕ∞) := by
    rw [enatAlgZeroSumConst_le_iff]
    intro T hT
    have hge : genIdempComplexity S hP ≤ (genIdempComplexity S hP - 1) + 1 := by
      have := one_le_genIdempComplexity S hP; omega
    exact hT (fun _ ↦ ⟨1, one_ne_zero⟩)
      (charP_prod_sub_idemp_eq_zero hp hP hexp R hge T).1
  refine ⟨hle, ?_, lt_of_le_of_lt hle (ENat.natCast_lt_top _)⟩
  rw [algZeroSumConst_def]
  exact ENat.toNat_le_of_le_natCast hle

end MainTheorem

section PropUsing

/-- If $R$ is an integral domain and $\mathrm{St}(e) \cap \Sigma(T) = \emptyset$ where
$e = \sum_{i=0}^{m-1} e(T_i)$, then the coefficient of $e$ in
$\prod_{i=0}^{m-1} (X^{T_i} - a_i X^{e(T_i)})$ is nonzero (and hence the product is nonzero)
for all $a_0, \dots, a_{m-1} \in R \setminus \{0\}$. -/
theorem coeff_prod_sub_idemp_ne_zero_of_disjoint {S R : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 0 < m) (T : Fin m → S) (a : Fin m → {r : R // r ≠ 0})
    (hdisj : ∀ I : Finset (Fin m), ∀ hI : I.Nonempty,
      finsetSum I hI T ∉ stabIn S {(finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ AddSemigroup.idemp hP (T i)))}) :
    let e := finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i ↦ AddSemigroup.idemp hP (T i))
    let f := finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (a i).1)
    f.coeff e ≠ 0 ∧ f ≠ 0 := by
  classical
  intro e f
  have hcoeff : f.coeff e = (-1 : R) ^ m * ∏ i : Fin m, (a i).1 := by
    dsimp only [f]
    rw [finsetProd_single_sub_single hm T (fun i ↦ AddSemigroup.idemp hP (T i))
      (fun i ↦ (a i).1), AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      Finset.sum_eq_single Finset.univ]
    · have heq : finsetSum Finset.univ (univ_nonempty_of_pos hm)
          (fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
            AddSemigroup.idemp hP (T i) else T i) = e :=
        finsetSum_congr _ _ rfl fun i _ ↦ by simp
      rw [AddMonoidAlgebra.coeff_single, heq, Finsupp.single_eq_same, Finset.card_univ,
        Fintype.card_fin]
    · intro I _ hIne; rw [AddMonoidAlgebra.coeff_single]; apply Finsupp.single_eq_of_ne'
      intro heq; obtain ⟨hJ, hmem⟩ := finsetSum_sdiff_mem_stabIn_of_ite_eq hP hm T hIne heq
      exact hdisj (Finset.univ \ I) hJ hmem
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hne0 : f.coeff e ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (a i).2)
  exact ⟨hne0, fun hf0 ↦ hne0 (by simp [hf0])⟩

end PropUsing

section ErdosBurgessBound

/-- **Erdős–Burgess vs. Algebraic Zero-Sum (Sequence Form)**: over any nontrivial commutative
ring $R$, if every idempotent $e$ in a periodic commutative semigroup $S$ satisfies
$\mathrm{St}(e) \subseteq E(S)$, then every idempotent-sum-free sequence over $S$ is
algebraically zero-sum-free over $R$. -/
theorem isAlgZeroSumFree_of_isIdempotentSumFree {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] [Nontrivial R]
    (hSt : ∀ e : S, IsIdempotentElem (Multiplicative.ofAdd e) →
      stabIn S {e} ⊆ {x : S | IsIdempotentElem (Multiplicative.ofAdd x)})
    {n : ℕ} (hn : 0 < n) {T : Fin n → S} (hT : IsIdempotentSumFree T) :
    IsAlgZeroSumFree R hP hn T := by
  classical
  intro a hprod
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hn) T
  let e := finsetSum Finset.univ (univ_nonempty_of_pos hn) (fun i ↦ AddSemigroup.idemp hP (T i))
  let r : Fin n → ℕ+ := fun k ↦ ⟨2 * (AddSemigroup.idempExp hP (T k) : ℕ) - 1,
    by have := (AddSemigroup.idempExp hP (T k)).pos; omega⟩
  have hid_eq : ∀ k : Fin n,
      AddSemigroup.idemp hP (T k) = T k + AddSemigroup.posNsmul (r k) (T k) := fun k ↦ by
    have h1r : (1 : ℕ+) + r k = AddSemigroup.idempExp hP (T k) + AddSemigroup.idempExp hP (T k) :=
      PNat.eq (by
        change 1 + (2 * (AddSemigroup.idempExp hP (T k) : ℕ) - 1) =
          (AddSemigroup.idempExp hP (T k) : ℕ) + (AddSemigroup.idempExp hP (T k) : ℕ)
        have := (AddSemigroup.idempExp hP (T k)).pos; omega)
    rw [← AddSemigroup.idemp_add_self hP (T k), AddSemigroup.idemp_def,
      ← AddSemigroup.posNsmul_add, ← h1r, AddSemigroup.posNsmul_add, AddSemigroup.posNsmul_one]
  rw [finsetProd_single_sub_single hn T (fun i ↦ AddSemigroup.idemp hP (T i))
    (fun i ↦ (a i).1)] at hprod
  have hcoeff := congrArg (fun x : AddMonoidAlgebra R S ↦ x.coeff s) hprod
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hneq : ∀ I : Finset (Fin n), I ≠ ∅ →
      finsetSum Finset.univ (univ_nonempty_of_pos hn)
        (fun i ↦ if i ∈ I then AddSemigroup.idemp hP (T i) else T i) ≠ s := by
    intro I hIne heq
    have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIne
    let Δ := finsetSum Finset.univ (univ_nonempty_of_pos hn)
      (fun k ↦ if k ∈ I then AddSemigroup.idemp hP (T k) else AddSemigroup.posNsmul (r k) (T k))
    have hLHS : finsetSum Finset.univ (univ_nonempty_of_pos hn)
        (fun k ↦ if k ∈ I then AddSemigroup.idemp hP (T k) else T k) + Δ = e := by
      rw [← finsetSum_add]
      refine finsetSum_congr _ _ rfl fun k _ ↦ ?_
      by_cases hk : k ∈ I <;> simp [hk, AddSemigroup.idemp_add_self, (hid_eq k).symm]
    have hRHS : s + Δ = finsetSum I hI T + e := by
      by_cases hIu : I = Finset.univ
      · rw [show Δ = e from finsetSum_congr _ _ rfl fun k _ ↦ by simp [hIu],
          show s = finsetSum I hI T from finsetSum_congr _ _ hIu.symm fun _ _ ↦ rfl]
      · let J := Finset.univ \ I; have hJ : J.Nonempty := sdiff_nonempty_of_ne_univ hIu
        have hs_split : s = finsetSum I hI T + finsetSum J hJ T := finsetSum_univ_sdiff hn hI hJ T
        have hΔ_split : Δ = finsetSum I hI (fun k ↦ AddSemigroup.idemp hP (T k)) +
            finsetSum J hJ (fun k ↦ AddSemigroup.posNsmul (r k) (T k)) := by
          rw [show Δ = finsetSum Finset.univ (univ_nonempty_of_pos hn) _ from rfl,
            finsetSum_univ_sdiff hn hI hJ]
          congr 1
          · exact finsetSum_congr hI hI rfl fun k hk ↦ by simp [hk]
          · exact finsetSum_congr hJ hJ rfl fun k hk ↦ by simp [(Finset.mem_sdiff.mp hk).2]
        have he_split : e = finsetSum I hI (fun k ↦ AddSemigroup.idemp hP (T k)) +
            finsetSum J hJ (fun k ↦ AddSemigroup.idemp hP (T k)) :=
          finsetSum_univ_sdiff hn hI hJ (fun k ↦ AddSemigroup.idemp hP (T k))
        have hJ_eq : finsetSum J hJ T + finsetSum J hJ (fun k ↦ AddSemigroup.posNsmul (r k) (T k)) =
            finsetSum J hJ (fun k ↦ AddSemigroup.idemp hP (T k)) := by
          rw [← finsetSum_add]; exact finsetSum_congr hJ hJ rfl fun k _ ↦ (hid_eq k).symm
        calc s + Δ
            = finsetSum I hI T + (finsetSum I hI (fun k ↦ AddSemigroup.idemp hP (T k)) +
                (finsetSum J hJ T + finsetSum J hJ (fun k ↦ AddSemigroup.posNsmul (r k) (T k)))) :=
              by rw [hs_split, hΔ_split]; ac_rfl
          _ = finsetSum I hI T + e := by rw [hJ_eq, ← he_split]
    have hstab : finsetSum I hI T ∈ stabIn S {e} := by
      rw [mem_stabIn_iff]; rintro _ rfl; rw [Set.mem_singleton_iff, ← hRHS, ← heq, hLHS]
    exact hT I hI (hSt e (isIdempotentElem_finsetSum_idemp_charP hP hn T) hstab)
  rw [Finset.sum_eq_single ∅] at hcoeff
  · have hs0 : finsetSum Finset.univ (univ_nonempty_of_pos hn)
        (fun i ↦ if i ∈ (∅ : Finset (Fin n)) then AddSemigroup.idemp hP (T i) else T i) = s :=
      finsetSum_congr _ _ rfl fun _ _ ↦ by simp
    rw [hs0, Finsupp.single_eq_same, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
      at hcoeff
    exact one_ne_zero hcoeff
  · exact fun I _ hIne ↦ Finsupp.single_eq_of_ne' (hneq I hIne)
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- **Erdős–Burgess vs. Algebraic Zero-Sum Bound**: for every periodic commutative semigroup $S$
and every commutative unitary ring $R$, if $\mathrm{St}(e) \subseteq E(S)$ for every idempotent
$e \in E(S)$, then $I(S) \le d(S, R) + 1$. -/
theorem erdosBurgessConstant_le_enatAlgZeroSumConst_add_one (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R]
    (hSt : ∀ e : S, IsIdempotentElem (Multiplicative.ofAdd e) →
      stabIn S {e} ⊆ {x : S | IsIdempotentElem (Multiplicative.ofAdd x)}) :
    erdosBurgessConstant S ≤ enatAlgZeroSumConst S R hP + 1 := by
  by_cases hEmpty : IsEmpty S
  · rw [erdosBurgessConstant_def]
    calc erdosBurgessConstant S
        ≤ (1 : ℕ∞) := sInf_le ⟨1, rfl, Nat.zero_lt_one, fun T _ ↦ IsEmpty.false (T 0)⟩
      _ ≤ enatAlgZeroSumConst S R hP + 1 := by rw [enatAlgZeroSumConst_eq_zero_of_isEmpty, zero_add]
  · rw [not_isEmpty_iff] at hEmpty
    rcases subsingleton_or_nontrivial R with hSub | hNontriv
    · have htop : enatAlgZeroSumConst S R hP = ⊤ := by
        rw [ENat.eq_top_iff_forall_ge]; intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact zero_le
        · obtain ⟨x₀⟩ := hEmpty
          exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := fun _ : Fin n ↦ x₀) (hn := hn)
            fun a _ ↦ (a ⟨0, hn⟩).2 (Subsingleton.elim _ 0)
      rw [htop, top_add]; exact le_top
    · by_cases htop : enatAlgZeroSumConst S R hP = ⊤
      · rw [htop, top_add]; exact le_top
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
        have hle : enatAlgZeroSumConst S R hP ≤ (d : ℕ∞) := hd.symm.le
        rw [enatAlgZeroSumConst_le_iff] at hle
        rw [← hd, erdosBurgessConstant_def]
        exact sInf_le ⟨d + 1, rfl, Nat.succ_pos d, fun T hT ↦
          hle T (isAlgZeroSumFree_of_isIdempotentSumFree hP R hSt (Nat.succ_pos d) hT)⟩

end ErdosBurgessBound

private lemma idempExp_addEquiv_le {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (hPS : Semigroup.IsPeriodic (Multiplicative S))
    (hPT : Semigroup.IsPeriodic (Multiplicative T)) (e : S ≃+ T) (x : S) :
    AddSemigroup.idempExp hPT (e x) ≤ AddSemigroup.idempExp hPS x := by
  let φ : Multiplicative S →ₙ* Multiplicative T := ⟨fun z ↦
    Multiplicative.ofAdd (e (Multiplicative.toAdd z)), fun _ _ ↦ congrArg _ (map_add e _ _)⟩
  refine AddSemigroup.idempExp_le_of_isIdempotentElem_ppow hPT ?_
  rw [show Multiplicative.ofAdd (e x) = φ (Multiplicative.ofAdd x) from rfl, ← Semigroup.map_ppow,
    isIdempotentElem_iff, ← map_mul, (AddSemigroup.isIdempotentElem_ppow_idempExp hPS x).eq]

private lemma idempExp_addEquiv {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    (hPS : Semigroup.IsPeriodic (Multiplicative S))
    (hPT : Semigroup.IsPeriodic (Multiplicative T)) (e : S ≃+ T) (x : S) :
    AddSemigroup.idempExp hPT (e x) = AddSemigroup.idempExp hPS x :=
  le_antisymm (idempExp_addEquiv_le hPS hPT e x) (by
    simpa [e.symm_apply_apply] using idempExp_addEquiv_le hPT hPS e.symm (e x))

private lemma closure_map_addEquiv {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
    (e : S ≃+ T) {A : Finset S} (hA : AddSubsemigroup.closure (A : Set S) = ⊤) :
    AddSubsemigroup.closure ((A.map e.toEmbedding : Finset T) : Set T) = ⊤ := by
  rw [eq_top_iff]; intro y _
  suffices hmem : ∀ x : S, x ∈ AddSubsemigroup.closure (A : Set S) →
      e x ∈ AddSubsemigroup.closure ((A.map e.toEmbedding : Finset T) : Set T) by
    simpa using hmem (e.symm y) (hA ▸ AddSubsemigroup.mem_top _)
  intro x hx; induction hx using AddSubsemigroup.closure_induction with
  | mem u hu =>
    exact AddSubsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hu))
  | add u v _ _ ihu ihv => rw [map_add]; exact AddSubsemigroup.add_mem _ ihu ihv

/-- Additive equivalences preserve the generating idempotent complexity invariant
$\Lambda(S) = \min_A \bigl(1 + \sum_{a \in A} (\rho(a) - 1)\bigr)$. -/
theorem genIdempComplexity_congr {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)} (e : S ≃+ T) :
    genIdempComplexity S hPS = genIdempComplexity T hPT := by
  have hset :
      {n : ℕ | ∃ A : Finset S, AddSubsemigroup.closure (A : Set S) = ⊤ ∧
        n = 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hPS a : ℕ) - 1)} =
      {n : ℕ | ∃ B : Finset T, AddSubsemigroup.closure (B : Set T) = ⊤ ∧
        n = 1 + ∑ b ∈ B, ((AddSemigroup.idempExp hPT b : ℕ) - 1)} := by
    ext n; refine ⟨fun ⟨A, hA, h⟩ ↦ ⟨A.map e.toEmbedding, closure_map_addEquiv e hA, ?_⟩,
      fun ⟨B, hB, h⟩ ↦ ⟨B.map e.symm.toEmbedding, closure_map_addEquiv e.symm hB, ?_⟩⟩
    · rw [h, Finset.sum_map]; exact congrArg (1 + ·) (Finset.sum_congr rfl fun a _ ↦
        congrArg (· - 1) (congrArg PNat.val (idempExp_addEquiv hPS hPT e a)).symm)
    · rw [h, Finset.sum_map]; exact congrArg (1 + ·) (Finset.sum_congr rfl fun b _ ↦
        congrArg (· - 1) (congrArg PNat.val (idempExp_addEquiv hPT hPS e.symm b)).symm)
  rw [genIdempComplexity_def, genIdempComplexity_def, hset]

section GroupComplexity
open AddCommGroup

private lemma list_sum_map_sub_one_eq_fin_sum : ∀ (l : List ℕ),
    (l.map (· - 1)).sum = ∑ i : Fin l.length, (l[i] - 1)
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_sum_map_sub_one_eq_fin_sum rest]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) ↦ (a :: rest)[i] - 1).symm

private lemma nsmul_mem_closure_of_pos {M : Type*} [AddCommMonoid M]
    {A : Set M} {a : M} (ha : a ∈ AddSubsemigroup.closure A) {k : ℕ} (hk : 0 < k) :
    k • a ∈ AddSubsemigroup.closure A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => simpa using ha
  | succ m ih => rw [succ_nsmul]; exact AddSubsemigroup.add_mem _ (ih (Nat.succ_pos m)) ha

private lemma sum_mem_closure_of_nonempty {ι M : Type*} [AddCommMonoid M] (W : AddSubsemigroup M)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ W) :
    ∑ i ∈ s, f i ∈ W := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact W.add_mem (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma sum_image_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (f : ι → α) (g : α → ℕ) :
    ∑ x ∈ s.image f, g x ≤ ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]; omega
    · rw [Finset.sum_insert hmem]; omega

private lemma sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (g : α → ℕ) :
    ∑ x ∈ insert a s, g x ≤ g a + ∑ x ∈ s, g x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; omega
  · rw [Finset.sum_insert ha]

private lemma addOrderOf_pi_single_one {r : ℕ} (d : Fin r → ℕ) (hd_pos : ∀ i, 0 < d i)
    (i : Fin r) : addOrderOf (Pi.single i (1 : ZMod (d i)) : ∀ j : Fin r, ZMod (d j)) = d i := by
  have : NeZero (d i) := ⟨(hd_pos i).ne'⟩
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (funext fun j ↦ ?_))
    ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
  · by_cases hij : j = i
    · subst hij; simp [nsmul_eq_mul]
    · simp [hij]
  · simpa [nsmul_eq_mul] using congrFun
      (addOrderOf_nsmul_eq_zero (Pi.single i (1 : ZMod (d i)) : ∀ j : Fin r, ZMod (d j))) i

private lemma pi_zmod_closure_single_eq_top {r : ℕ} (hr : 0 < r) (d : Fin r → ℕ)
    (hd_pos : ∀ i, 0 < d i) :
    AddSubsemigroup.closure ((Finset.univ.image (fun i : Fin r ↦ (Pi.single i (1 : ZMod (d i)) :
      ∀ j : Fin r, ZMod (d j))) : Finset (∀ j : Fin r, ZMod (d j))) :
        Set (∀ j : Fin r, ZMod (d j))) = ⊤ := by
  let H := ∀ j : Fin r, ZMod (d j); let gen : Fin r → H := fun i ↦ Pi.single i (1 : ZMod (d i))
  rw [eq_top_iff]; intro x _
  let c : Fin r → ℕ := fun i ↦ if (x i).val = 0 then d i else (x i).val
  have hc_cast (i : Fin r) : (c i : ZMod (d i)) = x i := by
    have : NeZero (d i) := ⟨(hd_pos i).ne'⟩; dsimp only [c]; split_ifs with h0
    · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (x i), h0, Nat.cast_zero]
    · exact ZMod.natCast_zmod_val (x i)
  have hx_eq : x = ∑ i : Fin r, c i • gen i := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply]; dsimp only [gen]; rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, hc_cast]
    · intro i _ hij; rw [Pi.smul_apply]; dsimp only [gen]
      rw [Pi.single_eq_of_ne hij.symm, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hx_eq]; exact sum_mem_closure_of_nonempty _ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ _ fun i _ ↦
    nsmul_mem_closure_of_pos (AddSubsemigroup.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) (by
        dsimp only [c]; split_ifs with h0 <;> [exact hd_pos i; exact Nat.pos_of_ne_zero h0])

/-- For every finite abelian group $G$, $\Lambda(G) \le d^*(G) + 1$
(`AddCommGroup.invariantFactorDavenportBound G`). -/
theorem genIdempComplexity_le_invariantFactorDavenportBound
    (G : Type*) [AddCommGroup G] [Finite G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) :
    genIdempComplexity G hP ≤ invariantFactorDavenportBound G := by
  classical
  by_cases hSub : Subsingleton G
  · rw [invariantFactorDavenportBound_eq_one_iff.mpr hSub]
    refine (genIdempComplexity_le_of_closure_eq_top hP (A := {0}) ?_).trans
      (by simp [AddSemigroup.idempExp_eq_addOrderOf])
    rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]
    exact AddSubsemigroup.subset_closure (by simp)
  · have hne : invariantFactors G ≠ [] := mt invariantFactors_eq_nil_iff.mp hSub
    have hd_pos (i : Fin (invariantFactors G).length) : 0 < (invariantFactors G)[i] :=
      (isInvariantFactorChain_invariantFactors G).pos (List.getElem_mem i.2)
    obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
    let H := ∀ i : Fin (invariantFactors G).length, ZMod (invariantFactors G)[i]
    have : Finite (Multiplicative H) := Finite.of_equiv G (e.toEquiv.trans Multiplicative.ofAdd)
    have hPH : Semigroup.IsPeriodic (Multiplicative H) := Semigroup.IsPeriodic.of_finite _
    rw [genIdempComplexity_congr (hPT := hPH) e]
    let gen : Fin (invariantFactors G).length → H :=
      fun i ↦ Pi.single i (1 : ZMod (invariantFactors G)[i])
    have hle := genIdempComplexity_le_of_closure_eq_top hPH
      (pi_zmod_closure_single_eq_top (List.length_pos_iff.mpr hne) _ hd_pos)
    have hsum : ∑ x ∈ Finset.univ.image gen, ((AddSemigroup.idempExp hPH x : ℕ) - 1) ≤
        ∑ i : Fin (invariantFactors G).length, ((invariantFactors G)[i] - 1) :=
      (sum_image_le Finset.univ gen _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [gen]; rw [AddSemigroup.idempExp_eq_addOrderOf,
          addOrderOf_pi_single_one (fun j ↦ (invariantFactors G)[j]) hd_pos i])
    dsimp only [gen] at hsum
    rw [invariantFactorDavenportBound_def, list_sum_map_sub_one_eq_fin_sum]; omega

private lemma exists_coprime_mul_of_not_prime_pow {n : ℕ} (hn1 : 1 < n)
    (hnot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, n ≠ p ^ k) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ Nat.Coprime a b ∧ n = a * b := by
  let p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
  let a := p ^ n.factorization p; let b := n / a
  have ha_mul_b : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ha_gt : 1 < a := lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.dvd_ordProj_of_dvd (by omega) hp (Nat.minFac_dvd n)))
  have hb_ne1 : b ≠ 1 := fun hb1 ↦ by
    rw [hb1, mul_one] at ha_mul_b; exact hnot p hp (n.factorization p) ha_mul_b.symm
  exact ⟨a, b, ha_gt, lt_of_le_of_ne (Nat.div_pos (Nat.ordProj_le p (by omega)) (pow_pos hp.pos _))
    hb_ne1.symm, (Nat.coprime_ordCompl hp (by omega)).pow_left _, ha_mul_b.symm⟩

private lemma exists_pos_bezout_nat {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    ∃ u v k : ℕ, 0 < u ∧ 0 < v ∧ u * b + v * a = k * (a * b) + 1 := by
  let x₀ : ℤ := Nat.gcdB a b; let y₀ : ℤ := Nat.gcdA a b
  have hbez : (a : ℤ) * y₀ + (b : ℤ) * x₀ = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  let m₁ : ℕ := x₀.natAbs + 1; let m₂ : ℕ := y₀.natAbs + 1
  have hpos : ∀ {z : ℤ} {c : ℕ}, 1 < c → 0 < z + ((z.natAbs + 1 : ℕ) : ℤ) * c := fun {z c} hc ↦ by
    have := neg_le_abs z; rw [← Int.natCast_natAbs] at this
    nlinarith [show (1 : ℤ) ≤ c by omega, show (z.natAbs : ℤ) < (z.natAbs + 1 : ℕ) by omega]
  have hx_pos := hpos (z := x₀) ha; have hy_pos := hpos (z := y₀) hb
  refine ⟨(x₀ + (m₁ : ℤ) * a).toNat, (y₀ + (m₂ : ℤ) * b).toNat, m₁ + m₂,
    Int.lt_toNat.mpr hx_pos, Int.lt_toNat.mpr hy_pos, Nat.cast_injective (R := ℤ) ?_⟩
  push_cast; rw [Int.toNat_of_nonneg hx_pos.le, Int.toNat_of_nonneg hy_pos.le]
  linear_combination hbez

private lemma genIdempComplexity_lt_invariantFactorDavenportBound_of_not_isAddPGroup
    (G : Type*) [AddCommGroup G] [Finite G]
    (hP : Semigroup.IsPeriodic (Multiplicative G))
    (hnot : ¬ ∃ p : ℕ, p.Prime ∧ IsAddPGroup p G) :
    genIdempComplexity G hP < invariantFactorDavenportBound G := by
  classical
  have hne : invariantFactors G ≠ [] := mt invariantFactors_eq_nil_iff.mp fun _ ↦
    hnot ⟨2, Nat.prime_two, IsAddPGroup.of_subsingleton 2 G⟩
  have hd := isInvariantFactorChain_invariantFactors G
  have hd_pos (i : Fin (invariantFactors G).length) : 0 < (invariantFactors G)[i] :=
    hd.pos (List.getElem_mem i.2)
  let ilast : Fin (invariantFactors G).length :=
    ⟨(invariantFactors G).length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one⟩
  have hn_eq : (invariantFactors G)[ilast] = AddMonoid.exponent G := by
    rw [Fin.getElem_fin, ← List.getLast_eq_getElem hne]
    exact getLast_invariantFactors_eq_exponent hne
  obtain ⟨a, b, ha1, hb1, hcop, hab⟩ := exists_coprime_mul_of_not_prime_pow
    (hd.one_lt (List.getElem_mem ilast.2)) fun p hp k heq ↦
      hnot ⟨p, hp, IsAddPGroup.of_exponent_dvd_pow (n := k) (hn_eq ▸ heq ▸ dvd_rfl)⟩
  have hab' : (invariantFactors G)[ilast] = a * b := by rw [Fin.getElem_fin]; exact hab
  obtain ⟨u, v, k, hu_pos, hv_pos, huv⟩ := exists_pos_bezout_nat ha1 hb1 hcop
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  let H := ∀ i : Fin (invariantFactors G).length, ZMod (invariantFactors G)[i]
  have : Finite (Multiplicative H) := Finite.of_equiv G (e.toEquiv.trans Multiplicative.ofAdd)
  have hPH : Semigroup.IsPeriodic (Multiplicative H) := Semigroup.IsPeriodic.of_finite _
  rw [genIdempComplexity_congr (hPT := hPH) e]
  let gen : Fin (invariantFactors G).length → H :=
    fun i ↦ Pi.single i (1 : ZMod (invariantFactors G)[i])
  let g₁ : H := b • gen ilast; let g₂ : H := a • gen ilast
  let initIdx : Finset (Fin (invariantFactors G).length) := Finset.univ.erase ilast
  let A' : Finset H := insert g₁ (insert g₂ (initIdx.image gen))
  have hgen_last : gen ilast ∈ AddSubsemigroup.closure (A' : Set H) := by
    have hsum_last : u • g₁ + v • g₂ = gen ilast := by
      have h0 := addOrderOf_nsmul_eq_zero
        (Pi.single ilast (1 : ZMod (invariantFactors G)[ilast]) : H)
      rw [addOrderOf_pi_single_one (fun j ↦ (invariantFactors G)[j]) hd_pos ilast] at h0
      dsimp only [g₁, g₂, gen]
      rw [← mul_nsmul', ← mul_nsmul', ← add_nsmul, huv, ← hab', add_nsmul, mul_nsmul', h0,
        smul_zero, zero_add, one_nsmul]
    rw [← hsum_last]; exact AddSubsemigroup.add_mem _
      (nsmul_mem_closure_of_pos (AddSubsemigroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) hu_pos)
      (nsmul_mem_closure_of_pos (AddSubsemigroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) hv_pos)
  have hcl_A' : AddSubsemigroup.closure (A' : Set H) = ⊤ := by
    rw [eq_top_iff, ← pi_zmod_closure_single_eq_top (List.length_pos_iff.mpr hne)
      (fun i ↦ (invariantFactors G)[i]) hd_pos, AddSubsemigroup.closure_le]
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    by_cases hi : i = ilast
    · subst hi; exact hgen_last
    · exact AddSubsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))))
  let w : H → ℕ := fun x ↦ (AddSemigroup.idempExp hPH x : ℕ) - 1
  have hord_smul (c : ℕ) (hc : c ≠ 0) (hcdvd : c ∣ a * b) : w (c • gen ilast) = a * b / c - 1 := by
    dsimp only [w]; rw [AddSemigroup.idempExp_eq_addOrderOf, addOrderOf_nsmul' (gen ilast) hc]
    dsimp only [gen]
    rw [addOrderOf_pi_single_one (fun j ↦ (invariantFactors G)[j]) hd_pos ilast, hab',
      Nat.gcd_eq_right hcdvd]
  have hle_sum :
      ∑ x ∈ A', w x ≤ (a - 1) + (b - 1) + ∑ i ∈ initIdx, ((invariantFactors G)[i] - 1) := by
    have h1 := sum_insert_le g₁ (insert g₂ (initIdx.image gen)) w
    have h2 := sum_insert_le g₂ (initIdx.image gen) w
    have h3 : ∑ x ∈ initIdx.image gen, w x ≤ ∑ i ∈ initIdx, ((invariantFactors G)[i] - 1) :=
      (sum_image_le initIdx gen w).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w, gen]; rw [AddSemigroup.idempExp_eq_addOrderOf,
          addOrderOf_pi_single_one (fun j ↦ (invariantFactors G)[j]) hd_pos i])
    have hord₁ : w g₁ = a - 1 := (hord_smul b (by omega) (dvd_mul_left b a)).trans
      (by rw [Nat.mul_div_left a (by omega : 0 < b)])
    have hord₂ : w g₂ = b - 1 := (hord_smul a (by omega) (dvd_mul_right a b)).trans
      (by rw [Nat.mul_div_right b (by omega : 0 < a)])
    rw [hord₁] at h1; rw [hord₂] at h2; dsimp only [A']; omega
  have hlt_ab : (a - 1) + (b - 1) < a * b - 1 := by
    nlinarith [Nat.mul_pos (by omega : 0 < a - 1) (by omega : 0 < b - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ a * b)]
  rw [invariantFactorDavenportBound_def, list_sum_map_sub_one_eq_fin_sum,
    ← Finset.add_sum_erase Finset.univ (fun i : Fin (invariantFactors G).length ↦
      (invariantFactors G)[i] - 1) (Finset.mem_univ ilast), hab']
  have hlt := genIdempComplexity_le_of_closure_eq_top hPH hcl_A'
  dsimp only [initIdx, w] at hle_sum; omega

/-- **Group complexity equality characterization**: for every finite abelian group $G$,
$\Lambda(G) = d^*(G) + 1$ (`AddCommGroup.invariantFactorDavenportBound G`) if and only if $G$ is a
finite abelian $p$-group for some prime $p$. -/
theorem genIdempComplexity_eq_invariantFactorDavenportBound_iff
    (G : Type*) [AddCommGroup G] [Finite G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) :
    genIdempComplexity G hP = invariantFactorDavenportBound G ↔
      ∃ p : ℕ, p.Prime ∧ IsAddPGroup p G := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦
      (genIdempComplexity_lt_invariantFactorDavenportBound_of_not_isAddPGroup G hP hnot).ne heq,
    fun ⟨p, hp, hG⟩ ↦ ?_⟩
  let _ : Fintype G := Fintype.ofFinite G; have : Fact p.Prime := ⟨hp⟩
  have hexp : ∃ t : ℕ, (AddSemigroup.exponent G hP : ℕ) = p ^ t := by
    rw [AddSemigroup.exponent_eq_addMonoid_exponent]; exact isAddPGroup_iff_exponent_eq_pow.mp hG
  have hle := (charP_algZeroSumConst_le_genIdempComplexity_sub_one hp hP hexp
    (ZMod p)).2.1
  rw [algZeroSumConst_eq_addCommGroup,
    IsAddPGroup.algZeroSumConst_zmod_eq_invariantFactorDavenportBound_sub_one hp hG] at hle
  have := genIdempComplexity_le_invariantFactorDavenportBound G hP
  have := one_le_genIdempComplexity G hP; omega

end GroupComplexity

end Papers.arxiv_2509_18724

end
