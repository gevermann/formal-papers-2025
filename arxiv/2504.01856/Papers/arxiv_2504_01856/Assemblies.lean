module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01856.AjtaiLinial
public import Papers.arxiv_2504_01856.Defs
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Player Assemblies and Oblivious Assembly Transformations

This module formalizes the assembly abstraction and its single-round primitives from Section 5
(`sections/constructions.tex`) of Chattopadhyay–Gurumukhani–Ringach–Servedio (`arXiv:2504.01856`):
* `(b, n, s)`-assemblies over `ℓ` players (`Assembly`, `Assembly.badSets`, `Assembly.IsGood`,
  `Assembly.singleton`);
* the three oblivious assembly transformations (`lem: assembly transformations`): Grouping
  (`Assembly.group`, `assembly_grouping`), Splitting (`Assembly.split`, `assembly_splitting`,
  `assembly_splitting_div`), and Feige's Lightest Bin (`Assembly.lightestBin`,
  `assembly_lightest_bin`, together with the concrete divisibility witness
  `lightest_bin_non_pow_two_counterexample`);
* the 1-round resilient coin-flipping step on an assembly (`Assembly.resilientCoinFlip`,
  `assembly_resilient_coin_flip`, i.e., `lem: resilient function`) backed by the unconditional
  Ajtai–Linial theorem in `AjtaiLinial.lean`;
* the multi-round adaptive failure-probability union bound (`multiround_adaptive_failure_bound`)
  used to compose oblivious assembly steps in `Constructions.lean`.

## Main definitions

* `Papers.arxiv_2504_01856.Assembly`: collection of `n` pairwise-disjoint `s`-element subsets
  of `Fin ℓ`.
* `Papers.arxiv_2504_01856.Assembly.badSets`, `Papers.arxiv_2504_01856.Assembly.IsGood`:
  bad sets of an assembly relative to a coalition `B` and the `(b, n, s)`-assembly predicate.
* `Papers.arxiv_2504_01856.Assembly.group`, `Papers.arxiv_2504_01856.Assembly.split`,
  `Papers.arxiv_2504_01856.Assembly.lightestBin`: the three oblivious assembly transformations.
* `Papers.arxiv_2504_01856.Assembly.resilientCoinFlip`: 1-round coin flip on an assembly.

## Main results

* `Papers.arxiv_2504_01856.assembly_grouping`, `Papers.arxiv_2504_01856.assembly_splitting`,
  `Papers.arxiv_2504_01856.assembly_lightest_bin`: the three parts of
  `lem: assembly transformations`.
* `Papers.arxiv_2504_01856.lightest_bin_non_pow_two_counterexample`: non-existence of an exact
  uniform 3-bin voting map from 2 random bits.
* `Papers.arxiv_2504_01856.assembly_resilient_coin_flip`: `lem: resilient function`.
* `Papers.arxiv_2504_01856.multiround_adaptive_failure_bound`: adaptive failure-budget
  composition across rounds.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Assemblies (`sections/constructions.tex:21-31`) -/

/-- A collection of `n` pairwise-disjoint subsets of `Fin ℓ`, each of size `s` (the structural
data of a `(b, n, s)`-assembly over `ℓ` players, oblivious to which players are bad). -/
@[ext]
structure Assembly (ℓ n s : ℕ) where
  /-- The `n` player subsets of the assembly. -/
  sets : Fin n → Finset (Fin ℓ)
  /-- Every subset has size exactly `s`. -/
  card_sets : ∀ i : Fin n, #(sets i) = s
  /-- Distinct subsets are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (sets i) (sets j)

/-- The indices of sets in `A` that contain at least one bad player from `B`. -/
def Assembly.badSets {ℓ n s : ℕ} (A : Assembly ℓ n s) (B : Finset (Fin ℓ)) : Finset (Fin n) :=
  univ.filter fun i => ¬Disjoint (A.sets i) B

/-- `A` is a `(b, n, s)`-assembly with respect to bad player set `B` when at most `b` sets of `A`
intersect `B` (so all remaining sets consist entirely of good players). -/
@[expose] def Assembly.IsGood {ℓ n s : ℕ} (A : Assembly ℓ n s) (B : Finset (Fin ℓ)) (b : ℝ) :
    Prop :=
  (#(A.badSets B) : ℝ) ≤ b

/-- Initial singleton assembly on `ℓ` players (`n = ℓ, s = 1`). -/
def Assembly.singleton (ℓ : ℕ) : Assembly ℓ ℓ 1 where
  sets := fun p => {p}
  card_sets := fun _ => card_singleton _
  pairwise_disjoint := fun _ _ h => disjoint_singleton.mpr h

theorem Assembly.singleton_badSets {ℓ : ℕ} (B : Finset (Fin ℓ)) :
    (Assembly.singleton ℓ).badSets B = B := by
  ext p
  simp [Assembly.badSets, Assembly.singleton]

theorem Assembly.singleton_isGood {ℓ : ℕ} {B : Finset (Fin ℓ)} {b : ℝ} (hB : (#B : ℝ) ≤ b) :
    (Assembly.singleton ℓ).IsGood B b := by
  simpa [Assembly.IsGood, Assembly.singleton_badSets] using hB

/-! ### Shared good-player coordinate-splitting helper -/

/-- Split the good players' 1-bit broadcast space `↥Bᶜ → Bool` along an injective family `p` of
good players into the bits of `p` and the remaining unused good players' bits. -/
private noncomputable def splitGoodPlayers {ℓ : ℕ} {B : Finset (Fin ℓ)} {ι : Type*}
    [Fintype ι] (p : ι → ↥Bᶜ) (hp : Function.Injective p) :
    (↥Bᶜ → Bool) ≃ (ι → Bool) × (↥(univ \ univ.image p) → Bool) where
  toFun y := (fun a => y (p a), fun r => y r.1)
  invFun u q :=
    if hq : q ∈ univ.image p then
      u.1 (mem_image.mp hq).choose
    else
      u.2 ⟨q, mem_sdiff.mpr ⟨mem_univ q, hq⟩⟩
  left_inv y := funext fun q => by
    by_cases hq : q ∈ univ.image p
    · simp only [hq, ↓reduceDIte]
      exact congrArg y (mem_image.mp hq).choose_spec.2
    · simp only [hq, ↓reduceDIte]
  right_inv u := Prod.ext
    (funext fun a => by
      have hq : p a ∈ univ.image p := mem_image.mpr ⟨a, mem_univ a, rfl⟩
      simp only [hq, ↓reduceDIte]
      exact congrArg u.1 (hp (mem_image.mp hq).choose_spec.2))
    (funext fun ⟨q, hq⟩ => by
      have hnot : q ∉ univ.image p := (mem_sdiff.mp hq).2
      simp only [hnot, ↓reduceDIte])

private theorem splitGoodPlayers_symm_apply_mem {ℓ : ℕ} {B : Finset (Fin ℓ)} {ι : Type*}
    [Fintype ι] (p : ι → ↥Bᶜ) (hp : Function.Injective p)
    (u : (ι → Bool) × (↥(univ \ univ.image p) → Bool)) (a : ι) :
    (splitGoodPlayers p hp).symm u (p a) = u.1 a := by
  have hq : p a ∈ univ.image p := mem_image.mpr ⟨a, mem_univ a, rfl⟩
  simp only [splitGoodPlayers, Equiv.coe_fn_symm_mk, hq, ↓reduceDIte]
  exact congrArg u.1 (hp (mem_image.mp hq).choose_spec.2)

/-! ### Assembly transformations (`lem: assembly transformations`) -/

/-- **Grouping transformation** (Part 1 of `lem: assembly transformations`,
`sections/constructions.tex:38-39`): partitions the `n` sets into `n / t` consecutive blocks of
size `t` and takes their unions, yielding an `Assembly ℓ (n / t) (s * t)` in `0` rounds. -/
def Assembly.group {ℓ n s : ℕ} (A : Assembly ℓ n s) (t : ℕ) (ht : 1 ≤ t) :
    Assembly ℓ (n / t) (s * t) where
  sets j := (univ : Finset (Fin t)).biUnion fun r =>
    A.sets ⟨j.1 * t + r.1, by
      have h1 : (j.1 + 1) * t ≤ n :=
        (Nat.mul_le_mul_right t (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self n t)
      nlinarith [r.isLt]⟩
  card_sets j := by
    rw [card_biUnion]
    · simp [A.card_sets, mul_comm]
    · intro r₁ _ r₂ _ hne
      refine A.pairwise_disjoint ?_
      intro heq
      have hval : j.1 * t + r₁.1 = j.1 * t + r₂.1 := congrArg Fin.val heq
      exact hne (Fin.ext (by omega))
  pairwise_disjoint j₁ j₂ hne := by
    dsimp only
    rw [disjoint_biUnion_left]
    intro r₁ _
    rw [disjoint_biUnion_right]
    intro r₂ _
    refine A.pairwise_disjoint ?_
    intro heq
    have hval : j₁.1 * t + r₁.1 = j₂.1 * t + r₂.1 := congrArg Fin.val heq
    have hj : j₁.1 = j₂.1 := by
      have h1 : (j₁.1 * t + r₁.1) / t = j₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < t),
          Nat.div_eq_of_lt r₁.isLt, zero_add]
      have h2 : (j₂.1 * t + r₂.1) / t = j₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < t),
          Nat.div_eq_of_lt r₂.isLt, zero_add]
      rw [← h1, ← h2, hval]
    exact hne (Fin.ext hj)

/-- **Grouping preserves bad-set count** (`lem: assembly transformations`, Part 1). -/
theorem assembly_grouping {ℓ n s : ℕ} (A : Assembly ℓ n s) (t : ℕ) (ht : 1 ≤ t)
    {B : Finset (Fin ℓ)} {b : ℝ} (hA : A.IsGood B b) :
    (A.group t ht).IsGood B b := by
  have hcard : #((A.group t ht).badSets B) ≤ #(A.badSets B) := by
    have hex : ∀ j ∈ (A.group t ht).badSets B, ∃ r : Fin t,
        (⟨j.1 * t + r.1, by
          have h1 : (j.1 + 1) * t ≤ n :=
            (Nat.mul_le_mul_right t (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self n t)
          nlinarith [r.isLt]⟩ : Fin n) ∈ A.badSets B := by
      intro j hj
      have hnot := (mem_filter.mp hj).2
      simp only [Assembly.group, disjoint_biUnion_left, not_forall] at hnot
      obtain ⟨r, -, hr⟩ := hnot
      exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
    choose rpick hrpick using hex
    let f : Fin (n / t) → Fin n := fun j =>
      if hj : j ∈ (A.group t ht).badSets B then
        ⟨j.1 * t + (rpick j hj).1, by
          have h1 : (j.1 + 1) * t ≤ n :=
            (Nat.mul_le_mul_right t (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self n t)
          nlinarith [(rpick j hj).isLt]⟩
      else ⟨0, by
        have hlt : j.1 < n / t := j.isLt
        have : 1 ≤ n / t := by omega
        have := Nat.div_mul_le_self n t
        nlinarith⟩
    have hinj : Set.InjOn f ((A.group t ht).badSets B) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ (A.group t ht).badSets B := hj₁
      have hj₂' : j₂ ∈ (A.group t ht).badSets B := hj₂
      simp only [f, hj₁', hj₂', ↓reduceDIte, Fin.mk.injEq] at heq
      have h1 : (j₁.1 * t + (rpick j₁ hj₁').1) / t = j₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < t),
          Nat.div_eq_of_lt (rpick j₁ hj₁').isLt, zero_add]
      have h2 : (j₂.1 * t + (rpick j₂ hj₂').1) / t = j₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < t),
          Nat.div_eq_of_lt (rpick j₂ hj₂').isLt, zero_add]
      exact Fin.ext (by rw [← h1, ← h2, heq])
    have hsub : ((A.group t ht).badSets B).image f ⊆ A.badSets B := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      simp only [f, hj, ↓reduceDIte]
      exact hrpick j hj
    calc #((A.group t ht).badSets B) = #(((A.group t ht).badSets B).image f) :=
          (card_image_of_injOn hinj).symm
      _ ≤ #(A.badSets B) := card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans hA

/-- **Splitting transformation** (Part 2 of `lem: assembly transformations`,
`sections/constructions.tex:41-42`): splits each `s`-element subset into `t` disjoint subsets of
size `s'` (for any `t * s' ≤ s`, in particular `s' = s / t`), yielding an `Assembly ℓ (n * t) s'`
in `0` rounds. -/
def Assembly.split {ℓ n s : ℕ} (A : Assembly ℓ n s) (t s' : ℕ) (hts : t * s' ≤ s) :
    Assembly ℓ (n * t) s' where
  sets idx :=
    let p := finProdFinEquiv.symm idx
    (univ : Finset (Fin s')).map
      ⟨fun u => (A.sets p.1).orderEmbOfFin (A.card_sets p.1)
        ⟨p.2.1 * s' + u.1, by nlinarith [p.2.isLt, u.isLt]⟩,
       fun u₁ u₂ h => by
         have h' := (EmbeddingLike.apply_eq_iff_eq _).mp h
         exact Fin.ext (by simp only [Fin.mk.injEq] at h'; omega)⟩
  card_sets idx := by simp
  pairwise_disjoint idx₁ idx₂ hne := by
    dsimp only
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u₁, -, rfl⟩ := mem_map.mp hx₁
    obtain ⟨u₂, -, heq⟩ := mem_map.mp hx₂
    set p₁ := finProdFinEquiv.symm idx₁
    set p₂ := finProdFinEquiv.symm idx₂
    have heq1 : (A.sets p₁.1).orderEmbOfFin (A.card_sets p₁.1)
        ⟨p₁.2.1 * s' + u₁.1, by nlinarith [p₁.2.isLt, u₁.isLt]⟩ =
        (A.sets p₂.1).orderEmbOfFin (A.card_sets p₂.1)
        ⟨p₂.2.1 * s' + u₂.1, by nlinarith [p₂.2.isLt, u₂.isLt]⟩ := heq.symm
    have hpne : p₁ ≠ p₂ := fun h => hne (finProdFinEquiv.symm.injective h)
    by_cases hfst : p₁.1 = p₂.1
    · have hsnd : p₁.2 ≠ p₂.2 := fun h => hpne (Prod.ext hfst h)
      have heq' : (A.sets p₁.1).orderEmbOfFin (A.card_sets p₁.1)
          ⟨p₁.2.1 * s' + u₁.1, by nlinarith [p₁.2.isLt, u₁.isLt]⟩ =
          (A.sets p₁.1).orderEmbOfFin (A.card_sets p₁.1)
          ⟨p₂.2.1 * s' + u₂.1, by nlinarith [p₂.2.isLt, u₂.isLt]⟩ := by
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        dsimp only at hfst heq1 ⊢
        subst hfst
        exact heq1
      have hidx := congrArg Fin.val ((EmbeddingLike.apply_eq_iff_eq _).mp heq')
      dsimp only at hidx
      have hspos : 0 < s' := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 u₁
      have h1 : (p₁.2.1 * s' + u₁.1) / s' = p₁.2.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt u₁.isLt, zero_add]
      have h2 : (p₂.2.1 * s' + u₂.1) / s' = p₂.2.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt u₂.isLt, zero_add]
      exact hsnd (Fin.ext (by rw [← h1, ← h2, hidx]))
    · have hmem₁ : (A.sets p₁.1).orderEmbOfFin (A.card_sets p₁.1)
          ⟨p₁.2.1 * s' + u₁.1, by nlinarith [p₁.2.isLt, u₁.isLt]⟩ ∈ A.sets p₁.1 :=
        orderEmbOfFin_mem (A.sets p₁.1) (A.card_sets p₁.1) _
      have hmem₂ : (A.sets p₂.1).orderEmbOfFin (A.card_sets p₂.1)
          ⟨p₂.2.1 * s' + u₂.1, by nlinarith [p₂.2.isLt, u₂.isLt]⟩ ∈ A.sets p₂.1 :=
        orderEmbOfFin_mem (A.sets p₂.1) (A.card_sets p₂.1) _
      rw [← heq1] at hmem₂
      exact disjoint_left.mp (A.pairwise_disjoint hfst) hmem₁ hmem₂

/-- **Splitting scales bad sets by at most `t`** (`lem: assembly transformations`, Part 2). -/
theorem assembly_splitting {ℓ n s : ℕ} (A : Assembly ℓ n s) (t s' : ℕ) (hts : t * s' ≤ s)
    {B : Finset (Fin ℓ)} {b : ℝ} (hA : A.IsGood B b) :
    (A.split t s' hts).IsGood B (b * (t : ℝ)) := by
  have hsub : (A.split t s' hts).badSets B ⊆
      ((A.badSets B) ×ˢ (univ : Finset (Fin t))).map finProdFinEquiv.toEmbedding := by
    intro idx hidx
    have hnot := (mem_filter.mp hidx).2
    set p := finProdFinEquiv.symm idx
    have hsub_set : (A.split t s' hts).sets idx ⊆ A.sets p.1 := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem (A.sets p.1) (A.card_sets p.1) _
    have hp1 : p.1 ∈ A.badSets B := mem_filter.mpr ⟨mem_univ _, fun hd =>
      hnot (hd.mono_left hsub_set)⟩
    exact mem_map.mpr ⟨p, mem_product.mpr ⟨hp1, mem_univ p.2⟩, finProdFinEquiv.apply_symm_apply idx⟩
  have hcard : #((A.split t s' hts).badSets B) ≤ #(A.badSets B) * t := by
    calc #((A.split t s' hts).badSets B)
        ≤ #(((A.badSets B) ×ˢ (univ : Finset (Fin t))).map finProdFinEquiv.toEmbedding) :=
          card_le_card hsub
      _ = #(A.badSets B) * t := by simp [card_product]
  have hcast : (#((A.split t s' hts).badSets B) : ℝ) ≤ (#(A.badSets B) : ℝ) * (t : ℝ) := by
    exact_mod_cast hcard
  exact hcast.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg t))

/-- Exact `s / t` specialization of `assembly_splitting`. -/
theorem assembly_splitting_div {ℓ n s : ℕ} (A : Assembly ℓ n s) (t : ℕ)
    {B : Finset (Fin ℓ)} {b : ℝ} (hA : A.IsGood B b) :
    (A.split t (s / t) (Nat.mul_div_le s t)).IsGood B (b * (t : ℝ)) :=
  assembly_splitting A t (s / t) (Nat.mul_div_le s t) hA

/-- **Feige's Lightest Bin vote** (Part 3 of `lem: assembly transformations`,
`sections/constructions.tex:44-45, 128-144`): using `m ≤ s` bits from each set `A.sets i` to vote
for one of `β = 2 ^ m` bins. -/
noncomputable def Assembly.lightestBinVote {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (m : ℕ) (hm : m ≤ s) (x : Fin ℓ → Bool) (i : Fin n) : Fin (2 ^ m) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m))
    (fun u : Fin m => x ((A.sets i).orderEmbOfFin (A.card_sets i) ⟨u.1, u.isLt.trans_le hm⟩))

/-- The chosen index set of size `n / 2 ^ m` produced by Feige's lightest-bin protocol on 1-round
broadcasts `x : Fin ℓ → Bool`. -/
noncomputable def Assembly.lightestBinChosen {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (m : ℕ) (hm : m ≤ s) (x : Fin ℓ → Bool) : Finset (Fin n) :=
  let bin (j : Fin (2 ^ m)) : Finset (Fin n) :=
    univ.filter fun i => A.lightestBinVote m hm x i = j
  have hne : (univ : Finset (Fin (2 ^ m))).Nonempty := ⟨⟨0, Nat.one_le_two_pow⟩, mem_univ _⟩
  let jstar : Fin (2 ^ m) := (exists_min_image univ (fun j => #(bin j)) hne).choose
  let Bstar : Finset (Fin n) := bin jstar
  have hle : #Bstar ≤ n / 2 ^ m := by
    have hmin : ∀ j : Fin (2 ^ m), #Bstar ≤ #(bin j) := fun j =>
      (exists_min_image univ (fun j => #(bin j)) hne).choose_spec.2 j (mem_univ j)
    have hsum : ∑ j : Fin (2 ^ m), #(bin j) = n := by
      have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin (2 ^ m)))) (f := A.lightestBinVote m hm x)
        (fun _ _ => mem_univ _)
      simpa [bin] using this.symm
    have hmul : 2 ^ m * #Bstar ≤ n := by
      calc 2 ^ m * #Bstar = ∑ _j : Fin (2 ^ m), #Bstar := by simp
        _ ≤ ∑ j : Fin (2 ^ m), #(bin j) := sum_le_sum fun j _ => hmin j
        _ = n := hsum
    exact (Nat.le_div_iff_mul_le Nat.one_le_two_pow).mpr (by rwa [mul_comm])
  have hpad_le : n / 2 ^ m - #Bstar ≤ #(univ \ Bstar) := by
    rw [card_sdiff_of_subset (subset_univ Bstar), card_univ, Fintype.card_fin]
    have : n / 2 ^ m ≤ n := Nat.div_le_self n _
    omega
  Bstar ∪ (exists_subset_card_eq hpad_le).choose

private theorem Assembly.lightestBinChosen_card {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (m : ℕ) (hm : m ≤ s) (x : Fin ℓ → Bool) :
    #(A.lightestBinChosen m hm x) = n / 2 ^ m := by
  dsimp only [Assembly.lightestBinChosen]
  set bin : Fin (2 ^ m) → Finset (Fin n) := fun j =>
    univ.filter fun i => A.lightestBinVote m hm x i = j
  have hne : (univ : Finset (Fin (2 ^ m))).Nonempty := ⟨⟨0, Nat.one_le_two_pow⟩, mem_univ _⟩
  set jstar : Fin (2 ^ m) := (exists_min_image univ (fun j => #(bin j)) hne).choose
  set Bstar : Finset (Fin n) := bin jstar
  have hle : #Bstar ≤ n / 2 ^ m := by
    have hmin : ∀ j : Fin (2 ^ m), #Bstar ≤ #(bin j) := fun j =>
      (exists_min_image univ (fun j => #(bin j)) hne).choose_spec.2 j (mem_univ j)
    have hsum : ∑ j : Fin (2 ^ m), #(bin j) = n := by
      have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin (2 ^ m)))) (f := A.lightestBinVote m hm x)
        (fun _ _ => mem_univ _)
      simpa [bin] using this.symm
    have hmul : 2 ^ m * #Bstar ≤ n := by
      calc 2 ^ m * #Bstar = ∑ _j : Fin (2 ^ m), #Bstar := by simp
        _ ≤ ∑ j : Fin (2 ^ m), #(bin j) := sum_le_sum fun j _ => hmin j
        _ = n := hsum
    exact (Nat.le_div_iff_mul_le Nat.one_le_two_pow).mpr (by rwa [mul_comm])
  have hpad_le : n / 2 ^ m - #Bstar ≤ #(univ \ Bstar) := by
    rw [card_sdiff_of_subset (subset_univ Bstar), card_univ, Fintype.card_fin]
    have : n / 2 ^ m ≤ n := Nat.div_le_self n _
    omega
  set pad := (exists_subset_card_eq hpad_le).choose
  have hpad_sub : pad ⊆ univ \ Bstar := (exists_subset_card_eq hpad_le).choose_spec.1
  have hpad_card : #pad = n / 2 ^ m - #Bstar := (exists_subset_card_eq hpad_le).choose_spec.2
  have hdisj : Disjoint Bstar pad := disjoint_sdiff.mono_right hpad_sub
  rw [card_union_of_disjoint hdisj, hpad_card]
  omega

/-- Output `Assembly ℓ (n / 2 ^ m) s` of one round of Feige's lightest-bin protocol on broadcasts
`x : Fin ℓ → Bool`. -/
noncomputable def Assembly.lightestBin {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (m : ℕ) (hm : m ≤ s) (x : Fin ℓ → Bool) : Assembly ℓ (n / 2 ^ m) s where
  sets j := A.sets ((A.lightestBinChosen m hm x).orderEmbOfFin (A.lightestBinChosen_card m hm x) j)
  card_sets _ := A.card_sets _
  pairwise_disjoint _ _ hne := A.pairwise_disjoint fun h =>
    hne (((A.lightestBinChosen m hm x).orderEmbOfFin (A.lightestBinChosen_card m hm x)).injective h)

private theorem expect_equiv_fst {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    [Nonempty γ] (e : α ≃ β × γ) (f : α → ℝ) (g : β → ℝ) (h : ∀ a, f a = g (e a).1) :
    (𝔼 a : α, f a) = 𝔼 b : β, g b := by
  have := Fintype.ofFinite γ
  rw [Fintype.expect_equiv e f (fun p => g p.1) h, Fintype.expect_prod_type]
  dsimp only
  exact expect_congr rfl fun b _ => Fintype.expect_const (g b)

/-- **Feige's Lightest Bin transformation** (`lem: assembly transformations`, Part 3,
`sections/constructions.tex:44-45, 128-144`): for `β = 2 ^ m ≤ 2 ^ s` and `0 < δ`, against
any coalition `B` with `A.IsGood B b` and any adaptive round strategy `adv`, the 1-round
lightest-bin protocol produces a `(b / β + δ (n - b) / β, n / β, s)`-assembly with failure
probability at most `β * exp(-δ² (n - b) / (2 β))`. -/
theorem assembly_lightest_bin {ℓ n s : ℕ} (A : Assembly ℓ n s) (m : ℕ) (hm : m ≤ s)
    {B : Finset (Fin ℓ)} {b δ : ℝ} (hA : A.IsGood B b) (hδ0 : 0 < δ)
    (adv : (↥Bᶜ → Bool) → (↥B → Bool)) :
    let β : ℝ := (2 ^ m : ℕ)
    (𝔼 y : ↥Bᶜ → Bool,
      Set.indicator
        {y | ¬(A.lightestBin m hm
          (fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩)).IsGood B
          (b / β + δ * ((n : ℝ) - b) / β)}
        (fun _ => (1 : ℝ)) y) ≤
      β * Real.exp (-(δ ^ 2 * ((n : ℝ) - b) / (2 * β))) := by
  intro β
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  set G : Finset (Fin n) := univ \ A.badSets B
  have hG_card : (n : ℝ) - b ≤ (#G : ℝ) := by
    have h1 : #G = n - #(A.badSets B) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hle : #(A.badSets B) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have h2 : (#G : ℝ) = (n : ℝ) - (#(A.badSets B) : ℝ) := by
      rw [h1, Nat.cast_sub hle]
    dsimp only [Assembly.IsGood] at hA
    linarith only [h2, hA]
  let pGood : (↥G × Fin m) → ↥Bᶜ := fun ⟨⟨i, hi⟩, u⟩ =>
    ⟨(A.sets i).orderEmbOfFin (A.card_sets i) ⟨u.1, u.isLt.trans_le hm⟩,
      mem_compl.mpr <| disjoint_left.mp (by
        have hnot : i ∉ A.badSets B := (mem_sdiff.mp hi).2
        simpa [Assembly.badSets] using hnot)
        (orderEmbOfFin_mem (A.sets i) (A.card_sets i) _)⟩
  have hpGood_inj : Function.Injective pGood := by
    rintro ⟨⟨i₁, hi₁⟩, u₁⟩ ⟨⟨i₂, hi₂⟩, u₂⟩ h
    have hval : (A.sets i₁).orderEmbOfFin (A.card_sets i₁) ⟨u₁.1, u₁.isLt.trans_le hm⟩ =
        (A.sets i₂).orderEmbOfFin (A.card_sets i₂) ⟨u₂.1, u₂.isLt.trans_le hm⟩ :=
      congrArg Subtype.val h
    have hi : i₁ = i₂ := by
      by_contra hne
      have hm₁ := orderEmbOfFin_mem (A.sets i₁) (A.card_sets i₁) ⟨u₁.1, u₁.isLt.trans_le hm⟩
      have hm₂ := orderEmbOfFin_mem (A.sets i₂) (A.card_sets i₂) ⟨u₂.1, u₂.isLt.trans_le hm⟩
      rw [← hval] at hm₂
      exact disjoint_left.mp (A.pairwise_disjoint hne) hm₁ hm₂
    subst hi
    have hu := (EmbeddingLike.apply_eq_iff_eq _).mp hval
    have hu' : u₁.1 = u₂.1 := congrArg (Fin.val (n := s)) hu
    exact Prod.ext (Subtype.ext rfl) (Fin.ext hu')
  let mergeY (y : ↥Bᶜ → Bool) : Fin ℓ → Bool :=
    fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩
  have hvote_good (y : ↥Bᶜ → Bool) (i : ↥G) :
      A.lightestBinVote m hm (mergeY y) i.1 =
        (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m))
          (fun u : Fin m => y (pGood (i, u))) := by
    dsimp only [Assembly.lightestBinVote]
    congr 1; funext u
    have hnotB : (A.sets i.1).orderEmbOfFin (A.card_sets i.1) ⟨u.1, u.isLt.trans_le hm⟩ ∉ B :=
      mem_compl.mp (pGood (i, u)).2
    simp only [mergeY, hnotB, ↓reduceDIte]
    rfl
  have hsuff (y : ↥Bᶜ → Bool)
      (hall : ∀ j : Fin (2 ^ m),
        (1 - δ) * (((n : ℝ) - b) / β) <
          (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ)) :
      (A.lightestBin m hm (mergeY y)).IsGood B (b / β + δ * ((n : ℝ) - b) / β) := by
    set C := A.lightestBinChosen m hm (mergeY y)
    have hC_card : #C = n / 2 ^ m := A.lightestBinChosen_card m hm (mergeY y)
    have hBstar_sub : ∃ jstar : Fin (2 ^ m),
        (univ.filter fun i => A.lightestBinVote m hm (mergeY y) i = jstar) ⊆ C := by
      dsimp only [C, Assembly.lightestBinChosen]
      exact ⟨_, subset_union_left⟩
    obtain ⟨jstar, hjstar_sub⟩ := hBstar_sub
    have hG_in_C : (1 - δ) * (((n : ℝ) - b) / β) < (#(C ∩ G) : ℝ) := by
      have hsub : (G.filter fun i => A.lightestBinVote m hm (mergeY y) i = jstar) ⊆ C ∩ G := by
        intro i hi
        obtain ⟨hiG, hvote⟩ := mem_filter.mp hi
        exact mem_inter.mpr ⟨hjstar_sub (mem_filter.mpr ⟨mem_univ i, hvote⟩), hiG⟩
      exact (hall jstar).trans_le (Nat.cast_le.mpr (card_le_card hsub))
    have hbad_eq : #((A.lightestBin m hm (mergeY y)).badSets B) = #(C \ G) := by
      refine Finset.card_bij
        (fun j _ => C.orderEmbOfFin hC_card j) ?_ ?_ ?_
      · intro j hj
        have hnot := (mem_filter.mp hj).2
        refine mem_sdiff.mpr ⟨orderEmbOfFin_mem _ _ _, fun hG => ?_⟩
        exact (mem_sdiff.mp hG).2 (mem_filter.mpr ⟨mem_univ _, hnot⟩)
      · intro j₁ _ j₂ _ h; exact (C.orderEmbOfFin hC_card).injective h
      · intro i hi
        obtain ⟨hiC, hiG⟩ := mem_sdiff.mp hi
        have hbad : i ∈ A.badSets B := by
          by_contra hnot
          exact hiG (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
        have hex : ∃ j : Fin (n / 2 ^ m), C.orderEmbOfFin hC_card j = i := by
          have hmem : i ∈ Set.range (C.orderEmbOfFin hC_card) := by
            rw [range_orderEmbOfFin]; exact hiC
          exact hmem
        obtain ⟨j, rfl⟩ := hex
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hbad).2⟩, rfl⟩
    have hC_split : #(C \ G) + #(C ∩ G) = #C := card_sdiff_add_card_inter C G
    have hC_le : (#C : ℝ) ≤ (n : ℝ) / β := by
      rw [hC_card, le_div_iff₀ (by positivity)]
      dsimp only [β]
      exact_mod_cast Nat.div_mul_le_self n (2 ^ m)
    have hbad_real : (#((A.lightestBin m hm (mergeY y)).badSets B) : ℝ) =
        (#C : ℝ) - (#(C ∩ G) : ℝ) := by
      rw [hbad_eq]
      have : (#(C \ G) : ℝ) + (#(C ∩ G) : ℝ) = (#C : ℝ) := by exact_mod_cast hC_split
      linarith
    change (#((A.lightestBin m hm (mergeY y)).badSets B) : ℝ) ≤ b / β + δ * ((n : ℝ) - b) / β
    have hβ_pos : 0 < β := by positivity
    have halg : (n : ℝ) / β - (1 - δ) * (((n : ℝ) - b) / β) = b / β + δ * ((n : ℝ) - b) / β := by
      field_simp [hβ_pos.ne']; ring
    linarith
  have hunion :
      (𝔼 y : ↥Bᶜ → Bool,
        if ¬(A.lightestBin m hm (mergeY y)).IsGood B (b / β + δ * ((n : ℝ) - b) / β)
        then (1 : ℝ) else 0) ≤
      ∑ j : Fin (2 ^ m),
        𝔼 y : ↥Bᶜ → Bool,
          if (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) ≤
              (1 - δ) * (((n : ℝ) - b) / β)
          then (1 : ℝ) else 0 := by
    rw [← expect_sum_comm]
    refine expect_le_expect fun y _ => ?_
    by_cases hbad : ¬(A.lightestBin m hm (mergeY y)).IsGood B (b / β + δ * ((n : ℝ) - b) / β)
    · rw [ite_eq_left hbad]
      have hex : ∃ j : Fin (2 ^ m),
          (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) ≤
            (1 - δ) * (((n : ℝ) - b) / β) := by
        by_contra hall
        push Not at hall
        exact hbad (hsuff y hall)
      obtain ⟨j₀, hj₀⟩ := hex
      refine (single_le_sum (f := fun j : Fin (2 ^ m) =>
        if (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) ≤
            (1 - δ) * (((n : ℝ) - b) / β)
        then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ j₀)).trans'
        (by rw [ite_eq_left hj₀])
    · rw [ite_eq_right hbad]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hbin (j : Fin (2 ^ m)) :
      (𝔼 y : ↥Bᶜ → Bool,
        if (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) ≤
            (1 - δ) * (((n : ℝ) - b) / β)
        then (1 : ℝ) else 0) ≤
      Real.exp (-(δ ^ 2 * ((n : ℝ) - b) / (2 * β))) := by
    let eBit : (Fin m → Bool) ≃ Fin (2 ^ m) :=
      Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)
    let eAll : (↥Bᶜ → Bool) ≃ (↥G → Fin (2 ^ m)) × (↥(univ \ univ.image pGood) → Bool) :=
      (splitGoodPlayers pGood hpGood_inj).trans
        (((Equiv.curry ↥G (Fin m) Bool).trans (Equiv.arrowCongr (Equiv.refl ↥G) eBit)).prodCongr
          (Equiv.refl _))
    have hvote_eAll (y : ↥Bᶜ → Bool) (i : ↥G) :
        A.lightestBinVote m hm (mergeY y) i.1 = (eAll y).1 i := by
      rw [hvote_good y i]; rfl
    have hcard_eq (y : ↥Bᶜ → Bool) :
        (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) =
          ∑ i : ↥G, if (eAll y).1 i = j then (1 : ℝ) else 0 := by
      have h1 : #(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) =
          ∑ i : ↥G, if (eAll y).1 i = j then 1 else 0 := by
        rw [card_filter, ← sum_coe_sort G]
        exact sum_congr rfl fun i _ => by rw [hvote_eAll y i]
      rw [h1, Nat.cast_sum]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    have htrans :
        (𝔼 y : ↥Bᶜ → Bool,
          if (#(G.filter fun i => A.lightestBinVote m hm (mergeY y) i = j) : ℝ) ≤
              (1 - δ) * (((n : ℝ) - b) / β)
          then (1 : ℝ) else 0) =
        𝔼 v : ↥G → Fin (2 ^ m),
          if (∑ i : ↥G, if v i = j then (1 : ℝ) else 0) ≤ (1 - δ) * (((n : ℝ) - b) / β)
          then (1 : ℝ) else 0 :=
      expect_equiv_fst eAll _ _ fun y => by simp only [hcard_eq y]
    rw [htrans]
    have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.one_le_two_pow⟩⟩
    have hμ : ((n : ℝ) - b) / β ≤
        ∑ _i : ↥G, ∑ a : Fin (2 ^ m),
          ((uniformOfFintype (Fin (2 ^ m))) a).toReal * (if a = j then (1 : ℝ) else 0) := by
      have h1 : ∑ a : Fin (2 ^ m),
          ((uniformOfFintype (Fin (2 ^ m))) a).toReal * (if a = j then (1 : ℝ) else 0) =
          1 / β := by
        rw [sum_eq_single j]
        · simp [PMF.uniformOfFintype_apply, β]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (mem_univ j) h
      simp only [h1, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right hG_card (by positivity)
    have hcb := pi_sum_le_one_sub_mul
      (p := fun _ : ↥G => uniformOfFintype (Fin (2 ^ m)))
      (score := fun _ a => if a = j then (1 : ℝ) else 0)
      (fun _ a _ => by split_ifs <;> simp) hμ hδ0.le
    have hsum_unif : ∀ (f : (↥G → Fin (2 ^ m)) → ℝ),
        ∑ v : ↥G → Fin (2 ^ m), ((uniformOfFintype (↥G → Fin (2 ^ m))) v).toReal * f v =
          𝔼 v : ↥G → Fin (2 ^ m), f v := by
      intro f
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        expect_eq_sum_div_card, card_univ, inv_mul_eq_div, sum_div]
    rw [pi_uniformOfFintype, toOuterMeasure_toReal_eq_sum_ite, hsum_unif] at hcb
    simp only [Set.mem_ofPred_eq] at hcb
    have hexp_eq : -(δ ^ 2 * (((n : ℝ) - b) / β) / 2) = -(δ ^ 2 * ((n : ℝ) - b) / (2 * β)) := by
      ring
    rwa [hexp_eq] at hcb
  calc (𝔼 y : ↥Bᶜ → Bool,
        if ¬(A.lightestBin m hm (mergeY y)).IsGood B (b / β + δ * ((n : ℝ) - b) / β)
        then (1 : ℝ) else 0)
      ≤ ∑ _j : Fin (2 ^ m), Real.exp (-(δ ^ 2 * ((n : ℝ) - b) / (2 * β))) :=
        hunion.trans (sum_le_sum fun j _ => hbin j)
    _ = β * Real.exp (-(δ ^ 2 * ((n : ℝ) - b) / (2 * β))) := by simp [β]

/-- **Divisibility witness for Feige's lightest-bin voting map** (`sections/constructions.tex:128`,
see `README.md` `## Formalization Notes`): when `β = 3` and `s = 2` (`β ≤ 2 ^ s = 4`), no
deterministic map `(Fin 2 → Bool) → Fin 3` assigns probability `1 / 3` to every bin under the
uniform distribution on `2` random bits. -/
theorem lightest_bin_non_pow_two_counterexample :
    ¬∃ v : (Fin 2 → Bool) → Fin 3,
      ∀ j : Fin 3, (𝔼 x : Fin 2 → Bool, if v x = j then (1 : ℝ) else 0) = 1 / 3 := by
  rintro ⟨v, hv⟩
  have h0 := hv 0
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h0
  have hsum : (∑ x : Fin 2 → Bool, if v x = 0 then (1 : ℝ) else 0) =
      (#{x : Fin 2 → Bool | v x = 0} : ℝ) := by simp
  rw [hsum] at h0
  have hnat : 3 * #{x : Fin 2 → Bool | v x = 0} = 4 := by
    have hreal : (3 : ℝ) * (#{x : Fin 2 → Bool | v x = 0} : ℝ) = 4 := by
      norm_num at h0; linarith
    exact_mod_cast hreal
  omega

/-! ### 1-round resilient coin flip on an assembly (`lem: resilient function`) -/

/-- One-round resilient coin flipping function on an assembly `A : Assembly ℓ n s` (`1 ≤ n, 1 ≤ s`),
selecting one canonical player per set and applying the Ajtai–Linial resilient function. -/
noncomputable def Assembly.resilientCoinFlip {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (x : Fin ℓ → Bool) : Bool :=
  (exists_ajtai_linial_resilient hn).choose
    (fun i : Fin n => x ((A.sets i).orderEmbOfFin (A.card_sets i) ⟨0, hs⟩))

/-- **One-round resilient coin flipping from an assembly** (`lem: resilient function`,
`sections/constructions.tex:52-55`): for any `(b, n, s)`-assembly `A` (`1 ≤ n`, `1 ≤ s`) and any
adaptive 1-round strategy `adv` controlling `B`, `A.resilientCoinFlip` outputs a bit whose
probability of `true` is within `3 * 10^6 * b * (log₂ n)^2 / n + 2^60 * n^(-0.99)` of `1 / 2`. -/
theorem assembly_resilient_coin_flip {ℓ n s : ℕ} (A : Assembly ℓ n s)
    (hn : 1 ≤ n) (hs : 1 ≤ s) {B : Finset (Fin ℓ)} {b : ℝ} (hA : A.IsGood B b)
    (adv : (↥Bᶜ → Bool) → (↥B → Bool)) :
    |(𝔼 y : ↥Bᶜ → Bool,
        if A.resilientCoinFlip hn hs
          (fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0) - 1 / 2| ≤
      (3 * 10 ^ 6 : ℝ) * b * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) +
      (2 ^ 60 : ℝ) * (n : ℝ) ^ (-(0.99 : ℝ)) := by
  classical
  let f : (Fin n → Bool) → Bool := (exists_ajtai_linial_resilient hn).choose
  have hf_bal : |(𝔼 x : Fin n → Bool, if f x = true then (1 : ℝ) else 0) - 1 / 2| ≤
      (2 ^ 60 : ℝ) * (n : ℝ) ^ (-(0.99 : ℝ)) := (exists_ajtai_linial_resilient hn).choose_spec.1
  have hf_inf : ∀ Q : Finset (Fin n),
      coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q f ≤
        (3 * 10 ^ 6 : ℝ) * (#Q : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) :=
    (exists_ajtai_linial_resilient hn).choose_spec.2
  set Q : Finset (Fin n) := A.badSets B
  let pGood : ↥Qᶜ → ↥Bᶜ := fun ⟨i, hi⟩ =>
    ⟨(A.sets i).orderEmbOfFin (A.card_sets i) ⟨0, hs⟩,
      mem_compl.mpr <| disjoint_left.mp (by
        have hnot : i ∉ A.badSets B := mem_compl.mp hi
        simpa [Assembly.badSets] using hnot)
        (orderEmbOfFin_mem (A.sets i) (A.card_sets i) _)⟩
  have hpGood_inj : Function.Injective pGood := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h
    have hval : (A.sets i₁).orderEmbOfFin (A.card_sets i₁) ⟨0, hs⟩ =
        (A.sets i₂).orderEmbOfFin (A.card_sets i₂) ⟨0, hs⟩ := congrArg Subtype.val h
    by_contra hne
    have hne' : i₁ ≠ i₂ := fun h => hne (Subtype.ext h)
    have hm₁ := orderEmbOfFin_mem (A.sets i₁) (A.card_sets i₁) ⟨0, hs⟩
    have hm₂ := orderEmbOfFin_mem (A.sets i₂) (A.card_sets i₂) ⟨0, hs⟩
    rw [← hval] at hm₂
    exact disjoint_left.mp (A.pairwise_disjoint hne') hm₁ hm₂
  let e := splitGoodPlayers pGood hpGood_inj
  let mergeY (y : ↥Bᶜ → Bool) : Fin ℓ → Bool :=
    fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩
  let strat (z : ↥(univ \ univ.image pGood) → Bool) (u : ↥Qᶜ → Bool) (i : ↥Q) : Bool :=
    mergeY (e.symm (u, z)) ((A.sets i.1).orderEmbOfFin (A.card_sets i.1) ⟨0, hs⟩)
  have hrew (u : ↥Qᶜ → Bool) (z : ↥(univ \ univ.image pGood) → Bool) :
      A.resilientCoinFlip hn hs (mergeY (e.symm (u, z))) =
        f (fun i : Fin n => if h : i ∈ Q then strat z u ⟨i, h⟩ else u ⟨i, mem_compl.mpr h⟩) := by
    change f (fun i : Fin n => mergeY (e.symm (u, z))
      ((A.sets i).orderEmbOfFin (A.card_sets i) ⟨0, hs⟩)) = _
    congr 1; funext i
    by_cases h : i ∈ Q
    · simp only [h, ↓reduceDIte, strat]
    · simp only [h, ↓reduceDIte]
      have hnotB : (pGood ⟨i, mem_compl.mpr h⟩).1 ∉ B :=
        mem_compl.mp (pGood ⟨i, mem_compl.mpr h⟩).2
      change mergeY (e.symm (u, z)) (pGood ⟨i, mem_compl.mpr h⟩).1 = u ⟨i, mem_compl.mpr h⟩
      simp only [mergeY, hnotB, ↓reduceDIte]
      exact splitGoodPlayers_symm_apply_mem pGood hpGood_inj (u, z) ⟨i, mem_compl.mpr h⟩
  have hexp_eq :
      (𝔼 y : ↥Bᶜ → Bool, if A.resilientCoinFlip hn hs (mergeY y) = true then (1 : ℝ) else 0) -
        1 / 2 =
      𝔼 z : ↥(univ \ univ.image pGood) → Bool,
        ((𝔼 u : ↥Qᶜ → Bool,
          if f (fun i => if h : i ∈ Q then strat z u ⟨i, h⟩ else u ⟨i, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2) := by
    rw [expect_sub_distrib, Fintype.expect_const]
    congr 1
    rw [Fintype.expect_equiv e _
      (fun p => if A.resilientCoinFlip hn hs (mergeY (e.symm p)) = true then (1 : ℝ) else 0)
      (fun y => by rw [e.symm_apply_apply]),
      Fintype.expect_prod_type, expect_comm]
    exact expect_congr rfl fun z _ => expect_congr rfl fun u _ => by rw [hrew u z]
  rw [hexp_eq]
  have habs_le :
      |𝔼 z : ↥(univ \ univ.image pGood) → Bool,
        ((𝔼 u : ↥Qᶜ → Bool,
          if f (fun i => if h : i ∈ Q then strat z u ⟨i, h⟩ else u ⟨i, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2)| ≤
      𝔼 z : ↥(univ \ univ.image pGood) → Bool,
        |(𝔼 u : ↥Qᶜ → Bool,
          if f (fun i => if h : i ∈ Q then strat z u ⟨i, h⟩ else u ⟨i, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2| := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card (↥(univ \ univ.image pGood) → Bool) : ℝ) from
        Nat.cast_pos.mpr Fintype.card_pos)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hpt (z : ↥(univ \ univ.image pGood) → Bool) :
      |(𝔼 u : ↥Qᶜ → Bool,
        if f (fun i => if h : i ∈ Q then strat z u ⟨i, h⟩ else u ⟨i, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0) - 1 / 2| ≤
      (3 * 10 ^ 6 : ℝ) * b * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) +
      (2 ^ 60 : ℝ) * (n : ℝ) ^ (-(0.99 : ℝ)) := by
    have h1 := abs_expect_adv_sub_half_le_of_coalitionInfluence f Q (strat z)
    have h2 := hf_inf Q
    have h3 : (3 * 10 ^ 6 : ℝ) * (#Q : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ≤
        (3 * 10 ^ 6 : ℝ) * b * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) (sq_nonneg _)
    linarith
  exact habs_le.trans ((expect_le univ_nonempty fun z _ => hpt z))

/-! ### Multi-round adaptive composition helpers -/

/-- Equivalence splitting an `(m + 1)`-round 1-bit good-player transcript into its `m`-round
prefix and its final-round 1-bit broadcast. -/
def splitLastGoodTranscript (m ℓ : ℕ) (B : Finset (Fin ℓ)) :
    GoodTranscript (m + 1) ℓ (fun _ => 1) B ≃
      GoodTranscript m ℓ (fun _ => 1) B × (↥Bᶜ → Bool) where
  toFun α := (fun i => α i.castSucc, fun p => α (Fin.last m) p 0)
  invFun p := Fin.snoc p.1 (fun q _ => p.2 q)
  left_inv α := funext fun i => Fin.lastCases
    (funext fun p => funext fun u => by fin_cases u; simp)
    (fun j => by simp) i
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

/-- Applying `(splitLastGoodTranscript m ℓ B).symm (α', y)` at the final round `Fin.last m`
recovers the final-round good-player broadcast `y`. -/
theorem splitLastGoodTranscript_symm_last {m ℓ : ℕ} {B : Finset (Fin ℓ)}
    (α' : GoodTranscript m ℓ (fun _ => 1) B) (y : ↥Bᶜ → Bool) (p : ↥Bᶜ) :
    (splitLastGoodTranscript m ℓ B).symm (α', y) (Fin.last m) p 0 = y p := by
  simp [splitLastGoodTranscript]

/-- Restriction of an `(m + 1)`-round adaptive strategy to its first `m` rounds. -/
def prefixStrategy {m ℓ : ℕ} {B : Finset (Fin ℓ)}
    (σ : Strategy (m + 1) ℓ (fun _ => 1) B) : Strategy m ℓ (fun _ => 1) B :=
  fun j hist => σ j.castSucc (fun r =>
    if hr : r.1.1 < m then hist ⟨⟨r.1.1, hr⟩, Fin.mk_le_mk.mpr r.2⟩
    else False.elim (by have : r.1.1 ≤ j.1 := r.2; omega))

theorem mergeTranscript_splitLast_castSucc {m ℓ : ℕ} {B : Finset (Fin ℓ)}
    (σ : Strategy (m + 1) ℓ (fun _ => 1) B)
    (α' : GoodTranscript m ℓ (fun _ => 1) B) (y : ↥Bᶜ → Bool) (j : Fin m) :
    mergeTranscript B σ ((splitLastGoodTranscript m ℓ B).symm (α', y)) j.castSucc =
      mergeTranscript B (prefixStrategy σ) α' j := by
  funext p
  by_cases hp : p ∈ B
  · rw [mergeTranscript_apply_of_mem _ _ _ hp, mergeTranscript_apply_of_mem _ _ _ hp]
    dsimp only [prefixStrategy]
    congr 2
    funext ⟨r, hr⟩
    have hrm : r.1 < m := Nat.lt_of_le_of_lt hr j.isLt
    have hrcast : (⟨r.1, hrm⟩ : Fin m).castSucc = r := Fin.ext rfl
    simp only [hrm, ↓reduceDIte]
    change Fin.snoc (α := fun _ : Fin (m + 1) => ↥Bᶜ → BitString 1) α' (fun q _ => y q) r =
      α' ⟨r.1, hrm⟩
    conv_lhs => rw [← hrcast]
    rw [Fin.snoc_castSucc]
  · rw [mergeTranscript_apply_of_notMem _ _ _ hp, mergeTranscript_apply_of_notMem _ _ _ hp]
    simp only [splitLastGoodTranscript, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]

/-- Round-by-round adaptive failure-probability bound for a deterministic assembly transition
protocol: if starting from `A₀` (`IsGood B b₀`) each round `j` transforms `A_j` into `A_{j+1}`
with adaptive failure probability at most `fail j ≥ 0`, then after `m` rounds the probability that
`A_m` fails `IsGood B b_m` is at most `∑ j : Fin m, fail j`. -/
theorem multiround_adaptive_failure_bound :
    ∀ (m ℓ : ℕ) (n s : Fin (m + 1) → ℕ)
      (A₀ : Assembly ℓ (n 0) (s 0))
      (step : ∀ j : Fin m, Assembly ℓ (n j.castSucc) (s j.castSucc) →
        (Fin ℓ → Bool) → Assembly ℓ (n j.succ) (s j.succ))
      (B : Finset (Fin ℓ)) (b : Fin (m + 1) → ℝ) (fail : Fin m → ℝ),
      (∀ j : Fin m, 0 ≤ fail j) →
      A₀.IsGood B (b 0) →
      (∀ (j : Fin m) (A : Assembly ℓ (n j.castSucc) (s j.castSucc)),
        A.IsGood B (b j.castSucc) →
        ∀ (adv : (↥Bᶜ → Bool) → (↥B → Bool)),
          (𝔼 y : ↥Bᶜ → Bool,
            Set.indicator
              {y | ¬(step j A
                (fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩)).IsGood B
                (b j.succ)}
              (fun _ => (1 : ℝ)) y) ≤ fail j) →
      ∀ (σ : Strategy m ℓ (fun _ => 1) B),
        let run : ∀ j : Fin (m + 1), Transcript m ℓ (fun _ => 1) → Assembly ℓ (n j) (s j) :=
          fun j t => Fin.induction A₀ (fun i prev => step i prev (fun p => t i p 0)) j
        (𝔼 α : GoodTranscript m ℓ (fun _ => 1) B,
          Set.indicator
            {α | ¬(run (Fin.last m) (mergeTranscript B σ α)).IsGood B (b (Fin.last m))}
            (fun _ => (1 : ℝ)) α) ≤ ∑ j : Fin m, fail j := by
  intro m
  induction m with
  | zero =>
    intro ℓ n s A₀ step B b fail _ hA₀ _ σ
    dsimp only
    simp [Fin.last_zero, Fin.induction_zero, hA₀]
  | succ m ih =>
    intro ℓ n s A₀ step B b fail hfail_nn hA₀ hstep σ
    classical
    let eGood := splitLastGoodTranscript m ℓ B
    let σ' := prefixStrategy σ
    let runFull : ∀ j : Fin (m + 2), Transcript (m + 1) ℓ (fun _ => 1) → Assembly ℓ (n j) (s j) :=
      fun j t => Fin.induction A₀ (fun i prev => step i prev (fun p => t i p 0)) j
    let runPref : ∀ j : Fin (m + 1), Transcript m ℓ (fun _ => 1) →
        Assembly ℓ (n j.castSucc) (s j.castSucc) :=
      fun j t => Fin.induction A₀ (fun i prev => step i.castSucc prev (fun p => t i p 0)) j
    have hrun_eq (α' : GoodTranscript m ℓ (fun _ => 1) B) (y : ↥Bᶜ → Bool) :
        ∀ j : Fin (m + 1),
          runFull j.castSucc (mergeTranscript B σ (eGood.symm (α', y))) =
            runPref j (mergeTranscript B σ' α') := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ i ihi =>
        dsimp only [runFull, runPref] at ihi ⊢
        simp only [Fin.castSucc_succ, Fin.induction_succ]
        rw [ihi]
        congr 1; funext p
        exact congrFun (congrFun (mergeTranscript_splitLast_castSucc σ α' y i) p) 0
    have hlast_eq (α' : GoodTranscript m ℓ (fun _ => 1) B) (y : ↥Bᶜ → Bool) :
        runFull (Fin.last (m + 1)) (mergeTranscript B σ (eGood.symm (α', y))) =
          step (Fin.last m) (runPref (Fin.last m) (mergeTranscript B σ' α'))
            (fun p => if h : p ∈ B then
              σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
            else y ⟨p, mem_compl.mpr h⟩) := by
      change runFull (Fin.last m).succ (mergeTranscript B σ (eGood.symm (α', y))) = _
      dsimp only [runFull]
      rw [Fin.induction_succ]
      have hprev := hrun_eq α' y (Fin.last m)
      dsimp only [runFull] at hprev
      rw [hprev]
      congr 1; funext p
      by_cases hp : p ∈ B
      · rw [mergeTranscript_apply_of_mem _ _ _ hp]
        simp only [hp, ↓reduceDIte]
      · rw [mergeTranscript_apply_of_notMem _ _ _ hp]
        simp only [hp, ↓reduceDIte, eGood, splitLastGoodTranscript, Equiv.coe_fn_symm_mk,
          Fin.snoc_last]
    have hih := ih ℓ (fun j => n j.castSucc) (fun j => s j.castSucc) A₀
      (fun j => step j.castSucc) B (fun j => b j.castSucc) (fun j => fail j.castSucc)
      (fun j => hfail_nn j.castSucc) hA₀ (fun j => hstep j.castSucc) σ'
    dsimp only at hih ⊢
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hih hstep ⊢
    rw [Fin.sum_univ_castSucc]
    rw [Fintype.expect_equiv eGood _
      (fun p => if ¬(runFull (Fin.last (m + 1)) (mergeTranscript B σ (eGood.symm p))).IsGood B
          (b (Fin.last (m + 1))) then (1 : ℝ) else 0)
      (fun α => by rw [eGood.symm_apply_apply]),
      Fintype.expect_prod_type]
    have hpt (α' : GoodTranscript m ℓ (fun _ => 1) B) :
        (𝔼 y : ↥Bᶜ → Bool,
          if ¬(runFull (Fin.last (m + 1)) (mergeTranscript B σ (eGood.symm (α', y)))).IsGood B
            (b (Fin.last (m + 1))) then (1 : ℝ) else 0) ≤
        (if ¬(runPref (Fin.last m) (mergeTranscript B σ' α')).IsGood B (b (Fin.last m).castSucc)
          then (1 : ℝ) else 0) + fail (Fin.last m) := by
      by_cases hgood :
          (runPref (Fin.last m) (mergeTranscript B σ' α')).IsGood B (b (Fin.last m).castSucc)
      · rw [ite_eq_right (not_not.mpr hgood), zero_add]
        let adv : (↥Bᶜ → Bool) → (↥B → Bool) := fun y p =>
          σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) p 0
        have hstep_m :=
          hstep (Fin.last m) (runPref (Fin.last m) (mergeTranscript B σ' α')) hgood adv
        refine (expect_congr rfl fun y _ => by rw [hlast_eq α' y]; rfl).trans_le hstep_m
      · rw [ite_eq_left hgood]
        have hle1 : (𝔼 y : ↥Bᶜ → Bool,
            if ¬(runFull (Fin.last (m + 1)) (mergeTranscript B σ (eGood.symm (α', y)))).IsGood B
              (b (Fin.last (m + 1))) then (1 : ℝ) else 0) ≤ 1 :=
          expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
        linarith [hfail_nn (Fin.last m)]
    have hexp := expect_le_expect fun α' (_ : α' ∈ univ) => hpt α'
    rw [expect_add_distrib, Fintype.expect_const] at hexp
    linarith

end Papers.arxiv_2504_01856
