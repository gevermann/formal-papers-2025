module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CompleteWeight
public import Papers.arxiv_2506_11349.CodewordCompleteWeight
public import Papers.arxiv_2506_11349.CyclicCodeWeightAndMultiplicity
public import Papers.arxiv_2506_11349.ShiftFolding

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Complete Weight Distributions of $\mathcal{C}_{q-1}$ and $\mathcal{C}_N$ for $N \mid (q - 1)$

Formalization of Sections V-D and V-E of Vega and Hernández: Theorem 3 and
Remark 1 for $\mathcal{C}_{q-1}$, block decomposition of `traceCodeword` via
`Fin ((q - 1) / N) × Fin (q + 1) ≃ Fin n`, and Theorem 4 (`\label{teotres}`,
`\label{teo3eq1}`–`\label{teo3eq3}`) for $\mathcal{C}_N$ when $N \mid (q - 1)$.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2506_11349

/-! ### Arithmetic, cyclotomic partition, and enumerator summation helpers -/

section Helpers

private lemma sq_sub_one_pos {q : ℕ} (hq : 1 < q) : 0 < q ^ 2 - 1 := by
  have : 4 ≤ q ^ 2 := by nlinarith
  omega

private lemma prod_succ_sub_one {q : ℕ} (hq : 1 < q) : (q + 1) * (q - 1) = q ^ 2 - 1 := by
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma orderOf_card_zmod_eq_two {q n : ℕ} (hq : 1 < q) (hle : q + 1 ≤ n)
    (hdvd : n ∣ q ^ 2 - 1) : orderOf (q : ZMod n) = 2 := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨k, hk⟩ := hdvd
  have hsq : (q : ZMod n) ^ 2 = 1 := by
    have : 1 ≤ q ^ 2 := by nlinarith
    rw [← Nat.cast_pow, show q ^ 2 = 1 + n * k by omega]; push_cast; simp
  have hne1 : (q : ZMod n) ≠ 1 := fun h1 ↦ by
    have hv := congrArg ZMod.val h1
    rw [← Nat.cast_one (R := ZMod n), ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hne1
  · exact h2

private lemma gcd_succ_eq_one {q N : ℕ} (hq : 1 < q) (hN_dvd : N ∣ q - 1)
    (h : Even q ∨ Odd N) : Nat.gcd (q + 1) N = 1 := by
  have hdvd2 := Nat.dvd_sub (Nat.gcd_dvd_left (q + 1) N) ((Nat.gcd_dvd_right _ _).trans hN_dvd)
  rw [show q + 1 - (q - 1) = 2 by omega] at hdvd2
  rcases h with hq_even | hN_odd
  · have h1 := Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) N) hdvd2
    rw [(hq_even.add_odd odd_one).coprime_two_left.symm.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1
  · have h1 := Nat.dvd_gcd (Nat.gcd_dvd_right (q + 1) N) hdvd2
    rw [hN_odd.coprime_two_right.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1

private lemma gcd_succ_eq_two {q N : ℕ} (hq : 1 < q) (hq_odd : Odd q) (hN_even : Even N)
    (hN_dvd : N ∣ q - 1) : Nat.gcd (q + 1) N = 2 := by
  have hdvd2 := Nat.dvd_sub (Nat.gcd_dvd_left (q + 1) N) ((Nat.gcd_dvd_right _ _).trans hN_dvd)
  rw [show q + 1 - (q - 1) = 2 by omega] at hdvd2
  exact Nat.dvd_antisymm hdvd2
    (Nat.dvd_gcd (even_iff_two_dvd.mp (hq_odd.add_odd odd_one)) (even_iff_two_dvd.mp hN_even))

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (h : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (2 * h), f i = ∑ j ∈ Finset.range h, (f (2 * j) + f (2 * j + 1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_bijective_mod {M : Type*} [AddCommMonoid M] {N : ℕ} (hN_pos : 0 < N)
    (φ : ℕ → ℕ) (hinj : Set.InjOn (fun j ↦ φ j % N) (Finset.range N)) (f : ℕ → M) :
    ∑ i ∈ Finset.range N, f i = ∑ j ∈ Finset.range N, f (φ j % N) := by
  have hbij : (Finset.range N).image (fun j ↦ φ j % N) = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_image_of_injOn hinj])
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
  conv_lhs => rw [← hbij]; exact Finset.sum_image hinj

private lemma odd_two_mul_add_injOn {N : ℕ} (hN_odd : Odd N) (c : ℕ) :
    Set.InjOn (fun j : ℕ ↦ (2 * j + c) % N) (Finset.range N) := fun a ha b hb hab ↦ by
  have ha_lt := Finset.mem_range.mp ha; have hb_lt := Finset.mem_range.mp hb
  have hmod : 2 * a ≡ 2 * b [MOD N] := Nat.ModEq.add_right_cancel' c hab
  have hdvd : N ∣ 2 * (max a b - min a b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 h)).mp hmod
    · rw [max_eq_left h, min_eq_right h, Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 h)).mp hmod.symm
  have := Nat.eq_zero_of_dvd_of_lt (hN_odd.coprime_two_right.dvd_of_dvd_mul_left hdvd) (by omega)
  omega

private lemma sum_range_add_mod {M : Type*} [AddCommMonoid M] {t : ℕ} (ht : 0 < t) (k : ℕ)
    (f : ℕ → M) : ∑ m ∈ Finset.range t, f ((m + k) % t) = ∑ m ∈ Finset.range t, f m :=
  (sum_range_bijective_mod ht (fun m ↦ m + k) (fun _ ha _ hb hab ↦ by
    have h := Nat.ModEq.add_right_cancel' k hab
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at h; exact h) f).symm

private lemma odd_half_shift_mod_eq {N i : ℕ} (hN_odd : Odd N) (hi : i < N) :
    (2 * (if i % 2 = 0 then i / 2 else (i + N) / 2)) % N = i := by
  rcases hN_odd with ⟨m, rfl⟩
  split_ifs with h
  · rw [show 2 * (i / 2) = i by omega, Nat.mod_eq_of_lt hi]
  · rw [show 2 * ((i + (2 * m + 1)) / 2) = i + (2 * m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]

private lemma odd_half_shift_two_mul_mod_eq {N j : ℕ} (hN_odd : Odd N) (hj : j < N) :
    (if (2 * j) % N % 2 = 0 then (2 * j) % N / 2 else ((2 * j) % N + N) / 2) = j := by
  rcases hN_odd with ⟨m, rfl⟩
  rcases lt_or_ge (2 * j) (2 * m + 1) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> omega
  · have hsub : 2 * j - (2 * m + 1) < 2 * m + 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]; split_ifs <;> omega

private lemma pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm_pos : 0 < m) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD m] := by
  have hsplit : ∀ k : ℕ, ζ ^ k = ζ ^ (k % m) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      mul_one]
  rw [Nat.ModEq, hsplit a, hsplit b]
  exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt a hm_pos) (Nat.mod_lt b hm_pos) h, fun h ↦ by rw [h]⟩

private lemma pow_mem_cyclotomicClass_of_modEq {E : Type*} [Field E] [Fintype E] {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {m a b : ℕ} (hm_pos : 0 < m)
    (hm_dvd : m ∣ Fintype.card E - 1) (hmod : a ≡ b [MOD m]) : γ ^ a ∈ cyclotomicClass γ m b := by
  rw [cyclotomicClass_mod hγ hm_pos hm_dvd, ← hmod, ← cyclotomicClass_mod hγ hm_pos hm_dvd]
  exact ⟨0, by simp⟩

private lemma sum_erase_zero_eq_sum_range_cyclotomicClassFinset {E M : Type*}
    [Field E] [Fintype E] [DecidableEq E] [AddCommMonoid M] {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) {N : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card E - 1) (f : E → M) :
    ∑ a ∈ Finset.univ.erase (0 : E), f a =
      ∑ i ∈ Finset.range N, ∑ a ∈ cyclotomicClassFinset γ N i, f a := by
  have hE : 1 < Fintype.card E := Fintype.one_lt_card
  have huniv : Finset.univ.erase (0 : E) =
      (Finset.range N).biUnion (cyclotomicClassFinset γ N) := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_range, mem_cyclotomicClassFinset_iff hγ hN_pos hN_dvd]
    refine ⟨fun ha ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h ▸ pow_ne_zero _ (hγ.ne_zero (by omega))⟩
    obtain ⟨k, _, hka⟩ := exists_pow_eq_of_isPrimitiveRoot hγ ha
    exact ⟨k % N, Nat.mod_lt k hN_pos, k / N,
      hka.symm.trans (congrArg (γ ^ ·) (Nat.mod_add_div k N).symm)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (cyclotomicClassFinset γ N) := by
    intro i₁ hi₁ i₂ hi₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
    rw [mem_cyclotomicClassFinset_iff hγ hN_pos hN_dvd] at ha₁ ha₂
    rcases ha₁ with ⟨k₁, rfl⟩; rcases ha₂ with ⟨k₂, hpow⟩
    have hmod := Nat.ModEq.of_dvd hN_dvd ((pow_eq_pow_iff_modEq hγ (by omega) _ _).mp hpow)
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hi₁),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hi₂)] at hmod; exact hne hmod
  rw [huniv, Finset.sum_biUnion hdisj]

private lemma traceCodeword_injective_of_finrank_eq_two {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E} {N n : ℕ}
    (hfin : Module.finrank F (irreducibleCyclicCode F γ N n) = 2) :
    Function.Injective (traceCodeword F γ N n) := by
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_two hq2]; omega)
  let L := TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E)
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  change Module.finrank F (irreducibleCyclicCode F γ N n) +
      Module.finrank F (LinearMap.ker L) = Module.finrank F E at hsum
  rw [hfin, finrank_eq_two hq2] at hsum
  have hinj : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  rwa [show traceCodeword F γ N n = ⇑L from funext (traceCodeword_eq_cyclicEvalMap F γ N n)]

private lemma indexedCompleteWeight_traceCodeword_const_on_cyclotomicClass
    {F E κ : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {γ : E} (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (u : κ → F) {i : ℕ} {a : E}
    (ha : a ∈ cyclotomicClass γ N i) :
    CodingTheory.indexedCompleteWeight u (traceCodeword F γ N n a) =
      CodingTheory.indexedCompleteWeight u (traceCodeword F γ N n (γ ^ i)) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    have := sq_sub_one_pos hq; rw [h0, zero_mul] at hnN; omega
  rcases ha with ⟨k, rfl⟩
  have : NeZero n := ⟨hn_pos.ne'⟩
  let e : Fin n ≃ Fin n := Equiv.addRight ⟨k % n, Nat.mod_lt _ hn_pos⟩
  have hcomp : traceCodeword F γ N n (γ ^ (i + N * k)) = (traceCodeword F γ N n (γ ^ i)) ∘ e := by
    ext s
    change Algebra.trace F E (γ ^ (i + N * k) * γ ^ (N * (s : ℕ))) =
      Algebra.trace F E (γ ^ i * γ ^ (N * ((s + ⟨k % n, Nat.mod_lt _ hn_pos⟩ : Fin n) : ℕ)))
    congr 1
    rw [← pow_add, ← pow_add, pow_eq_pow_iff_modEq hγ (sq_sub_one_pos hq), ← hnN, mul_comm n N,
      Fin.val_add, show i + N * k + N * (s : ℕ) = i + N * (k + (s : ℕ)) by ring]
    exact (Nat.ModEq.mul_left' N (by
      rw [Nat.ModEq, Nat.mod_mod, Nat.add_mod_mod, Nat.add_comm k])).add_left i
  rw [hcomp, CodingTheory.indexedCompleteWeight_comp_equiv]

private lemma indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hN_pos : 0 < N) (hnN : n * N = Fintype.card F ^ 2 - 1)
    (hfin : Module.finrank F (irreducibleCyclicCode F γ N n) = 2) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ i ∈ Finset.range N,
        CodingTheory.completeWeightMonomial (CodingTheory.indexedCompleteWeight
          (alphaOrderIdx α) (traceCodeword F γ N n (γ ^ i))) := by
  classical
  have hα_prim := isPrimitiveRoot_alpha hq2 hγ hα
  have hγ' : IsPrimitiveRoot γ (Fintype.card E - 1) := by rwa [hq2]
  have hN_dvd : N ∣ Fintype.card E - 1 := ⟨n, by rw [hq2, ← hnN, mul_comm]⟩
  have hdiv : (Fintype.card E - 1) / N = n := by rw [hq2, ← hnN, Nat.mul_div_cancel _ hN_pos]
  have hC : (irreducibleCyclicCode F γ N n : Set (Fin n → F)).Finite := Set.toFinite _
  have hinj := traceCodeword_injective_of_finrank_eq_two hq2 hfin
  have htoFinset : hC.toFinset = Finset.univ.image (traceCodeword F γ N n) := by
    ext v; simp [SetLike.mem_coe, mem_irreducibleCyclicCode_iff, eq_comm]
  rw [Set.indexedCompleteWeightEnumerator_eq_sum _ hC, htoFinset,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E)),
    show traceCodeword F γ N n 0 = 0 from by ext k; simp,
    CodingTheory.indexedCompleteWeight_zero (alphaOrderIdx_ne_zero hα_prim),
    CodingTheory.completeWeightMonomial_zero, sum_erase_zero_eq_sum_range_cyclotomicClassFinset hγ'
      hN_pos hN_dvd, Finset.mul_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hterm : ∀ a ∈ cyclotomicClassFinset γ N i, CodingTheory.completeWeightMonomial
        (CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a)) =
      CodingTheory.completeWeightMonomial (CodingTheory.indexedCompleteWeight
        (alphaOrderIdx α) (traceCodeword F γ N n (γ ^ i))) := fun a ha ↦ by
    rw [mem_cyclotomicClassFinset_iff hγ' hN_pos hN_dvd] at ha
    rw [indexedCompleteWeight_traceCodeword_const_on_cyclotomicClass hγ hnN _ ha]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cyclotomicClassFinset hγ' hN_pos hN_dvd,
    hdiv, nsmul_eq_mul, MvPolynomial.C_eq_natCast]

private lemma completeWeightEnumerator_eq_of_indexed {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ} {ι : Type*}
    {s : Finset ι} {f : ι → MvPolynomial (Fin (Fintype.card F - 1)) ℤ}
    (hind : Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ s, f j) :
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ s,
        CodingTheory.homogenizeAt (alphaOrderIdx α) (0 : F) n (f j) := by
  classical
  have hα_prim := isPrimitiveRoot_alpha hq2 hγ hα
  have hone : CodingTheory.homogenizeAt (alphaOrderIdx α) (0 : F) n
      (1 : MvPolynomial (Fin (Fintype.card F - 1)) ℤ) = MvPolynomial.X (0 : F) ^ n := by
    rw [← CodingTheory.completeWeightMonomial_zero,
      CodingTheory.homogenizeAt_completeWeightMonomial _ (0 : F) (by simp)]; simp
  have hsmul : MvPolynomial.C (n : ℤ) * ∑ j ∈ s, f j = (n : ℤ) • ∑ j ∈ s, f j := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [← Set.homogenizeAt_indexedCompleteWeightEnumerator (alphaOrderIdx_ne_zero hα_prim)
      (alphaOrderIdx_injective hα_prim) (alphaOrderIdx_surjective hα_prim),
    Fintype.card_fin, hind, map_add, hone, hsmul, LinearMap.map_smul, map_sum,
    Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma completeWeightEnumerator_one_weight {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hgcd : Nat.gcd (Fintype.card F + 1) N = 1)
    (hn_fact : n = (Fintype.card F + 1) * ((Fintype.card F - 1) / N))
    {s : Finset ℕ} {w : ℕ → Fin (Fintype.card F - 1) → ℕ}
    (hind : Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ s, CodingTheory.completeWeightMonomial (w j))
    (hw : ∀ j ∈ s, ∃ a : E, a ≠ 0 ∧
      CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) = w j) :
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ s,
        MvPolynomial.X (0 : F) ^ ((Fintype.card F - 1) / N) *
          ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^ w j k := by
  classical
  have hα_prim := isPrimitiveRoot_alpha hq2 hγ hα
  rw [completeWeightEnumerator_eq_of_indexed hq2 hγ hα hind]
  refine congrArg (MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ·)
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  obtain ⟨a, ha0, ha⟩ := hw j hj
  have hsum : ∑ k : Fin (Fintype.card F - 1), w j k =
      Fintype.card F * ((Fintype.card F - 1) / N) := by
    rw [← ha, CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm
        (alphaOrderIdx_ne_zero hα_prim) (alphaOrderIdx_injective hα_prim)
        (alphaOrderIdx_surjective hα_prim),
      hammingNorm_traceCodeword_of_gcd_eq_one hq2 hγ hnN hgcd ha0, hn_fact,
      show (Fintype.card F + 1) * ((Fintype.card F - 1) / N) * Fintype.card F =
        (Fintype.card F + 1) * (Fintype.card F * ((Fintype.card F - 1) / N)) by ring,
      Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  have hle : ∑ k, w j k ≤ n := by
    rw [hsum, hn_fact, Nat.add_mul, one_mul]; exact Nat.le_add_right _ _
  have hsub : n - ∑ k, w j k = (Fintype.card F - 1) / N := by
    rw [hsum, hn_fact, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [CodingTheory.homogenizeAt_completeWeightMonomial _ _ hle, hsub]

private lemma completeWeightEnumerator_two_weight {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    {s : Finset ℕ} {w₀ w₁ : ℕ → Fin (Fintype.card F - 1) → ℕ}
    (hind : Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ s,
        (CodingTheory.completeWeightMonomial (w₀ j) + CodingTheory.completeWeightMonomial (w₁ j)))
    (hw₀ : ∀ j ∈ s, ∃ a : E,
      CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) = w₀ j)
    (hw₁ : ∀ j ∈ s, ∃ a : E,
      CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) = w₁ j) :
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ s,
        (MvPolynomial.X (0 : F) ^ (n - ∑ k, w₀ j k) *
            ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^ w₀ j k +
          MvPolynomial.X (0 : F) ^ (n - ∑ k, w₁ j k) *
            ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^ w₁ j k) := by
  classical
  have hα_prim := isPrimitiveRoot_alpha hq2 hγ hα
  have hle_of : ∀ (a : E) (w : Fin (Fintype.card F - 1) → ℕ),
      CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) = w →
      ∑ k, w k ≤ n := fun a w ha ↦ by
    rw [← ha, CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm
      (alphaOrderIdx_ne_zero hα_prim) (alphaOrderIdx_injective hα_prim)
      (alphaOrderIdx_surjective hα_prim)]
    exact hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin _)
  rw [completeWeightEnumerator_eq_of_indexed hq2 hγ hα hind]
  refine congrArg (MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ·)
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  obtain ⟨a₀, ha₀⟩ := hw₀ j hj; obtain ⟨a₁, ha₁⟩ := hw₁ j hj
  rw [map_add, CodingTheory.homogenizeAt_completeWeightMonomial _ _ (hle_of a₀ _ ha₀),
    CodingTheory.homogenizeAt_completeWeightMonomial _ _ (hle_of a₁ _ ha₁)]

end Helpers

/-! ### Section V-D: Theorem 3 for $\mathcal{C}_{q-1}$ -/

section SectionVD

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

/-- **Theorem 3 (`\label{teodos}`, cyclicity)**: $\mathcal{C}_{q-1}$ is cyclic of length `q + 1`. -/
theorem isCyclicCode_irreducibleCyclicCode_sub_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    TauCeti.IsCyclicCode (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :=
  isCyclicCode_irreducibleCyclicCode F (hq2 ▸ hγ) (hq2 ▸ prod_succ_sub_one Fintype.one_lt_card)

/-- **Theorem 3 (`\label{teodos}`, dimension)**: $\mathrm{ord}_{q+1}(q) = 2$ and
$\dim_F \mathcal{C}_{q-1} = 2$. -/
theorem finrank_irreducibleCyclicCode_sub_one'
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    orderOf (Fintype.card F : ZMod (Fintype.card F + 1)) = 2 ∧
      Module.finrank F
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) = 2 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card; have hprod := prod_succ_sub_one hq
  refine ⟨orderOf_card_zmod_eq_two hq le_rfl ⟨Fintype.card F - 1, hprod.symm⟩, ?_⟩
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · exact finrank_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hprod
      (gcd_succ_eq_one hq dvd_rfl (Or.inl hq_even))
  · have hgcd := gcd_succ_eq_two hq hq_odd (Nat.Odd.sub_odd hq_odd odd_one) dvd_rfl
    exact finrank_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hprod (by omega) (by omega)

/-- **Theorem 3 (`\label{teodos}`, weight distribution, even `q`)**: one-weight with weight `q`. -/
theorem weightDistribution_irreducibleCyclicCode_sub_one_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) (hq_even : Even (Fintype.card F)) (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ (Fintype.card F - 1)
        (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) w =
      if w = 0 then 1 else if w = Fintype.card F then Fintype.card F ^ 2 - 1 else 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hwd := weightDistribution_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ
    (prod_succ_sub_one hq) (gcd_succ_eq_one hq dvd_rfl (Or.inl hq_even)) w
  rwa [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hwd

/-- **Theorem 3 (`\label{teodos}`, weight dist., odd `q`)**: two-weight (`q - 1`, `q + 1`). -/
theorem weightDistribution_irreducibleCyclicCode_sub_one_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) (hq_odd : Odd (Fintype.card F)) (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ (Fintype.card F - 1)
        (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) w =
      if w = 0 then 1 else if w = Fintype.card F - 1 then (Fintype.card F ^ 2 - 1) / 2
      else if w = Fintype.card F + 1 then (Fintype.card F ^ 2 - 1) / 2 else 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hgcd := gcd_succ_eq_two hq hq_odd (Nat.Odd.sub_odd hq_odd odd_one) dvd_rfl
  have hwd := weightDistribution_irreducibleCyclicCode_of_two_le_gcd hq2 hγ
    (prod_succ_sub_one hq) (by omega) (by omega) w
  dsimp only at hwd; rw [hgcd, Nat.mul_div_cancel_left _ (Nat.succ_pos _), Nat.mul_one] at hwd
  rwa [show Fintype.card F + 1 - 2 = Fintype.card F - 1 by omega] at hwd

/-- **Theorem 3 (`\label{teodos}`, combined weight distribution)** for $\mathcal{C}_{q-1}$. -/
theorem weightDistribution_irreducibleCyclicCode_sub_one [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ (Fintype.card F - 1)
        (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) w =
      if Even (Fintype.card F) then
        (if w = 0 then 1 else if w = Fintype.card F then Fintype.card F ^ 2 - 1 else 0)
      else (if w = 0 then 1 else if w = Fintype.card F - 1 then (Fintype.card F ^ 2 - 1) / 2
        else if w = Fintype.card F + 1 then (Fintype.card F ^ 2 - 1) / 2 else 0) := by
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h)]
    exact weightDistribution_irreducibleCyclicCode_sub_one_even hq2 hγ hq_even w
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hq_odd))]
    exact weightDistribution_irreducibleCyclicCode_sub_one_odd hq2 hγ hq_odd w

/-- **Theorem 3 (`\label{teodos}`, even `q`)**: indexed CWE of $\mathcal{C}_{q-1}$. -/
theorem indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F)) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α) (irreducibleCyclicCode F γ
        (Fintype.card F - 1) (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) =
      1 + MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) *
        ∑ j ∈ Finset.range (Fintype.card F - 1), CodingTheory.completeWeightMonomial
          ((TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ j) (weightVecEven α)) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hN_odd : Odd (Fintype.card F - 1) := by rcases hq_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
  have hE_dvd : Fintype.card F - 1 ∣ Fintype.card E - 1 :=
    ⟨Fintype.card F + 1, by rw [hq2, ← prod_succ_sub_one hq, mul_comm]⟩
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add hq2 hγ hα (by omega)
      (prod_succ_sub_one hq) (finrank_irreducibleCyclicCode_sub_one' hq2 hγ).2,
    sum_range_bijective_mod hN_odd.pos _ (odd_two_mul_add_injOn hN_odd 1)]
  refine congrArg (1 + MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) * ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj := pow_mem_cyclotomicClass_of_modEq (hq2 ▸ hγ) (by omega) hE_dvd
    (Nat.mod_modEq (2 * j + 1) (Fintype.card F - 1))
  rw [indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass hq2 hγ hα hq_even j hj]

/-- **Theorem 3 (`\label{teodos}`, odd `q`, `vecRepeat`)**: indexed CWE of $\mathcal{C}_{q-1}$. -/
theorem indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α) (irreducibleCyclicCode F γ
        (Fintype.card F - 1) (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) =
      1 + MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) *
        ∑ j ∈ Finset.range ((Fintype.card F - 1) / 2),
          (CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hh_pos
              ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j)
                (weightVecOddZero α))) +
           CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hh_pos
              ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j)
                (weightVecOddOne α)))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))).symm
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add hq2 hγ hα (by omega)
    (prod_succ_sub_one hq) (finrank_irreducibleCyclicCode_sub_one' hq2 hγ).2]
  refine congrArg (1 + MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) * ·) ?_
  rw [congrArg Finset.range hhalf, sum_range_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
      hq2 hγ hα hq_odd hh_pos j ⟨0, by simp⟩,
    indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
      hq2 hγ hα hq_odd hh_pos j ⟨0, by simp⟩]

/-- **Theorem 3 (`\label{teodos}`, odd `q`, `vecSelfConcat`)**: CWE of $\mathcal{C}_{q-1}$. -/
theorem indexedCompleteWeightEnumerator_sub_one_odd_vecSelfConcat [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2)) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α) (irreducibleCyclicCode F γ
        (Fintype.card F - 1) (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) =
      1 + MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) *
        ∑ j ∈ Finset.range ((Fintype.card F - 1) / 2),
          (CodingTheory.completeWeightMonomial (vecSelfConcat hhalf
              ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j)
                (weightVecOddZero α))) +
           CodingTheory.completeWeightMonomial (vecSelfConcat hhalf
              ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j)
                (weightVecOddOne α)))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hh_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd hq2 hγ hα hq_odd hh_pos]
  simp_rw [vecRepeat_eq_vecSelfConcat hhalf hh_pos]

/-- **Theorem 3 (`\label{teodos}`, homogeneous CWE, Remark 1, even `q`)**. -/
theorem completeWeightEnumerator_irreducibleCyclicCode_sub_one_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F)) :
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ (Fintype.card F - 1)
        (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) =
      MvPolynomial.X (0 : F) ^ (Fintype.card F + 1) +
        MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) *
          ∑ j ∈ Finset.range (Fintype.card F - 1), MvPolynomial.X (0 : F) *
            ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^
              ((TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ j) (weightVecEven α) k) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hdiv : (Fintype.card F - 1) / (Fintype.card F - 1) = 1 := Nat.div_self (by omega)
  have hres := completeWeightEnumerator_one_weight hq2 hγ hα (prod_succ_sub_one hq)
    (gcd_succ_eq_one hq dvd_rfl (Or.inl hq_even)) (by rw [hdiv, mul_one])
    (indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_even hq2 hγ hα hq_even)
    fun j _ ↦ ⟨γ ^ (2 * j + 1), pow_ne_zero _ (hγ.ne_zero (sq_sub_one_pos hq).ne'),
      indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass hq2 hγ hα hq_even j
        ⟨0, by simp⟩⟩
  rwa [hdiv, pow_one] at hres

/-- **Theorem 3 (`\label{teodos}`, homogeneous CWE, Remark 1, odd `q`)**. -/
theorem completeWeightEnumerator_irreducibleCyclicCode_sub_one_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (hh_pos : 0 < (Fintype.card F - 1) / 2) :
    let w0 := fun j : ℕ ↦ vecRepeat (Fintype.card F - 1) hh_pos
      ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddZero α))
    let w1 := fun j : ℕ ↦ vecRepeat (Fintype.card F - 1) hh_pos
      ((TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ j) (weightVecOddOne α))
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ (Fintype.card F - 1)
        (Fintype.card F + 1) : Set (Fin (Fintype.card F + 1) → F)) =
      MvPolynomial.X (0 : F) ^ (Fintype.card F + 1) +
        MvPolynomial.C ((Fintype.card F + 1 : ℕ) : ℤ) *
          ∑ j ∈ Finset.range ((Fintype.card F - 1) / 2),
            (MvPolynomial.X (0 : F) ^ (Fintype.card F + 1 - ∑ k, w0 j k) *
                ∏ k, MvPolynomial.X (alphaOrderIdx α k) ^ w0 j k +
              MvPolynomial.X (0 : F) ^ (Fintype.card F + 1 - ∑ k, w1 j k) *
                ∏ k, MvPolynomial.X (alphaOrderIdx α k) ^ w1 j k) :=
  completeWeightEnumerator_two_weight hq2 hγ hα
    (indexedCompleteWeightEnumerator_irreducibleCyclicCode_sub_one_odd hq2 hγ hα hq_odd hh_pos)
    (fun j _ ↦ ⟨γ ^ (2 * j),
      indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
        hq2 hγ hα hq_odd hh_pos j ⟨0, by simp⟩⟩)
    (fun j _ ↦ ⟨γ ^ (2 * j + 1),
      indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
        hq2 hγ hα hq_odd hh_pos j ⟨0, by simp⟩⟩)

end SectionVD

/-! ### Section V-E: Code parameters, block decomposition, and Theorem 4 -/

section SectionVE

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

/-- **Section V-E (`\label{teotres}`, parameters)**: length, `orderOf (q : ZMod n) = 2`,
dimension `2`, and one-weight or two-weight Hamming distribution for $\mathcal{C}_N$ with
`N ∣ q - 1`. -/
theorem irreducibleCyclicCode_dvd_params [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card F - 1) (hnN : n * N = Fintype.card F ^ 2 - 1) :
    n = (Fintype.card F ^ 2 - 1) / N ∧ Fintype.card F + 1 ≤ n ∧
      n = (Fintype.card F + 1) * ((Fintype.card F - 1) / N) ∧
      TauCeti.IsCyclicCode (irreducibleCyclicCode F γ N n) ∧
      orderOf (Fintype.card F : ZMod n) = 2 ∧
      Module.finrank F (irreducibleCyclicCode F γ N n) = 2 ∧
      ((Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ Odd N)) →
        Nat.gcd (Fintype.card F + 1) N = 1 ∧
        (∀ w : ℕ, Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
          if w = 0 then 1
          else if w = Fintype.card F * ((Fintype.card F - 1) / N) then Fintype.card F ^ 2 - 1
          else 0) ∧
        n * Fintype.card F / (Fintype.card F + 1) = Fintype.card F * ((Fintype.card F - 1) / N)) ∧
      ((Odd (Fintype.card F) ∧ Even N) →
        Nat.gcd (Fintype.card F + 1) N = 2 ∧ 2 < Fintype.card F + 1 ∧
        (∀ w : ℕ, Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
          if w = 0 then 1
          else if w = n - 2 * n / (Fintype.card F + 1) then (Fintype.card F ^ 2 - 1) / 2
          else if w = n then (Fintype.card F ^ 2 - 1) / 2 else 0) ∧
        n - 2 * n / (Fintype.card F + 1) = n * (Fintype.card F - 1) / (Fintype.card F + 1)) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set t := (Fintype.card F - 1) / N
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos
  have hNt : N * t = Fintype.card F - 1 := Nat.mul_div_cancel' hN_dvd
  have hn_fact : n = (Fintype.card F + 1) * t := Nat.eq_of_mul_eq_mul_right hN_pos (by
    rw [hnN, ← prod_succ_sub_one hq, ← hNt]; ring)
  have hle : Fintype.card F + 1 ≤ n := hn_fact ▸ Nat.le_mul_of_pos_right _ ht_pos
  have hfin : Module.finrank F (irreducibleCyclicCode F γ N n) = 2 := by
    rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
    · exact finrank_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hnN
        (gcd_succ_eq_one hq hN_dvd (Or.inl hq_even))
    · rcases Nat.even_or_odd N with hN_even | hN_odd
      · have hgcd := gcd_succ_eq_two hq hq_odd hN_even hN_dvd
        exact finrank_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hnN (by omega) (by omega)
      · exact finrank_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hnN
          (gcd_succ_eq_one hq hN_dvd (Or.inr hN_odd))
  refine ⟨Nat.eq_div_of_mul_eq_left hN_pos.ne' hnN, hle, hn_fact,
    isCyclicCode_irreducibleCyclicCode F (hq2 ▸ hγ) (hq2 ▸ hnN),
    orderOf_card_zmod_eq_two hq hle ⟨N, hnN.symm⟩, hfin, fun hcase ↦ ?_, ?_⟩
  · have hu := gcd_succ_eq_one hq hN_dvd (hcase.imp id And.right)
    have hw_eq : n * Fintype.card F / (Fintype.card F + 1) = Fintype.card F * t := by
      rw [hn_fact, show (Fintype.card F + 1) * t * Fintype.card F =
        (Fintype.card F + 1) * (Fintype.card F * t) by ring,
        Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    exact ⟨hu, fun w ↦ by
      rw [weightDistribution_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hnN hu w, hw_eq], hw_eq⟩
  · rintro ⟨hq_odd, hN_even⟩
    have hu := gcd_succ_eq_two hq hq_odd hN_even hN_dvd
    rcases hq_odd with ⟨m, hm⟩; have hq_ge3 : 3 ≤ Fintype.card F := by omega
    have hw_sub : n - 2 * n / (Fintype.card F + 1) =
        n * (Fintype.card F - 1) / (Fintype.card F + 1) := by
      rw [hn_fact, show 2 * ((Fintype.card F + 1) * t) = (Fintype.card F + 1) * (2 * t) by ring,
        show (Fintype.card F + 1) * t * (Fintype.card F - 1) =
          (Fintype.card F + 1) * ((Fintype.card F - 1) * t) by ring,
        Nat.mul_div_cancel_left _ (Nat.succ_pos _), Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      have hle2 : 2 * t ≤ (Fintype.card F + 1) * t := Nat.mul_le_mul_right t (by omega)
      zify [show 1 ≤ Fintype.card F by omega, hle2]; ring
    refine ⟨hu, by omega, fun w ↦ ?_, hw_sub⟩
    have hwd := weightDistribution_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hnN
      (by omega) (by omega) w
    dsimp only at hwd
    rwa [hu, show Fintype.card F + 1 - 2 = Fintype.card F - 1 by omega, Nat.mul_one, ← hw_sub]
      at hwd

omit [Fintype E] in
/-- **Section V-E (codeword block decomposition)**: `indexedCompleteWeight` of
`traceCodeword F γ N n a` splits via `Fin ((q - 1) / N) × Fin (q + 1) ≃ Fin n`. -/
theorem indexedCompleteWeight_traceCodeword_eq_sum
    {γ : E} {α : F} {N n : ℕ} (hN_pos : 0 < N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) (a : E) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) =
      ∑ m ∈ Finset.range ((Fintype.card F - 1) / N),
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
          (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) (a * γ ^ (N * m))) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card; set t := (Fintype.card F - 1) / N
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos
  have hNt : N * t = Fintype.card F - 1 := Nat.mul_div_cancel' hN_dvd
  have hn_eq : n = t * (Fintype.card F + 1) := Nat.eq_of_mul_eq_mul_right hN_pos (by
    rw [hnN, ← prod_succ_sub_one hq, ← hNt]; ring)
  let e : Fin t × Fin (Fintype.card F + 1) ≃ Fin n :=
    { toFun := fun p ↦ ⟨(p.1 : ℕ) + t * (p.2 : ℕ), by rw [hn_eq]; nlinarith [p.1.2, p.2.2]⟩
      invFun := fun k ↦ (⟨(k : ℕ) % t, Nat.mod_lt _ ht_pos⟩,
        ⟨(k : ℕ) / t, Nat.div_lt_of_lt_mul (hn_eq ▸ k.2)⟩)
      left_inv := fun p ↦ Prod.ext
        (Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.2]))
        (Fin.ext (by simp [Nat.mul_comm t, Nat.add_mul_div_right _ _ ht_pos,
          Nat.div_eq_of_lt p.1.2]))
      right_inv := fun k ↦ Fin.ext (Nat.mod_add_div (k : ℕ) t) }
  ext j
  rw [Finset.sum_apply, CodingTheory.indexedCompleteWeight_apply,
    ← CodingTheory.wordSymbolCount_comp_equiv e, CodingTheory.wordSymbolCount_eq_card_filter,
    Finset.card_filter, Fintype.sum_prod_type]
  have hfin_sum : ∀ mf : Fin t,
      (∑ s : Fin (Fintype.card F + 1),
          if (traceCodeword F γ N n a ∘ e) (mf, s) = alphaOrderIdx α j then 1 else 0) =
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
          (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
            (a * γ ^ (N * (mf : ℕ)))) j := fun mf ↦ by
    rw [CodingTheory.indexedCompleteWeight_apply, CodingTheory.wordSymbolCount_eq_card_filter,
      Finset.card_filter]
    refine Fintype.sum_congr _ _ fun s ↦ congrArg (if · = alphaOrderIdx α j then 1 else 0) (by
      simp only [Function.comp_apply, traceCodeword_apply]; congr 1
      change a * γ ^ (N * ((mf : ℕ) + t * (s : ℕ))) = _
      rw [mul_add, ← mul_assoc, hNt, pow_add, mul_assoc])
  simp_rw [hfin_sum]
  exact Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
    (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) (a * γ ^ (N * m))) j) t

private lemma sum_indexedCompleteWeight_traceCodeword_shift
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) (α : F)
    {N n : ℕ} (hN_pos : 0 < N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) {l : ℕ} {a : E} (ha : a ∈ cyclotomicClass γ N l) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) =
      ∑ m ∈ Finset.range ((Fintype.card F - 1) / N),
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
          (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) (γ ^ (l + N * m))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card; set t := (Fintype.card F - 1) / N
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) hN_dvd) hN_pos
  have hNt : N * t = Fintype.card F - 1 := Nat.mul_div_cancel' hN_dvd
  have hF_dvd : Fintype.card F - 1 ∣ Fintype.card E - 1 :=
    ⟨Fintype.card F + 1, by rw [hq2, ← prod_succ_sub_one hq, mul_comm]⟩
  rcases ha with ⟨k, rfl⟩; rw [indexedCompleteWeight_traceCodeword_eq_sum hN_pos hN_dvd hnN]
  have hterm : ∀ m : ℕ, CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
          (γ ^ (l + N * k) * γ ^ (N * m))) =
      CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
          (γ ^ (l + N * ((m + k) % t)))) := fun m ↦ by
    rw [← pow_add]
    have hmod : l + N * k + N * m ≡ l + N * ((m + k) % t) [MOD Fintype.card F - 1] := by
      rw [show l + N * k + N * m = l + N * (m + k) by ring, ← hNt]
      exact (Nat.ModEq.mul_left' N (Nat.mod_modEq (m + k) t).symm).add_left l
    exact indexedCompleteWeight_traceCodeword_const_on_cyclotomicClass hγ (prod_succ_sub_one hq)
      _ (pow_mem_cyclotomicClass_of_modEq (hq2 ▸ hγ) (by omega) hF_dvd hmod)
  simp_rw [hterm]
  exact sum_range_add_mod ht_pos k (fun m ↦ CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
    (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) (γ ^ (l + N * m))))

/-- **Section V-E (codeword weight, even `q`)**: for `a ∈ cyclotomicClass γ N i` with
`(2 * j + 1) % N = i % N`, `indexedCompleteWeight` is `vecRepeat ... (σ^j (vecFold W N))`. -/
theorem indexedCompleteWeight_traceCodeword_dvd_even_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) {i j : ℕ} (hmod : (2 * j + 1) % N = i % N)
    {a : E} (ha : a ∈ cyclotomicClass γ N i) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) =
      vecRepeat (Fintype.card F - 1) hN_pos
        ((TauCeti.cyclicShiftEquiv ℕ N ^ j) (vecFold (weightVecEven α) N)) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card; set t := (Fintype.card F - 1) / N
  have hNt : N * t = Fintype.card F - 1 := Nat.mul_div_cancel' hN_dvd
  have ht_odd : Odd t := by
    rcases hq_even with ⟨m, hm⟩
    exact Odd.of_dvd_nat (⟨m - 1, by omega⟩ : Odd (Fintype.card F - 1))
      ⟨N, by rw [← hNt, mul_comm]⟩
  have hE_dvd : N ∣ Fintype.card E - 1 := ⟨n, by rw [hq2, ← hnN, mul_comm]⟩
  have hF_dvd : Fintype.card F - 1 ∣ Fintype.card E - 1 :=
    ⟨Fintype.card F + 1, by rw [hq2, ← prod_succ_sub_one hq, mul_comm]⟩
  have ha' : a ∈ cyclotomicClass γ N (2 * j + 1) := by
    rw [cyclotomicClass_mod (hq2 ▸ hγ) hN_pos hE_dvd, hmod,
      ← cyclotomicClass_mod (hq2 ▸ hγ) hN_pos hE_dvd]; exact ha
  rw [sum_indexedCompleteWeight_traceCodeword_shift hq2 hγ α hN_pos hN_dvd hnN ha',
    sum_range_bijective_mod ht_odd.pos _ (odd_two_mul_add_injOn ht_odd 0)]
  have hterm : ∀ r : ℕ, CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
          (γ ^ (2 * j + 1 + N * ((2 * r + 0) % t)))) =
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ (j + N * r)) (weightVecEven α) :=
    fun r ↦ by
      have hmod_r : 2 * j + 1 + N * ((2 * r + 0) % t) ≡ 2 * (j + N * r) + 1
          [MOD Fintype.card F - 1] := by
        rw [show 2 * (j + N * r) + 1 = 2 * j + 1 + N * (2 * r + 0) by ring, ← hNt]
        exact (Nat.ModEq.mul_left' N (Nat.mod_modEq _ t)).add_left (2 * j + 1)
      exact indexedCompleteWeight_traceCodeword_even_of_mem_cyclotomicClass hq2 hγ hα hq_even
        (j + N * r) (pow_mem_cyclotomicClass_of_modEq (hq2 ▸ hγ) (by omega) hF_dvd hmod_r)
  simp_rw [hterm]
  exact sum_cyclicShiftEquiv_pow_add_mul_eq_vecRepeat_vecFold hN_pos hN_dvd j (weightVecEven α)

/-- **Section V-E (codeword weight, odd `q`, even `N`)**: for `a ∈ cyclotomicClass γ N i` with
`i % N = 2 * j + v` (`v < 2`), weight is `vecRepeat ... (σ^j (vecFold W_v (N/2)))`. -/
theorem indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hNeven : Even N) (hN2_pos : 0 < N / 2) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) {i j v : ℕ} (hv : v < 2)
    (hmod : i % N = 2 * j + v) {a : E} (ha : a ∈ cyclotomicClass γ N i) :
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) =
      vecRepeat (Fintype.card F - 1) hN2_pos
        ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j)
          (vecFold (if v = 0 then weightVecOddZero α else weightVecOddOne α) (N / 2))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hN_pos : 0 < N := by obtain ⟨c, rfl⟩ := hNeven; omega
  have hN2 : 2 * (N / 2) = N := Nat.mul_div_cancel' (even_iff_two_dvd.mp hNeven)
  have hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))).symm
  have hh_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hdvd_mk : (Fintype.card F - 1) / 2 ∣ Fintype.card F - 1 := ⟨2, by omega⟩
  have hE_dvd : N ∣ Fintype.card E - 1 := ⟨n, by rw [hq2, ← hnN, mul_comm]⟩
  have ha' : a ∈ cyclotomicClass γ N (2 * j + v) := by
    rw [cyclotomicClass_mod (hq2 ▸ hγ) hN_pos hE_dvd, hmod] at ha; exact ha
  rw [sum_indexedCompleteWeight_traceCodeword_shift hq2 hγ α hN_pos hN_dvd hnN ha']
  have hterm : ∀ m : ℕ, CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) (γ ^ (2 * j + v + N * m))) =
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ (j + (N / 2) * m))
        (vecRepeat (Fintype.card F - 1) hh_pos
          (if v = 0 then weightVecOddZero α else weightVecOddOne α)) := fun m ↦ by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · have hmem : γ ^ (2 * j + 0 + N * m) ∈
          cyclotomicClass γ (Fintype.card F - 1) (2 * (j + (N / 2) * m)) :=
        ⟨0, congrArg (γ ^ ·) (by
          simp only [mul_zero, add_zero]
          rw [show 2 * (j + (N / 2) * m) = 2 * j + (2 * (N / 2)) * m by ring, hN2])⟩
      simp only [↓reduceIte]
      rw [indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
          hq2 hγ hα hq_odd hh_pos (j + (N / 2) * m) hmem,
        ← cyclicShiftEquiv_pow_vecRepeat hh_pos hdvd_mk]
    · obtain rfl : v = 1 := by omega
      have hmem : γ ^ (2 * j + 1 + N * m) ∈
          cyclotomicClass γ (Fintype.card F - 1) (2 * (j + (N / 2) * m) + 1) :=
        ⟨0, congrArg (γ ^ ·) (by
          simp only [mul_zero, add_zero]
          rw [show 2 * (j + (N / 2) * m) + 1 = 2 * j + 1 + (2 * (N / 2)) * m by ring, hN2])⟩
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
          hq2 hγ hα hq_odd hh_pos (j + (N / 2) * m) hmem,
        ← cyclicShiftEquiv_pow_vecRepeat hh_pos hdvd_mk]
  simp_rw [hterm]
  exact sum_cyclicShiftEquiv_pow_div_two_vecRepeat_eq hhalf hh_pos hNeven hN_pos hN_dvd j _

/-- **Section V-E (codeword weight, odd `q`, odd `N`)**: for `a ∈ cyclotomicClass γ N i`,
`indexedCompleteWeight` is `vecRepeat ... (σ^j (vecFold (W₀ + σ^e(W₁)) N))`. -/
theorem indexedCompleteWeight_traceCodeword_dvd_odd_odd_of_mem_cyclotomicClass [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hN_odd : Odd N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) {i : ℕ} {a : E} (ha : a ∈ cyclotomicClass γ N i) :
    let j := if i % N % 2 = 0 then (i % N) / 2 else (i % N + N) / 2
    let e := (N - 1) / 2
    CodingTheory.indexedCompleteWeight (alphaOrderIdx α) (traceCodeword F γ N n a) =
      vecRepeat (Fintype.card F - 1) hN_pos ((TauCeti.cyclicShiftEquiv ℕ N ^ j)
        (vecFold (weightVecOddZero α + (TauCeti.cyclicShiftEquiv ℕ
          ((Fintype.card F - 1) / 2) ^ e) (weightVecOddOne α)) N)) := by
  intro j e
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hhalf : Fintype.card F - 1 = 2 * ((Fintype.card F - 1) / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one))).symm
  have hh_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hdvd_mk : (Fintype.card F - 1) / 2 ∣ Fintype.card F - 1 := ⟨2, by omega⟩
  have hE_dvd : N ∣ Fintype.card E - 1 := ⟨n, by rw [hq2, ← hnN, mul_comm]⟩
  have ha' : a ∈ cyclotomicClass γ N (2 * j) := by
    rw [cyclotomicClass_mod (hq2 ▸ hγ) hN_pos hE_dvd,
      odd_half_shift_mod_eq hN_odd (Nat.mod_lt i hN_pos),
      ← cyclotomicClass_mod (hq2 ▸ hγ) hN_pos hE_dvd]; exact ha
  have hNt : N * ((Fintype.card F - 1) / N) = Fintype.card F - 1 := Nat.mul_div_cancel' hN_dvd
  have h2 : 2 ∣ N * ((Fintype.card F - 1) / N) := by
    rw [hNt]; exact even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one)
  have ht_even : (Fintype.card F - 1) / N = 2 * (((Fintype.card F - 1) / N) / 2) :=
    (Nat.mul_div_cancel' (hN_odd.coprime_two_left.dvd_of_dvd_mul_left h2)).symm
  have hN_eq : N = 2 * e + 1 := by rcases hN_odd with ⟨m, rfl⟩; dsimp [e]; omega
  rw [sum_indexedCompleteWeight_traceCodeword_shift hq2 hγ α hN_pos hN_dvd hnN ha',
    congrArg Finset.range ht_even, sum_range_two_mul]
  have hterm : ∀ r : ℕ, (CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
          (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
            (γ ^ (2 * j + N * (2 * r)))) +
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α)
          (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1)
            (γ ^ (2 * j + N * (2 * r + 1))))) =
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ (j + N * r))
        (vecRepeat (Fintype.card F - 1) hh_pos (weightVecOddZero α)) +
      (TauCeti.cyclicShiftEquiv ℕ (Fintype.card F - 1) ^ (j + e + N * r))
        (vecRepeat (Fintype.card F - 1) hh_pos (weightVecOddOne α)) := fun r ↦ by
    have hm0 : γ ^ (2 * j + N * (2 * r)) ∈
        cyclotomicClass γ (Fintype.card F - 1) (2 * (j + N * r)) :=
      ⟨0, congrArg (γ ^ ·) (by simp only [mul_zero, add_zero]; ring)⟩
    have hm1 : γ ^ (2 * j + N * (2 * r + 1)) ∈
        cyclotomicClass γ (Fintype.card F - 1) (2 * (j + e + N * r) + 1) :=
      ⟨0, congrArg (γ ^ ·) (by simp only [mul_zero, add_zero]; rw [hN_eq]; ring)⟩
    rw [indexedCompleteWeight_traceCodeword_odd_even_of_mem_cyclotomicClass_vecRepeat
        hq2 hγ hα hq_odd hh_pos (j + N * r) hm0,
      indexedCompleteWeight_traceCodeword_odd_odd_of_mem_cyclotomicClass_vecRepeat
        hq2 hγ hα hq_odd hh_pos (j + e + N * r) hm1,
      ← cyclicShiftEquiv_pow_vecRepeat hh_pos hdvd_mk,
      ← cyclicShiftEquiv_pow_vecRepeat hh_pos hdvd_mk]
  simp_rw [hterm]
  exact sum_cyclicShiftEquiv_pow_odd_vecRepeat_add_eq hhalf hh_pos hN_odd hN_dvd j e
    (weightVecOddZero α) (weightVecOddOne α)

/-- **Theorem 4**: indexed CWE of $\mathcal{C}_N$
for even `q`. -/
theorem indexedCompleteWeightEnumerator_irreducibleCyclicCode_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N, CodingTheory.completeWeightMonomial
        (vecRepeat (Fintype.card F - 1) hN_pos
          ((TauCeti.cyclicShiftEquiv ℕ N ^ j) (vecFold (weightVecEven α) N))) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hN_odd : Odd N := by
    rcases hq_even with ⟨m, hm⟩
    exact Odd.of_dvd_nat (⟨m - 1, by omega⟩ : Odd (Fintype.card F - 1)) hN_dvd
  have hfin := (irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN).2.2.2.2.2.1
  have hE_dvd : N ∣ Fintype.card E - 1 := ⟨n, by rw [hq2, ← hnN, mul_comm]⟩
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add hq2 hγ hα hN_pos hnN hfin,
    sum_range_bijective_mod hN_odd.pos _ (odd_two_mul_add_injOn hN_odd 1)]
  refine congrArg (1 + MvPolynomial.C (n : ℤ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj := pow_mem_cyclotomicClass_of_modEq (hq2 ▸ hγ) hN_pos hE_dvd (Nat.mod_modEq (2 * j + 1) N)
  rw [indexedCompleteWeight_traceCodeword_dvd_even_of_mem_cyclotomicClass
    hq2 hγ hα hq_even hN_pos hN_dvd hnN rfl hj]

/-- **Theorem 4**: indexed CWE of $\mathcal{C}_N$
for odd `q`, even `N`. -/
theorem indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hNeven : Even N) (hN2_pos : 0 < N / 2) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range (N / 2),
        (CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hN2_pos
            ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j) (vecFold (weightVecOddZero α) (N / 2)))) +
         CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hN2_pos
            ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j) (vecFold (weightVecOddOne α) (N / 2))))) := by
  have hN_pos : 0 < N := by obtain ⟨c, rfl⟩ := hNeven; omega
  have hN_eq : N = 2 * (N / 2) := by obtain ⟨c, rfl⟩ := hNeven; omega
  have hfin := (irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN).2.2.2.2.2.1
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add hq2 hγ hα hN_pos hnN hfin]
  refine congrArg (1 + MvPolynomial.C (n : ℤ) * ·) ?_
  rw [congrArg Finset.range hN_eq, sum_range_two_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < N / 2 := Finset.mem_range.mp hj
  have h0 := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
    hq2 hγ hα hq_odd hNeven hN2_pos hN_dvd hnN (i := 2 * j) (v := 0) (by decide)
    (Nat.mod_eq_of_lt (by omega)) (a := γ ^ (2 * j)) ⟨0, by simp⟩
  have h1 := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
    hq2 hγ hα hq_odd hNeven hN2_pos hN_dvd hnN (i := 2 * j + 1) (v := 1) (by decide)
    (Nat.mod_eq_of_lt (by omega)) (a := γ ^ (2 * j + 1)) ⟨0, by simp⟩
  simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1; rw [h0, h1]

/-- **Theorem 4**: indexed CWE of $\mathcal{C}_N$
for odd `q`, odd `N`. -/
theorem indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hNodd : Odd N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    let e := (N - 1) / 2
    Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
        (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N, CodingTheory.completeWeightMonomial
        (vecRepeat (Fintype.card F - 1) hN_pos ((TauCeti.cyclicShiftEquiv ℕ N ^ j) (vecFold
          (weightVecOddZero α + (TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ e)
            (weightVecOddOne α)) N))) := by
  intro e
  have hfin := (irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN).2.2.2.2.2.1
  rw [indexedCompleteWeightEnumerator_irreducibleCyclicCode_eq_one_add hq2 hγ hα hN_pos hnN hfin,
    sum_range_bijective_mod hNodd.pos _ (odd_two_mul_add_injOn hNodd 0)]
  refine congrArg (1 + MvPolynomial.C (n : ℤ) * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hw := indexedCompleteWeight_traceCodeword_dvd_odd_odd_of_mem_cyclotomicClass
    hq2 hγ hα hq_odd hN_pos hNodd hN_dvd hnN (i := (2 * j + 0) % N)
    (a := γ ^ ((2 * j + 0) % N)) ⟨0, by simp⟩
  dsimp only at hw
  rw [add_zero, Nat.mod_mod, odd_half_shift_two_mul_mod_eq hNodd (Finset.mem_range.mp hj)] at hw
  simp only [add_zero]
  exact congrArg CodingTheory.completeWeightMonomial hw

/-- **Theorem 4**: combined summary of parameters, Hamming weight
distribution, and `\label{teo3eq1}`–`\label{teo3eq3}` for $\mathcal{C}_N$ (`N ∣ q - 1`). -/
theorem theorem_four_completeWeightDistribution [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ} (hN_pos : 0 < N)
    (hN_dvd : N ∣ Fintype.card F - 1) (hnN : n * N = Fintype.card F ^ 2 - 1) :
    n = (Fintype.card F ^ 2 - 1) / N ∧ TauCeti.IsCyclicCode (irreducibleCyclicCode F γ N n) ∧
      orderOf (Fintype.card F : ZMod n) = 2 ∧ Module.finrank F (irreducibleCyclicCode F γ N n) = 2 ∧
      (Even (Fintype.card F) →
        (∀ w : ℕ, Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
          if w = 0 then 1
          else if w = Fintype.card F * ((Fintype.card F - 1) / N) then Fintype.card F ^ 2 - 1
          else 0) ∧
        Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
            (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
          1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N, CodingTheory.completeWeightMonomial
            (vecRepeat (Fintype.card F - 1) hN_pos
              ((TauCeti.cyclicShiftEquiv ℕ N ^ j) (vecFold (weightVecEven α) N)))) ∧
      (Odd (Fintype.card F) → Even N → ∀ (hN2_pos : 0 < N / 2),
        (∀ w : ℕ, Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
          if w = 0 then 1
          else if w = n - 2 * n / (Fintype.card F + 1) then (Fintype.card F ^ 2 - 1) / 2
          else if w = n then (Fintype.card F ^ 2 - 1) / 2 else 0) ∧
        Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
            (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
          1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range (N / 2),
            (CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hN2_pos
                ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j)
                  (vecFold (weightVecOddZero α) (N / 2)))) +
             CodingTheory.completeWeightMonomial (vecRepeat (Fintype.card F - 1) hN2_pos
                ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j)
                  (vecFold (weightVecOddOne α) (N / 2)))))) ∧
      (Odd (Fintype.card F) → Odd N →
        (∀ w : ℕ, Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
          if w = 0 then 1
          else if w = Fintype.card F * ((Fintype.card F - 1) / N) then Fintype.card F ^ 2 - 1
          else 0) ∧
        Set.indexedCompleteWeightEnumerator (alphaOrderIdx α)
            (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
          1 + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N, CodingTheory.completeWeightMonomial
            (vecRepeat (Fintype.card F - 1) hN_pos ((TauCeti.cyclicShiftEquiv ℕ N ^ j)
              (vecFold (weightVecOddZero α +
                (TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ ((N - 1) / 2))
                  (weightVecOddOne α)) N)))) := by
  have hp := irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN
  refine ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    fun hq_even ↦ ⟨(hp.2.2.2.2.2.2.1 (Or.inl hq_even)).2.1,
      indexedCompleteWeightEnumerator_irreducibleCyclicCode_even hq2 hγ hα hq_even hN_pos hN_dvd
        hnN⟩,
    fun hq_odd hNeven hN2_pos ↦ ⟨(hp.2.2.2.2.2.2.2 ⟨hq_odd, hNeven⟩).2.2.1,
      indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_even hq2 hγ hα hq_odd hNeven
        hN2_pos hN_dvd hnN⟩,
    fun hq_odd hNodd ↦ ⟨(hp.2.2.2.2.2.2.1 (Or.inr ⟨hq_odd, hNodd⟩)).2.1,
      indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_odd hq2 hγ hα hq_odd hN_pos hNodd
        hN_dvd hnN⟩⟩

/-- **Theorem 4 (`\label{teotres}`, homogeneous CWE, Remark 1, even `q`)**. -/
theorem completeWeightEnumerator_irreducibleCyclicCode_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N,
        MvPolynomial.X (0 : F) ^ ((Fintype.card F - 1) / N) *
          ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^
            (vecRepeat (Fintype.card F - 1) hN_pos
              ((TauCeti.cyclicShiftEquiv ℕ N ^ j) (vecFold (weightVecEven α) N)) k) :=
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  completeWeightEnumerator_one_weight hq2 hγ hα hnN (gcd_succ_eq_one hq hN_dvd (Or.inl hq_even))
    (irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN).2.2.1
    (indexedCompleteWeightEnumerator_irreducibleCyclicCode_even hq2 hγ hα hq_even hN_pos hN_dvd hnN)
    fun j _ ↦ ⟨γ ^ (2 * j + 1), pow_ne_zero _ (hγ.ne_zero (sq_sub_one_pos hq).ne'),
      indexedCompleteWeight_traceCodeword_dvd_even_of_mem_cyclotomicClass
        hq2 hγ hα hq_even hN_pos hN_dvd hnN rfl ⟨0, by simp⟩⟩

/-- **Theorem 4 (`\label{teotres}`, homogeneous CWE, Remark 1, odd `q`, even `N`)**. -/
theorem completeWeightEnumerator_irreducibleCyclicCode_odd_even [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hNeven : Even N) (hN2_pos : 0 < N / 2) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    let w0 := fun j : ℕ ↦ vecRepeat (Fintype.card F - 1) hN2_pos
      ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j) (vecFold (weightVecOddZero α) (N / 2)))
    let w1 := fun j : ℕ ↦ vecRepeat (Fintype.card F - 1) hN2_pos
      ((TauCeti.cyclicShiftEquiv ℕ (N / 2) ^ j) (vecFold (weightVecOddOne α) (N / 2)))
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range (N / 2),
        (MvPolynomial.X (0 : F) ^ (n - ∑ k, w0 j k) *
            ∏ k, MvPolynomial.X (alphaOrderIdx α k) ^ w0 j k +
          MvPolynomial.X (0 : F) ^ (n - ∑ k, w1 j k) *
            ∏ k, MvPolynomial.X (alphaOrderIdx α k) ^ w1 j k) :=
  completeWeightEnumerator_two_weight hq2 hγ hα
    (indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_even
      hq2 hγ hα hq_odd hNeven hN2_pos hN_dvd hnN)
    (fun j hj ↦ ⟨γ ^ (2 * j), by
      have hj_lt : j < N / 2 := Finset.mem_range.mp hj
      have hN_eq : N = 2 * (N / 2) := by obtain ⟨c, rfl⟩ := hNeven; omega
      have h0 := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
        hq2 hγ hα hq_odd hNeven hN2_pos hN_dvd hnN (i := 2 * j) (v := 0) (by decide)
        (Nat.mod_eq_of_lt (by omega)) (a := γ ^ (2 * j)) ⟨0, by simp⟩
      simp only [↓reduceIte] at h0; exact h0⟩)
    (fun j hj ↦ ⟨γ ^ (2 * j + 1), by
      have hj_lt : j < N / 2 := Finset.mem_range.mp hj
      have hN_eq : N = 2 * (N / 2) := by obtain ⟨c, rfl⟩ := hNeven; omega
      have h1 := indexedCompleteWeight_traceCodeword_dvd_odd_even_of_mem_cyclotomicClass
        hq2 hγ hα hq_odd hNeven hN2_pos hN_dvd hnN (i := 2 * j + 1) (v := 1) (by decide)
        (Nat.mod_eq_of_lt (by omega)) (a := γ ^ (2 * j + 1)) ⟨0, by simp⟩
      simp only [Nat.one_ne_zero, ↓reduceIte] at h1; exact h1⟩)

/-- **Theorem 4 (`\label{teotres}`, homogeneous CWE, Remark 1, odd `q`, odd `N`)**. -/
theorem completeWeightEnumerator_irreducibleCyclicCode_odd_odd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {N n : ℕ} (hN_pos : 0 < N) (hNodd : Odd N) (hN_dvd : N ∣ Fintype.card F - 1)
    (hnN : n * N = Fintype.card F ^ 2 - 1) :
    let e := (N - 1) / 2
    Set.completeWeightEnumerator (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      MvPolynomial.X (0 : F) ^ n + MvPolynomial.C (n : ℤ) * ∑ j ∈ Finset.range N,
        MvPolynomial.X (0 : F) ^ ((Fintype.card F - 1) / N) *
          ∏ k : Fin (Fintype.card F - 1), MvPolynomial.X (alphaOrderIdx α k) ^
            (vecRepeat (Fintype.card F - 1) hN_pos ((TauCeti.cyclicShiftEquiv ℕ N ^ j)
              (vecFold (weightVecOddZero α +
                (TauCeti.cyclicShiftEquiv ℕ ((Fintype.card F - 1) / 2) ^ e) (weightVecOddOne α))
                N)) k) :=
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  completeWeightEnumerator_one_weight hq2 hγ hα hnN (gcd_succ_eq_one hq hN_dvd (Or.inr hNodd))
    (irreducibleCyclicCode_dvd_params hq2 hγ hN_pos hN_dvd hnN).2.2.1
    (indexedCompleteWeightEnumerator_irreducibleCyclicCode_odd_odd
      hq2 hγ hα hq_odd hN_pos hNodd hN_dvd hnN)
    fun j hj ↦ ⟨γ ^ (2 * j), pow_ne_zero _ (hγ.ne_zero (sq_sub_one_pos hq).ne'), by
      have hwt := indexedCompleteWeight_traceCodeword_dvd_odd_odd_of_mem_cyclotomicClass
        hq2 hγ hα hq_odd hN_pos hNodd hN_dvd hnN (i := 2 * j) (a := γ ^ (2 * j)) ⟨0, by simp⟩
      dsimp only at hwt
      rwa [odd_half_shift_two_mul_mod_eq hNodd (Finset.mem_range.mp hj)] at hwt⟩

end SectionVE

end Papers.arxiv_2506_11349
