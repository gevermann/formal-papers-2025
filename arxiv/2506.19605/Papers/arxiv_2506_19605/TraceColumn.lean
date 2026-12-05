module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.DeBruijnStrip
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Trace Structure and Column Occurrence Criteria in Algebraic De Bruijn Tori

Formalizes Sections 3.4 and 3.5 of Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without
Zeros: A Field-Theoretic Perspective* (`arXiv:2506.19605v1`), over finite field towers
`F ⊆ K ⊆ E`.

## Main declarations

* **Sec. 3.4**: `traceTorusColumn`, `shiftedDBSeq`, `traceTorusColumn_eq_trace_mul_pow`,
  `intermediateField_pow_right_primitive`, `shiftedDBSeq_ne_zero`, `traceTorusColumn_dichotomy`,
  `traceTorusColumn_eq_of_frobenius_conj`, `traceTorusColumn_eq_shiftedDBSeq_iff`.
* **Repaired Thm. 3.4**: `trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff`,
  `X_pow_sub_one_eq_prod_zmod`, `X_pow_sub_one_separable`,
  `normalizedFactors_X_pow_sub_one_toFinset_eq_image_minpoly`,
  `X_pow_sub_one_eq_prod_normalizedFactors`, `occurs_shiftedDBSeq_iff`,
  `card_traceTorusColumn_eq_shiftedDBSeq`.
* **Sec. 3.5**: `algebraMap_trace_quadratic`, `algebraMap_trace_gamma_pow`,
  `trace_gamma_pow_eq_zero_iff`, `irreducible_quadratic_of_trace_gamma_pow`,
  `card_irreducible_quadratic_trace_one`, `card_nonzero_trace_gamma_pow`,
  `occurs_shiftedDBSeq_iff_irreducible_quadratic`,
  `card_traceTorusColumn_eq_shiftedDBSeq_of_irreducible_quadratic`.

## Formalization Notes

* **Thm. 3.4 (L344--363)**: When `d = deg m_O < k = [𝔽_{p^n} : 𝔽_{p^m}]`, the trace is
  `-(k / d)` times the subleading coefficient (e.g., `𝔽_16 / 𝔽_4`, `X - 1 ∣ X^5 - 1`,
  `tr(1) = 0 ≠ 1`); repaired with `-((finrank K E / f.natDegree : ℕ) : K) * coeff (d - 1)`.
* **Sec. 3.5 (L367, L379)**: For `n = 2m`, `orderOf γ = 2^m + 1`, not `2^n + 1`.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField

/-! ### 1. Column Maps, Tower Trace Factorization, and Theorem 3.3 -/

section ColumnDefs

/-- The `j`-th column of `traceDeBruijnTorus F β γ`, viewed as `Fin s → F`. -/
noncomputable def traceTorusColumn (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (s : ℕ) {t : ℕ} (β γ : E) (j : ZMod t) (i : Fin s) : F :=
  traceDeBruijnTorus F β γ ((i.1 : ZMod s), j)

theorem traceTorusColumn_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (s : ℕ) {t : ℕ} (β γ : E) (j : ZMod t) :
    traceTorusColumn F s β γ j = fun i ↦ traceDeBruijnTorus F β γ ((i.1 : ZMod s), j) := by rfl

@[simp, grind =] theorem traceTorusColumn_apply (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] (s : ℕ) {t : ℕ} (β γ : E) (j : ZMod t) (i : Fin s) :
    traceTorusColumn F s β γ j i = traceDeBruijnTorus F β γ ((i.1 : ZMod s), j) := by rfl

/-- The `r`-shifted standard trace De Bruijn sequence `DB_β^[r]` of length `s` over `F`. -/
noncomputable def shiftedDBSeq (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (s : ℕ) (β : K) (r : ℕ) (i : Fin s) : F :=
  shiftSeq r (traceDeBruijnSeq F β) i.1

theorem shiftedDBSeq_def (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (s : ℕ) (β : K) (r : ℕ) :
    shiftedDBSeq F s β r = fun i ↦ shiftSeq r (traceDeBruijnSeq F β) i.1 := by rfl

@[simp, grind =] theorem shiftedDBSeq_apply (F : Type*) {K : Type*} [Field F] [Field K]
    [Algebra F K] (s : ℕ) (β : K) (r : ℕ) (i : Fin s) :
    shiftedDBSeq F s β r i = shiftSeq r (traceDeBruijnSeq F β) i.1 := by rfl

end ColumnDefs

section TowerAndSubfieldSetup

private lemma natCard_eq_pow_finrank {F K : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] : Nat.card K = Nat.card F ^ Module.finrank F K := by
  have := Finite.of_injective (algebraMap F K) (algebraMap F K).injective
  have : Fintype F := Fintype.ofFinite F; have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card (α := K), Nat.card_eq_fintype_card (α := F),
    Module.card_eq_pow_finrank (K := F) (V := K)]

private lemma finite_tower_left {F K E : Type*} [Field F] [Field K] [Field E] [Finite E]
    [Algebra F K] [Algebra K E] : Finite F ∧ Finite K :=
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  ⟨Finite.of_injective (algebraMap F K) (algebraMap F K).injective, hK⟩

private lemma finiteField_char_pow (K : Type*) [Field K] [Finite K] :
    ∃ p k : ℕ, CharP K p ∧ Nat.Prime p ∧ 0 < k ∧ Nat.card K = p ^ k := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' (K := K)
  exact ⟨p, n, hchar, hp, n.pos, by rw [Nat.card_eq_fintype_card (α := K), hcard]⟩

private lemma trace_frobenius_step {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (x : E) : Algebra.trace K E (x ^ Nat.card K) = Algebra.trace K E x := by
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, k, _, hp, _, hcardK⟩ := finiteField_char_pow K
  have : Fact p.Prime := ⟨hp⟩
  have hcharE : CharP E p := charP_of_injective_ringHom (algebraMap K E).injective p
  have hsum (S : Finset ℕ) (f : ℕ → E) :
      (∑ i ∈ S, f i) ^ Nat.card K = ∑ i ∈ S, (f i) ^ Nat.card K := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, hcardK, add_pow_char_pow, ← hcardK, ih, Finset.sum_insert ha]
  have hfrob : (algebraMap K E (Algebra.trace K E x)) ^ Nat.card K =
      algebraMap K E (Algebra.trace K E (x ^ Nat.card K)) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow, hsum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
  conv_lhs at hfrob => rw [← map_pow, Nat.card_eq_fintype_card (α := K), FiniteField.pow_card]
  exact (algebraMap K E).injective hfrob.symm

private lemma trace_frobenius_pow {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (x : E) (k : ℕ) : Algebra.trace K E (x ^ (Nat.card K ^ k)) = Algebra.trace K E x := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_mul, trace_frobenius_step, ih]

/-- Tower trace factorization for columns of the trace De Bruijn torus:
`B_{i,j} = Tr_{K/F}(Tr_{E/K}(γ^j) * β^i)` when `β ∈ K` and `F ⊆ K ⊆ E`. -/
theorem traceTorusColumn_eq_trace_mul_pow {F K E : Type*} [Field F] [Field K] [Field E]
    [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (s : ℕ) {t : ℕ} (β : K) (γ : E) (j : ZMod t) (i : Fin s) :
    traceTorusColumn F s (algebraMap K E β) γ j i =
      Algebra.trace F K (Algebra.trace K E (γ ^ j.val) * β ^ i.1) := by
  obtain ⟨_, _⟩ := finite_tower_left (F := F) (K := K) (E := E)
  rw [traceTorusColumn_apply, traceDeBruijnTorus_apply, deBruijnTorusElem_apply]
  dsimp only
  rw [ZMod.val_natCast_of_lt i.2, ← map_pow, ← Algebra.trace_trace (R := F) (S := K) (T := E)]
  congr 1; rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- For `m ∣ finrank F E`, `s = |F|^m - 1`, `t = (|E| - 1)/s`, and a primitive element `α` of
`E`, the intermediate field `K = F⟮α^t⟯` has `[K : F] = m`, `|K| = |F|^m`, and primitive element
`α^t`. -/
theorem intermediateField_pow_right_primitive {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {m s t : ℕ} (hm : 0 < m) (hmn : m ∣ Module.finrank F E)
    (hs : s = Nat.card F ^ m - 1) (ht : t = (Nat.card E - 1) / s)
    {α : E} (hα : IsPrimitiveElement E α) :
    let K := IntermediateField.adjoin F {α ^ t}
    Module.finrank F K = m ∧ Nat.card K = Nat.card F ^ m ∧
      IsPrimitiveElement K ⟨α ^ t, IntermediateField.mem_adjoin_simple_self F (α ^ t)⟩ := by
  classical
  have hF := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : Fintype F := Fintype.ofFinite F
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hqm1 : 1 < Nat.card F ^ m := one_lt_pow₀ hq1 hm.ne'
  have hs_add : s + 1 = Nat.card F ^ m := by rw [hs]; exact Nat.sub_add_cancel hqm1.le
  obtain ⟨k, hk⟩ := hmn
  have hdvd : s ∣ Nat.card E - 1 := by
    rw [natCard_eq_pow_finrank (F := F) (K := E), hk, pow_mul, hs]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F ^ m) 1 k
  have hst : s * t = Nat.card E - 1 := by rw [ht, Nat.mul_div_cancel' hdvd]
  let K := IntermediateField.adjoin F {α ^ t}
  let β : K := ⟨α ^ t, IntermediateField.mem_adjoin_simple_self F (α ^ t)⟩
  have hβ_ord : orderOf β = s := by
    rw [← orderOf_injective (algebraMap K E).toMonoidHom Subtype.val_injective β]
    exact hα.orderOf_pow_right hst
  have hβ0 : β ≠ 0 := fun h0 ↦ pow_ne_zero t hα.ne_zero (congrArg Subtype.val h0)
  have : Fintype K := Fintype.ofFinite K
  have hcardK_lower : Nat.card F ^ m ≤ Nat.card K := by
    have hu := orderOf_dvd_card (x := Units.mk0 β hβ0)
    rw [← orderOf_units, Units.val_mk0, hβ_ord, Fintype.card_units,
      ← Nat.card_eq_fintype_card (α := K)] at hu
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt Finite.one_lt_card) hu; omega
  have hcardK_upper : Nat.card K ≤ Nat.card F ^ m := by
    obtain ⟨p, r, _, hp, _, hcardF_eq⟩ := finiteField_char_pow F
    have : Fact p.Prime := ⟨hp⟩
    have hcharE : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
    have hpow_add (a b : E) : (a + b) ^ (Nat.card F ^ m) =
        a ^ (Nat.card F ^ m) + b ^ (Nat.card F ^ m) := by
      rw [hcardF_eq, ← pow_mul, add_pow_char_pow]
    have hpow_F (c : F) : c ^ (Nat.card F ^ m) = c := by
      suffices ∀ n : ℕ, c ^ (Nat.card F ^ n) = c from this m
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card (α := F), FiniteField.pow_card]
    let S : IntermediateField F E :=
      { carrier := {x : E | x ^ (Nat.card F ^ m) = x}
        mul_mem' := fun {x y} hx hy ↦ (mul_pow x y _).trans (congrArg₂ (· * ·) hx hy)
        one_mem' := one_pow _
        add_mem' := fun {x y} hx hy ↦ (hpow_add x y).trans (congrArg₂ (· + ·) hx hy)
        zero_mem' := zero_pow (Nat.ne_zero_of_lt hqm1)
        algebraMap_mem' := fun c ↦
          (map_pow (algebraMap F E) c _).symm.trans (congrArg _ (hpow_F c))
        inv_mem' := fun {x} hx ↦ (inv_pow x _).trans (congrArg Inv.inv hx) }
    have hK_le : K ≤ S := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx
      change (α ^ t) ^ (Nat.card F ^ m) = α ^ t
      rw [← hs_add, pow_add, pow_one, hα.pow_right_pow_left hst, one_mul]
    have hdeg : (X ^ (Nat.card F ^ m) - X : K[X]).natDegree = Nat.card F ^ m := by
      rw [natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_X, natDegree_X_pow]; exact hqm1), natDegree_X_pow]
    have hne : (X ^ (Nat.card F ^ m) - X : K[X]) ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg; omega
    have hcard_le : Fintype.card K ≤ (X ^ (Nat.card F ^ m) - X : K[X]).roots.card := by
      rw [← Finset.card_univ]
      refine (Finset.card_le_card fun y _ ↦ Multiset.mem_toFinset.mpr ?_).trans
        (Multiset.toFinset_card_le _)
      rw [mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact Subtype.ext (hK_le y.2)
    rw [Nat.card_eq_fintype_card (α := K)]
    exact hcard_le.trans ((Polynomial.card_roots' _).trans hdeg.le)
  have hcardK : Nat.card K = Nat.card F ^ m := le_antisymm hcardK_upper hcardK_lower
  have hpow_eq : Nat.card F ^ Module.finrank F K = Nat.card F ^ m := by
    rw [← natCard_eq_pow_finrank, hcardK]
  exact ⟨Nat.pow_right_injective hq1 hpow_eq, hcardK,
    by rw [isPrimitiveElement_iff_orderOf_eq, hβ_ord, hcardK, hs]⟩

end TowerAndSubfieldSetup

section ShiftedDBSeqNonzero

/-- Every length-`s` shifted standard trace De Bruijn sequence `shiftedDBSeq F s β r` is
nonzero when `s = Nat.card K - 1` and `β` is primitive in `K`. -/
theorem shiftedDBSeq_ne_zero {F K : Type*} [Field F] [Field K] [Finite K] [Algebra F K]
    {s : ℕ} (hs : s = Nat.card K - 1) {β : K} (hβ : IsPrimitiveElement K β) (r : ℕ) :
    shiftedDBSeq F s β r ≠ 0 := by
  have hF := Finite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hle : Module.finrank F K ≤ s := by
    rw [hs, natCard_eq_pow_finrank (F := F) (K := K)]
    have := (Nat.lt_two_pow_self (n := Module.finrank F K)).trans_le
      (Nat.pow_le_pow_left (Finite.one_lt_card (α := F)) _)
    omega
  intro hzero; apply deBruijnWindow_ne_zero hβ (trace_ne_zero F K) r; ext k
  simpa [deBruijnWindow_apply, shiftedDBSeq_apply, traceDeBruijnSeq_apply, add_comm] using
    congrFun hzero ⟨k.1, lt_of_lt_of_le k.2 hle⟩

end ShiftedDBSeqNonzero

section Theorem3_3

variable {F K E : Type*} [Field F] [Field K] [Field E] [Finite E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- **Theorem 3.3 (1)**: If `Tr_{E/K}(γ^j) = 0`, then the `j`-th column is identically zero. -/
theorem traceTorusColumn_eq_zero_of_trace_eq_zero (s : ℕ) {t : ℕ} (β : K) (γ : E) {j : ZMod t}
    (h0 : Algebra.trace K E (γ ^ j.val) = 0) :
    traceTorusColumn F s (algebraMap K E β) γ j = 0 := by
  ext i; rw [traceTorusColumn_eq_trace_mul_pow, h0, zero_mul, map_zero, Pi.zero_apply]

/-- **Theorem 3.3 (2)**: If `Tr_{E/K}(γ^j) = β^r`, then the `j`-th column is `DB_β^[r]`. -/
theorem traceTorusColumn_eq_shiftedDBSeq_of_trace_eq_pow (s : ℕ) {t : ℕ} (β : K) (γ : E)
    {j : ZMod t} {r : ℕ} (hr : Algebra.trace K E (γ ^ j.val) = β ^ r) :
    traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r := by
  ext i; rw [traceTorusColumn_eq_trace_mul_pow, hr, ← pow_add, shiftedDBSeq_apply,
    shiftSeq_traceDeBruijnSeq_apply, add_comm]

/-- **Theorem 3.3 (Dichotomy)**: Every column `j` is either zero (when `Tr_{E/K}(γ^j) = 0`) or a
cyclic shift `DB_β^[r]` (when `Tr_{E/K}(γ^j) = β^r`). -/
theorem traceTorusColumn_dichotomy {s t : ℕ} (hs : s = Nat.card K - 1) {β : K}
    (hβ : IsPrimitiveElement K β) (γ : E) (j : ZMod t) :
    (Algebra.trace K E (γ ^ j.val) = 0 ∧ traceTorusColumn F s (algebraMap K E β) γ j = 0) ∨
      ∃ r : Fin s, Algebra.trace K E (γ ^ j.val) = β ^ r.1 ∧
        traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r.1 := by
  by_cases h0 : Algebra.trace K E (γ ^ j.val) = 0
  · exact Or.inl ⟨h0, traceTorusColumn_eq_zero_of_trace_eq_zero s β γ h0⟩
  · have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
    obtain ⟨k, hk⟩ := hβ.exists_pow_eq h0
    let r : Fin s :=
      ⟨k % s, Nat.mod_lt k (by rw [hs]; exact Nat.sub_pos_of_lt Finite.one_lt_card)⟩
    have hr : Algebra.trace K E (γ ^ j.val) = β ^ r.1 := by
      rw [← hk]; change β ^ k = β ^ (k % s); rw [hs, hβ.pow_mod_card_sub_one k]
    exact Or.inr ⟨r, hr, traceTorusColumn_eq_shiftedDBSeq_of_trace_eq_pow s β γ hr⟩

/-- **Frobenius Invariance**: If `γ^{j'}` and `γ^j` are Frobenius conjugates over `K`, then
columns `j'` and `j` are equal. -/
theorem traceTorusColumn_eq_of_frobenius_conj (s : ℕ) {t : ℕ} (β : K) (γ : E) {j j' : ZMod t}
    {k : ℕ} (hconj : γ ^ j'.val = (γ ^ j.val) ^ (Nat.card K ^ k)) :
    traceTorusColumn F s (algebraMap K E β) γ j' =
      traceTorusColumn F s (algebraMap K E β) γ j := by
  ext i; rw [traceTorusColumn_eq_trace_mul_pow, traceTorusColumn_eq_trace_mul_pow,
    hconj, trace_frobenius_pow]

/-- **Column Characterization**: A column `j` equals `DB_β^[r]` if and only if
`Tr_{E/K}(γ^j) = β^r`. -/
theorem traceTorusColumn_eq_shiftedDBSeq_iff {s t : ℕ} (hs : s = Nat.card K - 1) {β : K}
    (hβ : IsPrimitiveElement K β) (γ : E) (j : ZMod t) (r : ℕ) :
    traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r ↔
      Algebra.trace K E (γ ^ j.val) = β ^ r := by
  refine ⟨fun hcol ↦ ?_, traceTorusColumn_eq_shiftedDBSeq_of_trace_eq_pow s β γ⟩
  obtain ⟨_, _⟩ := finite_tower_left (F := F) (K := K) (E := E)
  have hs_pos : 0 < s := by rw [hs]; exact Nat.sub_pos_of_lt Finite.one_lt_card
  rcases traceTorusColumn_dichotomy (F := F) hs hβ γ j with ⟨_, hcol0⟩ | ⟨r₀, hr₀, hcol₀⟩
  · exfalso; rw [hcol0] at hcol; exact shiftedDBSeq_ne_zero hs hβ r hcol.symm
  · let r₁ : Fin s := ⟨r % s, Nat.mod_lt r hs_pos⟩
    have hβ_mod : β ^ r₁.1 = β ^ r := by
      change β ^ (r % s) = β ^ r; rw [hs, hβ.pow_mod_card_sub_one r]
    have hnat : shiftSeq r₀.1 (traceDeBruijnSeq F β) = shiftSeq r₁.1 (traceDeBruijnSeq F β) := by
      ext m
      have hm := congrFun (hcol₀.symm.trans hcol) ⟨m % s, Nat.mod_lt m hs_pos⟩
      simp only [shiftedDBSeq_apply, shiftSeq_traceDeBruijnSeq_apply] at hm ⊢
      have hpow_m (u : ℕ) : β ^ (u + m) = β ^ (u + m % s) := by
        rw [pow_add, pow_add, hs, hβ.pow_mod_card_sub_one m]
      rw [hpow_m r₀.1, hpow_m r₁.1, pow_add β r₁.1, hβ_mod, ← pow_add]; exact hm
    have heq : (⟨r₀.1, hs ▸ r₀.2⟩ : Fin (Nat.card K - 1)) = ⟨r₁.1, hs ▸ r₁.2⟩ :=
      injective_shiftSeq_traceDeBruijnSeq hβ hnat
    rw [hr₀, congrArg Fin.val heq, hβ_mod]

end Theorem3_3

/-! ### 2. Repaired Theorem 3.4: Occurrence Criterion and Multiplicity -/

section Theorem3_4

/-- For any `j : ZMod t`, `Tr_{E/K}(γ^j) = -([E : K] / deg(minpoly K (γ^j))) * coeff_{d-1}`. -/
theorem trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff {K E : Type*}
    [Field K] [Field E] [Finite E] [Algebra K E] {t : ℕ} (γ : E) (j : ZMod t) :
    Algebra.trace K E (γ ^ j.val) =
      -(((Module.finrank K E / (minpoly K (γ ^ j.val)).natDegree : ℕ) : K) *
        (minpoly K (γ ^ j.val)).coeff ((minpoly K (γ ^ j.val)).natDegree - 1)) := by
  have hK : Finite K := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have hpos : 0 < (minpoly K (γ ^ j.val)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (γ ^ j.val))
  rw [Algebra.trace_eq_neg_finrank_adjoin_mul_coeff_minpoly (γ ^ j.val),
    Nat.eq_div_of_mul_eq_right hpos.ne' (minpoly.natDegree_mul_finrank_adjoin (γ ^ j.val))]

private lemma zmod_pow_injective {E : Type*} [Field E] {t : ℕ} [NeZero t] {γ : E}
    (hγ : orderOf γ = t) : Function.Injective (fun j : ZMod t ↦ γ ^ j.val) := fun j₁ j₂ hij ↦
  ZMod.val_injective t (pow_injOn_Iio_orderOf
    ((ZMod.val_lt j₁).trans_eq hγ.symm) ((ZMod.val_lt j₂).trans_eq hγ.symm) hij)

private lemma ne_zero_of_orderOf_pos {E : Type*} [MonoidWithZero E] [Nontrivial E] {t : ℕ}
    [NeZero t] {γ : E} (hγ : orderOf γ = t) : γ ≠ 0 := fun h0 ↦ by
  rw [h0, orderOf_zero] at hγ; exact NeZero.ne t hγ.symm

/-- When `orderOf γ = t` and `t ≠ 0`, `X^t - 1 = ∏ j : ZMod t, (X - C (γ ^ j.val))` in `E[X]`. -/
theorem X_pow_sub_one_eq_prod_zmod {E : Type*} [Field E] {t : ℕ} [NeZero t]
    {γ : E} (hγ : orderOf γ = t) :
    (X ^ t - 1 : E[X]) = ∏ j : ZMod t, (X - C (γ ^ j.val)) := by
  have hγt : γ ^ t = 1 := by rw [← hγ, pow_orderOf_eq_one]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
    (monic_X_pow_sub_C 1 (NeZero.ne t)) (Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ((zmod_pow_injective hγ).ne hne)).isUnit)
      fun j _ ↦ by
        rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm, pow_mul, hγt, one_pow, sub_self]) ?_
  rw [natDegree_prod_of_monic (s := Finset.univ) (f := fun j : ZMod t ↦ X - C (γ ^ j.val))
    (fun _ _ ↦ monic_X_sub_C _)]
  have h1 : (X ^ t - 1 : E[X]).natDegree ≤ t := by compute_degree!
  refine h1.trans_eq ((Finset.sum_congr rfl fun x _ ↦ natDegree_X_sub_C (γ ^ x.val)).trans
    (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one])).symm

/-- For a finite field extension `E / K` and `t ∣ |E| - 1` (`t ≠ 0`), `X^t - 1` is separable
over `K`. -/
theorem X_pow_sub_one_separable (K : Type*) {E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] {t : ℕ} (ht : t ∣ Nat.card E - 1) :
    (X ^ t - 1 : K[X]).Separable := by
  rw [Polynomial.X_pow_sub_one_separable_iff]
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨p, k, _, hp, hk, hcardK⟩ := finiteField_char_pow K
  intro h0; rw [CharP.cast_eq_zero_iff K p t] at h0
  have hpE : p ∣ Nat.card E := by
    rw [natCard_eq_pow_finrank (F := K) (K := E), hcardK, ← pow_mul]
    exact dvd_pow_self p (mul_ne_zero hk.ne' Module.finrank_pos.ne')
  have h1 := Nat.dvd_sub hpE (h0.trans ht)
  rw [Nat.sub_sub_self Finite.card_pos] at h1; exact hp.not_dvd_one h1

private lemma orderOf_dvd_card_sub_one {E : Type*} [Field E] [Finite E] {t : ℕ} [NeZero t]
    {γ : E} (hγ : orderOf γ = t) : t ∣ Nat.card E - 1 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have hdvd := orderOf_dvd_card (x := Units.mk0 γ (ne_zero_of_orderOf_pos hγ))
  rwa [← orderOf_units, Units.val_mk0, hγ, Fintype.card_units,
    ← Nat.card_eq_fintype_card (α := E)] at hdvd

private lemma X_pow_sub_one_ne_zero (K : Type*) [Field K] {t : ℕ} [NeZero t] :
    (X ^ t - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_C 1 (NeZero.ne t)).ne_zero

private lemma minpoly_mem_normalizedFactors_X_pow_sub_one {K E : Type*} [Field K] [Field E]
    [Finite E] [Algebra K E] [DecidableEq K] {t : ℕ} [NeZero t] {γ : E} (hγ : orderOf γ = t)
    (j : ZMod t) :
    minpoly K (γ ^ j.val) ∈ UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X]) := by
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have hγt : γ ^ t = 1 := by rw [← hγ, pow_orderOf_eq_one]
  rw [Polynomial.mem_normalizedFactors_iff (X_pow_sub_one_ne_zero K)]
  refine ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral _),
    minpoly.monic (Algebra.IsIntegral.isIntegral _), minpoly.dvd K (γ ^ j.val) ?_⟩
  rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hγt, one_pow, sub_self]

private lemma card_filter_minpoly_eq_natDegree {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] [DecidableEq K] {t : ℕ} [NeZero t] {γ : E} (hγ : orderOf γ = t) {f : K[X]}
    (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])) :
    (Finset.univ.filter (fun j : ZMod t ↦ minpoly K (γ ^ j.val) = f)).card = f.natDegree := by
  classical
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨hf_irr, hf_monic, hf_dvd⟩ :=
    (Polynomial.mem_normalizedFactors_iff (X_pow_sub_one_ne_zero K)).mp hf
  have hP_sepE : (X ^ t - 1 : E[X]).Separable := by
    simpa [Polynomial.map_sub, Polynomial.map_pow] using
      (X_pow_sub_one_separable K (orderOf_dvd_card_sub_one hγ)).map (f := algebraMap K E)
  have hf_dvdE : f.map (algebraMap K E) ∣ (X ^ t - 1 : E[X]) := by
    simpa [Polynomial.map_sub, Polynomial.map_pow] using
      Polynomial.map_dvd (algebraMap K E) hf_dvd
  have hf_splits : (f.map (algebraMap K E)).Splits :=
    ((Polynomial.splits_prod_iff (fun _ _ ↦ (monic_X_sub_C _).ne_zero)).mpr
      fun _ _ ↦ Polynomial.Splits.X_sub_C _).of_dvd
      (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
      (by rwa [← X_pow_sub_one_eq_prod_zmod hγ])
  have hroots_card : (f.map (algebraMap K E)).roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hP_sepE.of_dvd hf_dvdE)),
      hf_splits.natDegree_eq_card_roots.symm, hf_monic.natDegree_map]
  have hbij : (Finset.univ.filter (fun j : ZMod t ↦ minpoly K (γ ^ j.val) = f)).image
      (fun j : ZMod t ↦ γ ^ j.val) = (f.map (algebraMap K E)).roots.toFinset := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.mem_toFinset, mem_roots (hf_monic.map (algebraMap K E)).ne_zero,
      IsRoot.def, eval_map, ← aeval_def]
    refine ⟨by rintro ⟨j, hj, rfl⟩; rw [← hj]; exact minpoly.aeval K (γ ^ j.val), fun hz ↦ ?_⟩
    have hpr : (∏ j : ZMod t, (X - C (γ ^ j.val))).IsRoot z := by
      rw [← X_pow_sub_one_eq_prod_zmod hγ]
      exact IsRoot.dvd (by rw [IsRoot.def, eval_map, ← aeval_def]; exact hz) hf_dvdE
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hpr
    obtain ⟨j, _, hjz⟩ := hpr
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hjz; subst hjz
    exact ⟨j, (minpoly.eq_of_irreducible_of_monic hf_irr hz hf_monic).symm, rfl⟩
  rw [← hroots_card, ← hbij, Finset.card_image_of_injective _ (zmod_pow_injective hγ)]

/-- The irreducible monic factors of `X ^ t - 1` over `K` are precisely the minimal polynomials
`minpoly K (γ ^ j.val)` of the Frobenius orbits in `⟨γ⟩` (Section 3.4, line 347). -/
theorem normalizedFactors_X_pow_sub_one_toFinset_eq_image_minpoly {K E : Type*} [Field K] [Field E]
    [Finite E] [Algebra K E] [DecidableEq K] {t : ℕ} [NeZero t] {γ : E} (hγ : orderOf γ = t) :
    (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).toFinset =
      Finset.univ.image (fun j : ZMod t ↦ minpoly K (γ ^ j.val)) := by
  ext f
  simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hf
    obtain ⟨hf_irr, _, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff (X_pow_sub_one_ne_zero K)).mp hf
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
      rw [card_filter_minpoly_eq_natDegree hγ hf]; exact hf_irr.natDegree_pos)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨j, rfl⟩
    exact minpoly_mem_normalizedFactors_X_pow_sub_one (K := K) hγ j

/-- **Section 3.4 Factorization (line 347)**: Over `K`, `X ^ t - 1` factors as the squarefree
product of the distinct minimal polynomials `m_O(x)` of Frobenius orbits in `⟨γ⟩`. -/
theorem X_pow_sub_one_eq_prod_normalizedFactors {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] [DecidableEq K] {t : ℕ} [NeZero t] {γ : E} (hγ : orderOf γ = t) :
    (X ^ t - 1 : K[X]) =
      ∏ f ∈ (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).toFinset, f := by
  have hsep : (X ^ t - 1 : K[X]).Separable :=
    X_pow_sub_one_separable K (orderOf_dvd_card_sub_one hγ)
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      (X_pow_sub_one_ne_zero K)).mp hsep.squarefree
  have hmon : (X ^ t - 1 : K[X]).Monic := by simpa using monic_X_pow_sub_C (1 : K) (NeZero.ne t)
  have hprod : (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).prod =
      X ^ t - 1 := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors (X ^ t - 1 : K[X])
    rwa [hmon.leadingCoeff, map_one, one_mul] at h
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup, Multiset.map_id', hprod]

/-- **Repaired Theorem 3.4 (Occurrence Criterion)**: `DB_β^[r]` occurs as a column iff
some irreducible factor `f ∈ normalizedFactors (X^t - 1)` over `K` satisfies
`-(([E : K] / deg f : ℕ) : K) * f.coeff (deg f - 1) = β ^ r`. -/
theorem occurs_shiftedDBSeq_iff {F K E : Type*} [Field F] [Field K] [Field E] [Finite E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E] [DecidableEq K]
    {s t : ℕ} [NeZero t] (hs : s = Nat.card K - 1)
    {β : K} (hβ : IsPrimitiveElement K β) {γ : E} (hγ : orderOf γ = t) (r : ℕ) :
    let factors := (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).toFinset
    (∃ j : ZMod t, traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r) ↔
      ∃ f ∈ factors, -(((Module.finrank K E / f.natDegree : ℕ) : K) *
        f.coeff (f.natDegree - 1)) = β ^ r := by
  intro factors; constructor
  · rintro ⟨j, hj⟩
    rw [traceTorusColumn_eq_shiftedDBSeq_iff hs hβ,
      trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff] at hj
    exact ⟨minpoly K (γ ^ j.val),
      Multiset.mem_toFinset.mpr (minpoly_mem_normalizedFactors_X_pow_sub_one (K := K) hγ j), hj⟩
  · rintro ⟨f, hf, hcoeff⟩
    have hf_mem := Multiset.mem_toFinset.mp hf
    obtain ⟨hf_irr, _, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff (X_pow_sub_one_ne_zero K)).mp hf_mem
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
      rw [card_filter_minpoly_eq_natDegree hγ hf_mem]; exact hf_irr.natDegree_pos)
    refine ⟨j, ?_⟩
    rw [traceTorusColumn_eq_shiftedDBSeq_iff hs hβ,
      trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff,
      (Finset.mem_filter.mp hj).2, hcoeff]

/-- **Repaired Theorem 3.4 (Column Multiplicity)**: The number of columns equal to `DB_β^[r]`
is the sum of `deg f` over all irreducible factors `f ∈ normalizedFactors (X^t - 1)` over `K`
satisfying `-(([E : K] / deg f : ℕ) : K) * f.coeff (deg f - 1) = β ^ r`. -/
theorem card_traceTorusColumn_eq_shiftedDBSeq {F K E : Type*} [Field F] [Field K] [Field E]
    [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [DecidableEq F] [DecidableEq K] {s t : ℕ} [NeZero t] (hs : s = Nat.card K - 1)
    {β : K} (hβ : IsPrimitiveElement K β) {γ : E} (hγ : orderOf γ = t) (r : ℕ) :
    let factors := (UniqueFactorizationMonoid.normalizedFactors (X ^ t - 1 : K[X])).toFinset
    (Finset.univ.filter fun j : ZMod t ↦
      traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r).card =
      ∑ f ∈ factors.filter (fun f ↦ -(((Module.finrank K E / f.natDegree : ℕ) : K) *
        f.coeff (f.natDegree - 1)) = β ^ r), f.natDegree := by
  intro factors
  let T := Finset.univ.filter fun j : ZMod t ↦
    traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β r
  have hmaps : ∀ j ∈ T, minpoly K (γ ^ j.val) ∈ factors.filter (fun f ↦
      -(((Module.finrank K E / f.natDegree : ℕ) : K) * f.coeff (f.natDegree - 1)) = β ^ r) :=
    fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      have hj_tr := (traceTorusColumn_eq_shiftedDBSeq_iff hs hβ γ j r).mp hj.2
      rw [trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff] at hj_tr
      exact ⟨Multiset.mem_toFinset.mpr
        (minpoly_mem_normalizedFactors_X_pow_sub_one (K := K) hγ j), hj_tr⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfib : T.filter (fun j : ZMod t ↦ minpoly K (γ ^ j.val) = f) =
      Finset.univ.filter (fun j : ZMod t ↦ minpoly K (γ ^ j.val) = f) := by
    ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hmin
    rw [traceTorusColumn_eq_shiftedDBSeq_iff hs hβ,
      trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff, hmin]
    exact (Finset.mem_filter.mp hf).2
  rw [hfib, card_filter_minpoly_eq_natDegree hγ
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hf).1)]

end Theorem3_4

/-! ### 3. Degree-2 Extensions in Characteristic 2 and Theorem 3.5 -/

section Section3_5

/-- For a quadratic extension `E / K` of finite fields, `Tr_{E/K}(x) = x + x^{|K|}`. -/
theorem algebraMap_trace_quadratic {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hdeg : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.trace K E x) = x + x ^ (Nat.card K) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hdeg, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one]

/-- When `[E : K] = 2` and `orderOf γ = |K| + 1`, `Tr_{E/K}(γ^j) = γ^j + (γ^j)⁻¹`. -/
theorem algebraMap_trace_gamma_pow {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hdeg : Module.finrank K E = 2) {γ : E} (hγ : orderOf γ = Nat.card K + 1)
    (j : ZMod (Nat.card K + 1)) :
    algebraMap K E (Algebra.trace K E (γ ^ j.val)) = γ ^ j.val + (γ ^ j.val)⁻¹ := by
  have hord : γ ^ (Nat.card K + 1) = 1 := by rw [← hγ, pow_orderOf_eq_one]
  have hinv : γ ^ Nat.card K = γ⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
  rw [algebraMap_trace_quadratic hdeg, ← pow_mul, mul_comm, pow_mul, hinv, inv_pow]

private lemma two_dvd_card_of_charP_two (K : Type*) [Field K] [Finite K] [CharP K 2] :
    2 ∣ Nat.card K := by
  obtain ⟨p, k, hchar, _, hk, hcard⟩ := finiteField_char_pow K
  rw [hcard, CharP.eq K hchar ‹CharP K 2›]; exact dvd_pow_self 2 hk.ne'

private lemma coprime_two_card_add_one (K : Type*) [Field K] [Finite K] [CharP K 2] :
    Nat.Coprime 2 (Nat.card K + 1) := by
  obtain ⟨m, hm⟩ := two_dvd_card_of_charP_two K
  rw [Nat.coprime_two_left, Nat.odd_iff]; omega

private lemma zmod_ne_neg_of_ne_zero {K : Type*} [Field K] [Finite K] [CharP K 2]
    {j : ZMod (Nat.card K + 1)} (hj : j ≠ 0) : j ≠ -j := fun hneg ↦ by
  have h2j : (2 : ZMod (Nat.card K + 1)) * j = 0 := by
    rw [two_mul]; nth_rw 2 [hneg]; exact add_neg_cancel j
  exact hj ((ZMod.unitOfCoprime 2 (coprime_two_card_add_one K)).isUnit.mul_right_eq_zero.mp h2j)

private lemma charTwo_add_inv_eq_iff {K : Type*} [Field K] [CharP K 2] {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) : u + u⁻¹ = v + v⁻¹ ↔ u = v ∨ u * v = 1 := by
  have hmul : u * v * (u + u⁻¹ + (v + v⁻¹)) = (u + v) * (u * v + 1) := by
    field_simp [hu, hv]; ring
  rw [← CharTwo.add_eq_zero (a := u + u⁻¹) (b := v + v⁻¹)]
  refine ⟨fun h ↦ (mul_eq_zero.mp (by rw [← hmul, h, mul_zero])).imp
    CharTwo.add_eq_zero.mp CharTwo.add_eq_zero.mp, ?_⟩
  rintro (rfl | huv)
  · exact CharTwo.add_self_eq_zero _
  · have h0 : (u + v) * (u * v + 1) = 0 := by rw [huv, CharTwo.add_self_eq_zero, mul_zero]
    rw [← hmul] at h0; exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hu hv)

private lemma trace_gamma_pow_eq_iff {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    [CharP K 2] (hdeg : Module.finrank K E = 2) {γ : E} (hγ : orderOf γ = Nat.card K + 1)
    (j₁ j₂ : ZMod (Nat.card K + 1)) :
    Algebra.trace K E (γ ^ j₁.val) = Algebra.trace K E (γ ^ j₂.val) ↔ j₁ = j₂ ∨ j₂ = -j₁ := by
  have hcharE : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  have hγ0 : γ ≠ 0 := ne_zero_of_orderOf_pos hγ
  have hγ_ord : γ ^ (Nat.card K + 1) = 1 := by rw [← hγ, pow_orderOf_eq_one]
  have hγ_pow_add (a b : ZMod (Nat.card K + 1)) : γ ^ (a + b).val = γ ^ a.val * γ ^ b.val := by
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) (Nat.card K + 1)]
    rw [pow_add, pow_mul, hγ_ord, one_pow, one_mul]
  rw [← (algebraMap K E).injective.eq_iff, algebraMap_trace_gamma_pow hdeg hγ,
    algebraMap_trace_gamma_pow hdeg hγ,
    charTwo_add_inv_eq_iff (pow_ne_zero _ hγ0) (pow_ne_zero _ hγ0)]
  refine ⟨fun h ↦ h.imp (fun heq ↦ zmod_pow_injective hγ heq) fun hm ↦ eq_neg_of_add_eq_zero_right
      (zmod_pow_injective hγ (by simpa [← hγ_pow_add] using hm)), ?_⟩
  rintro (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (by rw [← hγ_pow_add]; simp)

/-- In characteristic 2 with `[E : K] = 2` and `orderOf γ = |K| + 1`, `Tr_{E/K}(γ^j) = 0`
if and only if `j = 0`. -/
theorem trace_gamma_pow_eq_zero_iff {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    [CharP K 2] (hdeg : Module.finrank K E = 2) {γ : E} (hγ : orderOf γ = Nat.card K + 1)
    (j : ZMod (Nat.card K + 1)) :
    Algebra.trace K E (γ ^ j.val) = 0 ↔ j = 0 := by
  have hcharE : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have hj0 : γ ^ j.val ≠ 0 := pow_ne_zero _ (ne_zero_of_orderOf_pos hγ)
  have hdvd : (Nat.card K + 1) ∣ 2 * j.val ↔ γ ^ (2 * j.val) = 1 :=
    Iff.trans (by rw [hγ]) orderOf_dvd_iff_pow_eq_one
  rw [← map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective,
    algebraMap_trace_gamma_pow hdeg hγ, CharTwo.add_eq_zero,
    ← mul_left_inj' hj0, inv_mul_cancel₀ hj0, ← sq, ← pow_mul, mul_comm,
    ← hdvd, (coprime_two_card_add_one K).symm.dvd_mul_left]
  exact ⟨fun hd ↦ ZMod.val_injective _ (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt j)),
    by rintro rfl; simp⟩

private lemma irreducible_quadratic_iff_no_root {K : Type*} [Field K] (a : K) :
    Irreducible (X ^ 2 + C a * X + 1 : K[X]) ↔
      ∀ x : K, ¬ (X ^ 2 + C a * X + 1 : K[X]).IsRoot x := by
  have hdeg : (X ^ 2 + C a * X + 1 : K[X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + 1 : K[X]).Monic := by monicity!
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmonic
    (by omega) (by omega), Multiset.eq_zero_iff_forall_notMem]
  simp [mem_roots hmonic.ne_zero]

/-- For `j ≠ 0`, `X^2 + Tr_{E/K}(γ^j) X + 1` is irreducible over `K`. -/
theorem irreducible_quadratic_of_trace_gamma_pow {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] [CharP K 2] (hdeg : Module.finrank K E = 2)
    {γ : E} (hγ : orderOf γ = Nat.card K + 1) {j : ZMod (Nat.card K + 1)} (hj : j ≠ 0) :
    Irreducible (X ^ 2 + C (Algebra.trace K E (γ ^ j.val)) * X + 1 : K[X]) := by
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have : Fintype K := Fintype.ofFinite K
  have hcharE : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  rw [irreducible_quadratic_iff_no_root]; intro x hroot
  have hrootE : (algebraMap K E x) ^ 2 + (γ ^ j.val + (γ ^ j.val)⁻¹) *
      algebraMap K E x + 1 = 0 := by
    rw [← algebraMap_trace_gamma_pow hdeg hγ]
    simpa [IsRoot.def] using congrArg (algebraMap K E) hroot.eq_zero
  have hfac : (algebraMap K E x + γ ^ j.val) * (algebraMap K E x + (γ ^ j.val)⁻¹) = 0 := by
    calc _ = (algebraMap K E x) ^ 2 + (γ ^ j.val + (γ ^ j.val)⁻¹) * algebraMap K E x +
            γ ^ j.val * (γ ^ j.val)⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ (pow_ne_zero _ (ne_zero_of_orderOf_pos hγ))]; exact hrootE
  have hpow_card : (algebraMap K E x) ^ Nat.card K = algebraMap K E x := by
    rw [← map_pow, Nat.card_eq_fintype_card (α := K), FiniteField.pow_card]
  have hinv_pow : (γ ^ j.val) ^ Nat.card K = (γ ^ j.val)⁻¹ := add_left_cancel
    ((algebraMap_trace_quadratic hdeg _).symm.trans (algebraMap_trace_gamma_pow hdeg hγ j))
  refine hj ((trace_gamma_pow_eq_zero_iff hdeg hγ j).mp ?_)
  rw [← map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective,
    algebraMap_trace_gamma_pow hdeg hγ, CharTwo.add_eq_zero]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hEq := CharTwo.add_eq_zero.mp h1
    rw [← hEq, hpow_card] at hinv_pow; exact hEq.symm.trans (hinv_pow.trans (congrArg _ hEq))
  · have hEq := CharTwo.add_eq_zero.mp h2
    have h1 := congrArg (fun z : E ↦ z ^ Nat.card K) hEq
    rw [hpow_card, inv_pow, hinv_pow, inv_inv] at h1; exact h1.symm.trans hEq

/-- Over a finite field `K` of characteristic 2, exactly `|K| / 2` polynomials `X^2 + a X + 1`
are irreducible. -/
theorem card_irreducible_quadratic_trace_one (K : Type*) [Field K] [Finite K] [CharP K 2] :
    Nat.card {a : K // Irreducible (X ^ 2 + C a * X + 1 : K[X])} = Nat.card K / 2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, hm⟩ := two_dvd_card_of_charP_two K
  have hm0 : 0 < m := by have := Finite.card_pos (α := K); omega
  let f : Kˣ → K := fun y ↦ (y : K) + (y⁻¹ : K)
  have hf_img (a : K) :
      ¬ Irreducible (X ^ 2 + C a * X + 1 : K[X]) ↔ a ∈ Finset.univ.image f := by
    rw [irreducible_quadratic_iff_no_root, not_forall, Finset.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      simp only [not_not, IsRoot.def, eval_add, eval_pow, eval_mul,
        eval_X, eval_C, eval_one] at hy
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      refine ⟨Units.mk0 y hy0, Finset.mem_univ _, ?_⟩
      have hay : a * y = y ^ 2 + 1 := CharTwo.add_eq_zero.mp (by linear_combination hy)
      dsimp only [f, Units.val_mk0]
      rw [← mul_inv_cancel_right₀ hy0 a, hay, add_mul, sq, mul_inv_cancel_right₀ hy0, one_mul]
    · rintro ⟨u, _, rfl⟩
      refine ⟨(u : K), ?_⟩
      simp only [not_not, IsRoot.def, eval_add, eval_pow, eval_mul, eval_X, eval_C, eval_one, f]
      rw [add_mul, ← sq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
        inv_mul_cancel₀ (Units.ne_zero u), CharTwo.add_self_eq_zero]
  have hf0 : (0 : K) ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [f, CharTwo.add_self_eq_zero]⟩
  have hf_fib_zero : (Finset.univ.filter fun y : Kˣ ↦ f y = 0) = {1} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f,
      CharTwo.add_eq_zero]
    refine ⟨fun h ↦ Units.ext (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp ?_)),
      by rintro rfl; simp⟩
    have h1 : ((y : K) + ((1 : Kˣ) : K)) ^ 2 = (y : K) ^ 2 + 2 * (y : K) + 1 := by simp; ring
    rw [h1, CharTwo.two_eq_zero (R := K), zero_mul, add_zero, sq]
    nth_rw 2 [h]; rw [mul_inv_cancel₀ (Units.ne_zero y), CharTwo.add_self_eq_zero]
  have hf_fib_ne : ∀ a ∈ (Finset.univ.image f).erase 0,
      (Finset.univ.filter fun y : Kˣ ↦ f y = a).card = 2 := fun a ha ↦ by
    obtain ⟨ha0, y, _, rfl⟩ := by simpa [Finset.mem_erase, Finset.mem_image] using ha
    have hy_inv : y ≠ y⁻¹ := fun hinv ↦ ha0 (by
      have h1 : (y : K) = (y : K)⁻¹ := by simpa using congrArg Units.val hinv
      dsimp only [f]; rw [← h1, CharTwo.add_self_eq_zero])
    have hset : (Finset.univ.filter fun z : Kˣ ↦ f z = f y) = {y, y⁻¹} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, charTwo_add_inv_eq_iff (Units.ne_zero z) (Units.ne_zero y)]
      refine ⟨fun h ↦ h.elim (fun hz ↦ Or.inl (Units.ext hz)) fun hm ↦ Or.inr (Units.ext ?_),
        by rintro (rfl | rfl) <;> simp⟩
      rw [Units.val_inv_eq_inv_val]; exact eq_inv_of_mul_eq_one_left hm
    rw [hset, Finset.card_pair hy_inv]
  have hsum : Fintype.card Kˣ = 1 + 2 * ((Finset.univ.image f).card - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.image f)
      (fun y _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ y)),
      ← Finset.add_sum_erase _ _ hf0, hf_fib_zero, Finset.card_singleton,
      Finset.sum_congr rfl hf_fib_ne, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_erase_of_mem hf0]
  have hpos_img : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨0, hf0⟩
  have hcard_img : (Finset.univ.image f).card = Nat.card K / 2 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card (α := K), hm] at hsum; omega
  have hcomp : (Finset.univ.filter fun a : K ↦ Irreducible (X ^ 2 + C a * X + 1 : K[X])) =
      Finset.univ \ Finset.univ.image f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, ← hf_img, not_not]
  rw [Nat.card_eq_fintype_card (α := {a : K // Irreducible (X ^ 2 + C a * X + 1 : K[X])}),
    Fintype.card_subtype, hcomp, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card (α := K), hcard_img, hm]
  omega

private lemma ne_zero_of_trace_eq_pow {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    [CharP K 2] (hdeg : Module.finrank K E = 2) {γ : E} (hγ : orderOf γ = Nat.card K + 1)
    {β : K} (hβ : IsPrimitiveElement K β) {j : ZMod (Nat.card K + 1)} {i : ℕ}
    (hj : Algebra.trace K E (γ ^ j.val) = β ^ i) : j ≠ 0 := fun h0 ↦ by
  subst h0; rw [(trace_gamma_pow_eq_zero_iff hdeg hγ 0).mpr rfl] at hj
  exact pow_ne_zero i hβ.ne_zero hj.symm

/-- **Section 3.5 Distinct Nonzero Trace Count (line 387)**: Among the `|K| + 1` powers of `γ`,
the `|K|` nonzero indices `j ≠ 0` yield exactly `|K| / 2` distinct nonzero trace values
`Tr_{E/K}(γ^j)`. -/
theorem card_nonzero_trace_gamma_pow {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    [CharP K 2] [DecidableEq K] (hdeg : Module.finrank K E = 2) {γ : E}
    (hγ : orderOf γ = Nat.card K + 1) :
    ((Finset.univ.erase (0 : ZMod (Nat.card K + 1))).image
      fun j ↦ Algebra.trace K E (γ ^ j.val)).card = Nat.card K / 2 := by
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  let g : ZMod (Nat.card K + 1) → K := fun j ↦ Algebra.trace K E (γ ^ j.val)
  let S₀ : Finset (ZMod (Nat.card K + 1)) := Finset.univ.erase 0
  have hS₀_card : S₀.card = Nat.card K := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hfib_card : ∀ a ∈ S₀.image g, (S₀.filter fun j ↦ g j = a).card = 2 := fun a ha ↦ by
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp ha
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hjS).1
    have hset : S₀.filter (fun z ↦ g z = g j) = {j, -j} := by
      ext z; simp only [S₀, g, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton, trace_gamma_pow_eq_iff hdeg hγ]
      refine ⟨fun ⟨_, h⟩ ↦ h.imp id (fun h' ↦ by rw [h', neg_neg]), ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hj0, Or.inl rfl⟩
      · exact ⟨neg_ne_zero.mpr hj0, Or.inr (neg_neg j).symm⟩
    rw [hset, Finset.card_pair (zmod_ne_neg_of_ne_zero hj0)]
  have hsum_S₀ : Nat.card K = 2 * (S₀.image g).card := by
    calc Nat.card K = S₀.card := hS₀_card.symm
      _ = ∑ a ∈ S₀.image g, (S₀.filter fun j ↦ g j = a).card :=
          Finset.card_eq_sum_card_fiberwise fun j hj ↦ Finset.mem_image_of_mem g hj
      _ = 2 * (S₀.image g).card := by
          rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
  change (S₀.image g).card = Nat.card K / 2; omega

/-- **Theorem 3.5 (Occurrence Criterion)**:
In a degree-2 extension `E / K` of characteristic 2 with `orderOf γ = |K| + 1`, the shifted
sequence `DB_β^[i]` appears as a column iff `X^2 + β^i X + 1` is irreducible over `K`. -/
theorem occurs_shiftedDBSeq_iff_irreducible_quadratic {F K E : Type*} [Field F] [Field K]
    [Field E] [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [CharP K 2] (hdeg : Module.finrank K E = 2) {s : ℕ} (hs : s = Nat.card K - 1)
    {β : K} (hβ : IsPrimitiveElement K β) {γ : E} (hγ : orderOf γ = Nat.card K + 1)
    (i : ℕ) :
    (∃ j : ZMod (Nat.card K + 1),
      traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β i) ↔
        Irreducible (X ^ 2 + C (β ^ i) * X + 1 : K[X]) := by
  classical
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  have : Fintype K := Fintype.ofFinite K
  constructor
  · rintro ⟨j, hj⟩
    rw [traceTorusColumn_eq_shiftedDBSeq_iff hs hβ] at hj
    simpa [hj] using irreducible_quadratic_of_trace_gamma_pow hdeg hγ
      (ne_zero_of_trace_eq_pow hdeg hγ hβ hj)
  · intro hirr
    let g : ZMod (Nat.card K + 1) → K := fun j ↦ Algebra.trace K E (γ ^ j.val)
    let S₀ : Finset (ZMod (Nat.card K + 1)) := Finset.univ.erase 0
    let I : Finset K := Finset.univ.filter fun a : K ↦ Irreducible (X ^ 2 + C a * X + 1 : K[X])
    have hsub : S₀.image g ⊆ I := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        irreducible_quadratic_of_trace_gamma_pow hdeg hγ (Finset.mem_erase.mp hj).1⟩
    have hcard_img : (S₀.image g).card = Nat.card K / 2 :=
      card_nonzero_trace_gamma_pow hdeg hγ
    have hcard_I : I.card = Nat.card K / 2 := by
      have hc := card_irreducible_quadratic_trace_one K
      rwa [Nat.card_eq_fintype_card (α := {a : K // Irreducible (X ^ 2 + C a * X + 1 : K[X])}),
        Fintype.card_subtype] at hc
    have heq_set : S₀.image g = I :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_I, hcard_img])
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (by
      rw [heq_set, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hirr⟩)
    exact ⟨j, (traceTorusColumn_eq_shiftedDBSeq_iff hs hβ γ j i).mpr hj⟩

/-- **Theorem 3.5 (Multiplicity Two)**:
Whenever `X^2 + β^i X + 1` is irreducible over `K`, `DB_β^[i]` appears in exactly two columns
`j` and `-j` with `j ≠ -j`. -/
theorem card_traceTorusColumn_eq_shiftedDBSeq_of_irreducible_quadratic {F K E : Type*}
    [Field F] [Field K] [Field E] [Finite E] [Algebra F K] [Algebra K E] [Algebra F E]
    [IsScalarTower F K E] [CharP K 2] [DecidableEq F] (hdeg : Module.finrank K E = 2)
    {s : ℕ} (hs : s = Nat.card K - 1) {β : K} (hβ : IsPrimitiveElement K β)
    {γ : E} (hγ : orderOf γ = Nat.card K + 1) {i : ℕ}
    (hirr : Irreducible (X ^ 2 + C (β ^ i) * X + 1 : K[X])) :
    (Finset.univ.filter fun j : ZMod (Nat.card K + 1) ↦
      traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β i).card = 2 ∧
    ∃ j : ZMod (Nat.card K + 1), j ≠ -j ∧
      traceTorusColumn F s (algebraMap K E β) γ j = shiftedDBSeq F s β i ∧
      traceTorusColumn F s (algebraMap K E β) γ (-j) = shiftedDBSeq F s β i := by
  have hK := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨j, hj⟩ :=
    (occurs_shiftedDBSeq_iff_irreducible_quadratic (F := F) hdeg hs hβ hγ i).mpr hirr
  have hj_tr : Algebra.trace K E (γ ^ j.val) = β ^ i :=
    (traceTorusColumn_eq_shiftedDBSeq_iff hs hβ γ j i).mp hj
  have hj_ne_neg : j ≠ -j := zmod_ne_neg_of_ne_zero (ne_zero_of_trace_eq_pow hdeg hγ hβ hj_tr)
  have hneg_col : traceTorusColumn F s (algebraMap K E β) γ (-j) = shiftedDBSeq F s β i := by
    rw [traceTorusColumn_eq_shiftedDBSeq_iff hs hβ, ← hj_tr, trace_gamma_pow_eq_iff hdeg hγ]
    exact Or.inr (neg_neg j).symm
  have hfilter : (Finset.univ.filter fun j' : ZMod (Nat.card K + 1) ↦
      traceTorusColumn F s (algebraMap K E β) γ j' = shiftedDBSeq F s β i) = {j, -j} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, traceTorusColumn_eq_shiftedDBSeq_iff hs hβ, ← hj_tr,
      trace_gamma_pow_eq_iff hdeg hγ]
    exact or_congr_right ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  refine ⟨?_, j, hj_ne_neg, hj, hneg_col⟩
  rw [hfilter, Finset.card_pair hj_ne_neg]

end Section3_5

end Papers.arxiv_2506_19605
