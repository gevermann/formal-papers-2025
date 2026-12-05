module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SkewRankCodes
public import Papers.arxiv_2511_05084.AdjointAndFrobenius
public import Papers.arxiv_2511_05084.AdjointAndDualCodes
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Trace.Basic

/-!
# Concrete Finite-Field Boundary Counterexamples and Non-Vacuity Witnesses for LSS Codes

Constructs genuine finite-field boundary counterexamples and joint non-vacuity witnesses for LSS
codes and the Final Theorem Part 2 in `arXiv:2511.05084v1` under all standing and local paper
hypotheses:

1. `counterexample_prop58_II_gamma_zero`: Proposition 5.8 II (`adjointD`) fails at `γ = 0`.
2. `counterexample_prop59_II_gamma_zero` and `counterexample_prop59_II_proof_step`: Proposition
   5.9 II (`dualD`) fails at `γ = 0`, and its proof step fails even for `γ ≠ 0` when `a₀' = 0`.
3. `counterexample_final_thm2_even_q`: Final Theorem Part 2 fails over characteristic-`2` fields
   for every `γ : L` at `q = 2, n = 4, s = 3, k = 3`.
4. `nonvacuity_prop58_II_lssCode` and `nonvacuity_prop59_II_lssCode`: joint non-vacuity witnesses
   for Propositions 5.8 II (`isCodeEquiv_adjointCode_lssCode`) and 5.9 II
   (`isCodeEquiv_dualCode_lssCode`) at `q = 3, n = 4, s = 1, k = 2, γ = 1 ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Finite-field, polynomial irreducibility, and `γ = 0` LSS helpers -/

section ConcreteHelpers

private lemma zpowers_frobenius_eq_top (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Finite L]
    [Algebra (ZMod p) L] :
    Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) = ⊤ := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  have hcard : Nat.card ((⊤ : Subgroup (L ≃ₐ[ZMod p] L)) : Set (L ≃ₐ[ZMod p] L)) ≤
      Nat.card ((Subgroup.zpowers σ : Subgroup (L ≃ₐ[ZMod p] L)) :
        Set (L ≃ₐ[ZMod p] L)) := by
    change Nat.card (⊤ : Subgroup (L ≃ₐ[ZMod p] L)) ≤ Nat.card (Subgroup.zpowers σ)
    rw [Nat.card_zpowers, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      Nat.card_congr (Subgroup.topEquiv (G := L ≃ₐ[ZMod p] L)).toEquiv,
      IsGalois.card_aut_eq_finrank (ZMod p) L]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (fun _ _ ↦ trivial) hcard
    (Set.toFinite _))

private lemma irred_monic_le3 {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)}
    (hm : P.Monic) (h2 : 2 ≤ P.natDegree) (h3 : P.natDegree ≤ 3)
    (hr : ∀ x : ZMod p, P.eval x ≠ 0) : Irreducible P := by
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3,
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx; rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def] at hx; exact hr x hx

private lemma monic_natDeg_X_pow_add_X_add_C {F : Type*} [Ring F] [Nontrivial F]
    (d : ℕ) (hd : 2 ≤ d) (c : F) :
    (Polynomial.X ^ d + Polynomial.X + Polynomial.C c).Monic ∧
      (Polynomial.X ^ d + Polynomial.X + Polynomial.C c).natDegree = d := by
  have hlt : (Polynomial.X + Polynomial.C c).natDegree <
      (Polynomial.X ^ d : Polynomial F).natDegree := by
    rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow]; omega
  rw [add_assoc]
  exact ⟨(Polynomial.monic_X_pow d).add_of_left (Polynomial.degree_lt_degree hlt),
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow d)⟩

private lemma irreducible_X_add_two_zmod3 :
    Irreducible (Polynomial.X + 2 : Polynomial (ZMod 3)) := by
  change Irreducible (Polynomial.X + Polynomial.C 2)
  rw [show (Polynomial.X + Polynomial.C (2 : ZMod 3)) = Polynomial.X - Polynomial.C (-2) from by
    simp [sub_eq_add_neg]]
  exact Polynomial.irreducible_X_sub_C (-2)

private lemma irreducible_X_sq_add_one_zmod3 :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) := by
  change Irreducible (Polynomial.X ^ 2 + Polynomial.C 1)
  refine irred_monic_le3 (Polynomial.monic_X_pow_add_C 1 two_ne_zero)
    (by rw [Polynomial.natDegree_X_pow_add_C]) (by rw [Polynomial.natDegree_X_pow_add_C]; decide)
    fun x hx ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
  fin_cases x <;> revert hx <;> decide

private lemma irred_X_pow_add_X_add_C {p : ℕ} [Fact p.Prime] (d : ℕ) (h2 : 2 ≤ d) (h3 : d ≤ 3)
    (c : ZMod p) (hr : ∀ x : ZMod p, x ^ d + x + c ≠ 0) :
    Irreducible (Polynomial.X ^ d + Polynomial.X + Polynomial.C c) := by
  obtain ⟨hm, hd⟩ := monic_natDeg_X_pow_add_X_add_C d h2 c
  exact irred_monic_le3 hm (by omega) (by omega) fun x hx ↦ hr x (by simpa using hx)

private lemma charP_zmod_alg (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (ZMod p) L] : CharP L p :=
  (RingHom.charP_iff (algebraMap (ZMod p) L) (RingHom.injective _) p).mp (ZMod.charP p)

private lemma algebra_trace_zmod_congr {p q r : ℕ} {E : Type*} [Field E]
    (hq : q = p) (hr : r = p) (A₁ : Algebra (ZMod q) E) (A₂ : Algebra (ZMod r) E) {x : E} :
    @Algebra.trace (ZMod q) E _ _ A₁ x = 0 ↔ @Algebra.trace (ZMod r) E _ _ A₂ x = 0 := by
  subst hq; subst hr; rw [Subsingleton.elim A₂ A₁]

private lemma one_add_i_ne_zero_zmod3 {L : Type*} [Field L] [CharP L 3] {i : L}
    (hi2 : i ^ 2 = -1) : (1 + i : L) ≠ 0 := fun h0 ↦ by
  have h12 : (1 : L) = -1 := by simpa [eq_neg_of_add_eq_zero_right h0] using hi2
  have h2 : (2 : L) = 0 :=
    (one_add_one_eq_two.symm.trans (by rw [← h12])).trans (add_neg_cancel 1)
  have h3 : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  exact one_ne_zero (by rw [show (1 : L) = 3 - 2 by norm_num, h3, h2, sub_zero])

private lemma ncard_addSubgroup {A : Type*} [AddGroup A] (C : AddSubgroup A) :
    (C : Set A).ncard = Nat.card C := (Nat.card_coe_set_eq (C : Set A)).symm

private lemma quotCoeff_zero_loc {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (i : ℕ) : quotCoeff hσ hF_monic 0 i = 0 := by
  rw [quotCoeff_def, quotRep_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_zero, Pi.zero_apply, map_zero, zero_mul, coeff_zero]

private lemma quotCoeff_add_loc {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (a b : SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (a + b) i = quotCoeff hσ hF_monic a i + quotCoeff hσ hF_monic b i := by
  simp only [quotCoeff_def, quotRep_def, finsetSum_coeff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, Pi.add_apply, map_add, add_mul, coeff_add]

private lemma quotCoeff_sum_loc {ι F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (s : Finset ι) (g : ι → SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (∑ k ∈ s, g k) i = ∑ k ∈ s, quotCoeff hσ hF_monic (g k) i :=
  map_sum ({ toFun := fun a ↦ quotCoeff hσ hF_monic a i
             map_zero' := quotCoeff_zero_loc hσ hF_monic i
             map_add' := fun a b ↦ quotCoeff_add_loc hσ hF_monic a b i } :
    SkewQuotRing σ F_poly →+ L) g s

private lemma quotCoeff_baseHom_mul_gen_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (c : L) {j : ℕ}
    (hj : j < Module.finrank F L * F_poly.natDegree) (i : ℕ) :
    quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) c *
      gen (centralSkewPoly σ F_poly) ^ j) i = if i = j then c else 0 := by
  classical
  let f := centralSkewPoly σ F_poly
  have hsingle : baseHom f c * gen f ^ j = ∑ k ∈ Finset.range (Module.finrank F L *
      F_poly.natDegree), baseHom f (if k = j then c else 0) * gen f ^ k := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), map_zero, zero_mul])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)]; simp
  by_cases hi : i < Module.finrank F L * F_poly.natDegree
  · rw [hsingle, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hi]
  · rw [quotCoeff_eq_zero_of_le hσ hF_monic hF_irred _ (not_lt.mp hi)]
    exact (ite_eq_right_iff.mpr fun hij ↦ absurd (hij ▸ hj) hi).symm

private lemma gen_pow_mul_baseHom {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (f : SkewRing σ) (k : ℕ) (a : L) :
    gen f ^ k * baseHom f a = baseHom f ((σ ^ k) a) * gen f ^ k := by
  rw [← quotMk_X, ← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C,
    map_mul, map_pow, quotMk_C, quotMk_X]

private lemma gen_mul_baseHom {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (f : SkewRing σ) (a : L) :
    gen f * baseHom f a = baseHom f (σ a) * gen f := by
  simpa only [pow_one] using gen_pow_mul_baseHom σ f 1 a

private lemma baseHom_mul_gen {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (f : SkewRing σ) (a : L) :
    baseHom f a * gen f = gen f * baseHom f (σ.symm a) := by
  simp only [← quotMk_X, ← quotMk_C, ← map_mul, skewRing_C_mul_X]

private lemma baseHom_mul_gen_pow_mul {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (f : SkewRing σ) (a b : L) (j k : ℕ) :
    (baseHom f a * gen f ^ j) * (baseHom f b * gen f ^ k) =
      baseHom f (a * (σ ^ j) b) * gen f ^ (j + k) := by
  rw [mul_assoc (baseHom f a), ← mul_assoc (gen f ^ j), gen_pow_mul_baseHom,
    mul_assoc (baseHom f ((σ ^ j) b)), ← mul_assoc (baseHom f a), ← map_mul, ← pow_add]

private lemma skewQuotFrobBilin_eq_zero_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod p) L] {σ : L ≃ₐ[ZMod p] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial (ZMod p)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (a b : SkewQuotRing σ F_poly) :
    skewQuotFrobBilin hσ hF_monic hF_irred a b = 0 ↔
      Algebra.trace (ZMod p) L (quotCoeff hσ hF_monic (a * b) 0) = 0 := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  have _ : CharP (SkewQuotRing σ F_poly) (ringChar (ZMod p)) :=
    charP_skewQuotRing hσ hF_monic hF_irred
  let _ := zmodAlg (SkewQuotRing σ F_poly) (ringChar (ZMod p))
  have _ : CharP L (ringChar (ZMod p)) := (RingHom.charP_iff (algebraMap (ZMod p) L)
    (RingHom.injective _) (ringChar (ZMod p))).mp (ringChar.charP (ZMod p))
  exact algebra_trace_zmod_congr (ZMod.ringChar_zmod_n p) rfl (zmodAlg L _) ‹_›

private lemma card_lssCode_zero {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) :
    Nat.card (lssCode σ F_poly k (0 : L)) = Fintype.card F ^
      (Module.finrank F L / 2 + Module.finrank F L * (F_poly.natDegree * k - 1)) := by
  classical
  have _ := Fintype.ofFinite L; have _ := Fintype.ofFinite (midSubfield σ)
  let s := F_poly.natDegree
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (by
    rw [← centralSkewPoly_natDegree σ hF_monic]
    exact centralSkewPoly_natDegree_pos σ hF_monic hF_irred)
  have hsk0 : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsk_lt : s * k < Module.finrank F L * s := by
    rw [mul_comm s k]; exact Nat.mul_lt_mul_of_pos_right hk hs0
  let f := centralSkewPoly σ F_poly
  let d : (midSubfield σ × (Fin (s * k - 1) → L)) → ℕ → L := fun x j ↦
    if j = 0 then (x.1 : L) else if h : 1 ≤ j ∧ j < s * k then x.2 ⟨j - 1, by omega⟩ else 0
  let toQ : (midSubfield σ × (Fin (s * k - 1) → L)) → SkewQuotRing σ F_poly := fun x ↦
    ∑ j ∈ Finset.range (Module.finrank F L * s), baseHom f (d x j) * gen f ^ j
  have hcoeff : ∀ x {i}, i < Module.finrank F L * s → quotCoeff hσ hF_monic (toQ x) i = d x i :=
    fun x _ hi ↦ quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic (d x) hi
  let e : (midSubfield σ × (Fin (s * k - 1) → L)) ≃ lssCode σ F_poly k (0 : L) :=
    { toFun := fun x ↦ ⟨toQ x, (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk _).mpr
        ⟨by rw [hcoeff x (by nlinarith)]; exact x.1.2,
         ⟨0, by rw [hcoeff x hsk_lt]; simp [d, hsk0.ne']⟩, fun i hi ↦ by
           by_cases hi' : i < Module.finrank F L * s
           · rw [hcoeff x hi']; dsimp only [d, s]; split_ifs <;> first | omega | rfl
           · exact quotCoeff_eq_zero_of_le hσ hF_monic hF_irred _ (not_lt.mp hi')⟩⟩
      invFun := fun z ↦
        (⟨quotCoeff hσ hF_monic z.1 0,
           ((mem_lssCode_iff hσ hF_monic hF_irred hk0 hk z.1).mp z.2).1⟩,
         fun j ↦ quotCoeff hσ hF_monic z.1 (j.1 + 1))
      left_inv := fun ⟨a₀', v⟩ ↦ Prod.ext
        (Subtype.ext (by dsimp only; rw [hcoeff (a₀', v) (Nat.mul_pos (lt_trans hk0 hk) hs0)]; rfl))
        (funext fun j ↦ by
          have hjlt : j.1 + 1 < s * k := by omega
          dsimp only; rw [hcoeff (a₀', v) (lt_trans hjlt hsk_lt)]; dsimp only [d]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.le_add_left, hjlt, and_self, ↓reduceDIte]
          exact congrArg v (Fin.ext (Nat.add_sub_cancel j.1 1)))
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
        obtain ⟨_, ⟨_, ha_sk⟩, htail⟩ := (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk z).mp hz
        dsimp only; conv_rhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [d]; split_ifs with hj0 h1
        · subst hj0; rfl
        · rw [Nat.sub_add_cancel h1.1]
        · rcases eq_or_lt_of_le (show s * k ≤ j by omega) with hj | hgt
          · rw [← hj, show s * k = F_poly.natDegree * k from rfl, ha_sk, zero_mul, map_zero,
              zero_mul]
          · rw [htail j hgt, map_zero, zero_mul]) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Module.card_eq_pow_finrank (K := F) (V := midSubfield σ),
    Module.card_eq_pow_finrank (K := F) (V := L), finrank_midSubfield_left hσ hn_even,
    ← pow_mul, ← pow_add]

private lemma exists_sqrt_neg_one_galoisField32 :
    let L := GaloisField 3 2
    ∃ i : L, i ^ 2 = -1 ∧ FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L i = -i := by
  classical
  intro L; have _ := Fintype.ofFinite L
  have hcardU : Fintype.card Lˣ = 8 := by
    rw [Fintype.card_units, Module.card_eq_pow_finrank (K := ZMod 3) (V := L),
      GaloisField.finrank 3 (by decide), ZMod.card 3]; norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = 8 := by
    rw [← Nat.card_zpowers, htop, Nat.card_congr (Subgroup.topEquiv (G := Lˣ)).toEquiv,
      Nat.card_eq_fintype_card, hcardU]
  let i : L := ((g ^ 2 : Lˣ) : L)
  have hi4 : i ^ 4 = 1 := by
    rw [show i ^ 4 = (((g ^ 2 : Lˣ) ^ 4 : Lˣ) : L) from (Units.val_pow_eq_pow_val _ 4).symm,
      show ((g ^ 2 : Lˣ) ^ 4 : Lˣ) = 1 from by
        rw [← pow_mul, show 2 * 4 = 8 by rfl, ← hord, pow_orderOf_eq_one], Units.val_one]
  have hi2_ne : i ^ 2 ≠ 1 := fun h1 ↦ by
    have hg4 : g ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        ← Units.val_pow_eq_pow_val]; exact h1)
    have hdvd := orderOf_dvd_of_pow_eq_one hg4; rw [hord] at hdvd; omega
  have hi2 : i ^ 2 = -1 := (mul_eq_zero.mp (by
    rw [show (i ^ 2 - 1) * (i ^ 2 + 1) = i ^ 4 - 1 by ring, hi4, sub_self])).elim
    (fun h ↦ absurd (sub_eq_zero.mp h) hi2_ne) eq_neg_of_add_eq_zero_left
  refine ⟨i, hi2, ?_⟩
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 3]
  dsimp only; rw [pow_succ _ 2, hi2]; ring

end ConcreteHelpers

/-! ### 2. Counterexample 1: Proposition 5.8 II (`adjointD`) fails at `γ = 0` -/

section Prop58Counterexample

private lemma ringEquiv_eq_refl_of_finrank_eq_one {p : ℕ} [Fact p.Prime] {E : Type*}
    [Field E] [Finite E] [Algebra (ZMod p) E] (hdim : Module.finrank (ZMod p) E = 1)
    (ρ : E ≃+* E) : ρ = RingEquiv.refl E := by
  have _ := Fintype.ofFinite E
  have hbij : Function.Bijective (algebraMap (ZMod p) E) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨RingHom.injective _, by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E), hdim, pow_one, ZMod.card p]⟩
  ext e; obtain ⟨c, rfl⟩ := hbij.2 e; rw [← ZMod.natCast_zmod_val c]; simp only [map_natCast]

private lemma quotCoeff_four_terms {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hns : 4 ≤ Module.finrank F L * F_poly.natDegree) (c₀ c₁ c₂ c₃ : L) (i : ℕ) :
    quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) c₀ +
      baseHom (centralSkewPoly σ F_poly) c₁ * gen (centralSkewPoly σ F_poly) +
      baseHom (centralSkewPoly σ F_poly) c₂ * gen (centralSkewPoly σ F_poly) ^ 2 +
      baseHom (centralSkewPoly σ F_poly) c₃ * gen (centralSkewPoly σ F_poly) ^ 3) i =
      if i = 0 then c₀ else if i = 1 then c₁ else if i = 2 then c₂
      else if i = 3 then c₃ else 0 := by
  have h0 := quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred c₀ (by omega : 0 < _) i
  have h1 := quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred c₁ (by omega : 1 < _) i
  have h2 := quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred c₂ (by omega : 2 < _) i
  have h3 := quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred c₃ (by omega : 3 < _) i
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  rw [quotCoeff_add_loc, quotCoeff_add_loc, quotCoeff_add_loc, h0, h1, h2, h3]
  split_ifs <;> first | (exfalso; omega) | ring

private lemma baseHom_add_mul_gen_comm {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hns : Module.finrank F L * F_poly.natDegree = 4) {c w₀ w₁ c' : L}
    (hcomm : baseHom (centralSkewPoly σ F_poly) c * (baseHom (centralSkewPoly σ F_poly) w₀ +
        baseHom (centralSkewPoly σ F_poly) w₁ * gen (centralSkewPoly σ F_poly)) =
      (baseHom (centralSkewPoly σ F_poly) w₀ +
        baseHom (centralSkewPoly σ F_poly) w₁ * gen (centralSkewPoly σ F_poly)) *
      baseHom (centralSkewPoly σ F_poly) c') :
    c * w₀ = w₀ * c' ∧ c * w₁ = w₁ * σ c' := by
  let f := centralSkewPoly σ F_poly
  have heq : baseHom f (c * w₀) + baseHom f (c * w₁) * gen f + baseHom f 0 * gen f ^ 2 +
      baseHom f 0 * gen f ^ 3 = baseHom f (w₀ * c') + baseHom f (w₁ * σ c') * gen f +
      baseHom f 0 * gen f ^ 2 + baseHom f 0 * gen f ^ 3 := by
    have hL : baseHom f c * (baseHom f w₀ + baseHom f w₁ * gen f) =
        baseHom f (c * w₀) + baseHom f (c * w₁) * gen f := by
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    have hR : (baseHom f w₀ + baseHom f w₁ * gen f) * baseHom f c' =
        baseHom f (w₀ * c') + baseHom f (w₁ * σ c') * gen f := by
      rw [add_mul, mul_assoc _ (gen f), gen_mul_baseHom, ← mul_assoc, ← map_mul, ← map_mul]
    simpa only [map_zero, zero_mul, add_zero] using hL.symm.trans (hcomm.trans hR)
  have h0 := congrArg (fun x ↦ quotCoeff hσ hF_monic x 0) heq
  have h1 := congrArg (fun x ↦ quotCoeff hσ hF_monic x 1) heq
  rw [quotCoeff_four_terms hσ hF_monic hF_irred hns.ge,
    quotCoeff_four_terms hσ hF_monic hF_irred hns.ge] at h0 h1
  simpa only [↓reduceIte, one_ne_zero] using And.intro h0 h1

private def conjHom {R : Type*} [Ring R] (W : Rˣ) : R →+* R where
  toFun x := W.1 * x * W⁻¹.1
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]

private lemma conjHom_apply {R : Type*} [Ring R] (W : Rˣ) (x : R) :
    conjHom W x = W.1 * x * W⁻¹.1 := rfl

private lemma conjHom_inj {R : Type*} [Ring R] (W : Rˣ) :
    Function.Injective (conjHom W) := fun x y h ↦ by
  simpa only [conjHom_apply, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
    mul_one] using congrArg (conjHom W⁻¹) h

private lemma prop58_no_unit_equiv (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hn : Module.finrank (ZMod 3) L = 4) {σ : L ≃ₐ[ZMod 3] L}
    (hσ : Subgroup.zpowers σ = ⊤) (hσ_frob : ∀ x : L, σ x = x ^ 3)
    {F_hat : Polynomial (ZMod 3)} (hF_hat_monic : F_hat.Monic) (hF_hat_irred : Irreducible F_hat)
    (hF_hat0 : F_hat.coeff 0 ≠ 0) (hs_hat : F_hat.natDegree = 1) (U V : (SkewQuotRing σ F_hat)ˣ)
    (hUV : (lssCode σ F_hat 2 0 : Set (SkewQuotRing σ F_hat)) = (fun y ↦ U.1 * y * V.1) ''
      { y | ∃ (b₀ : L) (b₁ : midSubfield σ), y = baseHom (centralSkewPoly σ F_hat) b₀ +
        baseHom (centralSkewPoly σ F_hat) (b₁ : L) * gen (centralSkewPoly σ F_hat) }) :
    False := by
  classical
  let f_hat := centralSkewPoly σ F_hat; let R_hat := SkewQuotRing σ F_hat
  let K := midSubfield σ; let D_hat : Set R_hat := (lssCode σ F_hat 2 0 : Set R_hat)
  have _ := nontrivial_skewQuotRing hσ hF_hat_monic hF_hat_irred
  have hinj := RingHom.injective (baseHom f_hat)
  have hns : Module.finrank (ZMod 3) L * F_hat.natDegree = 4 := by rw [hn, hs_hat]
  have hDhat_repr : ∀ w ∈ D_hat, ∃ (w₀ : K) (w₁ : L),
      w = baseHom f_hat (w₀ : L) + baseHom f_hat w₁ * gen f_hat := fun w hw ↦ by
    obtain ⟨hw0, ⟨_, hw2⟩, htail⟩ :=
      (mem_lssCode_iff hσ hF_hat_monic hF_hat_irred (k := 2) (by omega) (by omega) w).mp hw
    have hsum := eq_sum_baseHom_mul_gen_pow hσ hF_hat_monic hF_hat_irred w
    rw [hns, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      show quotCoeff hσ hF_hat_monic w 2 = 0 by simpa [hs_hat] using hw2,
      htail 3 (by rw [hs_hat]; omega)] at hsum
    simp only [map_zero, zero_mul, add_zero, pow_zero, mul_one, pow_one] at hsum
    exact ⟨⟨quotCoeff hσ hF_hat_monic w 0, hw0⟩, quotCoeff hσ hF_hat_monic w 1, hsum⟩
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hgen_mem : gen f_hat ∈ D_hat := by
    rw [SetLike.mem_coe, mem_lssCode_def]; refine ⟨0, 0, fun _ ↦ 1, ?_⟩
    rw [hs_hat, one_mul, hIco, Finset.sum_singleton]
    simp only [pow_one, map_mul, quotMk_C, quotMk_X, ZeroMemClass.coe_zero, zero_mul, mul_zero,
      map_zero, map_one, one_mul, zero_add, add_zero]; rfl
  have h1_mem : (1 : R_hat) ∈ D_hat := by
    rw [SetLike.mem_coe, mem_lssCode_def]; refine ⟨1, 0, fun _ ↦ 0, ?_⟩
    rw [hs_hat, one_mul, hIco, Finset.sum_singleton]
    simp only [pow_one, quotMk_C, ZeroMemClass.coe_zero, OneMemClass.coe_one, zero_mul, mul_zero,
      map_zero, map_one, add_zero]
  have hDhat_side : ∀ w : R_hat,
      ((∀ z ∈ D_hat, w * z ∈ D_hat) ∨ (∀ z ∈ D_hat, z * w ∈ D_hat)) →
      ∃ c : K, w = baseHom f_hat (c : L) := fun w hw ↦ by
    rcases hw with hL | hR
    · obtain ⟨w₀, w₁, hw_eq⟩ := hDhat_repr w (by simpa using hL 1 h1_mem)
      obtain ⟨_, hwg2⟩ := ((mem_lssCode_iff hσ hF_hat_monic hF_hat_irred (k := 2) (by omega)
        (by omega) _).mp (hL (gen f_hat) hgen_mem)).2.1
      have hp : w * gen f_hat = baseHom f_hat 0 + baseHom f_hat (w₀ : L) * gen f_hat +
          baseHom f_hat w₁ * gen f_hat ^ 2 + baseHom f_hat 0 * gen f_hat ^ 3 := by
        rw [hw_eq, add_mul, mul_assoc _ (gen f_hat), ← pow_two]
        simp only [map_zero, zero_mul, add_zero, zero_add]
      rw [hp, quotCoeff_four_terms hσ hF_hat_monic hF_hat_irred hns.ge] at hwg2
      exact ⟨w₀, by rw [hw_eq, show w₁ = 0 by simpa [hs_hat] using hwg2, map_zero, zero_mul,
        add_zero]⟩
    · obtain ⟨w₀, w₁, hw_eq⟩ := hDhat_repr w (by simpa using hR 1 h1_mem)
      obtain ⟨_, hgw2⟩ := ((mem_lssCode_iff hσ hF_hat_monic hF_hat_irred (k := 2) (by omega)
        (by omega) _).mp (hR (gen f_hat) hgen_mem)).2.1
      have hp : gen f_hat * w = baseHom f_hat 0 + baseHom f_hat (σ (w₀ : L)) * gen f_hat +
          baseHom f_hat (σ w₁) * gen f_hat ^ 2 + baseHom f_hat 0 * gen f_hat ^ 3 := by
        rw [hw_eq, mul_add, gen_mul_baseHom, ← mul_assoc (gen f_hat), gen_mul_baseHom,
          mul_assoc (baseHom f_hat (σ w₁)), ← pow_two]
        simp only [map_zero, zero_mul, add_zero, zero_add]
      rw [hp, quotCoeff_four_terms hσ hF_hat_monic hF_hat_irred hns.ge] at hgw2
      have hsw1 : σ w₁ = 0 := by simpa [hs_hat] using hgw2
      exact ⟨w₀, by rw [hw_eq, (map_eq_zero_iff σ σ.injective).mp hsw1, map_zero, zero_mul,
        add_zero]⟩
  have hU_K : ∀ c : K, ∃ c' : K, conjHom U (baseHom f_hat (c : L)) = baseHom f_hat (c' : L) :=
    fun c ↦ hDhat_side _ (Or.inl fun z hz ↦ by
      dsimp only [D_hat] at hz ⊢; rw [hUV] at hz ⊢; obtain ⟨y, ⟨b₀, b₁, rfl⟩, rfl⟩ := hz
      refine ⟨_, ⟨c.1 * b₀, c * b₁, rfl⟩, ?_⟩
      simp only [conjHom_apply, mul_assoc, Units.inv_mul_cancel_left, map_mul,
        IntermediateField.coe_mul, mul_add, add_mul]; rfl)
  have hV_K : ∀ c : K, ∃ c' : K,
      conjHom V⁻¹ (baseHom f_hat (c : L)) = baseHom f_hat (c' : L) := fun c ↦
    hDhat_side _ (Or.inr fun z hz ↦ by
      dsimp only [D_hat] at hz ⊢; rw [hUV] at hz ⊢; obtain ⟨y, ⟨b₀, b₁, rfl⟩, rfl⟩ := hz
      let b₁' : K := ⟨b₁.1 * σ c.1, K.mul_mem b₁.2 (sigma_pow_mem_midSubfield σ 1 c.2)⟩
      refine ⟨_, ⟨b₀ * c.1, b₁', rfl⟩, ?_⟩
      have hid : baseHom f_hat (b₀ * ↑c) + baseHom f_hat (↑b₁ * σ ↑c) * gen f_hat =
          (baseHom f_hat b₀ + baseHom f_hat ↑b₁ * gen f_hat) * baseHom f_hat ↑c := by
        rw [add_mul, mul_assoc _ (gen f_hat), gen_mul_baseHom, ← mul_assoc, ← map_mul, ← map_mul]
      dsimp only [b₁']; rw [hid]
      simp only [conjHom_apply, inv_inv, mul_assoc, Units.mul_inv_cancel_left]; rfl)
  have _ := Fintype.ofFinite K; have _ := Fintype.ofFinite L
  have hK_card : Fintype.card K = 9 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := K),
      finrank_midSubfield_left hσ (by rw [hn]; exact ⟨2, rfl⟩), hn, ZMod.card]; norm_num
  have hroot3 : ∀ a : L, σ a = a → a = 0 ∨ a = 1 ∨ a = -1 := fun a ha ↦ by
    have ha3 : a * (a - 1) * (a + 1) = 0 := by
      rw [show a * (a - 1) * (a + 1) = a ^ 3 - a by ring, ← hσ_frob, ha, sub_self]
    rcases mul_eq_zero.mp ha3 with h0 | h1
    · exact (mul_eq_zero.mp h0).elim Or.inl fun h ↦ Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h1))
  have hfix_conj : ∀ (W : R_hatˣ) {a : L}, σ a = a →
      conjHom W (baseHom f_hat a) = baseHom f_hat a := fun W a ha ↦ by
    rcases hroot3 a ha with rfl | rfl | rfl <;> simp only [map_zero, map_one, map_neg]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : K, σ (c₀ : L) ≠ (c₀ : L) := by
    by_contra! h
    have hsub : Finset.univ.image (fun c : K ↦ (c : L)) ⊆ {0, 1, -1} := fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      rcases hroot3 (c : L) (h c) with h0 | h0 | h0 <;> simp [h0]
    have hle := (Finset.card_image_of_injective Finset.univ Subtype.val_injective).symm.trans_le
      ((Finset.card_le_card hsub).trans Finset.card_le_three)
    rw [Finset.card_univ, hK_card] at hle; omega
  have hσ2_c₀ : σ (σ (c₀ : L)) = (c₀ : L) := by
    change (σ ^ 2) (c₀ : L) = (c₀ : L)
    rw [show (2 : ℕ) = Module.finrank (ZMod 3) L / 2 by rw [hn], ← mem_midSubfield_iff]; exact c₀.2
  let Tr : L := (c₀ : L) + σ (c₀ : L); let Nm : L := (c₀ : L) * σ (c₀ : L)
  have hσTr : σ Tr = Tr := by dsimp only [Tr]; rw [map_add, hσ2_c₀, add_comm]
  have hσNm : σ Nm = Nm := by dsimp only [Nm]; rw [map_mul, hσ2_c₀, mul_comm]
  have hquad : ∀ (W : R_hatˣ) (w : K),
      conjHom W (baseHom f_hat (c₀ : L)) = baseHom f_hat (w : L) →
      (w : L) = (c₀ : L) ∨ (w : L) = σ (c₀ : L) := fun W w hw ↦ by
    have h0 : conjHom W (baseHom f_hat ((c₀ : L) ^ 2 - Tr * (c₀ : L) + Nm)) = 0 := by
      rw [show (c₀ : L) ^ 2 - Tr * (c₀ : L) + Nm = 0 by dsimp only [Tr, Nm]; ring,
        map_zero, map_zero]
    rw [map_add, map_sub, map_pow, map_mul, map_add, map_sub, map_pow, map_mul, hw,
      hfix_conj W hσTr, hfix_conj W hσNm, ← map_mul, ← map_pow, ← map_sub, ← map_add] at h0
    have h2 := hinj (h0.trans (map_zero (baseHom f_hat)).symm)
    rw [show (w : L) ^ 2 - Tr * (w : L) + Nm = ((w : L) - (c₀ : L)) * ((w : L) - σ (c₀ : L)) by
      dsimp only [Tr, Nm]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h2
    exact h2
  obtain ⟨u₀, hu₀⟩ := hU_K c₀; obtain ⟨v₀, hv₀⟩ := hV_K c₀
  have hu_mem := hquad U u₀ hu₀; have hv_mem := hquad V⁻¹ v₀ hv₀
  have hσu : σ (u₀ : L) ≠ (u₀ : L) := by
    rcases hu_mem with h | h <;> rw [h]; exacts [hc₀, by rw [hσ2_c₀]; exact hc₀.symm]
  have h_comm_c0 : ∀ (b : L), baseHom f_hat (u₀ : L) * (U.1 * baseHom f_hat b * V.1) =
      (U.1 * baseHom f_hat b * V.1) * baseHom f_hat (v₀ : L) := fun b ↦ by
    rw [← hu₀, ← hv₀]; simp only [conjHom_apply, inv_inv, mul_assoc, Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_left]
    rw [← mul_assoc (baseHom f_hat (c₀ : L)), ← mul_assoc (baseHom f_hat b), ← map_mul, ← map_mul,
      mul_comm (c₀ : L) b]
  have h_in_Dhat : ∀ b : L, U.1 * baseHom f_hat b * V.1 ∈ D_hat := fun b ↦ by
    dsimp only [D_hat]; rw [hUV]
    exact ⟨baseHom f_hat b, ⟨b, 0, by
      simp only [ZeroMemClass.coe_zero, map_zero, zero_mul, add_zero]; rfl⟩, rfl⟩
  by_cases huv : (u₀ : L) = (v₀ : L)
  · have h_in_K : ∀ b : L, ∃ w₀ : K, U.1 * baseHom f_hat b * V.1 = baseHom f_hat (w₀ : L) :=
      fun b ↦ by
      obtain ⟨w₀, w₁, hw⟩ := hDhat_repr _ (h_in_Dhat b)
      have hc1 := (baseHom_add_mul_gen_comm hσ hF_hat_monic hF_hat_irred hns
        (c := (u₀ : L)) (c' := (u₀ : L)) (by
          dsimp only [f_hat] at hw ⊢; rw [← hw]; nth_rw 2 [huv]; exact h_comm_c0 b)).2
      have hw1 : w₁ = 0 := by
        by_contra hw10; rw [mul_comm (u₀ : L) w₁] at hc1; exact hσu (mul_left_cancel₀ hw10 hc1).symm
      exact ⟨w₀, by rw [hw, hw1, map_zero, zero_mul, add_zero]⟩
    have hg_inj : Function.Injective (fun b : L ↦ Classical.choose (h_in_K b)) := fun b₁ b₂ h ↦
      hinj ((Units.mul_right_inj U).mp (by
        simpa only [mul_assoc] using (Units.mul_left_inj V).mp
          ((Classical.choose_spec (h_in_K b₁)).trans ((congrArg (fun x : K ↦
            baseHom f_hat (x : L)) h).trans (Classical.choose_spec (h_in_K b₂)).symm))))
    have hcard_le := Fintype.card_le_of_injective _ hg_inj
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := L), hn, ZMod.card, hK_card] at hcard_le
    norm_num at hcard_le
  · have hv_eq : (v₀ : L) = σ (u₀ : L) ∧ (u₀ : L) + (v₀ : L) = Tr := by
      rcases hu_mem with hu | hu <;> rcases hv_mem with hv | hv <;> rw [hu, hv] at huv ⊢
      exacts [absurd rfl huv, ⟨rfl, rfl⟩, ⟨hσ2_c₀.symm, add_comm _ _⟩, absurd rfl huv]
    have h_in_Lgen : ∀ b : L, ∃ w₁ : L,
        U.1 * baseHom f_hat b * V.1 = baseHom f_hat w₁ * gen f_hat := fun b ↦ by
      obtain ⟨w₀, w₁, hw⟩ := hDhat_repr _ (h_in_Dhat b)
      have hc0' := (baseHom_add_mul_gen_comm hσ hF_hat_monic hF_hat_irred hns
        (c := (u₀ : L)) (c' := (v₀ : L)) (by
          dsimp only [f_hat] at hw ⊢; rw [← hw]; exact h_comm_c0 b)).1
      rw [hv_eq.1] at hc0'
      have hw0 : (w₀ : L) = 0 := by
        by_contra hw00; rw [mul_comm (u₀ : L) (w₀ : L)] at hc0'
        exact hσu (mul_left_cancel₀ hw00 hc0').symm
      exact ⟨w₁, by rw [hw, hw0, map_zero, zero_add]⟩
    obtain ⟨β, hβ⟩ := h_in_Lgen 1; rw [map_one, mul_one] at hβ
    have hβ_ne : β ≠ 0 := fun h0 ↦ one_ne_zero (by
      rw [h0, map_zero, zero_mul] at hβ
      simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul, mul_zero, zero_mul] using
        congrArg (U⁻¹.1 * · * V⁻¹.1) hβ)
    have hV_L : ∀ b : L, ∃ b' : L,
        conjHom V⁻¹ (baseHom f_hat b) = baseHom f_hat b' := fun b ↦ by
      obtain ⟨w₁, hw₁⟩ := h_in_Lgen b; refine ⟨σ.symm (β⁻¹ * w₁), ?_⟩
      have h1 : U.1 * baseHom f_hat b * V.1 =
          (U.1 * V.1) * baseHom f_hat (σ.symm (β⁻¹ * w₁)) := by
        rw [hw₁, hβ, mul_assoc (baseHom f_hat β), ← baseHom_mul_gen, ← mul_assoc, ← map_mul,
          mul_inv_cancel_left₀ hβ_ne]
      have h2 := congrArg (U⁻¹.1 * ·) h1
      simp only [← mul_assoc, Units.inv_mul, one_mul] at h2
      simpa only [conjHom_apply, inv_inv, ← mul_assoc, Units.inv_mul, one_mul] using
        congrArg (V⁻¹.1 * ·) h2
    let f_V : L → L := fun b ↦ Classical.choose (hV_L b)
    have hfV : ∀ b : L, conjHom V⁻¹ (baseHom f_hat b) = baseHom f_hat (f_V b) :=
      fun b ↦ Classical.choose_spec (hV_L b)
    have hfV_inj : Function.Injective f_V := fun b₁ b₂ h ↦ hinj (conjHom_inj V⁻¹
      ((hfV b₁).trans ((congrArg (baseHom f_hat) h).trans (hfV b₂).symm)))
    have hfV_σ : ∀ b : L, f_V (σ b) = σ (f_V b) := fun b ↦ hinj (by
      rw [← hfV (σ b), hσ_frob b, hσ_frob (f_V b), map_pow, map_pow, hfV b, ← map_pow])
    have hU_comm : ∀ b : L, conjHom U (baseHom f_hat b) = baseHom f_hat (σ (f_V b)) := fun b ↦ by
      have h1 : U.1 * baseHom f_hat b * V.1 = baseHom f_hat (σ (f_V b)) * (U.1 * V.1) := by
        calc U.1 * baseHom f_hat b * V.1
            = (U.1 * V.1) * conjHom V⁻¹ (baseHom f_hat b) := by
              simp only [conjHom_apply, inv_inv, mul_assoc, Units.mul_inv_cancel_left]
          _ = baseHom f_hat β * (gen f_hat * baseHom f_hat (f_V b)) := by rw [hfV b, hβ, mul_assoc]
          _ = baseHom f_hat (σ (f_V b)) * (U.1 * V.1) := by
              rw [gen_mul_baseHom, ← mul_assoc, ← map_mul, mul_comm β, map_mul, mul_assoc, ← hβ]
      have h2 := congrArg (· * V⁻¹.1) h1
      simp only [mul_assoc, Units.mul_inv, mul_one] at h2
      simpa only [conjHom_apply, mul_assoc, Units.mul_inv, mul_one] using congrArg (· * U⁻¹.1) h2
    have hgen_Dhat : U.1 * gen f_hat * V.1 ∈ D_hat := by
      dsimp only [D_hat]; rw [hUV]
      exact ⟨gen f_hat, ⟨0, 1, by
        simp only [OneMemClass.coe_one, map_zero, zero_add, map_one, one_mul]; rfl⟩, rfl⟩
    obtain ⟨g₀, g₁, hg⟩ := hDhat_repr _ hgen_Dhat
    have hV_sc0 : conjHom V⁻¹ (baseHom f_hat (σ (c₀ : L))) = baseHom f_hat (u₀ : L) := by
      rw [show σ (c₀ : L) = Tr - (c₀ : L) by dsimp only [Tr]; ring, map_sub, map_sub,
        hfix_conj V⁻¹ hσTr, hv₀, ← map_sub, show Tr - (v₀ : L) = (u₀ : L) by rw [← hv_eq.2]; ring]
    have hg_comm : baseHom f_hat (u₀ : L) * (U.1 * gen f_hat * V.1) =
        (U.1 * gen f_hat * V.1) * baseHom f_hat (u₀ : L) := by
      calc baseHom f_hat (u₀ : L) * (U.1 * gen f_hat * V.1)
          = U.1 * (baseHom f_hat (c₀ : L) * gen f_hat) * V.1 := by
            rw [← hu₀]; simp only [conjHom_apply, mul_assoc, Units.inv_mul_cancel_left]
        _ = (U.1 * gen f_hat * V.1) * conjHom V⁻¹ (baseHom f_hat (σ (c₀ : L))) := by
            rw [baseHom_mul_gen, show σ.symm (c₀ : L) = σ (c₀ : L) from
              (congrArg σ.symm hσ2_c₀).symm.trans (σ.symm_apply_apply _)]
            simp only [conjHom_apply, inv_inv, mul_assoc, Units.mul_inv_cancel_left]
        _ = (U.1 * gen f_hat * V.1) * baseHom f_hat (u₀ : L) := by rw [hV_sc0]
    have hg1 : g₁ = 0 := by
      have hc1 := (baseHom_add_mul_gen_comm hσ hF_hat_monic hF_hat_irred hns (hg ▸ hg_comm)).2
      by_contra hg10; rw [mul_comm (u₀ : L) g₁] at hc1; exact hσu (mul_left_cancel₀ hg10 hc1).symm
    have hg_eq : U.1 * gen f_hat * V.1 = baseHom f_hat (g₀ : L) := by
      rw [hg, hg1, map_zero, zero_mul, add_zero]
    have hg0_ne : (g₀ : L) ≠ 0 := fun h0 ↦ (isUnit_gen_skewQuotRing σ (L := L) hF_hat0).ne_zero (by
      rw [h0, map_zero] at hg_eq
      simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left, mul_zero,
        zero_mul] using congrArg (U⁻¹.1 * · * V⁻¹.1) hg_eq)
    have hfV_in_K : ∀ b : L, f_V b ∈ K := fun b ↦ by
      have hid1 : U.1 * (gen f_hat * baseHom f_hat b) * V.1 = baseHom f_hat ((g₀ : L) * f_V b) := by
        rw [map_mul, ← hg_eq, ← hfV b]
        simp only [conjHom_apply, inv_inv, mul_assoc, Units.mul_inv_cancel_left]
      have hid2 : U.1 * (baseHom f_hat (σ b) * gen f_hat) * V.1 =
          baseHom f_hat (σ (f_V (σ b)) * (g₀ : L)) := by
        rw [map_mul, ← hg_eq, ← hU_comm (σ b)]
        simp only [conjHom_apply, mul_assoc, Units.inv_mul_cancel_left]
      have hbase := hinj (hid1.symm.trans (by rw [gen_mul_baseHom]; exact hid2))
      rw [mul_comm (g₀ : L)] at hbase
      have h2 : (σ ^ 2) (f_V b) = f_V b := by
        rw [pow_two, AlgEquiv.mul_apply, ← hfV_σ b]; exact (mul_right_cancel₀ hg0_ne hbase).symm
      rwa [mem_midSubfield_iff, show Module.finrank (ZMod 3) L / 2 = 2 by rw [hn]]
    have hcard_le := Fintype.card_le_of_injective (fun b : L ↦ (⟨f_V b, hfV_in_K b⟩ : K))
      fun _ _ h ↦ hfV_inj (congrArg Subtype.val h)
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := L), hn, ZMod.card, hK_card] at hcard_le
    norm_num at hcard_le

private lemma prop58_II_core (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hn : Module.finrank (ZMod 3) L = 4) {σ : L ≃ₐ[ZMod 3] L}
    (hσ : Subgroup.zpowers σ = ⊤) (hσ_frob : ∀ x : L, σ x = x ^ 3)
    {F_poly : Polynomial (ZMod 3)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hs : F_poly.natDegree = 1)
    (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
      (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
      (CenterSubalgebra σ F_poly))
    (M_RFhat : let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)) :
    let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    ¬ IsCodeEquiv (adjointCode (M_RF '' (lssCode σ F_poly 2 0 : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) 2 0 :
        Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  classical
  intro _ _ _ h_eq
  let F_hat := reciprocalPoly F_poly; let f := centralSkewPoly σ F_poly
  let f_hat := centralSkewPoly σ F_hat; let R := SkewQuotRing σ F_poly
  let R_hat := SkewQuotRing σ F_hat
  have hF_hat_monic := reciprocalPoly_monic hF0
  have hF_hat_irred := reciprocalPoly_irreducible hF_irred hF0
  have hF_hat0 := reciprocalPoly_coeff_zero_ne_zero hF_monic hF0
  have _ := nontrivial_skewQuotRing hσ hF_hat_monic hF_hat_irred
  have hs_hat : F_hat.natDegree = 1 := (reciprocalPoly_natDegree hF0).trans hs
  let D₀ : Set R := (lssCode σ F_poly 2 0 : Set R)
  let D_hat : Set R_hat := (lssCode σ F_hat 2 0 : Set R_hat)
  obtain ⟨N, hN⟩ := exists_conj_transpose_eq hσ hF_monic hF_irred hF0 M_RF M_RFhat
  have h_adj_eq : IsCodeEquiv (M_RFhat '' (adjointElem hσ hF_monic hF_irred hF0 '' D₀))
      (adjointCode (M_RF '' D₀)) := ⟨N⁻¹, N, RingEquiv.refl _, by
    ext X; simp only [Set.mem_image, mem_adjointCode_iff, RingEquiv.coe_refl, Matrix.map_id]
    exact ⟨fun ⟨a, ha, haX⟩ ↦ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩,
        by rw [hN a, haX, Matrix.transpose_transpose]⟩,
      fun ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hX⟩ ↦
        ⟨a, ha, by rw [← hX, hN a, Matrix.transpose_transpose]⟩⟩⟩
  rcases isCodeEquiv_trans h_adj_eq h_eq with ⟨U_m, V_m, ρ_E, h_img⟩
  have _ : Finite R := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  have hρ_id := ringEquiv_eq_refl_of_finrank_eq_one
    ((finrank_centerSubalgebra hσ hF_monic hF_irred).trans hs) ρ_E
  subst hρ_id
  let U : R_hatˣ := Units.map M_RFhat.symm.toMonoidHom U_m
  let V₀ : R_hatˣ := Units.map M_RFhat.symm.toMonoidHom V_m
  have h_conj₀ : D_hat =
      (fun x ↦ U.1 * x * V₀.1) '' (adjointElem hσ hF_monic hF_irred hF0 '' D₀) := by
    ext x; have hx := congrArg (M_RFhat x ∈ ·) h_img
    simp only [Set.mem_image, RingEquiv.coe_refl, Matrix.map_id] at hx
    constructor
    · intro hxD; obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hx.mp ⟨x, hxD, rfl⟩
      exact ⟨y, hy, M_RFhat.injective (by simpa [U, V₀, map_mul] using hyx)⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨z, hz, hzx⟩ := hx.mpr ⟨M_RFhat y, ⟨y, hy, rfl⟩, by
        simp [U, V₀, map_mul]⟩
      exact M_RFhat.injective hzx.symm ▸ hz
  let u_hat := (isUnit_gen_skewQuotRing σ (L := L) hF_hat0).unit
  have hu_spec : u_hat.1 = gen f_hat := (isUnit_gen_skewQuotRing σ (L := L) hF_hat0).unit_spec
  let D' : Set R_hat := { y | ∃ (b₀ : L) (b₁ : midSubfield σ),
    y = baseHom f_hat b₀ + baseHom f_hat (b₁ : L) * gen f_hat }
  have hadj_calc : ∀ (a₀' : midSubfield σ) (a₁ : L),
      adjointElem hσ hF_monic hF_irred hF0 (baseHom f (a₀' : L) + baseHom f a₁ * gen f) =
        (baseHom f_hat (σ.symm a₁) + baseHom f_hat (a₀' : L) * gen f_hat) * u_hat⁻¹.1 := by
    intro a₀' a₁
    have h1 : (baseHom f_hat (a₀' : L) + u_hat⁻¹.1 * baseHom f_hat a₁) * u_hat.1 =
        baseHom f_hat (σ.symm a₁) + baseHom f_hat (a₀' : L) * gen f_hat := by
      rw [add_mul, mul_assoc u_hat⁻¹.1, show baseHom f_hat a₁ * u_hat.1 =
        u_hat.1 * baseHom f_hat (σ.symm a₁) by rw [hu_spec, baseHom_mul_gen],
        Units.inv_mul_cancel_left, hu_spec, add_comm]
    rw [adjointElem_add, adjointElem_mul, adjointElem_def, adjointElem_def, adjointElem_def,
      thetaRingEquivOpp_baseHom, thetaRingEquivOpp_baseHom, thetaRingEquivOpp_gen,
      MulOpposite.unop_op, MulOpposite.unop_op, MulOpposite.unop_op]
    change baseHom f_hat (a₀' : L) + u_hat⁻¹.1 * baseHom f_hat a₁ = _
    rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hD'_eq : adjointElem hσ hF_monic hF_irred hF0 '' D₀ = (fun y ↦ y * u_hat⁻¹.1) '' D' := by
    ext w; constructor
    · rintro ⟨_, ha, rfl⟩
      rw [SetLike.mem_coe, mem_lssCode_def] at ha; obtain ⟨a₀', _, af, rfl⟩ := ha
      simp only [hs, one_mul, hIco, Finset.sum_singleton, pow_one, zero_mul, map_zero, add_zero,
        map_add, map_mul, quotMk_C, quotMk_X]
      exact ⟨_, ⟨σ.symm (af 1), a₀', rfl⟩, (hadj_calc a₀' (af 1)).symm⟩
    · rintro ⟨_, ⟨b₀, b₁, rfl⟩, rfl⟩
      refine ⟨baseHom f (b₁ : L) + baseHom f (σ b₀) * gen f, ?_, by simpa using hadj_calc b₁ (σ b₀)⟩
      rw [SetLike.mem_coe, mem_lssCode_def]; refine ⟨b₁, 0, fun _ ↦ σ b₀, ?_⟩
      simp only [hs, one_mul, hIco, Finset.sum_singleton, pow_one, map_zero, zero_mul,
        add_zero, map_add, map_mul, quotMk_C, quotMk_X, f]
  have hUV : D_hat = (fun y ↦ U.1 * y * (u_hat⁻¹ * V₀).1) '' D' := by
    rw [h_conj₀, hD'_eq]; ext w; simp only [Set.mem_image, Units.val_mul]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by simpa only [mul_assoc] using h⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, by simpa only [mul_assoc] using h⟩⟩
  exact prop58_no_unit_equiv L hn hσ hσ_frob hF_hat_monic hF_hat_irred hF_hat0 hs_hat
    U (u_hat⁻¹ * V₀) hUV

/-- Counterexample showing Proposition 5.8 II (`adjointD`) fails when `γ = 0`. -/
theorem counterexample_prop58_II_gamma_zero :
    let L := GaloisField 3 4
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X + 2
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0),
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      Nonempty (SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly)) ∧
      Nonempty (SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly)) ∧
      ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
          Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
            (CenterSubalgebra σ F_poly))
        (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
          Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
            (CenterSubalgebra σ F_poly)),
        ¬ IsCodeEquiv
          (adjointCode (M_RF '' (lssCode σ F_poly 2 0 : Set (SkewQuotRing σ F_poly))))
          (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) 2
            ((σ ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 2))) (0⁻¹ : L)) :
              Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  intro L σ F_poly
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top 3 L
  have hF_monic : F_poly.Monic := Polynomial.monic_X_add_C 2
  have hF_irred : Irreducible F_poly := irreducible_X_add_two_zmod3
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 2 by simp [F_poly]]; decide
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have hne := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  refine ⟨hσ, hF_monic, hF_irred, hF0, hne,
    ⟨transposeAlgEquiv hσ hF_monic hF_irred hF0 (Classical.choice hne)⟩, fun M_RF M_RFhat h_eq ↦ ?_⟩
  rw [show (σ ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 2))) (0⁻¹ : L) = 0 by simp]
    at h_eq
  exact prop58_II_core L (GaloisField.finrank 3 (by decide)) hσ (fun x ↦ by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 3])
    hF_monic hF_irred hF0 (Polynomial.natDegree_X_add_C 2) M_RF M_RFhat h_eq

end Prop58Counterexample

/-! ### 3. Counterexample 2: Proposition 5.9 II (`dualD`) at `γ = 0` and proof step -/

section Prop59Counterexamples

/-- Counterexample showing Proposition 5.9 II (`dualD`) fails when `γ = 0`. -/
theorem counterexample_prop59_II_gamma_zero :
    let L := GaloisField 3 2
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0),
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      Nonempty (SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)) ∧
      Nonempty (SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)) ∧
      ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
          (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly))
        (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly] Matrix
          (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly)),
        ¬ IsCodeEquiv
          (dualCode (M_RF '' (lssCode σ F_poly 1 0 : Set (SkewQuotRing σ F_poly))))
          (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) (Module.finrank (ZMod 3) L - 1)
            ((σ ^ (F_poly.natDegree * 1)) (0 : L)) :
              Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  classical
  intro L σ F_poly
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top 3 L
  have hF_monic : F_poly.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial (ZMod 3)).Monic
    exact Polynomial.monic_X_pow_add_C 1 two_ne_zero
  have hF_irred : Irreducible F_poly := irreducible_X_sq_add_one_zmod3
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 1 by simp [F_poly]]; decide
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have hne := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  refine ⟨hσ, hF_monic, hF_irred, hF0, hne,
    ⟨transposeAlgEquiv hσ hF_monic hF_irred hF0 (Classical.choice hne)⟩, fun M_RF M_RFhat h_eq ↦ ?_⟩
  have hn : Module.finrank (ZMod 3) L = 2 := GaloisField.finrank 3 (by decide)
  let F_hat := reciprocalPoly F_poly
  have hF_hat_monic := reciprocalPoly_monic hF0
  have hF_hat_irred := reciprocalPoly_irreducible hF_irred hF0
  have hs : F_poly.natDegree = 2 := by
    change (_ + Polynomial.C (1 : ZMod 3)).natDegree = 2; exact Polynomial.natDegree_X_pow_add_C
  have hs_hat : F_hat.natDegree = 2 := (reciprocalPoly_natDegree hF0).trans hs
  have h_even : Even (Module.finrank (ZMod 3) L) := ⟨1, by omega⟩
  have h_eq' : IsCodeEquiv (dualCode (M_RF '' (lssCode σ F_poly 1 0 : Set _)))
      (M_RFhat '' (lssCode σ F_hat 1 (0 : L) : Set _)) := by simpa [hn] using h_eq
  have hcard_eq := ncard_eq_of_isCodeEquiv h_eq'
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  let C_mat := (lssCode σ F_poly 1 0).map M_RF.toAddMonoidHom
  have hC_coe : (C_mat : Set _) = M_RF '' (lssCode σ F_poly 1 0 : Set _) := by ext X; simp [C_mat]
  have hC_card : Nat.card C_mat = 27 := by
    rw [← ncard_addSubgroup, hC_coe, Set.ncard_image_of_injective _ M_RF.injective,
      ncard_addSubgroup, card_lssCode_zero hσ hF_monic hF_irred h_even (by omega) (by omega),
      hn, hs, ZMod.card]; norm_num
  have hprod := ncard_mul_ncard_dualCode C_mat
  rw [ncard_addSubgroup C_mat, hC_card, card_centerSubalgebra hσ hF_monic hF_irred, ZMod.card, hs,
    show (3 ^ 2) ^ (Module.finrank (ZMod 3) L * Module.finrank (ZMod 3) L) = 6561 by
      rw [hn]; norm_num] at hprod
  have hrhs_card : (M_RFhat '' (lssCode σ F_hat 1 (0 : L) : Set _)).ncard = 27 := by
    rw [Set.ncard_image_of_injective _ M_RFhat.injective, ncard_addSubgroup,
      card_lssCode_zero hσ hF_hat_monic hF_hat_irred h_even (by omega) (by omega),
      hn, hs_hat, ZMod.card]; norm_num
  rw [← hC_coe, hrhs_card] at hcard_eq; omega

private lemma prop59_proof_step_core (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hn : Module.finrank (ZMod 3) L = 2) (i : L) (hi2 : i ^ 2 = -1)
    (hσi : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L i = -i)
    (hσ : Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L) = ⊤)
    {F_poly : Polynomial (ZMod 3)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hs : F_poly.natDegree = 1) (hc0 : F_poly.coeff 0 = 2) (hc1 : F_poly.coeff 1 = 1) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    ∃ (γ ζ : L), γ ≠ 0 ∧ ζ ≠ 0 ∧ Algebra.trace (midSubfield σ) L (ζ * γ) = 0 ∧
      ∃ a ∈ lssCode σ F_poly 1 γ,
        let c := quotMk (centralSkewPoly σ F_poly) ((C ζ : SkewRing σ) *
          (X : SkewRing σ) ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 1)))
        skewQuotFrobBilin hσ hF_monic hF_irred a c ≠ 0 := by
  classical
  intro σ; have _ := Fintype.ofFinite L; have _ : CharP L 3 := charP_zmod_alg 3 L
  have h3L : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  let γ : L := 1 + i; have hγ_ne : γ ≠ 0 := one_add_i_ne_zero_zmod3 hi2
  have hK_card : Nat.card (midSubfield σ) = 3 := by
    have _ := Fintype.ofFinite (midSubfield σ)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := midSubfield σ),
      finrank_midSubfield_left hσ ⟨1, by omega⟩, hn, ZMod.card 3]; norm_num
  have h_trK : Algebra.trace (midSubfield σ) L (γ * γ) = 0 := by
    apply (algebraMap (midSubfield σ) L).injective
    rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow (K := midSubfield σ) (L := L),
      finrank_midSubfield_right hσ ⟨1, by omega⟩, hK_card, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, pow_one]
    have hgg : γ * γ = -i := by
      rw [show γ * γ = 1 + i ^ 2 + 3 * i - i by dsimp only [γ]; ring, hi2, h3L]; ring
    rw [hgg, show (-i) ^ 3 = i by rw [show (-i) ^ 3 = -(i ^ 2 * i) by ring, hi2]; ring,
      neg_add_cancel]
  let f := centralSkewPoly σ F_poly; let a : SkewQuotRing σ F_poly := quotMk f (C γ * X)
  have ha_mem : a ∈ lssCode σ F_poly 1 γ := by
    rw [mem_lssCode_def]; refine ⟨0, 1, fun _ ↦ 0, ?_⟩; dsimp only [a]
    rw [hs, mul_one, show Finset.Ico 1 1 = ∅ by decide, Finset.sum_empty, add_zero,
      ZeroMemClass.coe_zero, OneMemClass.coe_one, mul_one, pow_one, map_zero, zero_add]
  refine ⟨γ, γ, hγ_ne, hγ_ne, h_trK, a, ha_mem, ?_⟩
  have hgen2 : gen f ^ 2 = 1 := by
    have hf0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
    rw [quotMk_self, hs, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hn, mul_zero,
      pow_zero, mul_one, mul_one] at hf0
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, quotMk_C, quotMk_X, one_mul] at hf0
    have h2neg : (2 : SkewQuotRing σ F_poly) = -1 := eq_neg_of_add_eq_zero_left (by
      rw [← map_one (baseHom f), ← map_ofNat (baseHom f) 2, ← map_add,
        show (2 : L) + 1 = 3 by norm_num, h3L, map_zero])
    rw [h2neg] at hf0; calc gen f ^ 2 = (-1 + gen f ^ 2) + 1 := by abel
      _ = 1 := by rw [← hf0, zero_add]
  have hprod : a * quotMk f ((C γ : SkewRing σ) *
      (X : SkewRing σ) ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 1))) = baseHom f 2 := by
    rw [hs, hn, one_mul, show 2 - 1 = 1 by omega, pow_one, map_mul, quotMk_C, quotMk_X]
    dsimp only [a]; rw [map_mul, quotMk_C, quotMk_X, mul_assoc (baseHom f γ), ← mul_assoc (gen f),
      gen_mul_baseHom, mul_assoc _ (gen f), ← pow_two, hgen2, mul_one, ← map_mul,
      show γ * σ γ = 2 by
        change (1 + i) * σ (1 + i) = 2
        rw [map_add, map_one, hσi, show (1 + i) * (1 + -i) = 1 - i ^ 2 by ring, hi2,
          sub_neg_eq_add, one_add_one_eq_two]]
  rw [ne_eq, skewQuotFrobBilin_eq_zero_iff, hprod]
  have hqc0 := quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred (2 : L) (j := 0)
    (by rw [hn, hs]; omega) 0
  simp only [pow_zero, mul_one, ↓reduceIte] at hqc0
  rw [hqc0, ← map_ofNat (algebraMap (ZMod 3) L) 2, Algebra.trace_algebraMap, hn, nsmul_eq_mul]
  decide

/-- Counterexample showing the proof step in Proposition 5.9 II (`dualD`) fails even when
`γ ≠ 0` (`a₀' = 0` term has nonzero Frobenius pairing). -/
theorem counterexample_prop59_II_proof_step :
    let L := GaloisField 3 2
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X + 2
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly), F_poly.coeff 0 ≠ 0 ∧ ∃ (γ ζ : L),
      γ ≠ 0 ∧ ζ ≠ 0 ∧ Algebra.trace (midSubfield σ) L (ζ * γ) = 0 ∧
      ∃ a ∈ lssCode σ F_poly 1 γ,
        let c := quotMk (centralSkewPoly σ F_poly) ((C ζ : SkewRing σ) *
          (X : SkewRing σ) ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 1)))
        skewQuotFrobBilin hσ hF_monic hF_irred a c ≠ 0 := by
  intro L σ F_poly
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top 3 L
  have hF_monic : F_poly.Monic := Polynomial.monic_X_add_C 2
  have hF_irred : Irreducible F_poly := irreducible_X_add_two_zmod3
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 2 by simp [F_poly]]; decide
  obtain ⟨i, hi2, hσi⟩ := exists_sqrt_neg_one_galoisField32
  exact ⟨hσ, hF_monic, hF_irred, hF0, prop59_proof_step_core L
    (GaloisField.finrank 3 (by decide)) i hi2 hσi hσ hF_monic hF_irred
    (Polynomial.natDegree_X_add_C 2) (by simp [F_poly]) (by simp [F_poly])⟩

end Prop59Counterexamples

/-! ### 4. Counterexample 3: Final Theorem Part 2 fails at `q = 2` for every `γ` -/

section FinalTheoremEvenQCounterexample

private lemma final_thm2_skew_witness (L : Type*) [Field L] [Finite L] [Algebra (ZMod 2) L]
    (hn : Module.finrank (ZMod 2) L = 4) {σ : L ≃ₐ[ZMod 2] L}
    (hσ_frob : σ = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L)
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial (ZMod 2)}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hs : F_poly.natDegree = 3)
    (hc0 : F_poly.coeff 0 = 1) (hc1 : F_poly.coeff 1 = 1) (hc2 : F_poly.coeff 2 = 0)
    {γ : L} (hγ : γ ≠ 0) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    ∃ c : SkewQuotRing σ F_poly, c ≠ 0 ∧ ¬ IsUnit c ∧
      ∀ a ∈ lssCode σ F_poly 3 γ, skewQuotFrobBilin hσ hF_monic hF_irred a c = 0 := by
  classical
  intro _; have _ := Fintype.ofFinite L; have _ : CharP L 2 := charP_zmod_alg 2 L
  have h2L : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
  have h2sk : (2 : SkewRing σ) = 0 := by
    rw [← one_add_one_eq_two (R := SkewRing σ), ← C_one, ← map_add C, one_add_one_eq_two, h2L,
      map_zero]
  let α : L := (σ ^ 3) γ⁻¹
  have hα_ne : α ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero hγ)
  have hα15 : α ^ 15 = 1 := by
    have hcardL : Fintype.card L - 1 = 15 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := L), hn, ZMod.card 2]; norm_num
    exact hcardL ▸ FiniteField.pow_card_sub_one_eq_one α hα_ne
  have hα_mod : ∀ m : ℕ, α ^ m = α ^ (m % 15) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 15, pow_add, pow_mul, hα15, one_pow, one_mul]
  have hα_mul_pow : ∀ a b : ℕ, α ^ a * α ^ b = α ^ ((a + b) % 15) := fun a b ↦ by
    rw [← pow_add, hα_mod]
  have hσ_pow : ∀ (k : ℕ) (x : L), (σ ^ k) x = x ^ (2 ^ k) := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hσ_frob,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 2]
      dsimp only; rw [← pow_mul, mul_comm _ 2, ← pow_succ']
  let f := centralSkewPoly σ F_poly
  have hf_def : f = 1 + (X : SkewRing σ) ^ 4 + (X : SkewRing σ) ^ 12 := by
    have hc3 : F_poly.coeff 3 = 1 := hs ▸ hF_monic.coeff_natDegree
    have hf := centralSkewPoly_def σ F_poly
    rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hc0, hc1, hc2, hc3, hn] at hf
    simp only [map_one, map_zero, C_one, zero_mul, one_mul, mul_zero, pow_zero, add_zero] at hf
    rwa [show 4 * 3 = 12 by decide] at hf
  let c₀ : SkewRing σ := 1 + C (α ^ 13) * X + C α * (X : SkewRing σ) ^ 3
  let q₀ : SkewRing σ := 1 + C (α ^ 13) * X + C (α ^ 9) * (X : SkewRing σ) ^ 2 +
    C (α ^ 13) * (X : SkewRing σ) ^ 5 + C (α ^ 9) * (X : SkewRing σ) ^ 6 +
    C α * (X : SkewRing σ) ^ 7 + C (α ^ 13) * (X : SkewRing σ) ^ 9
  have h_term : ∀ (b : L) (k : ℕ), (C b * (X : SkewRing σ) ^ k) * c₀ =
      C b * (X : SkewRing σ) ^ k + C (b * α ^ ((13 * 2 ^ k) % 15)) * (X : SkewRing σ) ^ (k + 1) +
      C (b * α ^ ((2 ^ k) % 15)) * (X : SkewRing σ) ^ (k + 3) := fun b k ↦ by
    have hXkC : ∀ u : L, (X : SkewRing σ) ^ k * C u = C (u ^ (2 ^ k)) * (X : SkewRing σ) ^ k :=
      fun u ↦ by rw [skewRing_X_pow_mul_C, hσ_pow]
    dsimp only [c₀]
    rw [mul_add, mul_add, mul_one, mul_assoc (C b) ((X : SkewRing σ) ^ k) (C (α ^ 13) * X),
      ← mul_assoc ((X : SkewRing σ) ^ k) (C (α ^ 13)) X, hXkC, mul_assoc (C _),
      ← mul_assoc (C b) (C _), ← C_mul, ← pow_mul, hα_mod (13 * 2 ^ k), ← pow_succ,
      mul_assoc (C b) ((X : SkewRing σ) ^ k),
      ← mul_assoc ((X : SkewRing σ) ^ k) (C α) ((X : SkewRing σ) ^ 3), hXkC,
      mul_assoc (C _), ← mul_assoc (C b) (C _), ← C_mul, hα_mod (2 ^ k), ← pow_add]
  have hq_prod : q₀ * c₀ = f := by
    have h1 := h_term (α ^ 13) 1; have h2 := h_term (α ^ 9) 2; have h5 := h_term (α ^ 13) 5
    have h6 := h_term (α ^ 9) 6; have h7 := h_term (α ^ 1) 7; have h9 := h_term (α ^ 13) 9
    norm_num only at h1 h2 h5 h6 h7 h9; simp only [hα_mul_pow] at h1 h2 h5 h6 h7 h9
    norm_num only at h1 h2 h5 h6 h7 h9; simp only [pow_zero, pow_one] at h1 h2 h5 h6 h7 h9
    dsimp only [q₀]; rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, one_mul,
      h1, h2, h5, h6, h7, h9, show c₀ = 1 + C (α ^ 13) * X + C α * (X : SkewRing σ) ^ 3 from rfl,
      hf_def]
    have h2z : ∀ x : SkewRing σ, (2 : ℤ) • x = 0 := fun x ↦ by
      rw [zsmul_eq_mul, Int.cast_ofNat, h2sk, zero_mul]
    abel_nf; simp only [h2z, zero_add, C_one, one_mul]
  let c := quotMk f c₀
  have hc_eq : c = baseHom f 1 + baseHom f (α ^ 13) * gen f + baseHom f α * gen f ^ 3 := by
    dsimp only [c, c₀]
    rw [map_add, map_add, map_one, ← map_one (baseHom f), map_mul, map_mul, quotMk_C, quotMk_C,
      map_pow (quotMk f) (X : SkewRing σ) 3, quotMk_X]
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hq0 := congrArg (fun x ↦ quotCoeff hσ hF_monic x 0) h0
    rw [show c = baseHom f 1 + baseHom f (α ^ 13) * gen f + baseHom f 0 * gen f ^ 2 +
        baseHom f α * gen f ^ 3 by rw [hc_eq, map_zero, zero_mul, add_zero],
      quotCoeff_four_terms hσ hF_monic hF_irred (by rw [hn, hs]; omega),
      quotCoeff_zero_loc] at hq0
    simp only [↓reduceIte] at hq0; exact one_ne_zero hq0
  have hq_ne : quotMk f q₀ ≠ 0 := fun h0 ↦ by
    rw [quotMk_eq_zero_iff] at h0
    have hm : ∀ (b : L) (k : ℕ), k ≤ 9 → natDegree (C b * (X : SkewRing σ) ^ k) ≤ 9 :=
      fun b k hk ↦ by rw [C_mul_X_pow_eq_monomial]; exact (natDegree_monomial_le k b).trans hk
    have had : ∀ p q : SkewRing σ, natDegree p ≤ 9 → natDegree q ≤ 9 → natDegree (p + q) ≤ 9 :=
      fun p q hp hq ↦ (natDegree_add_le p q).trans (max_le hp hq)
    have hdeg_le : natDegree q₀ ≤ 9 := by
      dsimp only [q₀]; repeat' apply had
      · exact natDegree_one.le.trans (by omega)
      · rw [← pow_one (X : SkewRing σ)]; exact hm (α ^ 13) 1 (by omega)
      all_goals exact hm _ _ (by omega)
    have hdeg_lt : natDegree q₀ < natDegree f := by
      rw [show natDegree f = 12 from (centralSkewPoly_natDegree σ hF_monic).trans (by rw [hn, hs])]
      omega
    have hq_eq0 := eq_zero_of_mem_twoSidedIdeal_span_of_natDegree_lt
      (centralSkewPoly_isTwoSidedMonic hσ hF_monic) h0 hdeg_lt
    have hq_fac : q₀ = 1 + (C (α ^ 13) + C (α ^ 9) * X + C (α ^ 13) * X ^ 4 +
        C (α ^ 9) * X ^ 5 + C α * X ^ 6 + C (α ^ 13) * X ^ 8) * X := by
      dsimp only [q₀]; simp only [add_mul, mul_assoc, ← pow_two, ← pow_succ, ← add_assoc]
    have hq0 := congrArg (fun p : SkewRing σ ↦ coeff p 0) hq_eq0
    rw [hq_fac, coeff_add, skewRing_coeff_mul_X, coeff_zero, ← C_one, ← mul_one (C (1 : L)),
      ← pow_zero (X : SkewRing σ), C_mul_X_pow_eq_monomial, coeff_monomial] at hq0
    simp only [↓reduceIte, add_zero] at hq0; exact one_ne_zero hq0
  have hc_not_unit : ¬ IsUnit c := fun ⟨u, hu⟩ ↦ hq_ne (by
    have hqc : quotMk f q₀ * c = 0 := by
      change quotMk f q₀ * quotMk f c₀ = 0; rw [← map_mul, hq_prod, quotMk_self]
    rw [← hu] at hqc; rw [← mul_one (quotMk f q₀), ← u.mul_inv, ← mul_assoc, hqc, zero_mul])
  have hc_orth : ∀ a ∈ lssCode σ F_poly 3 γ, skewQuotFrobBilin hσ hF_monic hF_irred a c = 0 := by
    intro a ha; rw [mem_lssCode_def] at ha; obtain ⟨a₀', a₀'', af, rfl⟩ := ha
    let T₀ := baseHom f (a₀' : L)
    let Tmid := ∑ i ∈ Finset.Ico 1 9, baseHom f (af i) * gen f ^ i
    let T₉ := baseHom f (γ * (a₀'' : L)) * gen f ^ 9
    have ha_eq : quotMk f (C (a₀' : L) + (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * 3),
        C (af i) * (X : SkewRing σ) ^ i) + C (γ * (a₀'' : L)) *
        (X : SkewRing σ) ^ (F_poly.natDegree * 3)) = T₀ + Tmid + T₉ := by
      rw [hs, show (3 * 3 : ℕ) = 9 by decide, map_add, map_add, map_sum, quotMk_C, map_mul,
        map_pow, quotMk_C, quotMk_X]
      refine congrArg₂ (· + ·) (congrArg (T₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)) rfl
      rw [map_mul, map_pow, quotMk_C, quotMk_X]
    have hzero_term : ∀ (w : L) {m : ℕ}, 0 < m → m < 12 →
        quotCoeff hσ hF_monic (baseHom f w * gen f ^ m) 0 = 0 := fun w m hm0 hm12 ↦ by
      rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred w (by rw [hn, hs]; omega) 0,
        ite_eq_right_iff.mpr (by omega)]
    have hgen12 : gen f ^ 12 = 1 + gen f ^ 4 := by
      have hf0 := congrArg (quotMk f) hf_def
      rw [quotMk_self, map_add, map_add, map_one, map_pow, map_pow, quotMk_X] at hf0
      have h2gen : (1 + gen f ^ 4) + (1 + gen f ^ 4) = 0 := by
        rw [← two_mul, ← map_ofNat (baseHom f) 2, h2L, map_zero, zero_mul]
      calc gen f ^ 12 = ((1 + gen f ^ 4) + (1 + gen f ^ 4)) + gen f ^ 12 := by rw [h2gen, zero_add]
        _ = 1 + gen f ^ 4 := by rw [add_assoc, ← hf0, add_zero]
    have hσ12 : (σ ^ 9) α = γ⁻¹ := by
      have hp4 := galGen_pow_finrank hσ; rw [hn] at hp4
      calc (σ ^ 9) ((σ ^ 3) γ⁻¹) = ((σ ^ 4) ^ 3) γ⁻¹ := by
            rw [← AlgEquiv.mul_apply, ← pow_add, ← pow_mul]
        _ = γ⁻¹ := by rw [hp4, one_pow, AlgEquiv.one_apply]
    have hT₀ : quotCoeff hσ hF_monic (T₀ * c) 0 = (a₀' : L) := by
      have h : T₀ * c = baseHom f (a₀' : L) + baseHom f ((a₀' : L) * α ^ 13) * gen f +
          baseHom f 0 * gen f ^ 2 + baseHom f ((a₀' : L) * α) * gen f ^ 3 := by
        rw [hc_eq]; simp only [T₀, map_one, mul_add, ← mul_assoc, ← map_mul, map_zero, zero_mul,
          add_zero, mul_one]
      rw [h, quotCoeff_four_terms hσ hF_monic hF_irred (by rw [hn, hs]; omega)]; rfl
    have hTmid : quotCoeff hσ hF_monic (Tmid * c) 0 = 0 := by
      rw [hc_eq]; simp only [Tmid, Finset.sum_mul]; rw [quotCoeff_sum_loc]
      refine Finset.sum_eq_zero fun i hi ↦ ?_; have := Finset.mem_Ico.mp hi
      have hz2 := baseHom_mul_gen_pow_mul σ f (af i) (α ^ 13) i 1
      rw [pow_one] at hz2
      rw [map_one, mul_add, mul_add, mul_one, quotCoeff_add_loc, quotCoeff_add_loc, hz2,
        baseHom_mul_gen_pow_mul, hzero_term _ (by omega) (by omega),
        hzero_term _ (by omega) (by omega), hzero_term _ (by omega) (by omega),
        add_zero, add_zero]
    have hT₉ : quotCoeff hσ hF_monic (T₉ * c) 0 = (a₀'' : L) := by
      have hz1 := baseHom_mul_gen_pow_mul σ f (γ * (a₀'' : L)) (α ^ 13) 9 1
      rw [pow_one] at hz1
      have hz3 : quotCoeff hσ hF_monic (T₉ * (baseHom f α * gen f ^ 3)) 0 = (a₀'' : L) := by
        dsimp only [T₉]
        rw [baseHom_mul_gen_pow_mul, hσ12, mul_assoc γ (a₀'' : L), mul_comm (a₀'' : L),
          ← mul_assoc γ, mul_inv_cancel₀ hγ, one_mul, hgen12, mul_add, mul_one,
          quotCoeff_add_loc, hzero_term _ (by omega) (by omega), add_zero,
          ← mul_one (baseHom f (a₀'' : L)), ← pow_zero (gen f),
          quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by rw [hn, hs]; omega)]; rfl
      rw [hc_eq, mul_add, mul_add, quotCoeff_add_loc, quotCoeff_add_loc, map_one, mul_one,
        hzero_term _ (by omega) (by omega), hz3]
      dsimp only [T₉]; rw [hz1, hzero_term _ (by omega) (by omega), zero_add, zero_add]
    rw [ha_eq, skewQuotFrobBilin_eq_zero_iff, add_mul, add_mul, quotCoeff_add_loc,
      quotCoeff_add_loc, hT₀, hTmid, hT₉, add_zero]
    let u : midSubfield σ := a₀' + a₀''
    change Algebra.trace (ZMod 2) L (algebraMap (midSubfield σ) L u) = 0
    rw [← Algebra.trace_trace (R := ZMod 2) (S := midSubfield σ) (T := L),
      Algebra.trace_algebraMap, finrank_midSubfield_right hσ ⟨2, by omega⟩, map_nsmul,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ⟨c, hc_ne, hc_not_unit, hc_orth⟩

private lemma final_thm2_core (L : Type*) [Field L] [Finite L] [Algebra (ZMod 2) L]
    (hn : Module.finrank (ZMod 2) L = 4) {σ : L ≃ₐ[ZMod 2] L}
    (hσ_frob : σ = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L)
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial (ZMod 2)}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hs : F_poly.natDegree = 3)
    (hc0 : F_poly.coeff 0 = 1) (hc1 : F_poly.coeff 1 = 1) (hc2 : F_poly.coeff 2 = 0) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
    have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
    let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
    ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 2) L)) (Fin (Module.finrank (ZMod 2) L))
        (CenterSubalgebra σ F_poly)) (γ : L),
      ¬ IsMRDCode (M_RF '' (lssCode σ F_poly 3 γ : Set (SkewQuotRing σ F_poly))) := by
  classical
  intro _ _ _ _ _ M_RF γ hMRD
  let E := CenterSubalgebra σ F_poly
  have hE_card : Fintype.card E = 8 := by
    rw [card_centerSubalgebra hσ hF_monic hF_irred, hs, ZMod.card 2]; norm_num
  have h_even : Even (Module.finrank (ZMod 2) L) := ⟨2, by omega⟩
  by_cases hγ : γ = 0
  · subst hγ
    have hnc : (M_RF '' (lssCode σ F_poly 3 0 : Set _)).ncard = 2 ^ 34 := by
      rw [Set.ncard_image_of_injective _ M_RF.injective, ncard_addSubgroup,
        card_lssCode_zero hσ hF_monic hF_irred h_even (by omega) (by omega), hn, hs, ZMod.card 2]
    have h2 := hMRD.2; generalize minRankDist (M_RF '' (lssCode σ F_poly 3 0 : Set _)) = d0 at h2
    rw [hnc, hE_card, hn] at h2
    have hpow : 2 ^ 34 = 2 ^ (3 * (4 * (4 - d0 + 1))) := by
      rw [h2, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow; omega
  · let C_add := (lssCode σ F_poly 3 γ).map M_RF.toAddMonoidHom
    have hC_coe : (C_add : Set _) = M_RF '' (lssCode σ F_poly 3 γ : Set _) := by
      ext X; simp [C_add]
    have hnc : Nat.card C_add = 2 ^ 36 := by
      rw [← ncard_addSubgroup, hC_coe, Set.ncard_image_of_injective _ M_RF.injective,
        ncard_addSubgroup, card_lssCode hσ hF_monic hF_irred h_even (by omega) (by omega) hγ,
        hn, hs, ZMod.card 2]
    have hMRD' := hMRD; rw [← hC_coe] at hMRD'
    set d := minRankDist (C_add : Set (Matrix (Fin (Module.finrank (ZMod 2) L))
      (Fin (Module.finrank (ZMod 2) L)) E))
    have h2 := hMRD'.2; rw [ncard_addSubgroup C_add, hnc, hE_card] at h2
    have hpow : 2 ^ 36 = 2 ^ (3 * (Module.finrank (ZMod 2) L *
        (Module.finrank (ZMod 2) L - d + 1))) := by
      rw [h2, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have hd_eq : d = 2 := by
      have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow; rw [hn] at hexp; omega
    have hdual_d : minRankDist (dualAddSubgroup C_add : Set (Matrix
        (Fin (Module.finrank (ZMod 2) L)) (Fin (Module.finrank (ZMod 2) L)) E)) = 4 := by
      have h := minRankDist_dualAddSubgroup_of_isMRD hMRD' (by change 2 ≤ d; omega)
      change _ = Module.finrank (ZMod 2) L - d + 2 at h; rw [h, hn, hd_eq]
    obtain ⟨c, hc_ne, hc_not_unit, hc_orth⟩ :=
      final_thm2_skew_witness L hn hσ_frob hσ hF_monic hF_irred hs hc0 hc1 hc2 hγ
    obtain ⟨U, hU⟩ := exists_unit_frobBilin_eq hσ hF_monic hF_irred hF0 M_RF
    let Y : Matrix (Fin (Module.finrank (ZMod 2) L)) (Fin (Module.finrank (ZMod 2) L)) E :=
      (M_RF c * U.1)ᵀ
    have hY_ne : Y ≠ 0 := fun h0 ↦ hc_ne (M_RF.injective (by
      have h1 : M_RF c * U.1 = 0 := Matrix.transpose_eq_zero.mp h0
      exact (by rw [← mul_one (M_RF c), ← U.mul_inv, ← mul_assoc, h1, zero_mul] :
        M_RF c = 0).trans (map_zero M_RF).symm))
    have hY_mem : Y ∈ dualAddSubgroup C_add := fun X ⟨a, ha, hX⟩ ↦ by
      subst hX
      have hringE : ringChar E = 2 := CharP.eq E (ringChar.charP E)
        ((RingHom.charP_iff (algebraMap (ZMod 2) E) (RingHom.injective _) 2).mp (ZMod.charP 2))
      have htr := hU a c; rw [hc_orth a ha] at htr
      let _ := _root_.ZMod.algebra E (ringChar E)
      rw [rankMetricBilin_eq_trace, Matrix.transpose_transpose]
      exact (algebra_trace_zmod_congr (ZMod.ringChar_zmod_n 2) hringE _ _).mp htr
    have hY_rk_le : Y.rank ≤ 4 := (Matrix.rank_le_width Y).trans_eq hn
    have hY_rk_ne : Y.rank ≠ 4 := fun h4 ↦ by
      have hr' : Y.rank = Fintype.card (Fin (Module.finrank (ZMod 2) L)) := by
        rw [h4, Fintype.card_fin, hn]
      obtain ⟨Z, hZ⟩ := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.injective_iff_surjective
        (f := Y.mulVecLin).mpr (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr'))
      have hunitMU : IsUnit (M_RF c * U.1) := by
        refine ⟨⟨M_RF c * U.1, (↑Z⁻¹ : Matrix _ _ E)ᵀ, ?_, ?_⟩, rfl⟩
        · have := congrArg Matrix.transpose Z.inv_mul
          rwa [Matrix.transpose_mul, Matrix.transpose_one, hZ, Matrix.transpose_transpose] at this
        · have := congrArg Matrix.transpose Z.mul_inv
          rwa [Matrix.transpose_mul, Matrix.transpose_one, hZ, Matrix.transpose_transpose] at this
      have hunitM : IsUnit (M_RF c) := by simpa [mul_assoc] using hunitMU.mul U⁻¹.isUnit
      exact hc_not_unit (by simpa using M_RF.symm.toRingHom.isUnit_map hunitM)
    have hle := minRankDist_le_rank_of_ne_zero
      (show Y ∈ (dualAddSubgroup C_add : Set _) from hY_mem) hY_ne
    rw [hdual_d] at hle; omega

/-- Counterexample showing Final Theorem Part 2 fails over characteristic-`2` fields
for every `γ`. -/
theorem counterexample_final_thm2_even_q :
    let L := GaloisField 2 4
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L
    let F_poly : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly), F_poly.coeff 0 ≠ 0 ∧
      (have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
       let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
       have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
       have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
       let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
       Nonempty (SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
         (Fin (Module.finrank (ZMod 2) L)) (Fin (Module.finrank (ZMod 2) L))
         (CenterSubalgebra σ F_poly)) ∧
       ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
           (Fin (Module.finrank (ZMod 2) L)) (Fin (Module.finrank (ZMod 2) L))
           (CenterSubalgebra σ F_poly)) (γ : L),
         ¬ IsMRDCode (M_RF '' (lssCode σ F_poly 3 γ : Set (SkewQuotRing σ F_poly)))) := by
  intro L σ F_poly
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top 2 L
  have hF_monic : F_poly.Monic :=
    (monic_natDeg_X_pow_add_X_add_C 3 (by omega) (1 : ZMod 2)).1
  have hF_irred : Irreducible F_poly :=
    irred_X_pow_add_X_add_C 3 (by omega) (by omega) 1 fun x ↦ by fin_cases x <;> decide
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 1 by simp [F_poly]]; decide
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  refine ⟨hσ, hF_monic, hF_irred, hF0, exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0,
    final_thm2_core L (GaloisField.finrank 2 (by decide)) rfl hσ hF_monic hF_irred hF0
      (monic_natDeg_X_pow_add_X_add_C 3 (by omega) (1 : ZMod 2)).2 (by simp [F_poly])
      (by simp [F_poly, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one])
      (by simp [F_poly, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one])⟩

end FinalTheoremEvenQCounterexample

/-! ### 5. Joint Non-Vacuity Witnesses for Repaired Propositions 5.8 II and 5.9 II -/

section NonVacuity

private lemma lss_nonvacuity_setup :
    let L := GaloisField 3 4; let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X + 2
    ∃ (_ : Subgroup.zpowers σ = ⊤) (_ : F_poly.Monic) (_ : Irreducible F_poly)
      (_ : F_poly.coeff 0 ≠ 0), Even (Module.finrank (ZMod 3) L) ∧
        2 < Module.finrank (ZMod 3) L := by
  intro L σ F_poly; have hn : Module.finrank (ZMod 3) L = 4 := GaloisField.finrank 3 (by decide)
  exact ⟨zpowers_frobenius_eq_top 3 L, Polynomial.monic_X_add_C 2, irreducible_X_add_two_zmod3,
    by rw [show F_poly.coeff 0 = 2 by simp [F_poly]]; decide, ⟨2, by omega⟩, by omega⟩

/-- Joint non-vacuity witness for the repaired Proposition 5.8 II
(`isCodeEquiv_adjointCode_lssCode`) on `q = 3, n = 4, s = 1, k = 2, γ = 1 ≠ 0`. -/
theorem nonvacuity_prop58_II_lssCode :
    let L := GaloisField 3 4
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X + 2
    let γ : L := 1
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0),
      Even (Module.finrank (ZMod 3) L) ∧
      0 < 2 ∧ 2 < Module.finrank (ZMod 3) L ∧ γ ≠ 0 ∧
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let E := CenterSubalgebra σ F_poly
      let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      let Mat := Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L)) E
      Nonempty (SkewQuotRing σ F_poly ≃ₐ[E] Mat) ∧
      Nonempty (SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[E] Mat) ∧
      ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[E] Mat)
        (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[E] Mat),
        IsCodeEquiv
          (adjointCode (M_RF '' (lssCode σ F_poly 2 γ : Set (SkewQuotRing σ F_poly))))
          (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) 2
            ((σ ^ (F_poly.natDegree * (Module.finrank (ZMod 3) L - 2))) γ⁻¹) :
              Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  intro L σ F_poly γ
  obtain ⟨hσ, hF_monic, hF_irred, hF0, hn_even, hn2⟩ := lss_nonvacuity_setup
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  exact ⟨hσ, hF_monic, hF_irred, hF0, hn_even, by omega, hn2, one_ne_zero,
    exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0,
    exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0,
    fun M_RF M_RFhat ↦ isCodeEquiv_adjointCode_lssCode hσ hF_monic hF_irred hF0 hn_even
      (by omega) hn2 one_ne_zero M_RF M_RFhat⟩

/-- Joint non-vacuity witness for the repaired Proposition 5.9 II
(`isCodeEquiv_dualCode_lssCode`) on `q = 3, n = 4, s = 1, k = 2, γ = 1 ≠ 0`. -/
theorem nonvacuity_prop59_II_lssCode :
    let L := GaloisField 3 4
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X + 2
    let γ : L := 1
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0),
      Even (Module.finrank (ZMod 3) L) ∧
      0 < 2 ∧ 2 < Module.finrank (ZMod 3) L ∧ γ ≠ 0 ∧
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let E := CenterSubalgebra σ F_poly
      let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      let Mat := Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L)) E
      Nonempty (SkewQuotRing σ F_poly ≃ₐ[E] Mat) ∧
      Nonempty (SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[E] Mat) ∧
      ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[E] Mat)
        (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[E] Mat),
        IsCodeEquiv
          (dualCode (M_RF '' (lssCode σ F_poly 2 γ : Set (SkewQuotRing σ F_poly))))
          (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) (Module.finrank (ZMod 3) L - 2)
            ((σ ^ (F_poly.natDegree * 2)) γ) :
              Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  intro L σ F_poly γ
  obtain ⟨hσ, hF_monic, hF_irred, hF0, hn_even, hn2⟩ := lss_nonvacuity_setup
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  exact ⟨hσ, hF_monic, hF_irred, hF0, hn_even, by omega, hn2, one_ne_zero,
    exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0,
    exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0,
    fun M_RF M_RFhat ↦ isCodeEquiv_dualCode_lssCode hσ hF_monic hF_irred hF0 hn_even
      (by omega) hn2 one_ne_zero M_RF M_RFhat⟩

end NonVacuity

end Papers.arxiv_2511_05084
