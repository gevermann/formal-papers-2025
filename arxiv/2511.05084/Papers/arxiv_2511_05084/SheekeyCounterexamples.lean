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
public import Papers.arxiv_2511_05084.MRDConstructions
public import Papers.arxiv_2511_05084.AdjointAndDualCodes
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Sheekey Construction Parameter Counterexamples

Concrete finite-field counterexamples for Theorems 5.16 and 5.18 of `arXiv:2511.05084v1`
under standard Lean axioms:

1. `counterexample_thm516_missing_mrd`: Theorem 5.16 (`th:parconstrsheekey`) fails without
   Sheekey's MRD norm condition (`leftIdealiser C'` contains a nonzero nilpotent element and
   has cardinality `≥ 10 ≠ 9`).
2. `counterexample_thm516_missing_j`: Theorem 5.16 (`th:parconstrsheekey`) fails when
   `σ(y) = y^(p^(ej))` with `gcd(j, n) = 1` and `j ≠ 1` if `rightIdealiser C'` uses
   `(ne, ske - h)` instead of `(ne, skej - h)`, even under Sheekey's MRD norm condition and
   `0 < h < n * e`.
3. `counterexample_thm518_s_one_k_sub_one`: Theorem 5.18 (`th:parconstrsheekey2`) fails when
   `s = 1` and `k = n - 1` (violating `1 < s * (n - k)`), even under Sheekey's MRD norm
   condition, `j = 1`, and `0 < h < n * e`.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05084
open TauCeti.OreExtension
open scoped Matrix

section Helpers

private lemma zpowers_frobenius_eq_top (F L : Type*) [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] : Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F L) = ⊤ := by
  have hc : Nat.card ((⊤ : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) ≤ Nat.card
      ((Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F L) :
        Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) := by
    change Nat.card (⊤ : Subgroup (L ≃ₐ[F] L)) ≤ Nat.card (Subgroup.zpowers _)
    rw [Nat.card_zpowers, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      Nat.card_congr (Subgroup.topEquiv (G := L ≃ₐ[F] L)).toEquiv, IsGalois.card_aut_eq_finrank]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (fun _ _ ↦ trivial) hc (Set.toFinite _))

private lemma charP_zmod_alg (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra (ZMod p) L] :
    CharP L p :=
  (RingHom.charP_iff (algebraMap (ZMod p) L) (RingHom.injective _) p).mp (ZMod.charP p)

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

private lemma irred_X_pow_add_X_add_C {p : ℕ} [Fact p.Prime] (d : ℕ) (h2 : 2 ≤ d) (h3 : d ≤ 3)
    (c : ZMod p) (hr : ∀ x : ZMod p, x ^ d + x + c ≠ 0) :
    Irreducible (Polynomial.X ^ d + Polynomial.X + Polynomial.C c) := by
  obtain ⟨hm, hd⟩ := monic_natDeg_X_pow_add_X_add_C d h2 c
  exact irred_monic_le3 hm (by omega) (by omega) fun x hx ↦ hr x (by simpa using hx)

private lemma one_add_i_ne_zero_zmod3 {L : Type*} [Field L] [CharP L 3] {i : L}
    (hi2 : i ^ 2 = -1) : (1 + i : L) ≠ 0 := fun h0 ↦ by
  have h12 : (1 : L) = -1 := by simpa [eq_neg_of_add_eq_zero_right h0] using hi2
  have h2 : (2 : L) = 0 :=
    (one_add_one_eq_two.symm.trans (by rw [← h12])).trans (add_neg_cancel 1)
  have h3 : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  exact one_ne_zero (by rw [show (1 : L) = 3 - 2 by norm_num, h3, h2, sub_zero])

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

private lemma quotCoeff_baseHom_mul_gen_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (c : L) {j : ℕ}
    (hj : j < Module.finrank F L * F_poly.natDegree) (i : ℕ) :
    quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) c *
      gen (centralSkewPoly σ F_poly) ^ j) i = if i = j then c else 0 := by
  classical
  have hs : baseHom (centralSkewPoly σ F_poly) c * gen (centralSkewPoly σ F_poly) ^ j =
      ∑ k ∈ Finset.range (Module.finrank F L * F_poly.natDegree),
        baseHom (centralSkewPoly σ F_poly) (if k = j then c else 0) *
          gen (centralSkewPoly σ F_poly) ^ k := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), map_zero, zero_mul])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)]; simp
  by_cases hi : i < Module.finrank F L * F_poly.natDegree
  · rw [hs, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hi]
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

private lemma baseHom_mul_gen_pow_mul {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (f : SkewRing σ) (a b : L) (j k : ℕ) :
    (baseHom f a * gen f ^ j) * (baseHom f b * gen f ^ k) =
      baseHom f (a * (σ ^ j) b) * gen f ^ (j + k) := by
  rw [mul_assoc (baseHom f a), ← mul_assoc (gen f ^ j), gen_pow_mul_baseHom,
    mul_assoc (baseHom f ((σ ^ j) b)), ← mul_assoc (baseHom f a), ← map_mul, ← pow_add]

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

private lemma rightIdealiser_equiv_skew {K R : Type*} [Field K] [Ring R] [Algebra K R] {n : ℕ}
    (M : R ≃ₐ[K] Matrix (Fin n) (Fin n) K) (S : AddSubgroup R) :
    Nonempty (rightIdealiser (S.map M.toAddMonoidHom) ≃ { v : R // ∀ a ∈ S, a * v ∈ S }) :=
  ⟨⟨fun B ↦ ⟨M.symm B.1, fun a ha ↦ by
      obtain ⟨y, hy, hE⟩ := B.2 (M a) ⟨a, ha, rfl⟩
      rw [← show M.symm (M a * B.1) = y by rw [← hE]; exact M.symm_apply_apply y,
        map_mul, M.symm_apply_apply] at hy; exact hy⟩,
    fun v ↦ ⟨M v.1, by rintro _ ⟨a, ha, rfl⟩; exact ⟨a * v.1, v.2 a ha, map_mul M _ _⟩⟩,
    fun B ↦ Subtype.ext (M.apply_symm_apply B.1), fun v ↦ Subtype.ext (M.symm_apply_apply v.1)⟩⟩

private lemma leftIdealiser_equiv_skew {K R : Type*} [Field K] [Ring R] [Algebra K R] {n : ℕ}
    (M : R ≃ₐ[K] Matrix (Fin n) (Fin n) K) (S : AddSubgroup R) :
    Nonempty (leftIdealiser (S.map M.toAddMonoidHom) ≃ { u : R // ∀ a ∈ S, u * a ∈ S }) :=
  ⟨⟨fun A ↦ ⟨M.symm A.1, fun a ha ↦ by
      obtain ⟨y, hy, hE⟩ := A.2 (M a) ⟨a, ha, rfl⟩
      rw [← show M.symm (A.1 * M a) = y by rw [← hE]; exact M.symm_apply_apply y,
        map_mul, M.symm_apply_apply] at hy; exact hy⟩,
    fun u ↦ ⟨M u.1, by rintro _ ⟨a, ha, rfl⟩; exact ⟨u.1 * a, u.2 a ha, map_mul M _ _⟩⟩,
    fun A ↦ Subtype.ext (M.apply_symm_apply A.1), fun u ↦ Subtype.ext (M.symm_apply_apply u.1)⟩⟩

private lemma norm_fixSubfield_eq_top_ne_one {F L : Type*} [Field F] [Field L]
    [Algebra F L] (ρ : L ≃+* L)
    (hρF : ∀ x : F, ρ (algebraMap F L x) = algebraMap F L x) (η : L)
    (hnormF : Algebra.norm F η ≠ 1) (F_poly : Polynomial F) (k : ℕ)
    (h1F : (-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) *
      F_poly.coeff 0 ^ k = 1) :
    let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
    Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
      (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1 := by
  classical
  intro K _; let _ : IsScalarTower K F L := ⟨fun c a b ↦ smul_assoc c.1 a b⟩
  have hK_top : K = ⊤ := eq_top_iff.mpr fun x _ ↦ (mem_fixSubfield_iff ρ x).mpr (hρF x)
  have hdimKF : Module.finrank K F = 1 :=
    (LinearEquiv.ofBijective (Algebra.ofId K F).toLinearMap
      ⟨K.subtype_injective, fun x ↦ ⟨⟨x, hK_top ▸ trivial⟩, rfl⟩⟩).symm.finrank_eq.trans
      (Module.finrank_self K)
  have hnorm_trans : Algebra.norm K η = Algebra.norm K (Algebra.norm F η) :=
    (@Algebra.norm_norm K F _ _ _ _ L _ _ _ ⟨fun c a b ↦ smul_assoc c.1 a b⟩ _ η).symm
  rw [h1F, map_one, mul_one, hnorm_trans,
    show Algebra.norm F η = algebraMap K F ⟨Algebra.norm F η, hK_top ▸ trivial⟩ from rfl,
    Algebra.norm_algebraMap, hdimKF, pow_one]
  exact fun h1 ↦ hnormF (congrArg Subtype.val h1)

private lemma mrd_one_mem_equiv {E : Type*} [Field E] [Fintype E] {n : ℕ}
    {R : Type*} [Ring R] [Algebra E R]
    (M : R ≃ₐ[E] Matrix (Fin n) (Fin n) E) {S : AddSubgroup R}
    (hmrd : IsMRDCode (M '' (S : Set R))) :
    ∃ C' : AddSubgroup (Matrix (Fin n) (Fin n) E),
      IsCodeEquiv (M '' (S : Set R)) (C' : Set _) ∧ (1 : Matrix (Fin n) (Fin n) E) ∈ C' := by
  have hC_coe : ((S.map M.toAddMonoidHom : AddSubgroup (Matrix (Fin n) (Fin n) E)) : Set _) =
      M '' (S : Set R) := by ext X; simp
  obtain ⟨C', hCE', h1⟩ := exists_isCodeEquiv_one_mem_of_isMRD (hC_coe.symm ▸ hmrd)
  exact ⟨C', hC_coe ▸ hCE', h1⟩

end Helpers

section Thm516MissingMrd

private lemma not_isField_and_card_ne_of_nilpotent {K : Type*} [Field K] [Finite K] {n : ℕ}
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ leftIdealiser C) (hA0 : A ≠ 0) (hA2 : A * A = 0)
    {ι : Type*} [Fintype ι] (g : ι → leftIdealiser C) (hg : Function.Injective g)
    (hnot : ∀ x : ι, g x ≠ ⟨A, hA⟩) (hcard : Fintype.card ι = 9) :
    ¬ IsField (leftIdealiser C) ∧ Nat.card (leftIdealiser C) ≠ 9 := by
  classical
  let _ := Fintype.ofFinite K; have _ : Finite (leftIdealiser C) := Subtype.finite
  let _ := Fintype.ofFinite (leftIdealiser C)
  refine ⟨fun hf ↦ ?_, ?_⟩
  · let a : leftIdealiser C := ⟨A, hA⟩
    have ha0 : a ≠ 0 := fun h ↦ hA0 (Subtype.ext_iff.mp h)
    have ha2 : a * a = 0 := Subtype.ext hA2
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha0
    exact ha0 (by rw [← mul_one a, ← hb, ← mul_assoc, ha2, zero_mul])
  · have hle := Finset.card_le_card (Finset.subset_univ
      (insert (⟨A, hA⟩ : leftIdealiser C) (Finset.univ.image g)))
    rw [Finset.card_insert_of_notMem fun hm ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm; exact hnot x hx,
      Finset.card_image_of_injective _ hg, Finset.card_univ, hcard, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hle; omega

private lemma thm516_skew_witness (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hn : Module.finrank (ZMod 3) L = 2) (i : L) (hi2 : i ^ 2 = -1)
    {σ : L ≃ₐ[ZMod 3] L} (hσi : σ i = -i) (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial (ZMod 3)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hs : F_poly.natDegree = 2) (hc0 : F_poly.coeff 0 = 2) (hc1 : F_poly.coeff 1 = 1) :
    let f := centralSkewPoly σ F_poly
    let S := sheekeyCode σ F_poly 1 (1 + i) (RingEquiv.refl L)
    ∃ u : SkewQuotRing σ F_poly, u ≠ 0 ∧ u * u = 0 ∧ (∀ a ∈ S, u * a ∈ S) ∧
      gen f ∈ S ∧ (∀ (c : L) (a : SkewQuotRing σ F_poly), a ∈ S → baseHom f c * a ∈ S) ∧
      (∀ c : L, u ≠ baseHom f c) := by
  classical
  intro f S; have _ : CharP L 3 := charP_zmod_alg 3 L
  have h3L : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  have hns : Module.finrank (ZMod 3) L * F_poly.natDegree = 4 := by rw [hn, hs]
  have hσ2 : σ ^ 2 = 1 := by have hp := galGen_pow_finrank hσ; rwa [hn] at hp
  have hσ3 : σ ^ 3 = σ := by rw [pow_succ σ 2, hσ2, one_mul]
  have h2L : (2 : L) = -1 :=
    eq_neg_of_add_eq_zero_left (by rw [show (2 : L) + 1 = 3 by norm_num, h3L])
  have h3q : ∀ z : SkewQuotRing σ F_poly, z + z + z = 0 := fun z ↦ by
    rw [← one_mul z, ← add_mul, ← add_mul, show (1 + 1 + 1 : SkewQuotRing σ F_poly) =
      baseHom f (1 + 1 + 1) by simp only [map_add, map_one],
      show (1 + 1 + 1 : L) = 3 by norm_num, h3L, map_zero, zero_mul]
  have hgen4 : gen f ^ 4 = 1 - gen f ^ 2 := by
    have hc2 : F_poly.coeff 2 = 1 := hs ▸ hF_monic.coeff_natDegree
    have hf0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
    rw [quotMk_self, hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2, hn, mul_zero, pow_zero, mul_one, mul_one,
      show (2 * 2 : ℕ) = 4 from rfl] at hf0
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, quotMk_C, quotMk_X, one_mul] at hf0
    rw [← map_ofNat (baseHom f) 2, h2L, map_neg, map_one] at hf0
    calc gen f ^ 4 = (-1 + gen f ^ 2 + gen f ^ 4) + (1 - gen f ^ 2) := by abel
      _ = 1 - gen f ^ 2 := by rw [← hf0, zero_add]
  have hgen5 : gen f ^ 5 = gen f - gen f ^ 3 := by
    rw [pow_succ' (gen f) 4, hgen4, mul_sub, mul_one, ← pow_succ']
  have hgen6 : gen f ^ 6 = -gen f ^ 2 - 1 := by
    calc gen f ^ 6 = (gen f ^ 2 - (1 - gen f ^ 2)) - (gen f ^ 2 + gen f ^ 2 + gen f ^ 2) := by
          rw [pow_succ' (gen f) 5, hgen5, mul_sub, ← pow_two, ← pow_succ', hgen4, h3q, sub_zero]
      _ = -gen f ^ 2 - 1 := by abel
  let u : SkewQuotRing σ F_poly := baseHom f (-1 + i) * gen f + gen f ^ 3
  have hu4 : u = baseHom f 0 + baseHom f (-1 + i) * gen f +
      baseHom f 0 * gen f ^ 2 + baseHom f 1 * gen f ^ 3 := by
    simp only [u, map_zero, zero_mul, zero_add, add_zero, map_one, one_mul]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hq := congrArg (fun x ↦ quotCoeff hσ hF_monic x 3) h0
    rw [hu4, quotCoeff_four_terms hσ hF_monic hF_irred hns.ge, quotCoeff_zero_loc] at hq
    split_ifs at hq <;> first | omega | exact one_ne_zero hq
  have hu_sq : u * u = 0 := by
    have hσu : σ (-1 + i) = -1 - i := by rw [map_add, map_neg, map_one, hσi, sub_eq_add_neg]
    have hmul : (-1 + i) * (-1 - i) = -1 := by
      rw [show (-1 + i) * (-1 - i) = 1 - i ^ 2 by ring, hi2, sub_neg_eq_add,
        one_add_one_eq_two, h2L]
    have hsum : (-1 + i) + (-1 - i) = 1 := by
      rw [show (-1 + i) + (-1 - i) = 1 - 3 by ring, h3L, sub_zero]
    have t1 : (baseHom f (-1 + i) * gen f ^ 1) * (baseHom f (-1 + i) * gen f ^ 1) =
        baseHom f (-1) * gen f ^ 2 := by rw [baseHom_mul_gen_pow_mul, pow_one, hσu, hmul]
    have t2 : (baseHom f (-1 + i) * gen f) * gen f ^ 3 = baseHom f (-1 + i) * gen f ^ 4 := by
      rw [mul_assoc, ← pow_succ']
    have t3 : gen f ^ 3 * (baseHom f (-1 + i) * gen f) = baseHom f (-1 - i) * gen f ^ 4 := by
      rw [← mul_assoc, gen_pow_mul_baseHom, hσ3, hσu, mul_assoc, ← pow_succ]
    calc u * u = (baseHom f (-1 + i) * gen f ^ 1) * (baseHom f (-1 + i) * gen f ^ 1) +
            (baseHom f (-1 + i) * gen f) * gen f ^ 3 +
            gen f ^ 3 * (baseHom f (-1 + i) * gen f) + gen f ^ 6 := by
          dsimp only [u]; rw [add_mul, mul_add, mul_add, pow_one, ← pow_add]; abel
      _ = -(gen f ^ 2 + gen f ^ 2 + gen f ^ 2) := by
          rw [t1, t2, t3, add_assoc (baseHom f (-1) * gen f ^ 2), ← add_mul, ← map_add, hsum,
            map_neg, map_one, neg_one_mul, one_mul, hgen4, hgen6]; abel
      _ = 0 := by rw [h3q, neg_zero]
  have hIco : Finset.Ico 1 (F_poly.natDegree * 1) = {1} := by rw [hs]; decide
  have hS_mem : ∀ b₀ b₁ : L,
      baseHom f b₀ + baseHom f b₁ * gen f + baseHom f ((1 + i) * b₀) * gen f ^ 2 ∈ S := by
    intro b₀ b₁; rw [mem_sheekeyCode_def]; refine ⟨fun j ↦ if j = 0 then b₀ else b₁, ?_⟩
    rw [hIco, Finset.sum_singleton, hs, mul_one, pow_one, RingEquiv.refl_apply]; dsimp only
    simp only [↓reduceIte, one_ne_zero, map_add, map_mul, map_pow, quotMk_C, quotMk_X]; rfl
  have hu_S : ∀ a ∈ S, u * a ∈ S := fun a ha ↦ by
    rw [mem_sheekeyCode_def] at ha; rcases ha with ⟨af, rfl⟩
    rw [hIco, Finset.sum_singleton, hs, mul_one, pow_one, RingEquiv.refl_apply,
      map_add, map_add, map_mul, map_mul, map_pow, quotMk_C, quotMk_C, quotMk_C, quotMk_X]
    set a₀ := af 0; set a₁ := af 1
    have hση : σ ((1 + i) * a₀) = (1 - i) * σ a₀ := by
      rw [map_mul, map_add, map_one, hσi, sub_eq_add_neg]
    have hmul_a0 : u * (baseHom f a₀ + baseHom f ((1 + i) * a₀) * gen f ^ 2) = 0 := by
      have t1 : (baseHom f (-1 + i) * gen f) * baseHom f a₀ =
          baseHom f ((-1 + i) * σ a₀) * gen f := by
        rw [mul_assoc, gen_mul_baseHom, ← mul_assoc, ← map_mul]
      have t2 : gen f ^ 3 * baseHom f a₀ = baseHom f (σ a₀) * gen f ^ 3 := by
        rw [gen_pow_mul_baseHom, hσ3]
      have t3 : (baseHom f (-1 + i) * gen f) * (baseHom f ((1 + i) * a₀) * gen f ^ 2) =
          baseHom f ((-1 + i) * ((1 - i) * σ a₀)) * gen f ^ 3 := by
        nth_rw 1 [← pow_one (gen f)]; rw [baseHom_mul_gen_pow_mul, pow_one, hση]
      have t4 : gen f ^ 3 * (baseHom f ((1 + i) * a₀) * gen f ^ 2) =
          baseHom f ((1 - i) * σ a₀) * gen f - baseHom f ((1 - i) * σ a₀) * gen f ^ 3 := by
        rw [← mul_assoc, gen_pow_mul_baseHom, hσ3, hση, mul_assoc, ← pow_add, hgen5, mul_sub]
      have h1 : (-1 + i) * σ a₀ + (1 - i) * σ a₀ = 0 := by ring
      have h3 : σ a₀ + (-1 + i) * ((1 - i) * σ a₀) - (1 - i) * σ a₀ = 0 := by
        rw [show σ a₀ + (-1 + i) * ((1 - i) * σ a₀) - (1 - i) * σ a₀ =
          (-1 + 3 * i - i ^ 2) * σ a₀ by ring, h3L, hi2]; ring
      dsimp only [u]; rw [add_mul, mul_add, mul_add, t1, t2, t3, t4]
      calc _ = baseHom f ((-1 + i) * σ a₀ + (1 - i) * σ a₀) * gen f +
          baseHom f (σ a₀ + (-1 + i) * ((1 - i) * σ a₀) - (1 - i) * σ a₀) * gen f ^ 3 := by
            simp only [map_add, map_sub, add_mul, sub_mul]; abel
        _ = 0 := by rw [h1, h3, map_zero, zero_mul, zero_mul, add_zero]
    have hmul_a1 : u * (baseHom f a₁ * gen f) =
        baseHom f (σ a₁) + baseHom f ((1 + i) * σ a₁) * gen f ^ 2 := by
      have hc2 : (-1 + i) * σ a₁ - σ a₁ = (1 + i) * σ a₁ := by
        rw [show (-1 + i) * σ a₁ - σ a₁ = (1 + i - 3) * σ a₁ by ring, h3L, sub_zero]
      have t1 : (baseHom f (-1 + i) * gen f) * (baseHom f a₁ * gen f) =
          baseHom f ((-1 + i) * σ a₁) * gen f ^ 2 := by
        (conv_lhs => rw [← pow_one (gen f)]); rw [baseHom_mul_gen_pow_mul, pow_one]
      have t2 : gen f ^ 3 * (baseHom f a₁ * gen f) = baseHom f (σ a₁) * (1 - gen f ^ 2) := by
        rw [← mul_assoc, gen_pow_mul_baseHom, hσ3, mul_assoc, ← pow_succ, hgen4]
      dsimp only [u]; rw [add_mul, t1, t2, mul_sub, mul_one, ← hc2, map_sub, sub_mul]; abel
    change u * (baseHom f a₀ + baseHom f a₁ * gen f +
        baseHom f ((1 + i) * a₀) * gen f ^ 2) ∈ S
    rw [show baseHom f a₀ + baseHom f a₁ * gen f + baseHom f ((1 + i) * a₀) * gen f ^ 2 =
        (baseHom f a₀ + baseHom f ((1 + i) * a₀) * gen f ^ 2) + baseHom f a₁ * gen f by abel,
      mul_add, hmul_a0, zero_add, hmul_a1]
    simpa only [map_zero, zero_mul, add_zero] using hS_mem (σ a₁) 0
  have hgen_mem : gen f ∈ S := by simpa only [mul_zero, map_zero, zero_add, map_one, one_mul,
    zero_mul, add_zero] using hS_mem 0 1
  have hc_S : ∀ (c : L) (a : SkewQuotRing σ F_poly), a ∈ S → baseHom f c * a ∈ S := by
    intro c a ha; rw [mem_sheekeyCode_def] at ha ⊢; rcases ha with ⟨af, rfl⟩
    refine ⟨fun j ↦ c * af j, ?_⟩
    rw [← quotMk_C, ← map_mul]; congr 1
    rw [hIco, hs]; simp only [Finset.sum_singleton, pow_one, RingEquiv.refl_apply]
    rw [mul_add, mul_add, ← mul_assoc (C c), ← mul_assoc (C c), ← C_mul, ← C_mul, ← C_mul,
      mul_left_comm c]
  have hnot : ∀ c : L, u ≠ baseHom f c := fun c huc ↦ by
    have hq3 := congrArg (fun x ↦ quotCoeff hσ hF_monic x 3) huc
    rw [hu4, show baseHom f c = baseHom f c + baseHom f 0 * gen f + baseHom f 0 * gen f ^ 2 +
        baseHom f 0 * gen f ^ 3 by simp only [map_zero, zero_mul, add_zero],
      quotCoeff_four_terms hσ hF_monic hF_irred hns.ge,
      quotCoeff_four_terms hσ hF_monic hF_irred hns.ge] at hq3
    split_ifs at hq3 <;> first | omega | exact one_ne_zero hq3
  exact ⟨u, hu_ne, hu_sq, hu_S, hgen_mem, hc_S, hnot⟩

private lemma thm516_core (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hn : Module.finrank (ZMod 3) L = 2) (i : L) (hi2 : i ^ 2 = -1)
    {σ : L ≃ₐ[ZMod 3] L} (hσi : σ i = -i) (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial (ZMod 3)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hs : F_poly.natDegree = 2)
    (hc0 : F_poly.coeff 0 = 2) (hc1 : F_poly.coeff 1 = 1) :
    let η : L := 1 + i; let ρ : L ≃+* L := RingEquiv.refl L
    let S := sheekeyCode σ F_poly 1 η ρ
    let uX := (isUnit_gen_skewQuotRing σ (L := L) hF0).unit
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
    ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)),
      let C' : AddSubgroup (Matrix (Fin (Module.finrank (ZMod 3) L))
          (Fin (Module.finrank (ZMod 3) L)) (CenterSubalgebra σ F_poly)) :=
        (S.map (AddMonoidHom.mulRight uX⁻¹.1)).map M_RF.toAddMonoidHom
      η ≠ 0 ∧ IsCodeEquiv (M_RF '' (S : Set (SkewQuotRing σ F_poly))) (C' : Set _) ∧
      (1 : Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)) ∈ C' ∧
      ¬ IsField (leftIdealiser C') ∧
      Nat.card (leftIdealiser C') ≠
        Fintype.card (ZMod 3) ^ Nat.gcd (Module.finrank (ZMod 3) L * 1) 0 := by
  classical
  intro η ρ S uX _ _ M_RF C'
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  have _ := Fintype.ofFinite L; have _ : CharP L 3 := charP_zmod_alg 3 L
  let f := centralSkewPoly σ F_poly
  have huX : uX.1 = gen f := (isUnit_gen_skewQuotRing σ (L := L) hF0).unit_spec
  have hC'_mem : ∀ X, X ∈ C' ↔ ∃ a ∈ S, M_RF (a * uX⁻¹.1) = X := fun X ↦ by
    simp only [C', AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a * uX⁻¹.1, ⟨a, ha, rfl⟩, h⟩⟩
  obtain ⟨u, hu_ne, hu_sq, hu_S, hgen_mem, hc_S, hnot⟩ :=
    thm516_skew_witness L hn i hi2 hσi hσ hF_monic hF_irred hs hc0 hc1
  have hu_id : M_RF u ∈ leftIdealiser C' := fun X hX ↦ by
    obtain ⟨a, ha, rfl⟩ := (hC'_mem X).mp hX
    exact (hC'_mem _).mpr ⟨u * a, hu_S a ha, by rw [mul_assoc, map_mul]⟩
  have hc_id : ∀ c : L, M_RF (baseHom f c) ∈ leftIdealiser C' := fun c X hX ↦ by
    obtain ⟨a, ha, rfl⟩ := (hC'_mem X).mp hX
    exact (hC'_mem _).mpr ⟨baseHom f c * a, hc_S c a ha, by rw [mul_assoc, map_mul]⟩
  have hL9 : Fintype.card L = 9 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := L), hn, ZMod.card 3]; norm_num
  have hres := not_isField_and_card_ne_of_nilpotent C' hu_id
    (fun h0 ↦ hu_ne (M_RF.injective (by simpa using h0))) (by rw [← map_mul, hu_sq, map_zero])
    (fun c ↦ ⟨M_RF (baseHom f c), hc_id c⟩)
    (fun _ _ h ↦ (RingHom.injective (baseHom f)) (M_RF.injective (Subtype.ext_iff.mp h)))
    (fun c hc ↦ hnot c (M_RF.injective (Subtype.ext_iff.mp hc).symm)) hL9
  refine ⟨one_add_i_ne_zero_zmod3 hi2, ⟨1, Units.map M_RF.toMonoidHom uX⁻¹, RingEquiv.refl _, ?_⟩,
    (hC'_mem _).mpr ⟨gen f, hgen_mem, by rw [← huX, uX.mul_inv, map_one]⟩, hres.1, ?_⟩
  · ext X; simp only [Set.mem_image, SetLike.mem_coe, RingEquiv.coe_refl, Matrix.map_id,
      Units.val_one, one_mul, Units.coe_map, hC'_mem]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨M_RF a, ⟨a, ha, rfl⟩, by rw [← h, map_mul]; rfl⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, by rw [← h, map_mul]; rfl⟩⟩
  · rw [show Fintype.card (ZMod 3) ^ Nat.gcd (Module.finrank (ZMod 3) L * 1) 0 = 9 by
      rw [hn, ZMod.card 3]; decide]; exact hres.2

/-- Counterexample showing Theorem 5.16 (`th:parconstrsheekey`) fails when Sheekey's MRD norm
condition is omitted: `leftIdealiser C'` contains a nonzero nilpotent element and has
cardinality `≥ 10 ≠ 9`. -/
theorem counterexample_thm516_missing_mrd :
    let L := GaloisField 3 2
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
    let F_poly : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 2
    let ρ : L ≃+* L := RingEquiv.refl L
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) (η : L),
      let S := sheekeyCode σ F_poly 1 η ρ
      let uX := (isUnit_gen_skewQuotRing σ (L := L) hF0).unit
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
      η ≠ 0 ∧
      Nonempty (SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
        (CenterSubalgebra σ F_poly)) ∧
      ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
          (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly)),
        let C' : AddSubgroup (Matrix (Fin (Module.finrank (ZMod 3) L))
            (Fin (Module.finrank (ZMod 3) L)) (CenterSubalgebra σ F_poly)) :=
          (S.map (AddMonoidHom.mulRight uX⁻¹.1)).map M_RF.toAddMonoidHom
        IsCodeEquiv (M_RF '' (S : Set (SkewQuotRing σ F_poly))) (C' : Set _) ∧
        (1 : Matrix (Fin (Module.finrank (ZMod 3) L)) (Fin (Module.finrank (ZMod 3) L))
          (CenterSubalgebra σ F_poly)) ∈ C' ∧
        ¬ IsField (leftIdealiser C') ∧
        Nat.card (leftIdealiser C') ≠
          Fintype.card (ZMod 3) ^ Nat.gcd (Module.finrank (ZMod 3) L * 1) 0 := by
  intro L σ F_poly ρ
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top (ZMod 3) L
  have hF_monic : F_poly.Monic := (monic_natDeg_X_pow_add_X_add_C 2 (by omega) (2 : ZMod 3)).1
  have hF_irred : Irreducible F_poly :=
    irred_X_pow_add_X_add_C 2 (by omega) (by omega) 2 fun x ↦ by fin_cases x <;> decide
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 2 by simp [F_poly]]; decide
  obtain ⟨i, hi2, hσi⟩ := exists_sqrt_neg_one_galoisField32
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have hcore := thm516_core L (GaloisField.finrank 3 (by decide)) i hi2 hσi hσ
    hF_monic hF_irred hF0 (monic_natDeg_X_pow_add_X_add_C 2 (by omega) (2 : ZMod 3)).2
    (by simp [F_poly]) (by simp [F_poly])
  have _ : CharP L 3 := charP_zmod_alg 3 L
  refine ⟨hσ, hF_monic, hF_irred, hF0, 1 + i, one_add_i_ne_zero_zmod3 hi2,
    exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0, fun M_RF ↦ (hcore M_RF).2⟩

end Thm516MissingMrd

section Thm516MissingJ

private lemma thm516_missing_j_card {L : Type*} [Field L] [Finite L] [Algebra (ZMod 3) L]
    (hfn : Module.finrank (ZMod 3) L = 3) {σ : L ≃ₐ[ZMod 3] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_frob : σ = (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L) ^ 2)
    {F_poly : Polynomial (ZMod 3)} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hs : F_poly.natDegree = 2) (hc0 : F_poly.coeff 0 = 1) (hc1 : F_poly.coeff 1 = 0) :
    let S := sheekeyCode σ F_poly 1 (2 : L) σ.toRingEquiv
    Nat.card { v : SkewQuotRing σ F_poly // ∀ a ∈ S, a * v ∈ S } = 3 := by
  classical
  intro S; have _ : CharP L 3 := charP_zmod_alg 3 L; have _ := Fintype.ofFinite L
  have h2neg : (2 : L) = -1 := eq_neg_of_add_eq_zero_left
    (by
      rw [show (2 : L) + 1 = 3 by norm_num]
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero L 3)
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) L
  have hfrob3 : frob ^ 3 = 1 := (congrArg (frob ^ ·)
    (by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfn])).trans (pow_orderOf_eq_one frob)
  let f := centralSkewPoly σ F_poly
  have hns : Module.finrank (ZMod 3) L * F_poly.natDegree = 6 := by rw [hfn, hs]
  have hgen6 : gen f ^ 6 = -1 := by
    have hf0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
    have hc2 : F_poly.coeff 2 = 1 := hs ▸ hF_monic.coeff_natDegree
    rw [quotMk_self, hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0,
      hc1, hc2, hfn, mul_zero, pow_zero, mul_one, mul_one, show 3 * 2 = 6 by rfl] at hf0
    simp only [map_add, map_mul, map_pow, map_one, map_zero, zero_mul, add_zero, quotMk_C,
      quotMk_X, one_mul] at hf0
    exact eq_neg_of_add_eq_zero_right hf0.symm
  have hσ3 : σ ^ 3 = 1 := by have hp := galGen_pow_finrank hσ; rwa [hfn] at hp
  obtain ⟨t, ht⟩ : ∃ t : L, σ t ≠ t := by
    by_contra! h; have hc : Nat.card (Subgroup.zpowers σ) = 1 := by
      rw [show σ = 1 from AlgEquiv.ext h, Subgroup.zpowers_one_eq_bot]; simp
    rw [hσ, Nat.card_congr (Subgroup.topEquiv (G := L ≃ₐ[ZMod 3] L)).toEquiv,
      IsGalois.card_aut_eq_finrank (ZMod 3) L, hfn] at hc; omega
  have hIco : Finset.Ico 1 (F_poly.natDegree * 1) = {1} := by rw [hs]; decide
  have hS_gen : ∀ α : L, baseHom f α * gen f ∈ S := fun α ↦ (mem_sheekeyCode_def _ _ _ _ _ _).mpr
    ⟨fun i ↦ if i = 1 then α else 0, by
      rw [hIco, Finset.sum_singleton, hs, mul_one, pow_one]; dsimp only
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [map_zero, mul_zero, zero_mul, zero_add, add_zero, map_mul, quotMk_C, quotMk_X]
      rfl⟩
  have hS_quad : baseHom f 1 + baseHom f 2 * gen f ^ 2 ∈ S := (mem_sheekeyCode_def _ _ _ _ _ _).mpr
    ⟨fun i ↦ if i = 0 then 1 else 0, by
      rw [hIco, Finset.sum_singleton, hs, mul_one, pow_one]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (by omega)]
      simp only [map_zero, zero_mul, add_zero, show σ.toRingEquiv (1 : L) = 1 from map_one σ,
        mul_one, map_add, map_mul, map_pow, quotMk_C, quotMk_X]; rfl⟩
  have hmem_S_iff : ∀ w : SkewQuotRing σ F_poly, w ∈ S ↔
      quotCoeff hσ hF_monic w 2 = 2 * σ (quotCoeff hσ hF_monic w 0) ∧
      ∀ i, 2 < i → quotCoeff hσ hF_monic w i = 0 := fun w ↦ by
    rw [mem_sheekeyCode_iff hσ hF_monic hF_irred (by omega) (by rw [hfn]; omega), hs, mul_one]; rfl
  let toSub : ZMod 3 → { v : SkewQuotRing σ F_poly // ∀ a ∈ S, a * v ∈ S } := fun x ↦
    ⟨baseHom f (algebraMap (ZMod 3) L x), fun a ha ↦ by
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
      rcases hx with rfl | rfl | rfl
      · rw [map_zero, map_zero, mul_zero]; exact S.zero_mem
      · rw [map_one, map_one, mul_one]; exact ha
      · rw [map_ofNat, h2neg, map_neg, map_one, mul_neg, mul_one]; exact S.neg_mem ha⟩
  have hsurj : Function.Surjective toSub := by
    rintro ⟨v, hv⟩; let c : ℕ → L := fun i ↦ quotCoeff hσ hF_monic v i
    have hv_sum : v = ∑ i ∈ Finset.range 6, baseHom f (c i) * gen f ^ i := by
      simpa [hns] using eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred v
    have hcoeff_α : ∀ (α : L) {i : ℕ}, i < 6 →
        quotCoeff hσ hF_monic ((baseHom f α * gen f) * v) i =
          if i = 0 then -α * σ (c 5) else α * σ (c (i - 1)) := fun α i hi ↦ by
      let d : ℕ → L := fun j ↦ if j = 0 then -α * σ (c 5) else α * σ (c (j - 1))
      have htk (k : ℕ) : (baseHom f α * gen f) * (baseHom f (c k) * gen f ^ k) =
          baseHom f (α * σ (c k)) * gen f ^ (k + 1) := by
        nth_rw 1 [← pow_one (gen f)]; rw [baseHom_mul_gen_pow_mul, pow_one, add_comm 1 k]
      have hprod : (baseHom f α * gen f) * v =
          ∑ j ∈ Finset.range 6, baseHom f (d j) * gen f ^ j := by
        conv_lhs => rw [hv_sum, Finset.mul_sum, Finset.sum_range_succ, htk 5, hgen6, mul_neg,
          mul_one, ← map_neg, ← neg_mul]
        conv_rhs => rw [Finset.sum_range_succ', pow_zero, mul_one]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [htk k]; simp [d]
      rw [hprod, show ∑ j ∈ Finset.range 6, baseHom f (d j) * gen f ^ j = ∑ j ∈ Finset.range
          (Module.finrank (ZMod 3) L * F_poly.natDegree), baseHom f (d j) * gen f ^ j by rw [hns],
        quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic d (by rw [hns]; exact hi)]
    have hmem_1 := (hmem_S_iff _).mp (hv _ (hS_gen 1))
    have hc_hi (k : ℕ) (hk : 2 < k) (hk6 : k < 6) : c (k - 1) = 0 := by
      have h := hmem_1.2 k hk; rw [hcoeff_α 1 hk6] at h; simpa [show k ≠ 0 by omega] using h
    have hrel : ∀ α : L, α * σ (c 1) = σ α * (σ ^ 2) (c 5) := fun α ↦ by
      have h := ((hmem_S_iff _).mp (hv _ (hS_gen α))).1
      rw [hcoeff_α α (by omega), hcoeff_α α (by omega)] at h
      simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      rw [h, neg_mul, map_neg, map_mul, mul_neg, h2neg, neg_one_mul, neg_neg]; rfl
    have hrel1 : σ (c 1) = (σ ^ 2) (c 5) := by simpa using hrel 1
    have hc1 : c 1 = 0 := (map_eq_zero_iff σ σ.injective).mp ((mul_eq_zero.mp
      (by have ht_eq := hrel t; rw [← hrel1] at ht_eq; rw [sub_mul, ht_eq, sub_self] :
        (t - σ t) * σ (c 1) = 0)).resolve_left (sub_ne_zero.mpr ht.symm))
    have hc5 : c 5 = 0 := (map_eq_zero_iff (σ ^ 2) (σ ^ 2).injective).mp
      (by rw [← hrel1, hc1, map_zero])
    have hv_eq : v = baseHom f (c 0) := by
      rw [hv_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc1,
        hc_hi 3 (by omega) (by omega), hc_hi 4 (by omega) (by omega),
        hc_hi 5 (by omega) (by omega), hc5]
      simp only [map_zero, zero_mul, add_zero, pow_zero, mul_one]
    have hquad_mem := ((hmem_S_iff _).mp (hv _ hS_quad)).1
    have hqc (x : L) {j i : ℕ} (hj : j < 6) :
        quotCoeff hσ hF_monic (baseHom f x * gen f ^ j) i = if i = j then x else 0 :=
      quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred x (hns ▸ hj) i
    rw [show (baseHom f 1 + baseHom f 2 * gen f ^ 2) * v =
        baseHom f (c 0) * gen f ^ 0 + baseHom f (2 * (σ ^ 2) (c 0)) * gen f ^ 2 by
      rw [hv_eq, add_mul, map_one, one_mul, pow_zero, mul_one, mul_assoc,
        gen_pow_mul_baseHom σ f 2 (c 0), ← mul_assoc, ← map_mul],
      quotCoeff_add_loc, quotCoeff_add_loc, hqc _ (by omega),
      hqc _ (by omega), hqc _ (by omega), hqc _ (by omega)] at hquad_mem
    simp only [show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      zero_add, add_zero] at hquad_mem
    have hσ2_eq : (σ ^ 2) (c 0) = σ (c 0) :=
      mul_left_cancel₀ (by rw [h2neg]; exact neg_ne_zero.mpr one_ne_zero) hquad_mem
    have hfrob_c0 : frob (c 0) = c 0 := calc
      frob (c 0) = (frob ^ 3 * frob) (c 0) := by rw [hfrob3, one_mul]
      _ = (σ ^ 2) (c 0) := by rw [← pow_succ, hσ_frob]; rfl
      _ = σ (σ (c 0)) := by rw [← AlgEquiv.mul_apply, ← pow_two]
      _ = σ ((σ ^ 2) (c 0)) := by rw [← hσ2_eq]
      _ = c 0 := by rw [← AlgEquiv.mul_apply, ← pow_succ', hσ3, AlgEquiv.one_apply]
    have hc0_3 : c 0 * (c 0 - 1) * (c 0 + 1) = 0 := by
      rw [show c 0 * (c 0 - 1) * (c 0 + 1) = c 0 ^ 3 - c 0 by ring,
        show c 0 ^ 3 = frob (c 0) by rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 3],
        hfrob_c0, sub_self]
    rcases mul_eq_zero.mp hc0_3 with h0 | h1
    · rcases mul_eq_zero.mp h0 with hc0' | hc0'
      · exact ⟨0, Subtype.ext <| by
          change baseHom f (algebraMap (ZMod 3) L 0) = v; simp [hv_eq, hc0']⟩
      · exact ⟨1, Subtype.ext <| by
          change baseHom f (algebraMap (ZMod 3) L 1) = v; simp [hv_eq, sub_eq_zero.mp hc0']⟩
    · exact ⟨2, Subtype.ext <| by
        change baseHom f (algebraMap (ZMod 3) L 2) = v
        rw [map_ofNat, h2neg, hv_eq, add_eq_zero_iff_eq_neg.mp h1]⟩
  have hinj : Function.Injective toSub := fun x y h ↦ by
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    exact (algebraMap (ZMod 3) L).injective ((baseHom f).injective (congrArg Subtype.val h))
  exact (Nat.card_congr (Equiv.ofBijective toSub ⟨hinj, hsurj⟩)).symm.trans (Nat.card_zmod 3)

/-- Counterexample showing Theorem 5.16 (`th:parconstrsheekey`) fails when `σ(y) = y^(p^(ej))`
with `gcd(j, n) = 1` and `j ≠ 1` if `rightIdealiser C'` uses `(ne, ske - h)` instead of
`(ne, skej - h)`, even under Sheekey's MRD norm condition and `0 < h < n * e`. -/
theorem counterexample_thm516_missing_j :
    let F := ZMod 3
    let L := GaloisField 3 3
    let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic F L) ^ 2
    let F_poly : Polynomial F := Polynomial.X ^ 2 + 1
    let ρ : L ≃+* L := σ.toRingEquiv
    let η : L := 2
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (_ : F_poly.coeff 0 ≠ 0),
      Module.finrank F L = 3 ∧ F_poly.natDegree = 2 ∧ Nat.Coprime 2 (Module.finrank F L) ∧
      (∀ y : L, σ y = y ^ (3 ^ (1 * 2))) ∧ (∀ y : L, ρ y = y ^ (3 ^ 2)) ∧
      1 ≤ Module.finrank F L / 2 ∧ 1 < F_poly.natDegree * 1 ∧
      0 < 2 ∧ 2 < Module.finrank F L * 1 ∧ η ≠ 0 ∧
      (let K := fixSubfield F ρ
       let _ : Algebra K L := Algebra.compHom L K.subtype
       Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * 1 *
         (Module.finrank F L - 1)) * F_poly.coeff 0 ^ 1) ≠ 1) ∧
      (have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
       let E := CenterSubalgebra σ F_poly
       let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
       have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
       have _ : Finite E := Subtype.finite
       let _ := Fintype.ofFinite E
       let Mat := Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E
       Nonempty (SkewQuotRing σ F_poly ≃ₐ[E] Mat) ∧
       ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[E] Mat),
         let C : Set Mat := M_RF '' (sheekeyCode σ F_poly 1 η ρ : Set (SkewQuotRing σ F_poly))
         IsMRDCode C ∧
         (∃ C' : AddSubgroup Mat, IsCodeEquiv C (C' : Set _) ∧ (1 : Mat) ∈ C') ∧
         ∀ (C' : AddSubgroup Mat), IsCodeEquiv C (C' : Set _) → (1 : Mat) ∈ C' →
           Nat.card (rightIdealiser C') = 3 ∧
           Nat.card (rightIdealiser C') ≠
             3 ^ Nat.gcd (Module.finrank F L * 1) (F_poly.natDegree * 1 * 1 - 2) ∧
           ¬ Nonempty (rightIdealiser C' ≃+*
             GaloisField 3 (Nat.gcd (Module.finrank F L * 1)
               (F_poly.natDegree * 1 * 1 - 2)))) := by
  classical
  intro F L σ F_poly ρ η; have _ : CharP L 3 := charP_zmod_alg 3 L
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hfn : Module.finrank F L = 3 := GaloisField.finrank 3 (by decide)
  have hfrob3 : frob ^ 3 = 1 := (congrArg (frob ^ ·)
    (by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfn])).trans (pow_orderOf_eq_one frob)
  have hσ : Subgroup.zpowers σ = ⊤ := top_unique (zpowers_frobenius_eq_top F L ▸
    Subgroup.zpowers_le.mpr ⟨2, by
      change (frob ^ 2) ^ (2 : ℕ) = frob
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, pow_one, hfrob3, one_mul]⟩)
  have hF_monic : F_poly.Monic := Polynomial.monic_X_pow_add_C 1 two_ne_zero
  have hF_irred : Irreducible F_poly := by
    change Irreducible (Polynomial.X ^ 2 + Polynomial.C 1)
    have hm := Polynomial.monic_X_pow_add_C (1 : ZMod 3) two_ne_zero
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [Polynomial.natDegree_X_pow_add_C])
        (by rw [Polynomial.natDegree_X_pow_add_C]; decide), Multiset.eq_zero_iff_forall_notMem]
    intro x hx; rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
    fin_cases x <;> revert hx <;> decide
  have hc0 : F_poly.coeff 0 = 1 := by simp [F_poly]
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [hc0]; exact one_ne_zero
  have hs : F_poly.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hcard := thm516_missing_j_card hfn hσ rfl hF_monic hF_irred hs hc0
    (by simp [F_poly, Polynomial.coeff_one])
  have hσ_pow : ∀ y : L, σ y = y ^ (3 ^ (1 * 2)) := fun y ↦ by
    change (frob ^ 2) y = y ^ (3 ^ (1 * 2))
    rw [pow_two, AlgEquiv.mul_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 3]
    dsimp only; ring
  have hη_ne : η ≠ 0 := fun h0 ↦ absurd ((algebraMap F L).injective
    ((by rw [map_ofNat]; exact h0 : algebraMap F L (2 : ZMod 3) = 0).trans (map_zero _).symm))
    (by decide)
  have hnorm := norm_fixSubfield_eq_top_ne_one ρ (fun x ↦ AlgEquiv.commutes σ x) η
    (by rw [show η = algebraMap F L (2 : ZMod 3) from by dsimp only [η]; rw [map_ofNat],
      Algebra.norm_algebraMap, hfn]; decide)
    F_poly 1 (by rw [hs, hfn, hc0]; norm_num)
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  refine ⟨hσ, hF_monic, hF_irred, hF0, hfn, hs, by rw [hfn]; decide, hσ_pow, hσ_pow,
    by omega, by omega, by omega, by omega, hη_ne, hnorm,
    exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0, fun M_RF ↦ ?_⟩
  have hmrd : IsMRDCode (M_RF '' (sheekeyCode σ F_poly 1 η ρ : Set (SkewQuotRing σ F_poly))) :=
    sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 (by omega) (by rw [hfn]; omega) η ρ hnorm
  refine ⟨hmrd, mrd_one_mem_equiv M_RF hmrd, fun C' hCE _ ↦ ?_⟩
  have hC'_card : Nat.card (rightIdealiser C') = 3 := by
    have hC_coe : (((sheekeyCode σ F_poly 1 η ρ).map M_RF.toAddMonoidHom : AddSubgroup _) : Set _) =
        M_RF '' (sheekeyCode σ F_poly 1 η ρ : Set (SkewQuotRing σ F_poly)) := by ext X; simp
    rw [← card_rightIdealiser_eq_of_isCodeEquiv (hC_coe ▸ hCE)]
    obtain ⟨e⟩ := rightIdealiser_equiv_skew M_RF (sheekeyCode σ F_poly 1 η ρ)
    exact (Nat.card_congr e).trans hcard
  have hg : Nat.gcd (Module.finrank F L * 1) (F_poly.natDegree * 1 * 1 - 2) = 3 := by
    rw [hfn, hs]; decide
  refine ⟨hC'_card, by rw [hg, hC'_card]; decide, fun ⟨e⟩ ↦ ?_⟩
  have hcard_rhs : Nat.card (GaloisField 3 (Nat.gcd (Module.finrank F L * 1)
      (F_poly.natDegree * 1 * 1 - 2))) = 27 := by
    rw [hg, GaloisField.card 3 3 (by decide)]; norm_num
  have hcard_eq := (Nat.card_congr e.toEquiv).trans hcard_rhs; omega

end Thm516MissingJ

section Thm518SOneKSubOne

private lemma thm518_skew_exists_u1 {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} (hord_σ : orderOf σ = 3) (hσ3 : σ ^ 3 = 1) (w : L)
    (hw_norm : w * σ w * (σ ^ 2) w = 1) : ∃ u₁ : L, u₁ ≠ 0 ∧ w * σ u₁ = u₁ := by
  have h1_ne : σ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord_σ; omega
  have h2_ne : σ ^ 2 ≠ 1 := fun h1 ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h1; rw [hord_σ] at hd; omega
  have h12_ne : σ ≠ σ ^ 2 := fun h12 ↦ h1_ne
    (by have h := congrArg (· * σ⁻¹) h12; simpa [pow_two, mul_assoc] using h.symm)
  let gs : Fin 3 → (L →ₐ[F] L) := ![AlgHom.id F L, σ.toAlgHom, (σ ^ 2).toAlgHom]
  have hgs_inj : Function.Injective gs := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x).symm h1_ne
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x).symm h2_ne
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x) h1_ne
    · rfl
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x) h12_ne
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x) h2_ne
    · exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hij x).symm h12_ne
    · rfl
  have hli := (linearIndependent_algHom_toLinearMap F L L).comp gs hgs_inj
  have hne : (1 : L) • (AlgHom.id F L).toLinearMap + w • σ.toAlgHom.toLinearMap +
      (w * σ w) • (σ ^ 2).toAlgHom.toLinearMap ≠ 0 := fun h0 ↦
    one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, w, w * σ w]
      (by rw [Fin.sum_univ_three]; simpa [gs, add_assoc] using h0) 0)
  obtain ⟨t, ht⟩ : ∃ t : L, t + w * σ t + w * σ w * (σ ^ 2) t ≠ 0 := by
    by_contra! h; apply hne; ext x
    simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_assoc] using h x
  refine ⟨t + w * σ t + w * σ w * (σ ^ 2) t, ht, ?_⟩
  have hs2 : σ ((σ ^ 2) t) = t := by
    change (σ * σ ^ 2) t = t; rw [← pow_succ', hσ3, AlgEquiv.one_apply]
  have h1 : w * σ (t + w * σ t + w * σ w * (σ ^ 2) t) =
      w * σ t + w * σ w * (σ ^ 2) t + (w * σ w * (σ ^ 2) w) * t := by
    rw [map_add, map_add, map_mul, map_mul, show σ (σ t) = (σ ^ 2) t from rfl, hs2,
      show σ (w * σ w) = σ w * (σ ^ 2) w from by rw [map_mul]; rfl]; ring
  rw [h1, hw_norm, one_mul]; ring

private lemma thm518_skew_gt_four_of {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] [CharP L 2] (hF_card : Nat.card F = 4) (hL_dim : Module.finrank F L = 3)
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) (hord_σ : orderOf σ = 3)
    {F_hat : Polynomial F} (hF_hat_monic : F_hat.Monic) (hF_hat_irred : Irreducible F_hat)
    (hs_hat : F_hat.natDegree = 1) (hc0_hat : F_hat.coeff 0 = 1) (hc1_hat : F_hat.coeff 1 = 1)
    {c : F} (hc0 : c ≠ 0) (η' : L) (hprod_η' : η' * σ η' * (σ ^ 2) η' = algebraMap F L c) :
    let S' := sheekeyCode σ F_hat 1 η' σ.toRingEquiv
    4 < Nat.card { z : SkewQuotRing σ F_hat // ∀ a ∈ S', z * a ∈ S' } := by
  classical
  intro S'; have _ := Fintype.ofFinite F
  have hF_fcard : Fintype.card F = 4 := Fintype.card_eq_nat_card.trans hF_card
  have hσ3 : σ ^ 3 = 1 := by have hp := galGen_pow_finrank hσ; rwa [hL_dim] at hp
  have hσ_pow3 : ∀ x : L, (σ ^ 3) x = x := fun x ↦ by rw [hσ3, AlgEquiv.one_apply]
  let f_hat := centralSkewPoly σ F_hat
  have h2_quot : ∀ z : SkewQuotRing σ F_hat, z + z = 0 := fun z ↦ by
    have h2L : (2 : L) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero L 2
    rw [← one_mul z, ← add_mul, show (1 + 1 : SkewQuotRing σ F_hat) = baseHom f_hat (1 + 1) by
      rw [map_add, map_one], show (1 + 1 : L) = 2 by norm_num, h2L, map_zero, zero_mul]
  have hgen3 : gen f_hat ^ 3 = 1 := by
    have hf0 := congrArg (quotMk f_hat) (centralSkewPoly_def σ F_hat)
    rw [quotMk_self, hs_hat, Finset.sum_range_succ, Finset.sum_range_one, hc0_hat, hc1_hat,
      hL_dim, mul_zero, pow_zero, mul_one, mul_one] at hf0
    simp only [map_add, map_mul, map_pow, map_one, quotMk_C, quotMk_X, one_mul] at hf0
    rw [show gen f_hat ^ 3 = (1 + gen f_hat ^ 3) + 1 by
      rw [add_comm (1 + gen f_hat ^ 3) 1, ← add_assoc, h2_quot 1, zero_add], ← hf0, zero_add]
  have hc3 : c ^ 3 = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one c hc0; rwa [hF_fcard] at h1
  let w : L := η' ^ 2 * (σ ^ 2) η'
  have hw_norm : w * σ w * (σ ^ 2) w = 1 := by
    have hσw : σ w = (σ η') ^ 2 * η' := by
      dsimp only [w]; rw [map_mul, map_pow]; change σ η' ^ 2 * (σ * σ ^ 2) η' = _
      rw [← pow_succ', hσ_pow3]
    have hσ2w : (σ ^ 2) w = ((σ ^ 2) η') ^ 2 * σ η' := by
      dsimp only [w]; rw [map_mul, map_pow]; change (σ ^ 2) η' ^ 2 * (σ ^ 2 * σ ^ 2) η' = _
      rw [← pow_add, show (σ ^ (2 + 2)) η' = (σ ^ 3 * σ) η' by rw [← pow_succ],
        AlgEquiv.mul_apply, hσ_pow3]
    rw [show w * σ w * (σ ^ 2) w = (η' * σ η' * (σ ^ 2) η') ^ 3 by rw [hσw, hσ2w]; ring,
      hprod_η', ← map_pow, hc3, map_one]
  obtain ⟨u₁, hu₁_ne, hu₁_fix⟩ := thm518_skew_exists_u1 hord_σ hσ3 w hw_norm
  have hS'_mem : ∀ b₀ : L, baseHom f_hat b₀ + baseHom f_hat (η' * σ b₀) * gen f_hat ∈ S' :=
    fun b₀ ↦ (mem_sheekeyCode_def _ _ _ _ _ _).mpr ⟨fun _ ↦ b₀, by
      rw [hs_hat, mul_one, Finset.Ico_self, Finset.sum_empty, pow_one, add_zero]
      simp only [map_add, map_mul (quotMk _), quotMk_C, quotMk_X]; rfl⟩
  let u : SkewQuotRing σ F_hat :=
    baseHom f_hat u₁ * gen f_hat + baseHom f_hat (u₁ * σ η') * gen f_hat ^ 2
  have hu_S' : ∀ a ∈ S', u * a ∈ S' := fun a ha ↦ by
    rw [mem_sheekeyCode_def] at ha; rcases ha with ⟨af, rfl⟩
    rw [hs_hat, mul_one, Finset.Ico_self, Finset.sum_empty, pow_one, add_zero]
    simp only [map_add, map_mul (quotMk _), quotMk_C, quotMk_X]; set a₀ := af 0
    have ht1 : (baseHom f_hat u₁ * gen f_hat) * baseHom f_hat a₀ =
        baseHom f_hat (u₁ * σ a₀) * gen f_hat := by
      rw [mul_assoc, gen_mul_baseHom, ← mul_assoc, ← map_mul]
    have ht23 : (baseHom f_hat u₁ * gen f_hat) * (baseHom f_hat (η' * σ a₀) * gen f_hat) =
        (baseHom f_hat (u₁ * σ η') * gen f_hat ^ 2) * baseHom f_hat a₀ := by
      have hL : (baseHom f_hat u₁ * gen f_hat) * (baseHom f_hat (η' * σ a₀) * gen f_hat) =
          baseHom f_hat (u₁ * σ η' * (σ ^ 2) a₀) * gen f_hat ^ 2 := by
        rw [mul_assoc (baseHom f_hat u₁), ← mul_assoc (gen f_hat), gen_mul_baseHom,
          mul_assoc (baseHom f_hat (σ (η' * σ a₀))), ← pow_two, ← mul_assoc, ← map_mul,
          map_mul σ, show σ (σ a₀) = (σ ^ 2) a₀ from rfl, ← mul_assoc]
      have hR : (baseHom f_hat (u₁ * σ η') * gen f_hat ^ 2) * baseHom f_hat a₀ =
          baseHom f_hat (u₁ * σ η' * (σ ^ 2) a₀) * gen f_hat ^ 2 := by
        rw [mul_assoc, gen_pow_mul_baseHom, ← mul_assoc, ← map_mul]
      exact hL.trans hR.symm
    have ht4 : (baseHom f_hat (u₁ * σ η') * gen f_hat ^ 2) *
        (baseHom f_hat (η' * σ a₀) * gen f_hat) = baseHom f_hat (u₁ * σ η' * (σ ^ 2) η' * a₀) := by
      nth_rw 2 [← pow_one (gen f_hat)]
      rw [baseHom_mul_gen_pow_mul, show 2 + 1 = 3 by rfl, hgen3, mul_one, map_mul (σ ^ 2),
        show (σ ^ 2) (σ a₀) = (σ ^ 3) a₀ from
          (AlgEquiv.mul_apply (σ ^ 2) σ a₀).symm.trans (congrArg (· a₀) (pow_succ' σ 2).symm),
        hσ_pow3, ← mul_assoc]
    have h1234 : u * (baseHom f_hat a₀ + baseHom f_hat (η' * σ.toRingEquiv a₀) * gen f_hat) =
        baseHom f_hat (u₁ * σ η' * (σ ^ 2) η' * a₀) + baseHom f_hat (u₁ * σ a₀) * gen f_hat := by
      change u * (baseHom f_hat a₀ + baseHom f_hat (η' * σ a₀) * gen f_hat) = _
      dsimp only [u]; rw [add_mul, mul_add, mul_add, ht1, ht23, ht4]
      rw [show ∀ A B C : SkewQuotRing σ F_hat, (B + A) + (A + C) = (A + A) + (C + B) by
        intros; abel, h2_quot, zero_add]
    have hmatch : η' * σ (u₁ * σ η' * (σ ^ 2) η' * a₀) = u₁ * σ a₀ := by
      have hsη : σ ((σ ^ 2) η') = η' := by change (σ * σ ^ 2) η' = η'; rw [← pow_succ', hσ_pow3]
      rw [map_mul, map_mul, map_mul, show σ (σ η') = (σ ^ 2) η' from rfl, hsη,
        show η' * (σ u₁ * (σ ^ 2) η' * η' * σ a₀) = w * σ u₁ * σ a₀ by dsimp only [w]; ring,
        hu₁_fix]
    rw [h1234, ← hmatch]; exact hS'_mem _
  have hc0_S' : ∀ c₀ : F, ∀ a ∈ S', baseHom f_hat (algebraMap F L c₀) * a ∈ S' := by
    intro c₀ a ha; rw [mem_sheekeyCode_def] at ha; rcases ha with ⟨af, rfl⟩
    rw [hs_hat, mul_one, Finset.Ico_self, Finset.sum_empty, pow_one, add_zero]
    simp only [map_add, map_mul (quotMk _), quotMk_C, quotMk_X]
    rw [show baseHom f_hat (algebraMap F L c₀) *
        (baseHom f_hat (af 0) + baseHom f_hat (η' * σ.toRingEquiv (af 0)) * gen f_hat) =
        baseHom f_hat (algebraMap F L c₀ * af 0) +
        baseHom f_hat (η' * σ (algebraMap F L c₀ * af 0)) * gen f_hat by
      rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul, AlgEquiv.coe_toRingEquiv,
        map_mul σ, AlgEquiv.commutes]; congr 2; ring_nf]
    exact hS'_mem _
  have hns : Module.finrank F L * F_hat.natDegree = 3 := by rw [hL_dim, hs_hat]
  have hu_ne : ∀ c₀ : F, u ≠ baseHom f_hat (algebraMap F L c₀) := fun c₀ huc ↦ by
    have hq1 := congrArg (fun z ↦ quotCoeff hσ hF_hat_monic z 1) huc
    have hqc (x : L) {j : ℕ} (hj : j < 3) :
        quotCoeff hσ hF_hat_monic (baseHom f_hat x * gen f_hat ^ j) 1 = if 1 = j then x else 0 :=
      quotCoeff_baseHom_mul_gen_pow hσ hF_hat_monic hF_hat_irred x (hns ▸ hj) 1
    rw [show quotCoeff hσ hF_hat_monic u 1 = u₁ by
        dsimp only [u]; rw [quotCoeff_add_loc]; nth_rw 1 [← pow_one (gen f_hat)]
        rw [hqc _ (by omega), hqc _ (by omega)]; simp,
      show quotCoeff hσ hF_hat_monic (baseHom f_hat (algebraMap F L c₀)) 1 = 0 by
        rw [← mul_one (baseHom f_hat (algebraMap F L c₀)), ← pow_zero (gen f_hat), hqc _ (by omega)]
        simp] at hq1
    exact hu₁_ne hq1
  let emb : Option F → { z : SkewQuotRing σ F_hat // ∀ a ∈ S', z * a ∈ S' }
    | none => ⟨u, hu_S'⟩
    | some c₀ => ⟨baseHom f_hat (algebraMap F L c₀), hc0_S' c₀⟩
  have hemb_inj : Function.Injective emb := by
    have _ := nontrivial_skewQuotRing hσ hF_hat_monic hF_hat_irred
    rintro (rfl | a) (rfl | b) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (hu_ne b)
    · exact absurd (congrArg Subtype.val h).symm (hu_ne a)
    · exact congrArg some ((algebraMap F L).injective
        ((baseHom f_hat).injective (congrArg Subtype.val h)))
  have _ : Finite (SkewQuotRing σ F_hat) := finite_skewQuotRing hσ hF_hat_monic
  have _ : Finite { z : SkewQuotRing σ F_hat // ∀ a ∈ S', z * a ∈ S' } := Subtype.finite
  have hle := Nat.card_le_card_of_injective emb hemb_inj
  rw [Nat.card_eq_fintype_card (α := Option F), Fintype.card_option, hF_fcard] at hle; omega

private lemma thm518_dual_leftIdealiser_gt_four {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hL_dim : Module.finrank F L = 3) (hc0_F : F_poly.coeff 0 = 1)
    (η : L) (ρ : L ≃+* L) (hρ_symm : ρ.symm = σ.toRingEquiv)
    (hgt4 : 4 < Nat.card { z : SkewQuotRing σ (reciprocalPoly F_poly) //
      ∀ a ∈ sheekeyCode σ (reciprocalPoly F_poly) 1 (σ η) σ.toRingEquiv,
        z * a ∈ sheekeyCode σ (reciprocalPoly F_poly) 1 (σ η) σ.toRingEquiv }) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
    let _ := @Fintype.ofFinite (CenterSubalgebra σ F_poly) Subtype.finite
    ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
        (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
      (C' : AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))),
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly 2 η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set _) →
      4 < Nat.card (leftIdealiser C') := by
  intro _ _ _ _ M_RF C' hCE
  let E := CenterSubalgebra σ F_poly
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  let S' := sheekeyCode σ (reciprocalPoly F_poly) (Module.finrank F L - 2)
    (ρ.symm (η * algebraMap F L (F_poly.coeff 0))) ρ.symm
  let C_add := (sheekeyCode σ F_poly 2 η ρ).map M_RF.toAddMonoidHom
  let C'_add := S'.map M_RFhat.toAddMonoidHom
  let Mat := Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E
  have hC_coe : (C_add : Set Mat) =
      M_RF '' (sheekeyCode σ F_poly 2 η ρ : Set (SkewQuotRing σ F_poly)) := by ext X; simp [C_add]
  have hC'_coe : (C'_add : Set Mat) = M_RFhat '' (S' : Set _) := by ext X; simp [C'_add]
  have hdual : IsCodeEquiv (dualAddSubgroup C_add : Set Mat) (C'_add : Set Mat) := by
    rw [coe_dualAddSubgroup, hC_coe, hC'_coe]
    exact isCodeEquiv_dualCode_sheekeyCode hσ hF_monic hF_irred hF0 (by omega)
      (by rw [hL_dim]; omega) η ρ M_RF M_RFhat
  obtain ⟨e⟩ := leftIdealiser_equiv_skew M_RFhat S'
  rw [← card_leftIdealiser_eq_of_isCodeEquiv (hC_coe ▸ hCE),
    ← natCard_leftIdealiser_dualAddSubgroup C_add,
    card_leftIdealiser_eq_of_isCodeEquiv hdual, Nat.card_congr e]
  dsimp only [S']; rw [hL_dim, show 3 - 2 = 1 by rfl, hc0_F, map_one, mul_one, hρ_symm]
  exact hgt4

private lemma thm518_core {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (hL_dim : Module.finrank F L = 3) (hc0_F : F_poly.coeff 0 = 1) {η : L} (ρ : L ≃+* L)
    (hρ_symm : ρ.symm = σ.toRingEquiv)
    (hnorm : let K := fixSubfield F ρ
      let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * 2 *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ 2) ≠ 1)
    (hgt4 : 4 < Nat.card { z : SkewQuotRing σ (reciprocalPoly F_poly) //
      ∀ a ∈ sheekeyCode σ (reciprocalPoly F_poly) 1 (σ η) σ.toRingEquiv,
        z * a ∈ sheekeyCode σ (reciprocalPoly F_poly) 1 (σ η) σ.toRingEquiv }) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
    let _ := @Fintype.ofFinite (CenterSubalgebra σ F_poly) Subtype.finite
    let Mat := Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)
    Nonempty (SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Mat) ∧
    ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Mat),
      let C : Set Mat := M_RF '' (sheekeyCode σ F_poly 2 η ρ : Set (SkewQuotRing σ F_poly))
      IsMRDCode C ∧
      (∃ C' : AddSubgroup Mat, IsCodeEquiv C (C' : Set _) ∧ (1 : Mat) ∈ C') ∧
      ∀ (C' : AddSubgroup Mat), IsCodeEquiv C (C' : Set _) → (1 : Mat) ∈ C' →
        4 < Nat.card (leftIdealiser C') ∧
        Nat.card (leftIdealiser C') ≠ 2 ^ Nat.gcd (Module.finrank F L * 2) 4 ∧
        ¬ Nonempty (leftIdealiser C' ≃+*
          GaloisField 2 (Nat.gcd (Module.finrank F L * 2) 4)) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  refine ⟨exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0, fun M_RF ↦ ?_⟩
  have hmrd : IsMRDCode (M_RF '' (sheekeyCode σ F_poly 2 η ρ : Set (SkewQuotRing σ F_poly))) :=
    sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 (by omega) (by rw [hL_dim]; omega) η ρ hnorm
  refine ⟨hmrd, mrd_one_mem_equiv M_RF hmrd, fun C' hCE _ ↦ ?_⟩
  have hC'_gt4 : 4 < Nat.card (leftIdealiser C') :=
    thm518_dual_leftIdealiser_gt_four hσ hF_monic hF_irred hF0 hL_dim hc0_F η ρ hρ_symm hgt4
      M_RF C' hCE
  have hg : Nat.gcd (Module.finrank F L * 2) 4 = 2 := by rw [hL_dim]; decide
  refine ⟨hC'_gt4, by rw [hg, show 2 ^ 2 = 4 by rfl]; exact Nat.ne_of_gt hC'_gt4, fun ⟨eIso⟩ ↦ ?_⟩
  have hcard_rhs : Nat.card (GaloisField 2 (Nat.gcd (Module.finrank F L * 2) 4)) = 4 := by
    rw [hg, GaloisField.card 2 2 (by decide)]; norm_num
  have hcard_eq := (Nat.card_congr eIso.toEquiv).trans hcard_rhs; omega

/-- Counterexample showing Theorem 5.18 (`th:parconstrsheekey2`) fails when `s = 1` and
`k = n - 1` (violating `1 < s * (n - k)`), even under Sheekey's MRD norm condition, `j = 1`,
and `0 < h < n * e`. -/
theorem counterexample_thm518_s_one_k_sub_one :
    let F := GaloisField 2 2
    let L := FiniteField.Extension F 2 3
    let σ : L ≃ₐ[F] L := FiniteField.Extension.frob F 2 3
    let F_poly : Polynomial F := Polynomial.X - 1
    let ρ : L ≃+* L := (σ ^ 2).toRingEquiv
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic)
      (hF_irred : Irreducible F_poly) (_ : F_poly.coeff 0 ≠ 0) (η : L),
      Nat.card F = 2 ^ 2 ∧ Module.finrank F L = 3 ∧ F_poly.natDegree = 1 ∧
      Nat.Coprime 1 (Module.finrank F L) ∧
      (∀ y : L, σ y = y ^ (2 ^ (2 * 1))) ∧ (∀ y : L, ρ y = y ^ (2 ^ 4)) ∧
      Module.finrank F L / 2 < 2 ∧ 2 ≤ Module.finrank F L - 1 ∧
      1 < F_poly.natDegree * 2 ∧ 0 < 4 ∧ 4 < Module.finrank F L * 2 ∧ η ≠ 0 ∧
      (let K := fixSubfield F ρ
       let _ : Algebra K L := Algebra.compHom L K.subtype
       Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * 2 *
         (Module.finrank F L - 1)) * F_poly.coeff 0 ^ 2) ≠ 1) ∧
      (have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
       let E := CenterSubalgebra σ F_poly
       let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
       have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
       have _ : Finite E := Subtype.finite
       let _ := Fintype.ofFinite E
       let Mat := Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E
       Nonempty (SkewQuotRing σ F_poly ≃ₐ[E] Mat) ∧
       ∀ (M_RF : SkewQuotRing σ F_poly ≃ₐ[E] Mat),
         let C : Set Mat := M_RF '' (sheekeyCode σ F_poly 2 η ρ : Set (SkewQuotRing σ F_poly))
         IsMRDCode C ∧
         (∃ C' : AddSubgroup Mat, IsCodeEquiv C (C' : Set _) ∧ (1 : Mat) ∈ C') ∧
         ∀ (C' : AddSubgroup Mat), IsCodeEquiv C (C' : Set _) → (1 : Mat) ∈ C' →
           4 < Nat.card (leftIdealiser C') ∧
           Nat.card (leftIdealiser C') ≠ 2 ^ Nat.gcd (Module.finrank F L * 2) 4 ∧
           ¬ Nonempty (leftIdealiser C' ≃+*
             GaloisField 2 (Nat.gcd (Module.finrank F L * 2) 4))) := by
  classical
  intro F L σ F_poly ρ; have _ := Fintype.ofFinite F
  have _ : CharP L 2 :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) 2).mp (inferInstance : CharP F 2)
  have hF_card : Nat.card F = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  have hL_dim : Module.finrank F L = 3 := FiniteField.finrank_extension F 2 3
  have hσ : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨i, _, hi⟩ := FiniteField.Extension.exists_frob_pow_eq F 2 3 g
    exact hi ▸ Subgroup.pow_mem (Subgroup.zpowers σ) (Subgroup.mem_zpowers σ) i
  have hord_σ : orderOf σ = 3 := by
    have h1 := Nat.card_zpowers σ
    rw [hσ, Nat.card_congr (Subgroup.topEquiv (G := L ≃ₐ[F] L)).toEquiv] at h1
    exact h1.symm.trans (FiniteField.natCard_algEquiv_extension F 2 3)
  have hσ_pow : ∀ y : L, σ y = y ^ (2 ^ (2 * 1)) := fun y ↦ by
    change (FiniteField.Extension.frob F 2 3) y = y ^ (2 ^ (2 * 1))
    rw [FiniteField.Extension.frob_apply, hF_card]
  have hρ_pow : ∀ y : L, ρ y = y ^ (2 ^ 4) := fun y ↦ by
    change (σ ^ 2) y = y ^ (2 ^ 4); rw [pow_two, AlgEquiv.mul_apply, hσ_pow, hσ_pow]; ring
  have hF_monic : F_poly.Monic := Polynomial.monic_X_sub_C 1
  have hF_irred : Irreducible F_poly := Polynomial.irreducible_X_sub_C 1
  have h2F : (2 : F) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero F 2
  have h_neg1 : (-1 : F) = 1 := by rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2F]
  have hc0_F : F_poly.coeff 0 = 1 := by simp [F_poly, h_neg1]
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [hc0_F]; exact one_ne_zero
  have hs : F_poly.natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  obtain ⟨c, hc0, hc1⟩ : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
    by_contra! h
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} :=
      fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx, h x]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hF_card] at hle; omega
  obtain ⟨η, hη_norm⟩ := FiniteField.norm_surjective F L c
  have hη_ne : η ≠ 0 := fun h0 ↦ hc0 (by rw [← hη_norm, h0, Algebra.norm_zero])
  have hnorm := norm_fixSubfield_eq_top_ne_one ρ (fun x ↦ AlgEquiv.commutes (σ ^ 2) x) η
    (by rw [hη_norm]; exact hc1) F_poly 2 (by rw [hc0_F, h_neg1]; simp)
  have hσ3 : σ ^ 3 = 1 := by have hp := galGen_pow_finrank hσ; rwa [hL_dim] at hp
  have hρ_symm : ρ.symm = σ.toRingEquiv := by
    ext x; apply (σ ^ 2).injective; change ρ ((ρ.symm) x) = (σ ^ 2) (σ x)
    rw [RingEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← pow_succ, hσ3, AlgEquiv.one_apply]
  have hprod_η' : σ η * σ (σ η) * (σ ^ 2) (σ η) = algebraMap F L c := by
    have h4 : ∀ y : L, σ y = y ^ 4 := fun y ↦ (hσ_pow y).trans (by norm_num)
    have hp := FiniteField.algebraMap_norm_eq_prod_pow (K := F) (x := σ η)
    rw [show Algebra.norm F (σ η) = c from (Algebra.norm_eq_of_algEquiv σ η).trans hη_norm,
      hL_dim, hF_card, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hp
    conv_lhs => rw [pow_two, AlgEquiv.mul_apply, h4 (σ η), h4 ((σ η) ^ 4), ← pow_mul]
    norm_num only; simpa [pow_one, mul_assoc] using hp.symm
  have hs_hat : (reciprocalPoly F_poly).natDegree = 1 := (reciprocalPoly_natDegree hF0).trans hs
  have hgt4 := thm518_skew_gt_four_of hF_card hL_dim hσ hord_σ
    (reciprocalPoly_monic hF0) (reciprocalPoly_irreducible hF_irred hF0) hs_hat
    (by rw [reciprocalPoly_coeff_zero_eq hF_monic, hc0_F, inv_one])
    (by rw [← hs_hat]; exact (reciprocalPoly_monic hF0).coeff_natDegree) hc0 (σ η) hprod_η'
  exact ⟨hσ, hF_monic, hF_irred, hF0, η, hF_card, hL_dim, hs, by rw [hL_dim]; decide,
    hσ_pow, hρ_pow, by omega, by omega, by omega, by omega, by omega, hη_ne, hnorm,
    thm518_core hσ hF_monic hF_irred hF0 hL_dim hc0_F ρ hρ_symm hnorm hgt4⟩

end Thm518SOneKSubOne

end Papers.arxiv_2511_05084
