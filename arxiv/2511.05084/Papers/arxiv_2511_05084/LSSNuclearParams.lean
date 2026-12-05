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

public import Papers.arxiv_2511_05084.MRDConstructions
public import Papers.arxiv_2511_05084.AdjointAndDualCodes
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Nuclear Parameters of Lobillo--Santonastaso--Sheekey (LSS) Codes

Formalizes Theorems 5.17 (`th:parametersextensiontrombetti`) and 5.19
(`th:parametersextensiontrombetti2`) of `newmain.tex`
(`arXiv:2511.05084v1`) in full generality over finite fields: for even $n = [L : F]$,
$1 \le k < n$, $3 \le s k$, and arbitrary $\gamma \in L$, the code $D_{n,s,k}(\gamma, F)$ and
every code equivalent to it containing the identity matrix have
$\mathcal{I}_\ell \cong \mathbb{F}_{q^{n/2}}$, $\mathcal{I}_r \cong \mathbb{F}_{q^{n/2}}$,
$\mathrm{Cen} \cong \mathbb{F}_{q^s}$, and $Z \cong \mathbb{F}_q$.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

section SkewQuotientHelpers
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private lemma pos_natDeg {F_poly : Polynomial F} (hm : F_poly.Monic) (hi : Irreducible F_poly) :
    0 < F_poly.natDegree := Nat.pos_of_ne_zero fun h ↦
  hi.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hm h ▸ isUnit_one)
private lemma gen_pow_mul_baseHom {σ : L ≃ₐ[F] L} (f : SkewRing σ) (r : ℕ) (α : L) :
    gen f ^ r * baseHom f α = baseHom f ((σ ^ r) α) * gen f ^ r := by
  rw [← quotMk_X]; simp only [← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C]
private lemma baseHom_mul_gen_pow_mul {σ : L ≃ₐ[F] L} (f : SkewRing σ) (α β : L) (i j : ℕ) :
    (baseHom f α * gen f ^ i) * (baseHom f β * gen f ^ j) =
      baseHom f (α * (σ ^ i) β) * gen f ^ (i + j) := by
  rw [mul_assoc (baseHom f α), ← mul_assoc (gen f ^ i), gen_pow_mul_baseHom,
    ← mul_assoc (baseHom f α), ← mul_assoc (baseHom f α), ← map_mul, mul_assoc, ← pow_add]
private lemma quotCoeff_sum [Finite L] {ι : Type*} {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {G : Polynomial F} (hG_monic : G.Monic) (T : Finset ι)
    (g : ι → SkewQuotRing σ G) (i : ℕ) :
    quotCoeff hσ hG_monic (∑ j ∈ T, g j) i = ∑ j ∈ T, quotCoeff hσ hG_monic (g j) i :=
  map_sum ({ toFun := fun a ↦ quotCoeff hσ hG_monic a i
             map_zero' := by simp only [quotCoeff_def, quotRep_def, map_zero, Pi.zero_apply,
               zero_mul, coeff_zero, Finset.sum_const_zero]
             map_add' := fun a b ↦ by simp only [quotCoeff_def, quotRep_def, finsetSum_coeff,
               map_add, Pi.add_apply, add_mul, coeff_add, Finset.sum_add_distrib] } :
    SkewQuotRing σ G →+ L) g T

section
variable [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {G : Polynomial F}
  (hG_monic : G.Monic) (hG_irred : Irreducible G)
include hG_irred
private lemma quotCoeff_baseHom_mul_gen_pow (α : L) {j : ℕ}
    (hj : j < Module.finrank F L * G.natDegree) (i : ℕ) :
    quotCoeff hσ hG_monic (baseHom (centralSkewPoly σ G) α *
      gen (centralSkewPoly σ G) ^ j) i = if i = j then α else 0 := by
  by_cases hi : i < Module.finrank F L * G.natDegree
  · suffices baseHom (centralSkewPoly σ G) α * gen (centralSkewPoly σ G) ^ j =
        ∑ t ∈ Finset.range (Module.finrank F L * G.natDegree), baseHom (centralSkewPoly σ G)
          (if t = j then α else 0) * gen (centralSkewPoly σ G) ^ t from
      this ▸ quotCoeff_sum_baseHom_mul_gen_pow hσ hG_monic _ hi
    rw [Finset.sum_eq_single j (fun t _ h ↦ by rw [ite_eq_right_iff.mpr (by tauto), map_zero,
      zero_mul]) (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]; simp only [↓reduceIte]
  · rw [quotCoeff_eq_zero_of_le hσ hG_monic hG_irred _ (not_lt.mp hi), eq_comm,
      ite_eq_right_iff]; rintro rfl; exact absurd hj hi
private lemma eq_sum_range_succ_of_tail_zero {u : SkewQuotRing σ G} {m : ℕ}
    (hm : m < Module.finrank F L * G.natDegree)
    (htail : ∀ i, m < i → quotCoeff hσ hG_monic u i = 0) : u = ∑ j ∈ Finset.range (m + 1),
      baseHom (centralSkewPoly σ G) (quotCoeff hσ hG_monic u j) *
        gen (centralSkewPoly σ G) ^ j := by
  have hz : ∑ j ∈ Finset.Ico (m + 1) (Module.finrank F L * G.natDegree),
      baseHom (centralSkewPoly σ G) (quotCoeff hσ hG_monic u j) * gen (centralSkewPoly σ G) ^ j =
      0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [htail j (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1), map_zero, zero_mul]
  conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hG_monic hG_irred u, ← Finset.sum_range_add_sum_Ico
    _ (show m + 1 ≤ Module.finrank F L * G.natDegree from hm), hz, add_zero]
private lemma quotCoeff_mul_right_monomial_add {u : SkewQuotRing σ G} {m t : ℕ}
    (hmt : m + t < Module.finrank F L * G.natDegree)
    (htail : ∀ i, m < i → quotCoeff hσ hG_monic u i = 0) (α : L) {i : ℕ} (hi : i ≤ m) :
    quotCoeff hσ hG_monic (u * (baseHom (centralSkewPoly σ G) α *
        gen (centralSkewPoly σ G) ^ t)) (i + t) = quotCoeff hσ hG_monic u i * (σ ^ i) α := by
  conv_lhs => rw [eq_sum_range_succ_of_tail_zero hσ hG_monic hG_irred (by omega) htail,
    Finset.sum_mul]
  rw [quotCoeff_sum hσ hG_monic]; refine (Finset.sum_eq_single i (fun j hj hne ↦ ?_) fun h ↦
    absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h).trans ?_
  · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [baseHom_mul_gen_pow_mul,
      quotCoeff_baseHom_mul_gen_pow hσ hG_monic hG_irred _ (by omega), ite_eq_right_iff]
    exact fun h ↦ absurd (by omega) hne
  · rw [baseHom_mul_gen_pow_mul, quotCoeff_baseHom_mul_gen_pow hσ hG_monic hG_irred _ (by omega)]
    simp only [↓reduceIte]
private lemma quotCoeff_left_monomial_mul_add {u : SkewQuotRing σ G} {m t : ℕ}
    (hmt : m + t < Module.finrank F L * G.natDegree)
    (htail : ∀ i, m < i → quotCoeff hσ hG_monic u i = 0) (α : L) {i : ℕ} (hi : i ≤ m) :
    quotCoeff hσ hG_monic ((baseHom (centralSkewPoly σ G) α *
        gen (centralSkewPoly σ G) ^ t) * u) (t + i) = α * (σ ^ t) (quotCoeff hσ hG_monic u i) := by
  conv_lhs => rw [eq_sum_range_succ_of_tail_zero hσ hG_monic hG_irred (by omega) htail,
    Finset.mul_sum]
  rw [quotCoeff_sum hσ hG_monic]; refine (Finset.sum_eq_single i (fun j hj hne ↦ ?_) fun h ↦
    absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h).trans ?_
  · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [baseHom_mul_gen_pow_mul,
      quotCoeff_baseHom_mul_gen_pow hσ hG_monic hG_irred _ (by omega), ite_eq_right_iff]
    exact fun h ↦ absurd (by omega) hne
  · rw [baseHom_mul_gen_pow_mul, quotCoeff_baseHom_mul_gen_pow hσ hG_monic hG_irred _ (by omega)]
    simp only [↓reduceIte]
private lemma eq_baseHom_of_quotCoeff_eq_zero {u : SkewQuotRing σ G}
    (h1 : ∀ i, 1 ≤ i → quotCoeff hσ hG_monic u i = 0) :
    u = baseHom (centralSkewPoly σ G) (quotCoeff hσ hG_monic u 0) := by
  have hu := eq_sum_range_succ_of_tail_zero hσ hG_monic hG_irred
    (Nat.mul_pos Module.finrank_pos (pos_natDeg hG_monic hG_irred)) h1
  rwa [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hu
end
end SkewQuotientHelpers

section LSSSkewStructure
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The identity element `1` always lies in `lssCode σ F_poly k γ`. -/
theorem one_mem_lssCode (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (γ : L) :
    (1 : SkewQuotRing σ F_poly) ∈ lssCode σ F_poly k γ := by
  rw [mem_lssCode_def]; refine ⟨1, 0, fun _ ↦ 0, ?_⟩
  simp only [IntermediateField.coe_one, IntermediateField.coe_zero, mul_zero, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero, C_one, map_one]

/-- Any monomial `α x^j` with `1 ≤ j < s * k` lies in `lssCode σ F_poly k γ`. -/
theorem baseHom_mul_gen_pow_mem_lssCode (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ)
    (γ α : L) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < F_poly.natDegree * k) :
    baseHom (centralSkewPoly σ F_poly) α * gen (centralSkewPoly σ F_poly) ^ j ∈
      lssCode σ F_poly k γ := by
  rw [mem_lssCode_def]; refine ⟨0, 0, fun i ↦ if i = j then α else 0, ?_⟩
  simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, zero_mul, zero_add, add_zero, map_sum,
    map_mul, map_pow, quotMk_C, quotMk_X]
  rw [Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hij, map_zero, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨hj1, hj2⟩) hnot)]; simp only [↓reduceIte]

private lemma gamma_mul_gen_pow_mem_lssCode (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ)
    (γ : L) : baseHom (centralSkewPoly σ F_poly) γ *
      gen (centralSkewPoly σ F_poly) ^ (F_poly.natDegree * k) ∈ lssCode σ F_poly k γ := by
  rw [mem_lssCode_def]; refine ⟨0, 1, fun _ ↦ 0, ?_⟩
  simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one, mul_one, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, map_mul, map_pow, quotMk_C, quotMk_X]
private lemma exists_not_mem_midSubfield [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) (hn_even : Even (Module.finrank F L)) :
    ∃ w : L, w ∉ midSubfield σ := by
  have hlt : Module.finrank F (midSubfield σ).toSubalgebra.toSubmodule < Module.finrank F L := by
    change Module.finrank F (midSubfield σ) < Module.finrank F L
    rw [finrank_midSubfield_left hσ hn_even]; have := Module.finrank_pos (R := F) (M := L); omega
  by_contra! hall; have htop : (midSubfield σ).toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_iff'.mpr hall; rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
private lemma eq_zero_of_mul_eq_gamma_midSubfield [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) (hn_even : Even (Module.finrank F L)) (γ : L) {c : L}
    (h : ∀ x : L, ∃ a : midSubfield σ, x * c = γ * (a : L)) : c = 0 := by
  by_cases hγ : γ = 0
  · obtain ⟨_, ha⟩ := h 1; rwa [hγ, zero_mul, one_mul] at ha
  · by_contra hc; obtain ⟨w, hw⟩ := exists_not_mem_midSubfield hσ hn_even
    obtain ⟨a, ha⟩ := h ((γ * w) * c⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hc, mul_one] at ha; exact hw (mul_left_cancel₀ hγ ha ▸ a.2)
private def midBaseHom (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) :
    midSubfield σ →+* SkewQuotRing σ F_poly :=
  (baseHom (centralSkewPoly σ F_poly)).comp (midSubfield σ).subtype
private lemma midBaseHom_injective [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) :
    Function.Injective (midBaseHom σ F_poly) :=
  (baseHom_injective (centralSkewPoly_isTwoSidedMonic hσ hF_monic)
    (centralSkewPoly_natDegree_pos σ hF_monic hF_irred)).comp Subtype.val_injective
private def skewLeftIdealiser {σ : L ≃ₐ[F] L} {G : Polynomial F}
    (S : AddSubgroup (SkewQuotRing σ G)) : Subring (SkewQuotRing σ G) :=
  { carrier := { u | ∀ a ∈ S, u * a ∈ S }, one_mem' := fun _ ha ↦ by rwa [one_mul],
    mul_mem' := fun hu hv a ha ↦ by rw [mul_assoc]; exact hu _ (hv a ha),
    zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact S.zero_mem,
    add_mem' := fun hu hv a ha ↦ by rw [add_mul]; exact S.add_mem (hu a ha) (hv a ha),
    neg_mem' := fun hu a ha ↦ by rw [neg_mul]; exact S.neg_mem (hu a ha) }
private def skewRightIdealiser {σ : L ≃ₐ[F] L} {G : Polynomial F}
    (S : AddSubgroup (SkewQuotRing σ G)) : Subring (SkewQuotRing σ G) :=
  { carrier := { u | ∀ a ∈ S, a * u ∈ S }, one_mem' := fun _ ha ↦ by rwa [mul_one],
    mul_mem' := fun hu hv a ha ↦ by rw [← mul_assoc]; exact hv _ (hu a ha),
    zero_mem' := fun _ _ ↦ by rw [mul_zero]; exact S.zero_mem,
    add_mem' := fun hu hv a ha ↦ by rw [mul_add]; exact S.add_mem (hu a ha) (hv a ha),
    neg_mem' := fun hu a ha ↦ by rw [mul_neg]; exact S.neg_mem (hu a ha) }
private def skewCentraliser {σ : L ≃ₐ[F] L} {G : Polynomial F}
    (S : AddSubgroup (SkewQuotRing σ G)) : Subring (SkewQuotRing σ G) :=
  { carrier := { z | ∀ a ∈ S, z * a = a * z }, one_mem' := fun _ _ ↦ by rw [one_mul, mul_one],
    mul_mem' := fun hz hw a ha ↦ by rw [mul_assoc, hw a ha, ← mul_assoc, hz a ha, mul_assoc],
    zero_mem' := fun _ _ ↦ by rw [zero_mul, mul_zero],
    add_mem' := fun hz hw a ha ↦ by rw [add_mul, mul_add, hz a ha, hw a ha],
    neg_mem' := fun hz a ha ↦ by rw [neg_mul, mul_neg, hz a ha] }
private lemma midBaseHom_range_le_skewLeftIdealiser (σ : L ≃ₐ[F] L) (F_poly : Polynomial F)
    (k : ℕ) (γ : L) : (midBaseHom σ F_poly).range ≤ skewLeftIdealiser (lssCode σ F_poly k γ) := by
  rintro _ ⟨c, rfl⟩ a ha; obtain ⟨a₀', a₀'', v, rfl⟩ := (mem_lssCode_def σ F_poly k γ a).mp ha
  rw [mem_lssCode_def]; refine ⟨c * a₀', c * a₀'', fun i ↦ (c : L) * v i, ?_⟩
  change baseHom (centralSkewPoly σ F_poly) (c : L) * quotMk _ _ = _; rw [← quotMk_C, ← map_mul]
  congr 1; simp only [IntermediateField.coe_mul, mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
  rw [mul_comm (c : L) γ]
private lemma midBaseHom_range_le_skewRightIdealiser (σ : L ≃ₐ[F] L) (F_poly : Polynomial F)
    (k : ℕ) (γ : L) : (midBaseHom σ F_poly).range ≤ skewRightIdealiser (lssCode σ F_poly k γ) := by
  rintro _ ⟨c, rfl⟩ a ha; obtain ⟨a₀', a₀'', v, rfl⟩ := (mem_lssCode_def σ F_poly k γ a).mp ha
  rw [mem_lssCode_def]; refine ⟨a₀' * c, a₀'' * ⟨(σ ^ (F_poly.natDegree * k)) (c : L),
      sigma_pow_mem_midSubfield σ _ c.2⟩, fun i ↦ v i * (σ ^ i) (c : L), ?_⟩
  change quotMk _ _ * baseHom (centralSkewPoly σ F_poly) (c : L) = _; rw [← quotMk_C, ← map_mul]
  congr 1; simp only [IntermediateField.coe_mul, add_mul, Finset.sum_mul, mul_assoc,
    skewRing_X_pow_mul_C, ← mul_assoc (C _), ← C_mul]
private lemma mul_pred_lt_finrank_mul {n s k : ℕ} (hk : k ≤ n / 2) (hsk : 2 ≤ s * k) :
    s * k + (s * k - 1) < n * s := by
  have h2k := Nat.mul_le_mul_left s (show 2 * k ≤ n by omega)
  rw [show s * (2 * k) = s * k + s * k by ring, mul_comm s n] at h2k; omega

section
variable [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
  (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
include hσ hF_monic hF_irred
private lemma skewCentraliser_lssCode_eq (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hsk : 2 ≤ F_poly.natDegree * k) (γ : L) :
    skewCentraliser (lssCode σ F_poly k γ) = (CenterSubalgebra σ F_poly).toSubring := by
  let f := centralSkewPoly σ F_poly; ext z
  refine ⟨fun hz ↦ ?_, fun hz a _ ↦
    (Subalgebra.mem_center_iff.mp (Subalgebra.mem_toSubring.mp hz) a).symm⟩
  have hgen : z * gen f = gen f * z := by
    rw [← pow_one (gen f), ← one_mul (gen f ^ 1), ← (baseHom f).map_one]
    exact hz _ (baseHom_mul_gen_pow_mem_lssCode σ F_poly k γ 1 le_rfl hsk)
  have hC : ∀ α : L, z * baseHom f α = baseHom f α * z := fun α ↦ by
    have hcomm : z * (baseHom f α * gen f) = (baseHom f α * gen f) * z := by
      rw [← pow_one (gen f)]; exact hz _ (baseHom_mul_gen_pow_mem_lssCode σ F_poly k γ α le_rfl hsk)
    exact (isUnit_gen_skewQuotRing σ hF0).mul_right_cancel
      (by rw [mul_assoc, hcomm, mul_assoc, ← hgen, ← mul_assoc])
  rw [Subalgebra.mem_toSubring, Subalgebra.mem_center_iff]; intro y
  rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred y, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((Commute.mul_right (hC _)
    (Commute.pow_right hgen i)).eq).symm
private lemma lssCode_mem_midBaseHom_range {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    {γ : L} {u : SkewQuotRing σ F_poly} (huS : u ∈ lssCode σ F_poly k γ)
    (h1 : quotCoeff hσ hF_monic u 1 = 0) (h2 : ∀ i, 2 ≤ i → quotCoeff hσ hF_monic u i = 0) :
    u ∈ (midBaseHom σ F_poly).range := by
  obtain ⟨hu0, _, _⟩ := (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk u).mp huS
  exact ⟨⟨_, hu0⟩, (eq_baseHom_of_quotCoeff_eq_zero hσ hF_monic hF_irred fun i hi ↦
    (eq_or_lt_of_le hi).elim (· ▸ h1) (h2 i)).symm⟩
private lemma skewIdealisers_lssCode_le_half (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ Module.finrank F L / 2)
    (hsk : 2 ≤ F_poly.natDegree * k) (γ : L) :
    skewLeftIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range ∧
      skewRightIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range := by
  have hk_lt : k < Module.finrank F L := by have := Module.finrank_pos (R := F) (M := L); omega
  have hmt := mul_pred_lt_finrank_mul hk hsk
  have h1k : 1 + (F_poly.natDegree * k - 1) = F_poly.natDegree * k := by omega
  let hm := mem_lssCode_iff hσ hF_monic hF_irred hk0 hk_lt (γ := γ)
  have hb : ∀ α, baseHom (centralSkewPoly σ F_poly) α * gen (centralSkewPoly σ F_poly) ^
      (F_poly.natDegree * k - 1) ∈ lssCode σ F_poly k γ :=
    fun α ↦ baseHom_mul_gen_pow_mem_lssCode σ F_poly k γ α (by omega) (by omega)
  refine ⟨le_antisymm ?_ (midBaseHom_range_le_skewLeftIdealiser σ F_poly k γ),
    le_antisymm ?_ (midBaseHom_range_le_skewRightIdealiser σ F_poly k γ)⟩
  · intro u hu; have huS : u ∈ lssCode σ F_poly k γ := by simpa using hu 1 (one_mem_lssCode ..)
    obtain ⟨_, _, hutail⟩ := (hm u).mp huS
    refine lssCode_mem_midBaseHom_range hσ hF_monic hF_irred hk0 hk_lt huS
      (eq_zero_of_mul_eq_gamma_midSubfield hσ hn_even γ fun x ↦ ?_) fun i hi ↦ ?_
    · obtain ⟨_, ⟨a, ha⟩, _⟩ := (hm _).mp (hu _ (hb (σ.symm x)))
      have hq := quotCoeff_mul_right_monomial_add hσ hF_monic hF_irred hmt hutail (σ.symm x)
        (i := 1) (by omega); rw [h1k, pow_one, AlgEquiv.apply_symm_apply,
        mul_comm (quotCoeff hσ hF_monic u 1) x] at hq; exact ⟨a, hq.symm.trans ha⟩
    · refine if him : i ≤ F_poly.natDegree * k then ?_ else hutail i (by omega)
      have h1 := ((hm _).mp (hu _ (hb 1))).2.2 (i + (F_poly.natDegree * k - 1)) (by omega)
      rwa [quotCoeff_mul_right_monomial_add hσ hF_monic hF_irred hmt hutail _ him,
        map_one, mul_one] at h1
  · intro u hu; have huS : u ∈ lssCode σ F_poly k γ := by simpa using hu 1 (one_mem_lssCode ..)
    obtain ⟨_, _, hutail⟩ := (hm u).mp huS
    refine lssCode_mem_midBaseHom_range hσ hF_monic hF_irred hk0 hk_lt huS ((map_eq_zero
      (σ ^ (F_poly.natDegree * k - 1))).mp <| eq_zero_of_mul_eq_gamma_midSubfield hσ hn_even γ
      fun x ↦ ?_) fun i hi ↦ ?_
    · obtain ⟨_, ⟨a, ha⟩, _⟩ := (hm _).mp (hu _ (hb x))
      have hq := quotCoeff_left_monomial_mul_add hσ hF_monic hF_irred hmt hutail x (i := 1)
        (by omega); rw [add_comm _ 1, h1k] at hq; exact ⟨a, hq.symm.trans ha⟩
    · refine if him : i ≤ F_poly.natDegree * k then ?_ else hutail i (by omega)
      have h1 := ((hm _).mp (hu _ (hb 1))).2.2 ((F_poly.natDegree * k - 1) + i) (by omega)
      rw [quotCoeff_left_monomial_mul_add hσ hF_monic hF_irred hmt hutail _ him, one_mul] at h1
      exact (map_eq_zero _).mp h1
private lemma skewIdealisers_lssCode_deg_one (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L / 2)
    (hsk : F_poly.natDegree * k = 1) {γ : L} (hγ : γ ≠ 0) :
    skewLeftIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range ∧
      skewRightIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range := by
  have hs1 : F_poly.natDegree = 1 := by nlinarith [pos_natDeg hF_monic hF_irred]
  have hn4 : 4 ≤ Module.finrank F L := by rcases hn_even with ⟨t, ht⟩; omega
  have hk_lt : k < Module.finrank F L := by omega
  have hmt : 1 + 1 < Module.finrank F L * F_poly.natDegree := by rw [hs1]; omega
  let hm := mem_lssCode_iff hσ hF_monic hF_irred hk0 hk_lt (γ := γ)
  refine ⟨le_antisymm ?_ (midBaseHom_range_le_skewLeftIdealiser σ F_poly k γ),
    le_antisymm ?_ (midBaseHom_range_le_skewRightIdealiser σ F_poly k γ)⟩ <;>
  · intro u hu; have huS : u ∈ lssCode σ F_poly k γ := by simpa using hu 1 (one_mem_lssCode ..)
    obtain ⟨_, _, hutail⟩ := (hm u).mp huS; rw [hsk] at hutail
    have htest := hu _ (gamma_mul_gen_pow_mem_lssCode σ F_poly k γ); rw [hsk] at htest
    have h2 := ((hm _).mp htest).2.2 2 (by omega)
    refine lssCode_mem_midBaseHom_range hσ hF_monic hF_irred hk0 hk_lt huS ?_ fun i hi ↦
      hutail i hi
    first
    | (rw [quotCoeff_mul_right_monomial_add hσ hF_monic hF_irred hmt hutail γ (i := 1) le_rfl,
        pow_one, mul_eq_zero] at h2; exact h2.resolve_right ((map_ne_zero σ).mpr hγ))
    | (rw [quotCoeff_left_monomial_mul_add hσ hF_monic hF_irred hmt hutail γ (i := 1) le_rfl,
        pow_one, mul_eq_zero, map_eq_zero] at h2; exact h2.resolve_left hγ)
private lemma skewIdealisers_lssCode_zero {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) :
    skewLeftIdealiser (lssCode σ F_poly k 0) = (midBaseHom σ F_poly).range ∧
      skewRightIdealiser (lssCode σ F_poly k 0) = (midBaseHom σ F_poly).range := by
  have hsk_lt : F_poly.natDegree * k < Module.finrank F L * F_poly.natDegree := by
    rw [mul_comm F_poly.natDegree k]; exact Nat.mul_lt_mul_of_pos_right hk
      (pos_natDeg hF_monic hF_irred)
  let hm := mem_lssCode_iff hσ hF_monic hF_irred hk0 hk (γ := 0)
  refine ⟨le_antisymm ?_ (midBaseHom_range_le_skewLeftIdealiser σ F_poly k 0),
    le_antisymm ?_ (midBaseHom_range_le_skewRightIdealiser σ F_poly k 0)⟩ <;>
  · intro u hu; obtain ⟨hu0, ⟨_, hsk0⟩, hutail⟩ :=
      (hm u).mp (by simpa using hu 1 (one_mem_lssCode ..)); rw [zero_mul] at hsk0
    have hstep : ∀ i, 1 ≤ i → i < F_poly.natDegree * k → (∀ j, i < j →
        quotCoeff hσ hF_monic u j = 0) → quotCoeff hσ hF_monic u i = 0 := fun i _ hilt ih ↦ by
      obtain ⟨_, ⟨_, hmul⟩, _⟩ := (hm _).mp (hu _ (baseHom_mul_gen_pow_mem_lssCode σ F_poly k 0 1
        (j := F_poly.natDegree * k - i) (by omega) (by omega)))
      rw [zero_mul] at hmul
      first
      | (have hq := quotCoeff_mul_right_monomial_add hσ hF_monic hF_irred
           (by rw [Nat.add_sub_cancel' hilt.le]; exact hsk_lt) ih (1 : L) le_rfl
         rw [Nat.add_sub_cancel' hilt.le, map_one (σ ^ i), mul_one] at hq
         exact hq.symm.trans hmul)
      | (have hq := quotCoeff_left_monomial_mul_add hσ hF_monic hF_irred
           (by rw [Nat.add_sub_cancel' hilt.le]; exact hsk_lt) ih (1 : L) le_rfl
         rw [Nat.sub_add_cancel hilt.le, one_mul] at hq; exact (map_eq_zero _).mp (hq.symm.trans
           hmul))
    have hdown : ∀ d i, F_poly.natDegree * k - d ≤ i → 1 ≤ i → quotCoeff hσ hF_monic u i = 0 := by
      intro d; induction d with
      | zero => intro i hi _; rcases eq_or_lt_of_le (by simpa using hi) with rfl | hgt
                exacts [hsk0, hutail i hgt]
      | succ d ih => exact fun i hi hi1 ↦ (if hid : F_poly.natDegree * k - d ≤ i then ih i hid hi1
          else hstep i hi1 (by omega) fun j hj ↦ ih j (by omega) (by omega))
    exact ⟨⟨_, hu0⟩, (eq_baseHom_of_quotCoeff_eq_zero hσ hF_monic hF_irred fun i hi ↦
      hdown (F_poly.natDegree * k) i (by simp) hi).symm⟩
private lemma midBaseHom_range_inf_center_eq : (midBaseHom σ F_poly).range ⊓
    (CenterSubalgebra σ F_poly).toSubring = (algebraMap F (SkewQuotRing σ F_poly)).range := by
  have hpos := Nat.mul_pos (Module.finrank_pos (R := F) (M := L)) (pos_natDeg hF_monic hF_irred)
  ext z; simp only [Subring.mem_inf, RingHom.mem_range, Subalgebra.mem_toSubring]; constructor
  · rintro ⟨⟨c, rfl⟩, hz⟩
    obtain ⟨r, hr⟩ := ((mem_centerSubalgebra_iff hσ hF_monic hF_irred _).mp hz 0).1
    have hc0 : quotCoeff hσ hF_monic (midBaseHom σ F_poly c) 0 = (c : L) := by
      change quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) (c : L)) 0 = (c : L)
      rw [← mul_one (baseHom (centralSkewPoly σ F_poly) (c : L)), ← pow_zero (gen _),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hpos 0]; simp only [↓reduceIte]
    rw [hc0] at hr; exact ⟨r, by rw [algebraMap_skewQuotRing_eq, hr]; rfl⟩
  · rintro ⟨r, rfl⟩; exact ⟨⟨algebraMap F (midSubfield σ) r, by
      rw [algebraMap_skewQuotRing_eq]; rfl⟩, Subalgebra.algebraMap_mem _ r⟩
end
end LSSSkewStructure

section MatrixTransportAndMain
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

section IdealiserImages
variable {σ : L ≃ₐ[F] L} {F_poly : Polynomial F} {K : Type*} [Field K] {n : ℕ}
  (M : SkewQuotRing σ F_poly ≃+* Matrix (Fin n) (Fin n) K)
  (S : AddSubgroup (SkewQuotRing σ F_poly)) (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
  (hC : (C : Set _) = M '' (S : Set _))
include hC
private lemma mem_iff_symm_mem_of_image (X : Matrix (Fin n) (Fin n) K) : X ∈ C ↔ M.symm X ∈ S := by
  change X ∈ (C : Set _) ↔ _; rw [hC]; exact ⟨fun ⟨y, hy, hyX⟩ ↦ by
    rw [← hyX, M.symm_apply_apply]; exact hy, fun h ↦ ⟨M.symm X, h, M.apply_symm_apply X⟩⟩
private lemma mem_leftIdealiser_image_iff (A : Matrix (Fin n) (Fin n) K) :
    A ∈ leftIdealiser C ↔ M.symm A ∈ skewLeftIdealiser S := by
  have hm := mem_iff_symm_mem_of_image M S C hC; rw [mem_leftIdealiser_iff]
  refine ⟨fun h a ha ↦ ?_, fun h X hX ↦ (hm _).mpr (by rw [map_mul]; exact h _ ((hm _).mp hX))⟩
  have h1 := (hm _).mp (h (M a) ((hm _).mpr (by rw [M.symm_apply_apply]; exact ha)))
  rwa [map_mul, M.symm_apply_apply] at h1
private lemma mem_rightIdealiser_image_iff (B : Matrix (Fin n) (Fin n) K) :
    B ∈ rightIdealiser C ↔ M.symm B ∈ skewRightIdealiser S := by
  have hm := mem_iff_symm_mem_of_image M S C hC; rw [mem_rightIdealiser_iff]
  refine ⟨fun h a ha ↦ ?_, fun h X hX ↦ (hm _).mpr (by rw [map_mul]; exact h _ ((hm _).mp hX))⟩
  have h1 := (hm _).mp (h (M a) ((hm _).mpr (by rw [M.symm_apply_apply]; exact ha)))
  rwa [map_mul, M.symm_apply_apply] at h1
private lemma mem_centraliser_image_iff (A : Matrix (Fin n) (Fin n) K) :
    A ∈ centraliser C ↔ M.symm A ∈ skewCentraliser S := by
  have hm := mem_iff_symm_mem_of_image M S C hC; rw [mem_centraliser_iff]
  refine ⟨fun h a ha ↦ M.injective ?_, fun h X hX ↦ ?_⟩
  · rw [map_mul, map_mul, M.apply_symm_apply]
    exact h (M a) ((hm _).mpr (by rw [M.symm_apply_apply]; exact ha))
  · rw [← M.apply_symm_apply A, ← M.apply_symm_apply X, ← M.map_mul, ← M.map_mul,
      h _ ((hm _).mp hX)]
end IdealiserImages

private noncomputable def ringEquivOfMemEquiv {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (S₁ : Subring R₁) (S₂ : Subring R₂)
    (h : ∀ x : R₂, x ∈ S₂ ↔ e.symm x ∈ S₁) : S₂ ≃+* S₁ :=
  ⟨⟨fun x ↦ ⟨e.symm x.1, (h x.1).mp x.2⟩,
    fun y ↦ ⟨e y.1, (h (e y.1)).mpr (by rw [e.symm_apply_apply]; exact y.2)⟩,
    fun x ↦ Subtype.ext (e.apply_symm_apply x.1), fun y ↦ Subtype.ext (e.symm_apply_apply y.1)⟩,
   fun _ _ ↦ Subtype.ext (e.symm.map_mul _ _), fun _ _ ↦ Subtype.ext (e.symm.map_add _ _)⟩
private noncomputable def ringEquivRange {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hφ : Function.Injective φ) : R ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
  ⟨fun _ _ h ↦ hφ (Subtype.ext_iff.mp h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

variable [Finite L]
private lemma natCard_midSubfield [Fintype F] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hn_even : Even (Module.finrank F L)) :
    Nat.card (midSubfield σ) = Fintype.card F ^ (Module.finrank F L / 2) := by
  have _ := Fintype.ofFinite L; have _ : Finite (midSubfield σ) := Subtype.finite
  let _ := Fintype.ofFinite (midSubfield σ); rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := midSubfield σ), finrank_midSubfield_left hσ hn_even]
private lemma skewIdealisers_lssCode_gt_half [Finite F] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 1 ≤ k) (hk : k < Module.finrank F L)
    (hle : ¬ k ≤ Module.finrank F L / 2) {γ : L} (hγ : γ ≠ 0) :
    skewLeftIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range ∧
      skewRightIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; have _ := finite_skewQuotRing hσ hF_monic
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RF⟩ := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  let Mat := Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
    (CenterSubalgebra σ F_poly)
  let M := M_RF.toRingEquiv; let C_add := (lssCode σ F_poly k γ).map M_RF.toAddMonoidHom
  have hC_coe : (C_add : Set _) = M '' (lssCode σ F_poly k γ : Set _) := by ext X; simp [C_add, M]
  have hL := mem_leftIdealiser_image_iff M (lssCode σ F_poly k γ) C_add hC_coe
  have hR := mem_rightIdealiser_image_iff M (lssCode σ F_poly k γ) C_add hC_coe
  let k' := Module.finrank F L - k; have hk'_pos : 0 < k' := by omega
  have hk'_lt_half : k' < Module.finrank F L / 2 := by rcases hn_even with ⟨t, ht⟩; omega
  have hF_hm := reciprocalPoly_monic hF0; have hF_hi := reciprocalPoly_irreducible hF_irred hF0
  let γ' := (σ ^ (F_poly.natDegree * k)) γ
  let S_hat := lssCode σ (reciprocalPoly F_poly) k' γ'
  let M_hat := M_RFhat.toRingEquiv; let C_hat := S_hat.map M_hat.toAddMonoidHom
  have hChat_coe : (C_hat : Set _) = M_hat '' (S_hat : Set _) := by ext X; simp [C_hat]
  obtain ⟨hL_hat, hR_hat⟩ := if h1 : (reciprocalPoly F_poly).natDegree * k' < 2 then
      skewIdealisers_lssCode_deg_one hσ hF_hm hF_hi hn_even hk'_pos hk'_lt_half
        (by have := pos_natDeg hF_hm hF_hi; nlinarith) ((map_ne_zero _).mpr hγ)
    else skewIdealisers_lssCode_le_half hσ hF_hm hF_hi hn_even hk'_pos hk'_lt_half.le (by omega) γ'
  have heq_dual : IsCodeEquiv (dualAddSubgroup C_add : Set Mat) (C_hat : Set Mat) := by
    rw [coe_dualAddSubgroup, hC_coe, hChat_coe]
    exact isCodeEquiv_dualCode_lssCode hσ hF_monic hF_irred hF0 hn_even hk0 hk hγ M_RF M_RFhat
  have e_mid := (ringEquivRange (midBaseHom σ (reciprocalPoly F_poly))
    (midBaseHom_injective hσ hF_hm hF_hi)).symm
  have hcard_L_eq : Nat.card (leftIdealiser C_add) = Nat.card (midSubfield σ) := by
    rw [← natCard_leftIdealiser_dualAddSubgroup C_add, card_leftIdealiser_eq_of_isCodeEquiv
      heq_dual]; exact Nat.card_congr ((ringEquivOfMemEquiv M_hat _ _ fun A ↦ by
        rw [mem_leftIdealiser_image_iff M_hat S_hat C_hat hChat_coe, hL_hat]).trans e_mid).toEquiv
  have hcard_R_eq : Nat.card (rightIdealiser C_add) = Nat.card (midSubfield σ) := by
    rw [← natCard_rightIdealiser_dualAddSubgroup C_add, card_rightIdealiser_eq_of_isCodeEquiv
      heq_dual]; exact Nat.card_congr ((ringEquivOfMemEquiv M_hat _ _ fun B ↦ by
        rw [mem_rightIdealiser_image_iff M_hat S_hat C_hat hChat_coe, hR_hat]).trans e_mid).toEquiv
  let f_mid : midSubfield σ → Mat := fun c ↦ M (midBaseHom σ F_poly c)
  have hf_inj : Function.Injective f_mid :=
    M.injective.comp (midBaseHom_injective hσ hF_monic hF_irred)
  have hmid_card : (f_mid '' Set.univ).ncard = Nat.card (midSubfield σ) := by
    have _ : Finite (midSubfield σ) := Subtype.finite; let _ := Fintype.ofFinite (midSubfield σ)
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  have eq_ideal : ∀ (S_I : Set Mat), (∀ c, f_mid c ∈ S_I) →
      S_I.ncard = Nat.card (midSubfield σ) →
      ∀ x, M x ∈ S_I ↔ x ∈ (midBaseHom σ F_poly).range := fun S_I hsub hcard x ↦ by
    have hsub' : f_mid '' Set.univ ⊆ S_I := by rintro _ ⟨c, _, rfl⟩; exact hsub c
    rw [← Set.eq_of_subset_of_ncard_le hsub' (by rw [hcard, hmid_card]) (Set.toFinite _)]
    exact ⟨fun ⟨c, _, hc⟩ ↦ M.injective hc ▸ ⟨c, rfl⟩, fun ⟨c, hc⟩ ↦ ⟨c, trivial, hc ▸ rfl⟩⟩
  refine ⟨SetLike.ext fun x ↦ ?_, SetLike.ext fun x ↦ ?_⟩
  · have hx := (hL (M x)).symm; rw [M.symm_apply_apply] at hx
    refine hx.trans (eq_ideal (leftIdealiser C_add : Set Mat) (fun c ↦ ?_)
      (by rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; exact hcard_L_eq) x)
    change M (midBaseHom σ F_poly c) ∈ leftIdealiser C_add
    rw [hL, M.symm_apply_apply]; exact midBaseHom_range_le_skewLeftIdealiser σ F_poly k γ ⟨c, rfl⟩
  · have hx := (hR (M x)).symm; rw [M.symm_apply_apply] at hx
    refine hx.trans (eq_ideal (rightIdealiser C_add : Set Mat) (fun c ↦ ?_)
      (by rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; exact hcard_R_eq) x)
    change M (midBaseHom σ F_poly c) ∈ rightIdealiser C_add
    rw [hR, M.symm_apply_apply]; exact midBaseHom_range_le_skewRightIdealiser σ F_poly k γ ⟨c, rfl⟩

/-- The identity matrix lies in `M_RF '' lssCode σ F_poly k γ`. -/
theorem one_mem_map_lssCode {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (k : ℕ) (γ : L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)) ∈ (lssCode σ F_poly k γ).map M_RF.toAddMonoidHom :=
  ⟨1, one_mem_lssCode σ F_poly k γ, map_one M_RF⟩

/-- **Theorem 5.19 (`th:parametersextensiontrombetti2`)**:
For even $n = [L : F]$, $1 \le k < n$, $3 \le s k$, and arbitrary $\gamma \in L$, every code
$C' \le M_n(E_F)$ containing $1$ and equivalent to $M_{R_F}(D_{n,s,k}(\gamma, F))$ satisfies
$\mathcal{I}_\ell(C') \cong \mathbb{F}_{q^{n/2}}$, $\mathcal{I}_r(C') \cong \mathbb{F}_{q^{n/2}}$,
$\mathrm{Cen}(C') \cong \mathbb{F}_{q^s}$, and $Z(C') \cong \mathbb{F}_q$. -/
theorem lssCode_nuclearParameters [Fintype F] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 1 ≤ k) (hk : k < Module.finrank F L)
    (hsk : 3 ≤ F_poly.natDegree * k) (γ : L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)))
    (hC' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      IsCodeEquiv (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) (C' : Set _))
    (h1 : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C') :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    (IsField (leftIdealiser C') ∧ Nonempty (leftIdealiser C' ≃+* midSubfield σ) ∧
      Nat.card (leftIdealiser C') = Fintype.card F ^ (Module.finrank F L / 2)) ∧
    (IsField (rightIdealiser C') ∧ Nonempty (rightIdealiser C' ≃+* midSubfield σ) ∧
      Nat.card (rightIdealiser C') = Fintype.card F ^ (Module.finrank F L / 2)) ∧
    (IsField (centraliser C') ∧ Nonempty (centraliser C' ≃+* CenterSubalgebra σ F_poly) ∧
      Nat.card (centraliser C') = Fintype.card F ^ F_poly.natDegree) ∧
    (IsField (codeCentre C') ∧ Nonempty (codeCentre C' ≃+* F) ∧
      Nat.card (codeCentre C') = Fintype.card F) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; have _ : Finite F := Finite.of_fintype F
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let C_add := (lssCode σ F_poly k γ).map M_RF.toAddMonoidHom; let M := M_RF.toRingEquiv
  have hC_coe : (C_add : Set _) = M '' (lssCode σ F_poly k γ : Set _) := by ext X; simp [C_add, M]
  have heqv : IsCodeEquiv (SetLike.coe C_add) (SetLike.coe C') := by rw [hC_coe]; exact hC'
  have h1_add := one_mem_map_lssCode hσ hF_monic hF_irred k γ M_RF
  obtain ⟨hL_eq, hR_eq⟩ : skewLeftIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range ∧
      skewRightIdealiser (lssCode σ F_poly k γ) = (midBaseHom σ F_poly).range := by
    by_cases hle : k ≤ Module.finrank F L / 2
    · exact skewIdealisers_lssCode_le_half hσ hF_monic hF_irred hn_even hk0 hle (by omega) γ
    · by_cases hγ : γ = 0
      · subst hγ; exact skewIdealisers_lssCode_zero hσ hF_monic hF_irred hk0 hk
      · exact skewIdealisers_lssCode_gt_half hσ hF_monic hF_irred hF0 hn_even hk0 hk hle hγ
  have hL_mem := fun A ↦ (mem_leftIdealiser_image_iff M _ C_add hC_coe A).trans (by rw [hL_eq])
  have hCen_mem := fun A ↦ (mem_centraliser_image_iff M _ C_add hC_coe A).trans
    (by rw [skewCentraliser_lssCode_eq hσ hF_monic hF_irred hF0 (by omega) γ])
  have e_mid := (ringEquivRange (midBaseHom σ F_poly)
    (midBaseHom_injective hσ hF_monic hF_irred)).symm
  let e_sub : (CenterSubalgebra σ F_poly).toSubring ≃+* CenterSubalgebra σ F_poly :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have eL := (leftIdealiserRingEquivOfIsCodeEquiv heqv).symm.trans
    ((ringEquivOfMemEquiv M _ _ hL_mem).trans e_mid)
  have eR := (rightIdealiserRingEquivOfIsCodeEquiv heqv).symm.trans ((ringEquivOfMemEquiv M _ _
    fun B ↦ (mem_rightIdealiser_image_iff M _ C_add hC_coe B).trans (by rw [hR_eq])).trans e_mid)
  have eCen := (centraliserRingEquivOfIsCodeEquiv heqv h1_add h1).symm.trans
    ((ringEquivOfMemEquiv M _ _ hCen_mem).trans e_sub)
  have eZ := (codeCentreRingEquivOfIsCodeEquiv heqv h1_add h1).symm.trans ((ringEquivOfMemEquiv M
    _ _ fun A ↦ by rw [mem_codeCentre_iff, hL_mem, hCen_mem,
      ← midBaseHom_range_inf_center_eq hσ hF_monic hF_irred]; rfl).trans
    (ringEquivRange (algebraMap F (SkewQuotRing σ F_poly)) (RingHom.injective _)).symm)
  have hcard_Z : Nat.card (CenterSubalgebra σ F_poly) = Fintype.card F ^ F_poly.natDegree := by
    have _ := finite_skewQuotRing hσ hF_monic; have _ : Finite (CenterSubalgebra σ F_poly) :=
      Subtype.finite; let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
    rw [Nat.card_eq_fintype_card, card_centerSubalgebra hσ hF_monic hF_irred]
  refine ⟨⟨eL.isField (Field.toIsField _), ⟨eL⟩, (Nat.card_congr eL.toEquiv).trans
      (natCard_midSubfield hσ hn_even)⟩, ⟨eR.isField (Field.toIsField _), ⟨eR⟩,
      (Nat.card_congr eR.toEquiv).trans (natCard_midSubfield hσ hn_even)⟩,
    ⟨eCen.isField (Field.toIsField _), ⟨eCen⟩, (Nat.card_congr eCen.toEquiv).trans hcard_Z⟩,
    ⟨eZ.isField (Field.toIsField _), ⟨eZ⟩, (Nat.card_congr eZ.toEquiv).trans
      Nat.card_eq_fintype_card⟩⟩

/-- **Theorem 5.17 (`th:parametersextensiontrombetti`)**:
For even $n = [L : F]$, $1 \le k \le n / 2$, $3 \le s k$, and arbitrary $\gamma \in L$, every code
$C' \le M_n(E_F)$ containing $1$ and equivalent to $M_{R_F}(D_{n,s,k}(\gamma, F))$ satisfies
$\mathcal{I}_\ell(C') \cong \mathbb{F}_{q^{n/2}}$, $\mathcal{I}_r(C') \cong \mathbb{F}_{q^{n/2}}$,
$\mathrm{Cen}(C') \cong \mathbb{F}_{q^s}$, and $Z(C') \cong \mathbb{F}_q$. -/
theorem lssCode_nuclearParameters_le_half [Fintype F] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ Module.finrank F L / 2)
    (hsk : 3 ≤ F_poly.natDegree * k) (γ : L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)))
    (hC' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      IsCodeEquiv (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) (C' : Set _))
    (h1 : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C') :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    (IsField (leftIdealiser C') ∧ Nonempty (leftIdealiser C' ≃+* midSubfield σ) ∧
      Nat.card (leftIdealiser C') = Fintype.card F ^ (Module.finrank F L / 2)) ∧
    (IsField (rightIdealiser C') ∧ Nonempty (rightIdealiser C' ≃+* midSubfield σ) ∧
      Nat.card (rightIdealiser C') = Fintype.card F ^ (Module.finrank F L / 2)) ∧
    (IsField (centraliser C') ∧ Nonempty (centraliser C' ≃+* CenterSubalgebra σ F_poly) ∧
      Nat.card (centraliser C') = Fintype.card F ^ F_poly.natDegree) ∧
    (IsField (codeCentre C') ∧ Nonempty (codeCentre C' ≃+* F) ∧
      Nat.card (codeCentre C') = Fintype.card F) :=
  lssCode_nuclearParameters hσ hF_monic hF_irred hF0 hn_even hk0
    (by have := Module.finrank_pos (R := F) (M := L); omega) hsk γ M_RF C' hC' h1

/-- Exact nuclear parameters tuple of any code `C'` containing `1` and equivalent to
`M_RF '' lssCode σ F_poly k γ` when `γ ≠ 0`. -/
theorem nuclearParameters_lssCode [Fintype F] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 1 ≤ k) (hk : k < Module.finrank F L)
    (hsk : 3 ≤ F_poly.natDegree * k) {γ : L} (hγ : γ ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)))
    (hC' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      IsCodeEquiv (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) (C' : Set _))
    (h1 : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C') :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    nuclearParameters C' = (Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k),
      Fintype.card F ^ (Module.finrank F L / 2), Fintype.card F ^ (Module.finrank F L / 2),
      Fintype.card F ^ F_poly.natDegree, Fintype.card F) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  obtain ⟨hL, hR, hCen, hZ⟩ :=
    lssCode_nuclearParameters hσ hF_monic hF_irred hF0 hn_even hk0 hk hsk γ M_RF C' hC' h1
  have hcardC' : Nat.card C' = Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) := by
    rw [← SetLike.coe_sort_coe C', Nat.card_coe_set_eq, ← ncard_eq_of_isCodeEquiv hC',
      ncard_lssCode_image hσ hF_monic hF_irred M_RF hn_even hk0 hk hγ]
  exact Prod.ext hcardC' (Prod.ext hL.2.2 (Prod.ext hR.2.2 (Prod.ext hCen.2.2 hZ.2.2)))
end MatrixTransportAndMain

section NonVacuity
private lemma zpowers_frobenius_eq_top (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Finite L]
    [Algebra (ZMod p) L] :
    Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) = ⊤ := by
  refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (fun _ _ ↦ trivial) ?_
    (Set.toFinite _))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, SetLike.coe_sort_coe,
    Nat.card_zpowers, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Nat.card_congr Subgroup.topEquiv.toEquiv, IsGalois.card_aut_eq_finrank]

/-- Unconditional non-vacuity witness for `lssCode_nuclearParameters` and
`nuclearParameters_lssCode` at `q = 3, n = 4, s = 3, k = 3` (`n / 2 < k < n`, `γ ≠ 0`). -/
theorem nonvacuity_lssCode_nuclearParameters :
    let F := ZMod 3; let L := GaloisField 3 4
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
    let F_poly : Polynomial F := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2
    ∃ (hσ : Subgroup.zpowers σ = ⊤) (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly),
      F_poly.coeff 0 ≠ 0 ∧ Even (Module.finrank F L) ∧ 3 ≤ F_poly.natDegree * 3 ∧
      (have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
       let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
       ∃ M_RF : SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix
           (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly),
         let C_add := (lssCode σ F_poly 3 (1 : L)).map M_RF.toAddMonoidHom
         IsField (leftIdealiser C_add) ∧ IsField (rightIdealiser C_add) ∧
           IsField (centraliser C_add) ∧ IsField (codeCentre C_add) ∧
           nuclearParameters C_add = (3 ^ 36, 9, 9, 27, 3)) := by
  intro F L σ F_poly; have hσ : Subgroup.zpowers σ = ⊤ := zpowers_frobenius_eq_top 3 L
  have hlt : (Polynomial.X ^ 2 + 2 : Polynomial F).natDegree <
      (Polynomial.X ^ 3 : Polynomial F).natDegree := by
    rw [show (2 : Polynomial F) = Polynomial.C 2 from rfl, Polynomial.natDegree_X_pow_add_C,
      Polynomial.natDegree_X_pow]; decide
  have hF_monic : F_poly.Monic := by dsimp [F_poly]; rw [add_assoc]; exact
    (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hlt)
  have hF_deg : F_poly.natDegree = 3 := by dsimp [F_poly]; rw [add_assoc]; exact
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow 3)
  have hF_irred : Irreducible F_poly := by
    rw [hF_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx; rw [Polynomial.mem_roots hF_monic.ne_zero, Polynomial.IsRoot.def] at hx
    simp only [F_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hx; fin_cases x <;> revert hx <;> decide
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [show F_poly.coeff 0 = 2 by
    simp [F_poly, show (2 : Polynomial F) = Polynomial.C 2 from rfl]]; decide
  have hn4 : Module.finrank F L = 4 := GaloisField.finrank 3 (by decide)
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  obtain ⟨M_RF⟩ := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  let C_add := (lssCode σ F_poly 3 (1 : L)).map M_RF.toAddMonoidHom
  have hC_coe : (C_add : Set _) = M_RF '' (lssCode σ F_poly 3 (1 : L) : Set _) := by
    ext X; simp [C_add]
  have h1 := one_mem_map_lssCode hσ hF_monic hF_irred 3 (1 : L) M_RF
  have hsk : 3 ≤ F_poly.natDegree * 3 := by rw [hF_deg]; decide
  obtain ⟨hL, hR, hCen, hZ⟩ := lssCode_nuclearParameters hσ hF_monic hF_irred hF0 ⟨2, by omega⟩
    (by decide : 1 ≤ 3) (by omega) hsk (1 : L) M_RF C_add (hC_coe ▸ isCodeEquiv_refl _) h1
  have hnp := nuclearParameters_lssCode hσ hF_monic hF_irred hF0 ⟨2, by omega⟩
    (by decide : 1 ≤ 3) (by omega) hsk one_ne_zero M_RF C_add (hC_coe ▸ isCodeEquiv_refl _) h1
  refine ⟨hσ, hF_monic, hF_irred, hF0, ⟨2, by omega⟩, hsk, M_RF, hL.1, hR.1, hCen.1, hZ.1,
    hnp.trans ?_⟩; rw [hn4, hF_deg, ZMod.card 3]; norm_num
end NonVacuity

end Papers.arxiv_2511_05084
