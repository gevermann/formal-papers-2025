module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22651.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LittleWedderburn

/-!
# Factorization in Principal Ideal Quaternion Orders

Formalization of Section 2 (`\label{fact}`) of Adriana Cardoso and António Machiavelo,
*The Dedekind–Hasse Criterion in Quaternion Algebras* (`arXiv:2506.22651`, lines 206–289):

* `IsLeftAssociate` and `IsRightAssociate`: left and right associate relations in a quaternion
  order `H`, with equivalence properties, norm invariance, and conjugation (`starOrder`) duality.
* `exists_unique_right_divisor_of_dvd_natNorm` and `exists_unique_left_divisor_of_dvd_natNorm`:
  arithmetic proof of Pall's divisor theorem (`Theorem 1`, `\label{divisor}`): in a left (resp.
  right) PID order `H`, any primitive element `θ` whose reduced norm is divisible by `m : ℕ` admits
  a right (resp. left) divisor of norm `m`, unique up to left (resp. right) associates.
* `isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing`: in a PID order `H`, an element
  `π` is a prime quaternion if and only if `natNorm hH π` is a rational prime.
* `exists_prime_factorization_of_prim_of_isPrincipalIdealRing`, `UnitMigrated`, and
  `unit_migration_of_prime_factorization`: prime quaternion factorization of primitive elements
  modeled on any prime factorization of their reduced norm, and uniqueness up to unit-migration
  (`Theorem 2`, `\label{Fact_thm}`).
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section Helpers

variable {a b : ℚ}

private theorem intCast_commutes {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (n : ℤ) (x : H) :
    (n : H) * x = x * (n : H) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_intCast_order, ← QuaternionAlgebra.coe_intCast]
  exact QuaternionAlgebra.coe_commutes (n : ℚ) (x : ℍ[ℚ,-a,-b])

private theorem natCast_commutes {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (n : ℕ) (x : H) :
    (n : H) * x = x * (n : H) := by
  simpa using intCast_commutes (n : ℤ) x

private theorem natNorm_natCast (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (n : ℕ) :
    natNorm hH (n : H) = n ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_natNorm ha hb hH, intNorm_natCast, Nat.cast_pow]

private theorem natNorm_starOrder (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (α : H) :
    natNorm hH (starOrder hH α) = natNorm hH α := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_natNorm ha hb hH, coe_natNorm ha hb hH, intNorm_starOrder]

private theorem self_add_starOrder_mem_range_intCast {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) (x : H) :
    ∃ t : ℤ, x + starOrder hH x = (t : H) := by
  obtain ⟨t, ht⟩ := reducedTrace_mem_range_int hH x.2
  refine ⟨t, Subtype.ext ?_⟩
  rw [Subalgebra.coe_add, coe_starOrder, QuaternionAlgebra.self_add_star_eq_reducedTrace,
    ← ht, coe_intCast_order, QuaternionAlgebra.coe_intCast]

private def starOrderUnit {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (u : Hˣ) : Hˣ where
  val := starOrder hH u
  inv := starOrder hH (↑u⁻¹ : H)
  val_inv := by
    rw [← starOrder_mul, Units.inv_mul]
    exact starOrder_intCast hH 1
  inv_val := by
    rw [← starOrder_mul, Units.mul_inv]
    exact starOrder_intCast hH 1

@[simp]
private theorem coe_starOrderUnit {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (u : Hˣ) :
    (starOrderUnit hH u : H) = starOrder hH u :=
  rfl

/-- Quaternion conjugation `starOrder` preserves primitivity in an order `H`. -/
@[grind =]
theorem isPrimitive_starOrder_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {α : H} :
    IsPrimitive (starOrder hH α) ↔ IsPrimitive α := by
  have hdir : ∀ β : H, IsPrimitive β → IsPrimitive (starOrder hH β) := by
    intro β hβ n hn1 hn2 ⟨q, hq⟩
    refine hβ n hn1 hn2 ⟨starOrder hH q, ?_⟩
    have h1 := congrArg (starOrder hH) hq
    rw [starOrder_starOrder, starOrder_mul, starOrder_intCast, ← intCast_commutes] at h1
    exact h1
  exact ⟨fun h ↦ by simpa [starOrder_starOrder] using hdir (starOrder hH α) h, hdir α⟩

end Helpers

section Associates

variable {a b : ℚ}

/-- Two elements `γ, δ` of a quaternion order `H` are **left associates** if `γ = u * δ` for some
unit `u : Hˣ`. -/
def IsLeftAssociate {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ δ : H) : Prop :=
  ∃ u : Hˣ, γ = (u : H) * δ

/-- Definitional formula for `IsLeftAssociate`. -/
lemma isLeftAssociate_def {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ δ : H) :
    IsLeftAssociate γ δ = ∃ u : Hˣ, γ = (u : H) * δ :=
  rfl

/-- Unfolding characterization of `IsLeftAssociate`. -/
@[simp, grind =]
theorem isLeftAssociate_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ : H} :
    IsLeftAssociate γ δ ↔ ∃ u : Hˣ, γ = (u : H) * δ :=
  Iff.rfl

/-- Two elements `γ, δ` of a quaternion order `H` are **right associates** if `γ = δ * u` for some
unit `u : Hˣ`. -/
def IsRightAssociate {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ δ : H) : Prop :=
  ∃ u : Hˣ, γ = δ * (u : H)

/-- Definitional formula for `IsRightAssociate`. -/
lemma isRightAssociate_def {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ δ : H) :
    IsRightAssociate γ δ = ∃ u : Hˣ, γ = δ * (u : H) :=
  rfl

/-- Unfolding characterization of `IsRightAssociate`. -/
@[simp, grind =]
theorem isRightAssociate_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ : H} :
    IsRightAssociate γ δ ↔ ∃ u : Hˣ, γ = δ * (u : H) :=
  Iff.rfl

/-- `IsLeftAssociate` is reflexive. -/
theorem IsLeftAssociate.refl {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ : H) :
    IsLeftAssociate γ γ :=
  ⟨1, by simp⟩

/-- `IsRightAssociate` is reflexive. -/
theorem IsRightAssociate.refl {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (γ : H) :
    IsRightAssociate γ γ :=
  ⟨1, by simp⟩

/-- `IsLeftAssociate` is symmetric. -/
theorem IsLeftAssociate.symm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ : H}
    (h : IsLeftAssociate γ δ) : IsLeftAssociate δ γ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by simp [← mul_assoc]⟩

/-- `IsRightAssociate` is symmetric. -/
theorem IsRightAssociate.symm {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ : H}
    (h : IsRightAssociate γ δ) : IsRightAssociate δ γ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by simp [mul_assoc]⟩

/-- `IsLeftAssociate` is transitive. -/
theorem IsLeftAssociate.trans {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ ε : H}
    (h₁ : IsLeftAssociate γ δ) (h₂ : IsLeftAssociate δ ε) : IsLeftAssociate γ ε := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, rfl⟩ := h₂
  exact ⟨u * v, by simp [mul_assoc]⟩

/-- `IsRightAssociate` is transitive. -/
theorem IsRightAssociate.trans {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {γ δ ε : H}
    (h₁ : IsRightAssociate γ δ) (h₂ : IsRightAssociate δ ε) : IsRightAssociate γ ε := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, rfl⟩ := h₂
  exact ⟨v * u, by simp [mul_assoc]⟩

/-- Left associates have equal natural reduced norms. -/
theorem IsLeftAssociate.natNorm_eq (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {γ δ : H}
    (h : IsLeftAssociate γ δ) : natNorm hH γ = natNorm hH δ := by
  obtain ⟨u, rfl⟩ := h
  rw [natNorm_mul ha hb hH, (isUnit_iff_natNorm_eq_one ha hb hH).mp u.isUnit, one_mul]

/-- Right associates have equal natural reduced norms. -/
theorem IsRightAssociate.natNorm_eq (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {γ δ : H}
    (h : IsRightAssociate γ δ) : natNorm hH γ = natNorm hH δ := by
  obtain ⟨u, rfl⟩ := h
  rw [natNorm_mul ha hb hH, (isUnit_iff_natNorm_eq_one ha hb hH).mp u.isUnit, mul_one]

/-- If `γ = α * δ` and `natNorm hH γ = natNorm hH δ`, then `γ` and `δ` are left associates. -/
theorem IsLeftAssociate.of_dvd_of_natNorm_eq (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {γ δ α : H}
    (hdvd : γ = α * δ) (hnorm : natNorm hH γ = natNorm hH δ) :
    IsLeftAssociate γ δ := by
  by_cases hδ : δ = 0
  · subst hδ; rw [mul_zero] at hdvd; subst hdvd; exact IsLeftAssociate.refl 0
  · have hpos : 0 < natNorm hH δ := natNorm_pos_of_ne_zero ha hb hH hδ
    have hmul : natNorm hH α * natNorm hH δ = 1 * natNorm hH δ := by
      rw [← natNorm_mul ha hb hH, ← hdvd, hnorm, one_mul]
    obtain ⟨u, rfl⟩ :=
      (isUnit_iff_natNorm_eq_one ha hb hH).mpr (Nat.eq_of_mul_eq_mul_right hpos hmul)
    exact ⟨u, hdvd⟩

/-- If `γ = δ * α` and `natNorm hH γ = natNorm hH δ`, then `γ` and `δ` are right associates. -/
theorem IsRightAssociate.of_dvd_of_natNorm_eq (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {γ δ α : H}
    (hdvd : γ = δ * α) (hnorm : natNorm hH γ = natNorm hH δ) :
    IsRightAssociate γ δ := by
  by_cases hδ : δ = 0
  · subst hδ; rw [zero_mul] at hdvd; subst hdvd; exact IsRightAssociate.refl 0
  · have hpos : 0 < natNorm hH δ := natNorm_pos_of_ne_zero ha hb hH hδ
    have hmul : natNorm hH δ * natNorm hH α = natNorm hH δ * 1 := by
      rw [← natNorm_mul ha hb hH, ← hdvd, hnorm, mul_one]
    obtain ⟨u, rfl⟩ :=
      (isUnit_iff_natNorm_eq_one ha hb hH).mpr (Nat.eq_of_mul_eq_mul_left hpos hmul)
    exact ⟨u, hdvd⟩

/-- Conjugation duality: `starOrder hH γ` and `starOrder hH δ` are left associates if and only if
`γ` and `δ` are right associates. -/
@[grind =]
theorem isLeftAssociate_starOrder_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {γ δ : H} :
    IsLeftAssociate (starOrder hH γ) (starOrder hH δ) ↔ IsRightAssociate γ δ := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨starOrderUnit hH u, by simpa [starOrder_mul] using congrArg (starOrder hH) hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨starOrderUnit hH u, by simp [starOrder_mul]⟩

/-- Conjugation duality: `starOrder hH γ` and `starOrder hH δ` are right associates if and only if
`γ` and `δ` are left associates. -/
@[grind =]
theorem isRightAssociate_starOrder_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    {γ δ : H} :
    IsRightAssociate (starOrder hH γ) (starOrder hH δ) ↔ IsLeftAssociate γ δ := by
  rw [← isLeftAssociate_starOrder_iff hH, starOrder_starOrder, starOrder_starOrder]

end Associates

section DivisorTheorem

variable {a b : ℚ}

private theorem natNorm_linear_comb_dvd (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {θ α β γ : H} {m : ℕ}
    (hm : m ∣ natNorm hH θ) (hγ : α * θ + β * (m : H) = γ) :
    m ∣ natNorm hH γ := by
  obtain ⟨t, ht⟩ := self_add_starOrder_mem_range_intCast hH (α * θ * starOrder hH β)
  have hstar_term :
      starOrder hH (α * θ * starOrder hH β) = β * starOrder hH θ * starOrder hH α := by
    simp [mul_assoc]
  have hm_cast : ((m : H)) = ((m : ℤ) : H) := rfl
  have hnorm_eq :
      ((intNorm hH γ : ℤ) : H) =
        ((intNorm hH α * intNorm hH θ + (m : ℤ) * ((m : ℤ) * intNorm hH β + t) : ℤ) : H) := by
    calc ((intNorm hH γ : ℤ) : H)
        = γ * starOrder hH γ := (mul_starOrder_eq_intNorm hH γ).symm
      _ = (α * θ + β * ((m : ℤ) : H)) *
            (starOrder hH θ * starOrder hH α + ((m : ℤ) : H) * starOrder hH β) := by
          rw [← hγ, starOrder_add, starOrder_mul, starOrder_mul, hm_cast, starOrder_intCast]
      _ = α * (θ * starOrder hH θ) * starOrder hH α +
            (((m : ℤ) : H) * ((m : ℤ) : H)) * (β * starOrder hH β) +
            ((m : ℤ) : H) * (α * θ * starOrder hH β + starOrder hH (α * θ * starOrder hH β)) := by
          rw [hstar_term]
          have h2 : α * θ * (((m : ℤ) : H) * starOrder hH β) =
              ((m : ℤ) : H) * (α * θ * starOrder hH β) := by
            rw [← mul_assoc (α * θ), ← intCast_commutes (m : ℤ) (α * θ), mul_assoc]
          have h3 : (β * ((m : ℤ) : H)) * (starOrder hH θ * starOrder hH α) =
              ((m : ℤ) : H) * (β * starOrder hH θ * starOrder hH α) := by
            rw [← intCast_commutes (m : ℤ) β, mul_assoc ((m : ℤ) : H), mul_assoc]
          have h4 : (β * ((m : ℤ) : H)) * (((m : ℤ) : H) * starOrder hH β) =
              (((m : ℤ) : H) * ((m : ℤ) : H)) * (β * starOrder hH β) := by
            rw [← intCast_commutes (m : ℤ) β, mul_assoc ((m : ℤ) : H) β,
              ← mul_assoc β ((m : ℤ) : H), ← intCast_commutes (m : ℤ) β]
            simp only [mul_assoc]
          calc (α * θ + β * ((m : ℤ) : H)) *
                (starOrder hH θ * starOrder hH α + ((m : ℤ) : H) * starOrder hH β)
              = α * θ * (starOrder hH θ * starOrder hH α) +
                  α * θ * (((m : ℤ) : H) * starOrder hH β) +
                  (β * ((m : ℤ) : H)) * (starOrder hH θ * starOrder hH α) +
                  (β * ((m : ℤ) : H)) * (((m : ℤ) : H) * starOrder hH β) := by noncomm_ring
            _ = _ := by rw [h2, h3, h4]; noncomm_ring
      _ = ((intNorm hH α : ℤ) : H) * ((intNorm hH θ : ℤ) : H) +
            ((m : ℤ) : H) * (((m : ℤ) : H) * ((intNorm hH β : ℤ) : H) + (t : H)) := by
          rw [mul_starOrder_eq_intNorm, mul_starOrder_eq_intNorm, ht,
            ← intCast_commutes (intNorm hH θ) α, mul_assoc ((intNorm hH θ : ℤ) : H),
            mul_starOrder_eq_intNorm]
          have hcomm_norm :
              ((intNorm hH θ : ℤ) : H) * ((intNorm hH α : ℤ) : H) =
                ((intNorm hH α : ℤ) : H) * ((intNorm hH θ : ℤ) : H) :=
            intCast_commutes (intNorm hH θ) ((intNorm hH α : ℤ) : H)
          rw [hcomm_norm]
          noncomm_ring
      _ = ((intNorm hH α * intNorm hH θ + (m : ℤ) * ((m : ℤ) * intNorm hH β + t) : ℤ) : H) := by
          push_cast; rfl
  have hint_eq :
      intNorm hH γ = intNorm hH α * intNorm hH θ + (m : ℤ) * ((m : ℤ) * intNorm hH β + t) := by
    apply Int.cast_injective (α := ℚ)
    have hq := congrArg (fun x : H ↦ (x : ℍ[ℚ,-a,-b])) hnorm_eq
    simp only [coe_intCast_order, ← QuaternionAlgebra.coe_intCast, QuaternionAlgebra.coe_inj]
      at hq
    exact_mod_cast hq
  have hm_int : (m : ℤ) ∣ intNorm hH θ := by
    rw [← coe_natNorm ha hb hH θ]
    exact Int.ofNat_dvd.mpr hm
  rw [← Int.ofNat_dvd, coe_natNorm ha hb hH γ, hint_eq]
  exact dvd_add (dvd_mul_of_dvd_right hm_int _) (dvd_mul_right _ _)

/-- **Theorem 1 (`\label{divisor}`, left-PID form)**: If `H` is a left PID order in
`ℍ[ℚ,-a,-b]` (`a, b > 0`), `θ ∈ H` is primitive, and `m : ℕ` divides `natNorm hH θ`, then `θ` has
a right divisor `γ` of norm `m`, unique up to left associates. -/
theorem exists_unique_right_divisor_of_dvd_natNorm (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H]
    {θ : H} (hθ : IsPrimitive θ) {m : ℕ} (hm : m ∣ natNorm hH θ) :
    ∃ γ : H, ((∃ f : H, θ = f * γ) ∧ natNorm hH γ = m) ∧
      ∀ δ : H, (∃ ε : H, θ = ε * δ) → natNorm hH δ = m → IsLeftAssociate γ δ := by
  let _ : IsDomain H := isDomain_of_isOrder ha hb H
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm (natNorm_pos_of_ne_zero ha hb hH hθ.ne_zero)
  let I : Ideal H := Ideal.span ({θ, (m : H)} : Set H)
  let γ : H := Submodule.IsPrincipal.generator I
  have hI_gen : Ideal.span ({γ} : Set H) = I := Ideal.span_singleton_generator I
  obtain ⟨α, β, hγ_comb⟩ := Submodule.mem_span_pair.mp (Submodule.IsPrincipal.generator_mem I)
  simp only [smul_eq_mul] at hγ_comb
  obtain ⟨t, ht⟩ := natNorm_linear_comb_dvd ha hb hH hm hγ_comb
  have hθ_mem : θ ∈ Ideal.span ({γ} : Set H) := by
    rw [hI_gen]
    exact Ideal.subset_span (by simp)
  have hm_mem : (m : H) ∈ Ideal.span ({γ} : Set H) := by
    rw [hI_gen]
    exact Ideal.subset_span (by simp)
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hθ_mem
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hm_mem
  simp only [smul_eq_mul] at hf hg
  have hm_ne : (m : H) ≠ 0 := by
    intro h0
    have hn0 := congrArg (natNorm hH) h0
    rw [natNorm_natCast ha hb hH, natNorm_zero] at hn0
    nlinarith
  have hg_ne : g ≠ 0 := fun hg0 ↦ hm_ne (by rw [hg0, zero_mul] at hg; exact hg.symm)
  have hm_sq : m * m = natNorm hH g * (m * t) := by
    have hnorm_gγ := congrArg (natNorm hH) hg
    rw [natNorm_mul ha hb hH, ht, natNorm_natCast ha hb hH, sq] at hnorm_gγ
    exact hnorm_gγ.symm
  have hm_eq : m = natNorm hH g * t :=
    Nat.eq_of_mul_eq_mul_left hm_pos (hm_sq.trans (by ring))
  have hgγ_eq : g * γ = g * (starOrder hH g * (t : H)) := by
    calc g * γ = (m : H) := hg
      _ = ((natNorm hH g * t : ℕ) : H) := by rw [← hm_eq]
      _ = ((intNorm hH g : ℤ) : H) * (t : H) := by
          rw [Nat.cast_mul, ← coe_natNorm ha hb hH g]; rfl
      _ = g * (starOrder hH g * (t : H)) := by rw [← mul_starOrder_eq_intNorm, mul_assoc]
  have hγ_eq : γ = starOrder hH g * (t : H) := mul_left_cancel₀ hg_ne hgγ_eq
  have ht_dvd_θ : (t : H) ∣ θ := by
    refine ⟨f * starOrder hH g, ?_⟩
    calc θ = f * γ := hf.symm
      _ = f * (starOrder hH g * (t : H)) := by rw [hγ_eq]
      _ = f * ((t : H) * starOrder hH g) := by rw [natCast_commutes]
      _ = ((t : H) * f) * starOrder hH g := by rw [← mul_assoc, natCast_commutes]
      _ = (t : H) * (f * starOrder hH g) := mul_assoc _ _ _
  have ht_not_gt : ¬ (1 < t) := fun h1t ↦ isPrimitive_iff_nat.mp hθ t h1t ht_dvd_θ
  have ht_ne_zero : t ≠ 0 := fun ht0 ↦ by rw [ht0, mul_zero] at hm_eq; omega
  have ht1 : t = 1 := by omega
  have hγ_norm : natNorm hH γ = m := by rw [ht, ht1, mul_one]
  refine ⟨γ, ⟨⟨f, hf.symm⟩, hγ_norm⟩, ?_⟩
  intro δ ⟨ε, hε⟩ hδ_norm
  have hδ_dvd_γ : γ = (α * ε + β * starOrder hH δ) * δ := by
    have hm_δ : (m : H) = starOrder hH δ * δ := by
      have hm_int : (m : H) = ((intNorm hH δ : ℤ) : H) := by
        rw [← coe_natNorm ha hb hH δ, hδ_norm]; rfl
      rw [hm_int, starOrder_mul_eq_intNorm]
    calc γ = α * θ + β * (m : H) := hγ_comb.symm
      _ = α * (ε * δ) + β * (starOrder hH δ * δ) := by rw [hε, hm_δ]
      _ = (α * ε + β * starOrder hH δ) * δ := by noncomm_ring
  exact IsLeftAssociate.of_dvd_of_natNorm_eq ha hb hH hδ_dvd_γ (hγ_norm.trans hδ_norm.symm)

/-- **Theorem 1 (`\label{divisor}`, right-PID form)**: If `H` is a right PID order
(`[IsPrincipalIdealRing Hᵐᵒᵖ]`) in `ℍ[ℚ,-a,-b]` (`a, b > 0`), `θ ∈ H` is primitive, and `m : ℕ`
divides `natNorm hH θ`, then `θ` has a left divisor `γ` of norm `m`, unique up to right
associates. -/
theorem exists_unique_left_divisor_of_dvd_natNorm (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing Hᵐᵒᵖ]
    {θ : H} (hθ : IsPrimitive θ) {m : ℕ} (hm : m ∣ natNorm hH θ) :
    ∃ γ : H, ((∃ f : H, θ = γ * f) ∧ natNorm hH γ = m) ∧
      ∀ δ : H, (∃ ε : H, θ = δ * ε) → natNorm hH δ = m → IsRightAssociate γ δ := by
  have _ : IsPrincipalIdealRing H := (isPrincipalIdealRing_iff_mulOpposite hH).mpr inferInstance
  have hm' : m ∣ natNorm hH (starOrder hH θ) := by
    rwa [natNorm_starOrder ha hb hH]
  obtain ⟨γ', ⟨⟨f', hf'⟩, hγ'_norm⟩, huniq⟩ :=
    exists_unique_right_divisor_of_dvd_natNorm ha hb hH ((isPrimitive_starOrder_iff hH).mpr hθ) hm'
  refine ⟨starOrder hH γ', ⟨⟨starOrder hH f', ?_⟩, ?_⟩, ?_⟩
  · simpa [starOrder_mul] using congrArg (starOrder hH) hf'
  · rw [natNorm_starOrder ha hb hH, hγ'_norm]
  · intro δ ⟨ε, hε⟩ hδ_norm
    have hε' : starOrder hH θ = starOrder hH ε * starOrder hH δ := by rw [hε, starOrder_mul]
    have hδ'_norm : natNorm hH (starOrder hH δ) = m := by
      rw [natNorm_starOrder ha hb hH, hδ_norm]
    have hassoc := huniq (starOrder hH δ) ⟨starOrder hH ε, hε'⟩ hδ'_norm
    rw [← isLeftAssociate_starOrder_iff hH, starOrder_starOrder]
    exact hassoc

end DivisorTheorem

section PrimeQuaternions

variable {a b : ℚ}

private theorem exists_basis_four_of_isOrder {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    Nonempty (Module.Basis (Fin 4) ℤ H) := by
  have : Module.Finite ℤ (Subalgebra.toSubmodule H) := (isOrder_iff.mp hH).1
  let f : ℍ[ℚ,-a,-b] →ₗ[ℤ] (Fin 4 → ℚ) :=
    { toFun := fun x ↦ ![x.re, x.imI, x.imJ, x.imK]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [← Int.cast_smul_eq_zsmul ℚ] }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext
    · exact congrFun hxy 0
    · exact congrFun hxy 1
    · exact congrFun hxy 2
    · exact congrFun hxy 3
  let L : Submodule ℤ (Fin 4 → ℚ) := (Subalgebra.toSubmodule H).map f
  let e : Subalgebra.toSubmodule H ≃ₗ[ℤ] L :=
    Submodule.equivMapOfInjective f hf_inj (Subalgebra.toSubmodule H)
  have : Module.Finite ℤ L := Module.Finite.equiv e
  let bL := Module.Free.chooseBasis ℤ L
  let bH := bL.map e.symm
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let : Fintype ι := inferInstance
  have hle : Fintype.card ι ≤ 4 := by
    have hv : LinearIndependent ℚ (fun i : ι ↦ (bH i : ℍ[ℚ,-a,-b])) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let D : ℕ := ∏ j : ι, (c j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).pos
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      let z : ι → ℤ := fun j ↦ ((D / (c j).den : ℕ) : ℤ) * (c j).num
      have hz_eq : ∀ j : ι, (z j : ℚ) = (D : ℚ) * c j := by
        intro j
        have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hmul : D / (c j).den * (c j).den = D := Nat.div_mul_cancel hdvd
        have hmul_q : ((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast hmul
        have hq : ((c j).den : ℚ) * c j = ((c j).num : ℚ) := Rat.den_mul_eq_num (c j)
        calc (z j : ℚ)
            = ((D / (c j).den : ℕ) : ℚ) * ((c j).num : ℚ) := by
              dsimp only [z]
              rw [Int.cast_mul, Int.cast_natCast]
          _ = ((D / (c j).den : ℕ) : ℚ) * (((c j).den : ℚ) * c j) := by rw [← hq]
          _ = (((D / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)) * c j := (mul_assoc _ _ _).symm
          _ = (D : ℚ) * c j := by rw [hmul_q]
      have hsum_H : (∑ j : ι, z j • bH j : Subalgebra.toSubmodule H) = 0 := by
        apply Subtype.ext
        have hcoe : ((∑ j : ι, z j • bH j : Subalgebra.toSubmodule H) : ℍ[ℚ,-a,-b]) =
            ∑ j : ι, (z j : ℚ) • (bH j : ℍ[ℚ,-a,-b]) := by
          simp [Int.cast_smul_eq_zsmul]
        rw [hcoe, ZeroMemClass.coe_zero]
        calc ∑ j : ι, (z j : ℚ) • (bH j : ℍ[ℚ,-a,-b])
            = ∑ j : ι, ((D : ℚ) * c j) • (bH j : ℍ[ℚ,-a,-b]) := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq]
          _ = (D : ℚ) • ∑ j : ι, c j • (bH j : ℍ[ℚ,-a,-b]) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
          _ = 0 := by rw [hc, smul_zero]
      have hzi : z i = 0 := Fintype.linearIndependent_iff.mp bH.linearIndependent z hsum_H i
      have hmul0 : (D : ℚ) * c i = 0 := by rw [← hz_eq i, hzi, Int.cast_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
    have hqfin : Module.finrank ℚ ℍ[ℚ,-a,-b] = 4 := by
      rw [Module.finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (-a) (0 : ℚ) (-b))]
      simp
    exact hqfin ▸ hv.fintype_card_le_finrank
  have hge : 4 ≤ Fintype.card ι := by
    let bQ := QuaternionAlgebra.basisOneIJK (-a) (0 : ℚ) (-b)
    have hex : ∀ j : Fin 4, ∃ n : ℕ, 0 < n ∧ (n : ℚ) • bQ j ∈ H :=
      fun j ↦ exists_pos_nat_smul_mem hH (bQ j)
    let n : Fin 4 → ℕ := fun j ↦ (hex j).choose
    have hn_pos : ∀ j : Fin 4, 0 < n j := fun j ↦ (hex j).choose_spec.1
    have hn_mem : ∀ j : Fin 4, (n j : ℚ) • bQ j ∈ H := fun j ↦ (hex j).choose_spec.2
    let w : Fin 4 → Subalgebra.toSubmodule H := fun j ↦ ⟨(n j : ℚ) • bQ j, hn_mem j⟩
    have hw : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hcoe : ∑ k : Fin 4, ((c k : ℚ) * (n k : ℚ)) • bQ k = 0 := by
        have h1 : ((∑ k : Fin 4, c k • w k : Subalgebra.toSubmodule H) : ℍ[ℚ,-a,-b]) = 0 := by
          rw [hc, ZeroMemClass.coe_zero]
        have h2 : ((∑ k : Fin 4, c k • w k : Subalgebra.toSubmodule H) : ℍ[ℚ,-a,-b]) =
            ∑ k : Fin 4, (c k : ℚ) • (w k : ℍ[ℚ,-a,-b]) := by
          simp [Int.cast_smul_eq_zsmul]
        have h3 : ∀ k : Fin 4, (c k : ℚ) • (w k : ℍ[ℚ,-a,-b]) =
            ((c k : ℚ) * (n k : ℚ)) • bQ k :=
          fun k ↦ by rw [show (w k : ℍ[ℚ,-a,-b]) = (n k : ℚ) • bQ k from rfl, smul_smul]
        rw [h2, Finset.sum_congr rfl fun k _ ↦ h3 k] at h1
        exact h1
      have hcj : (c j : ℚ) * (n j : ℚ) = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hcoe j
      have hnj_ne : (n j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
      exact Int.cast_injective ((mul_eq_zero.mp hcj).resolve_right hnj_ne)
    calc 4 = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
      _ ≤ Module.finrank ℤ (Subalgebra.toSubmodule H) := hw.fintype_card_le_finrank
      _ = Fintype.card ι := Module.finrank_eq_card_basis bH
  have hcard : Fintype.card ι = 4 := le_antisymm hle hge
  exact ⟨bH.reindex (Fintype.equivFinOfCardEq hcard)⟩

private theorem not_irreducible_natCast_prime (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H]
    {p : ℕ} (hp : Nat.Prime p) :
    ¬ Irreducible (p : H) := by
  intro hirr
  let _ : IsDomain H := isDomain_of_isOrder ha hb H
  have : Fact (Nat.Prime p) := ⟨hp⟩
  -- Step 1: Every element not divisible by `p` is invertible modulo `pH`.
  have hmod_inv : ∀ α : H, ¬ ((p : H) ∣ α) → ∃ u v : H, u * α + v * (p : H) = 1 := by
    intro α hndvd
    let I : Ideal H := Ideal.span ({α, (p : H)} : Set H)
    let γ : H := Submodule.IsPrincipal.generator I
    have hI_gen : Ideal.span ({γ} : Set H) = I := Ideal.span_singleton_generator I
    have hp_mem : (p : H) ∈ Ideal.span ({γ} : Set H) := by
      rw [hI_gen]
      exact Ideal.subset_span (by simp)
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hp_mem
    simp only [smul_eq_mul] at hg
    rcases hirr.isUnit_or_isUnit hg.symm with hg_unit | hγ_unit
    · exfalso
      obtain ⟨ug, hug⟩ := hg_unit
      have hα_mem : α ∈ Ideal.span ({γ} : Set H) := by
        rw [hI_gen]
        exact Ideal.subset_span (by simp)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hα_mem
      simp only [smul_eq_mul] at hr
      refine hndvd ⟨r * (↑ug⁻¹ : H), ?_⟩
      calc α = r * γ := hr.symm
        _ = r * ((↑ug⁻¹ : H) * ((ug : H) * γ)) := by simp [← mul_assoc]
        _ = (r * (↑ug⁻¹ : H)) * (p : H) := by rw [hug, hg, mul_assoc]
        _ = (p : H) * (r * (↑ug⁻¹ : H)) := (natCast_commutes p _).symm
    · obtain ⟨uγ, huγ⟩ := hγ_unit
      have h1_mem : (1 : H) ∈ I := by
        rw [← hI_gen]
        exact Submodule.mem_span_singleton.mpr ⟨(↑uγ⁻¹ : H), by simp [← huγ]⟩
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp h1_mem
      simp only [smul_eq_mul] at huv
      exact ⟨u, v, huv⟩
  -- Step 2: Obtain a `ℤ`-basis of `H` indexed by `Fin 4`.
  obtain ⟨b4⟩ := exists_basis_four_of_isOrder hH
  -- Step 3: Build the finite quotient field `Q := H ⧸ (p • H)` of cardinality `p ^ 4`.
  let M : AddSubgroup H := (AddMonoidHom.mulLeft (p : H)).range
  have hmem_M : ∀ x : H, x ∈ M ↔ (p : H) ∣ x := fun _ ↦
    AddMonoidHom.mem_range.trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  let Q := H ⧸ M
  let π : H →+ Q := QuotientAddGroup.mk' M
  have hπ_ker : ∀ x : H, π x = 0 ↔ (p : H) ∣ x := fun x ↦ by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, hmem_M]
  have hmul_compat : ∀ x₁ x₂ y₁ y₂ : H,
      -x₁ + x₂ ∈ M → -y₁ + y₂ ∈ M → -(x₁ * y₁) + x₂ * y₂ ∈ M := by
    intro x₁ x₂ y₁ y₂ hx hy
    obtain ⟨qx, hqx⟩ := (hmem_M _).mp hx
    obtain ⟨qy, hqy⟩ := (hmem_M _).mp hy
    refine ⟨qx * y₂ + x₁ * qy, ?_⟩
    calc (p : H) * (qx * y₂ + x₁ * qy)
        = ((p : H) * qx) * y₂ + ((p : H) * x₁) * qy := by noncomm_ring
      _ = ((p : H) * qx) * y₂ + (x₁ * (p : H)) * qy := by rw [natCast_commutes p x₁]
      _ = (-x₁ + x₂) * y₂ + x₁ * (-y₁ + y₂) := by rw [hqx, hqy, mul_assoc, mul_assoc]
      _ = -(x₁ * y₁) + x₂ * y₂ := by noncomm_ring
  let qMul : Q → Q → Q :=
    Quotient.lift₂ (fun x y ↦ π (x * y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : -x₁ + x₂ ∈ M := QuotientAddGroup.eq.mp (Quotient.sound hx)
      have hy' : -y₁ + y₂ ∈ M := QuotientAddGroup.eq.mp (Quotient.sound hy)
      exact QuotientAddGroup.eq.mpr (hmul_compat x₁ x₂ y₁ y₂ hx' hy')
  let : Ring Q :=
    { toAddCommGroup := inferInstance
      one := π 1
      mul := qMul
      mul_assoc := fun a b c ↦ Quotient.inductionOn₃' a b c fun x y z ↦
        congrArg π (mul_assoc x y z)
      one_mul := fun a ↦ Quotient.inductionOn' a fun x ↦ congrArg π (one_mul x)
      mul_one := fun a ↦ Quotient.inductionOn' a fun x ↦ congrArg π (mul_one x)
      left_distrib := fun a b c ↦ Quotient.inductionOn₃' a b c fun x y z ↦ by
        change π (x * (y + z)) = π (x * y) + π (x * z); rw [mul_add, map_add]
      right_distrib := fun a b c ↦ Quotient.inductionOn₃' a b c fun x y z ↦ by
        change π ((x + y) * z) = π (x * z) + π (y * z); rw [add_mul, map_add]
      zero_mul := fun a ↦ Quotient.inductionOn' a fun x ↦ by
        change π (0 * x) = 0; simp
      mul_zero := fun a ↦ Quotient.inductionOn' a fun x ↦ by
        change π (x * 0) = 0; simp }
  let πRing : H →+* Q :=
    { toFun := π, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := map_zero π, map_add' := map_add π }
  have hp_not_dvd_one : ¬ ((p : H) ∣ 1) := by
    rintro ⟨q, hq⟩
    have hnorm1 : natNorm hH (p : H) * natNorm hH q = 1 := by
      rw [← natNorm_mul ha hb hH, ← hq, natNorm_one]
    have hp1 : natNorm hH (p : H) = 1 := Nat.eq_one_of_mul_eq_one_right hnorm1
    rw [natNorm_natCast ha hb hH] at hp1
    have := hp.one_lt
    nlinarith
  have : Nontrivial Q :=
    ⟨⟨1, 0, fun h ↦ hp_not_dvd_one ((hπ_ker 1).mp h)⟩⟩
  have : NoZeroDivisors Q :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := by
        intro x y hxy
        by_cases hx : x = 0
        · exact Or.inl hx
        · right
          obtain ⟨α, rfl⟩ := QuotientAddGroup.mk'_surjective M x
          obtain ⟨u, v, huv⟩ := hmod_inv α (fun h ↦ hx ((hπ_ker α).mpr h))
          have huα : π u * π α = 1 := by
            have h1 := congrArg πRing huv
            change π u * π α + π v * π (p : H) = 1 at h1
            rw [(hπ_ker (p : H)).mpr (dvd_refl _), mul_zero, add_zero] at h1
            exact h1
          calc y = (π u * π α) * y := by rw [huα, one_mul]
            _ = π u * (π α * y) := mul_assoc _ _ _
            _ = 0 := by rw [hxy, mul_zero] }
  let equivZMod : (Fin 4 → ZMod p) ≃ Q :=
    { toFun := fun c ↦ π (∑ i, ((c i).val : ℤ) • b4 i)
      invFun := fun q i ↦ ((b4.repr (Quotient.out q) i : ℤ) : ZMod p)
      left_inv := fun c ↦ by
        ext i
        let x : H := ∑ j, ((c j).val : ℤ) • b4 j
        have hrel : -x + Quotient.out (π x) ∈ M := by
          have h1 : -Quotient.out (π x) + x ∈ M :=
            QuotientAddGroup.eq.mp (Quotient.out_eq (π x))
          simpa [neg_add_rev] using M.neg_mem h1
        obtain ⟨q, hq⟩ := (hmem_M _).mp hrel
        have hcoord : -b4.repr x i + b4.repr (Quotient.out (π x)) i =
            (p : ℤ) * b4.repr q i := by
          have h1 := congrArg (fun z : H ↦ b4.repr z i) hq
          have hpq : (p : H) * q = (p : ℤ) • q := by simp
          rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply, hpq, map_zsmul,
            Finsupp.smul_apply, smul_eq_mul] at h1
          simpa using h1
        have hx_coord : b4.repr x i = ((c i).val : ℤ) := by
          simp only [x]
          rw [b4.repr_sum_self]
        have heq_zmod : ((b4.repr (Quotient.out (π x)) i : ℤ) : ZMod p) =
            ((b4.repr x i : ℤ) : ZMod p) := by
          rw [← sub_eq_zero, ← Int.cast_sub, sub_eq_neg_add, hcoord, Int.cast_mul,
            Int.cast_natCast, ZMod.natCast_self, zero_mul]
        dsimp only
        rw [heq_zmod, hx_coord, Int.cast_natCast, ZMod.natCast_zmod_val]
      right_inv := fun q ↦ by
        let y : H := Quotient.out q
        have hsum_y : ∑ i, b4.repr y i • b4 i = y := b4.sum_repr y
        have hdiff : -y + (∑ i, (((b4.repr y i : ℤ) : ZMod p).val : ℤ) • b4 i) ∈ M := by
          have hrew :
              -y + (∑ i, (((b4.repr y i : ℤ) : ZMod p).val : ℤ) • b4 i) =
                ∑ i, ((((b4.repr y i : ℤ) : ZMod p).val : ℤ) - b4.repr y i) • b4 i := by
            calc -y + (∑ i, (((b4.repr y i : ℤ) : ZMod p).val : ℤ) • b4 i)
                = -(∑ i, b4.repr y i • b4 i) +
                    (∑ i, (((b4.repr y i : ℤ) : ZMod p).val : ℤ) • b4 i) := by rw [hsum_y]
              _ = ∑ i, ((((b4.repr y i : ℤ) : ZMod p).val : ℤ) - b4.repr y i) • b4 i := by
                  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [sub_smul]
          rw [hrew]
          refine Finset.sum_induction _ (fun z ↦ z ∈ M) (fun _ _ ha hb ↦ M.add_mem ha hb)
            M.zero_mem fun i _ ↦ ?_
          rw [hmem_M]
          have hdvd_p : (p : ℤ) ∣ (((b4.repr y i : ℤ) : ZMod p).val : ℤ) - b4.repr y i := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
              ZMod.natCast_zmod_val, sub_self]
          obtain ⟨k, hk⟩ := hdvd_p
          exact ⟨k • b4 i, by rw [hk, mul_smul, zsmul_eq_mul, Int.cast_natCast]⟩
        have hmk_eq : π (∑ i, (((b4.repr y i : ℤ) : ZMod p).val : ℤ) • b4 i) = π y :=
          (QuotientAddGroup.eq.mpr hdiff).symm
        exact hmk_eq.trans (Quotient.out_eq q) }
  have : Fintype Q := Fintype.ofEquiv (Fin 4 → ZMod p) equivZMod
  have hQ_card : Fintype.card Q = p ^ 4 := by
    rw [← Fintype.card_congr equivZMod]; simp
  -- Step 4: By Wedderburn's little theorem `Q` is a field, yet every element satisfies a quadratic
  -- equation over `ZMod p`, bounding `Fintype.card Q ≤ 2 * p ^ 2 < p ^ 4`.
  let : IsDomain Q := NoZeroDivisors.to_isDomain Q
  let : Field Q := (Finite.isDomain_to_isField Q).toField
  classical
  open Polynomial in
  let polyOf : ZMod p × ZMod p → Q[X] := fun ab ↦
    X ^ 2 - C ((ab.1.val : ℕ) : Q) * X + C ((ab.2.val : ℕ) : Q)
  have hpoly_ne : ∀ ab : ZMod p × ZMod p, polyOf ab ≠ 0 := fun ab h0 ↦ by
    have hcoeff2 := congrArg (fun f : Q[X] ↦ f.coeff 2) h0
    simp [polyOf] at hcoeff2
  have hpoly_deg : ∀ ab : ZMod p × ZMod p, (polyOf ab).natDegree ≤ 2 := fun ab ↦
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      have hn2 : n ≠ 2 := hn.ne'
      have hn1 : 1 ≠ n := by omega
      have hn0 : n ≠ 0 := by omega
      simp [polyOf, coeff_X_pow, hn2, coeff_X, hn1, coeff_C_of_ne_zero hn0]
  have hroot : ∀ z : Q, ∃ ab : ZMod p × ZMod p, z ∈ (polyOf ab).roots := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective M z
    obtain ⟨t, ht⟩ := reducedTrace_mem_range_int hH x.2
    let n : ℤ := intNorm hH x
    have hquad_H : x ^ 2 - (t : H) * x + (n : H) = 0 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, sq,
        coe_intCast_order, ZeroMemClass.coe_zero, n]
      have hch := QuaternionAlgebra.sq_sub_reducedTrace_smul_add_normForm (x : ℍ[ℚ,-a,-b])
      rw [sq, ← QuaternionAlgebra.coe_mul_eq_smul, ← ht, ← qNorm_def, ← coe_intNorm hH x] at hch
      simpa only [QuaternionAlgebra.coe_intCast] using hch
    have hcast_zmod : ∀ k : ℤ, πRing (k : H) = (((k : ZMod p).val : ℕ) : Q) := by
      intro k
      have hdvd_k : (p : ℤ) ∣ k - ((k : ZMod p).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨r, hr⟩ := hdvd_k
      have hk_eq : (k : H) = (((k : ZMod p).val : ℕ) : H) + (p : H) * (r : H) := by
        have h1 : (k : H) = (((k : ZMod p).val : ℤ) + (p : ℤ) * r : ℤ) := by congr 1; omega
        rw [h1]; push_cast; rfl
      have hp0 : πRing (p : H) = 0 := (hπ_ker (p : H)).mpr (dvd_refl _)
      rw [hk_eq, map_add, map_mul, hp0, zero_mul, add_zero, map_natCast]
    refine ⟨((t : ZMod p), (n : ZMod p)), (mem_roots (hpoly_ne _)).mpr ?_⟩
    have hq0 := congrArg πRing hquad_H
    rw [map_add, map_sub, map_pow, map_mul, map_zero, hcast_zmod t, hcast_zmod n] at hq0
    simp only [polyOf, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    exact hq0
  have huniv_sub : (Finset.univ : Finset Q) ⊆
      (Finset.univ : Finset (ZMod p × ZMod p)).biUnion fun ab ↦ (polyOf ab).roots.toFinset := by
    intro z _
    obtain ⟨ab, hab⟩ := hroot z
    exact Finset.mem_biUnion.mpr ⟨ab, Finset.mem_univ ab, Multiset.mem_toFinset.mpr hab⟩
  have hcard_le : Fintype.card Q ≤ p ^ 2 * 2 := by
    calc Fintype.card Q = (Finset.univ : Finset Q).card := rfl
      _ ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).biUnion
            fun ab ↦ (polyOf ab).roots.toFinset).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)), (polyOf ab).roots.toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)), 2 := Finset.sum_le_sum fun ab _ ↦
          (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hpoly_deg ab))
      _ = p ^ 2 * 2 := by simp [sq]
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
  have hp2_gt : 2 < p ^ 2 := by nlinarith
  rw [hQ_card, hp4] at hcard_le
  nlinarith

/-- Every prime quaternion in a left PID order `H` is primitive. -/
theorem IsPrimeQuaternion.isPrimitive_of_isPrincipalIdealRing (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H]
    {π : H} (hπ : IsPrimeQuaternion π) :
    IsPrimitive π := by
  rw [isPrimitive_iff_nat]
  intro n hn ⟨q, hq⟩
  rcases hπ.isUnit_or_isUnit hq with hn_unit | hq_unit
  · have hnorm1 := (isUnit_iff_natNorm_eq_one ha hb hH).mp hn_unit
    rw [natNorm_natCast ha hb hH] at hnorm1
    nlinarith
  · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hπp : π = (p : H) * ((k : H) * q) := by rw [hq, Nat.cast_mul, mul_assoc]
    rcases hπ.isUnit_or_isUnit hπp with hp_unit | hkq_unit
    · have hnorm1 := (isUnit_iff_natNorm_eq_one ha hb hH).mp hp_unit
      rw [natNorm_natCast ha hb hH] at hnorm1
      have := hp.two_le
      nlinarith
    · obtain ⟨u, hu⟩ := hkq_unit
      have hassoc : Associated (p : H) π := ⟨u, by rw [hu, ← hπp]⟩
      exact not_irreducible_natCast_prime ha hb hH hp (hassoc.irreducible_iff.mpr hπ)

/-- **Prime quaternion equivalence in a PID**: in a left PID order `H` in `ℍ[ℚ,-a,-b]` (`a, b > 0`),
an element `π ∈ H` is a prime quaternion if and only if `natNorm hH π` is a rational prime. -/
theorem isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H] {π : H} :
    IsPrimeQuaternion π ↔ Nat.Prime (natNorm hH π) := by
  refine ⟨fun hπ ↦ ?_, isPrimeQuaternion_of_prime_natNorm ha hb hH⟩
  have hprim : IsPrimitive π := hπ.isPrimitive_of_isPrincipalIdealRing ha hb hH
  have hne1 : natNorm hH π ≠ 1 := (isUnit_iff_natNorm_eq_one ha hb hH).not.mp hπ.not_isUnit
  by_contra hnotp
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
  obtain ⟨γ, ⟨⟨f, hf⟩, hγ_norm⟩, _⟩ :=
    exists_unique_right_divisor_of_dvd_natNorm ha hb hH hprim hdvd
  rcases hπ.isUnit_or_isUnit hf with hf_unit | hγ_unit
  · have hf1 := (isUnit_iff_natNorm_eq_one ha hb hH).mp hf_unit
    have hnorm_eq : natNorm hH π = p := by
      rw [hf, natNorm_mul ha hb hH, hf1, one_mul, hγ_norm]
    exact hnotp (hnorm_eq ▸ hp)
  · have hγ1 := (isUnit_iff_natNorm_eq_one ha hb hH).mp hγ_unit
    rw [hγ_norm] at hγ1
    exact hp.ne_one hγ1

/-- Right-PID version of `isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing`. -/
theorem isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing_op (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing Hᵐᵒᵖ] {π : H} :
    IsPrimeQuaternion π ↔ Nat.Prime (natNorm hH π) := by
  have _ : IsPrincipalIdealRing H := (isPrincipalIdealRing_iff_mulOpposite hH).mpr inferInstance
  exact isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing ha hb hH

end PrimeQuaternions

section FactorizationTheorem

variable {a b : ℚ}

private theorem natNorm_list_prod (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (πs : List H) :
    natNorm hH πs.prod = (πs.map (natNorm hH)).prod := by
  induction πs with
  | nil => simp
  | cons π rest ih => simp [natNorm_mul ha hb hH, ih]

/-- **Theorem 2 (`\label{Fact_thm}`, existence)**: In a left PID order `H` in `ℍ[ℚ,-a,-b]`
(`a, b > 0`), for any primitive element `γ ∈ H` and any non-empty factorization
`ps = [p₀, p₁, ..., pₖ]` of `natNorm hH γ` into rational primes, there exists a factorization
`πs = [π₀, π₁, ..., πₖ]` of `γ` into prime quaternions with `natNorm hH πᵢ = pᵢ`. -/
theorem exists_prime_factorization_of_prim_of_isPrincipalIdealRing (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H]
    {γ : H} (hγ : IsPrimitive γ) {ps : List ℕ}
    (hps_ne : ps ≠ []) (hps_prime : ∀ p ∈ ps, Nat.Prime p)
    (hps_prod : ps.prod = natNorm hH γ) :
    ∃ πs : List H, πs.length = ps.length ∧ πs.prod = γ ∧
      (∀ π ∈ πs, IsPrimeQuaternion π) ∧ πs.map (natNorm hH) = ps := by
  induction ps generalizing γ with
  | nil => exact absurd rfl hps_ne
  | cons p rest ih =>
    cases rest with
    | nil =>
      refine ⟨[γ], rfl, List.prod_singleton, ?_, ?_⟩
      · intro π hπ
        rw [List.mem_singleton] at hπ
        subst hπ
        have hnormp : natNorm hH π = p := by simpa using hps_prod.symm
        exact isPrimeQuaternion_of_prime_natNorm ha hb hH (hnormp ▸ hps_prime p (by simp))
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        simpa using hps_prod.symm
    | cons p' rest' =>
      let tail := p' :: rest'
      have htail_dvd : tail.prod ∣ natNorm hH γ :=
        ⟨p, by simpa [tail, mul_comm] using hps_prod.symm⟩
      obtain ⟨δ, ⟨⟨π₀, hγ_eq⟩, hδ_norm⟩, _⟩ :=
        exists_unique_right_divisor_of_dvd_natNorm ha hb hH hγ htail_dvd
      have hδ_prim : IsPrimitive δ := by rw [hγ_eq] at hγ; exact hγ.of_mul_left
      have hδ_pos : 0 < natNorm hH δ := natNorm_pos_of_ne_zero ha hb hH hδ_prim.ne_zero
      have hπ₀_norm : natNorm hH π₀ = p := by
        apply Nat.eq_of_mul_eq_mul_right hδ_pos
        calc natNorm hH π₀ * natNorm hH δ = natNorm hH γ := by
              rw [hγ_eq, natNorm_mul ha hb hH]
          _ = p * tail.prod := by simpa [tail] using hps_prod.symm
          _ = p * natNorm hH δ := by rw [hδ_norm]
      have hπ₀_prime : IsPrimeQuaternion π₀ :=
        isPrimeQuaternion_of_prime_natNorm ha hb hH (hπ₀_norm ▸ hps_prime p (by simp))
      obtain ⟨πs', hlen', hprod', hprime', hmap'⟩ :=
        ih hδ_prim (List.cons_ne_nil p' rest')
          (fun q hq ↦ hps_prime q (List.mem_cons_of_mem p hq)) hδ_norm.symm
      refine ⟨π₀ :: πs', by simp [hlen'], by simp [hprod', hγ_eq], ?_, by simp [hπ₀_norm, hmap']⟩
      intro π hπ
      rcases List.mem_cons.mp hπ with rfl | hmem
      · exact hπ₀_prime
      · exact hprime' π hmem

/-- Right-PID version of `exists_prime_factorization_of_prim_of_isPrincipalIdealRing`. -/
theorem exists_prime_factorization_of_prim_of_isPrincipalIdealRing_op (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing Hᵐᵒᵖ]
    {γ : H} (hγ : IsPrimitive γ) {ps : List ℕ}
    (hps_ne : ps ≠ []) (hps_prime : ∀ p ∈ ps, Nat.Prime p)
    (hps_prod : ps.prod = natNorm hH γ) :
    ∃ πs : List H, πs.length = ps.length ∧ πs.prod = γ ∧
      (∀ π ∈ πs, IsPrimeQuaternion π) ∧ πs.map (natNorm hH) = ps := by
  have _ : IsPrincipalIdealRing H := (isPrincipalIdealRing_iff_mulOpposite hH).mpr inferInstance
  exact exists_prime_factorization_of_prim_of_isPrincipalIdealRing
    ha hb hH hγ hps_ne hps_prime hps_prod

/-- Two lists of elements in a quaternion order `H` are related by **unit-migration** if they
arise from inserting adjacent inverse unit pairs `(u, u⁻¹)` between consecutive factors:
`[π₀, π₁, ...] ~ [π₀ * u, u⁻¹ * π₁, ...]`. -/
inductive UnitMigrated {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} : List H → List H → Prop
  | nil : UnitMigrated [] []
  | singleton (π : H) : UnitMigrated [π] [π]
  | cons {π₀ π'₀ π₁ π'₁ : H} {rest rest' : List H} (u : Hˣ)
      (hhead : π'₀ = π₀ * (u : H))
      (htail : UnitMigrated (((u⁻¹ : Hˣ) : H) * π₁ :: rest) (π'₁ :: rest')) :
      UnitMigrated (π₀ :: π₁ :: rest) (π'₀ :: π'₁ :: rest')

/-- Characterization of `UnitMigrated` on singleton lists. -/
@[simp, grind =]
theorem unitMigrated_singleton_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {π π' : H} :
    UnitMigrated [π] [π'] ↔ π = π' := by
  constructor
  · rintro (_ | _); rfl
  · rintro rfl; exact UnitMigrated.singleton π

/-- Stepwise characterization of `UnitMigrated` on lists of length at least `2`. -/
@[simp, grind =]
theorem unitMigrated_cons_cons_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    {π₀ π'₀ π₁ π'₁ : H} {rest rest' : List H} :
    UnitMigrated (π₀ :: π₁ :: rest) (π'₀ :: π'₁ :: rest') ↔
      ∃ u : Hˣ, π'₀ = π₀ * (u : H) ∧
        UnitMigrated (((u⁻¹ : Hˣ) : H) * π₁ :: rest) (π'₁ :: rest') := by
  constructor
  · rintro (_ | _ | ⟨u, hhead, htail⟩); exact ⟨u, hhead, htail⟩
  · rintro ⟨u, hhead, htail⟩; exact UnitMigrated.cons u hhead htail

/-- `UnitMigrated` is reflexive on any list `πs : List H`. -/
theorem UnitMigrated.refl {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (πs : List H) :
    UnitMigrated πs πs := by
  induction πs with
  | nil => exact UnitMigrated.nil
  | cons π₀ rest ih =>
    cases rest with
    | nil => exact UnitMigrated.singleton π₀
    | cons π₁ rest' =>
      exact UnitMigrated.cons 1 (by simp) (by simpa using ih)

/-- Unit-migrated factorizations have equal products in `H`. -/
theorem UnitMigrated.prod_eq {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {πs₁ πs₂ : List H}
    (h : UnitMigrated πs₁ πs₂) : πs₂.prod = πs₁.prod := by
  induction h with
  | nil => rfl
  | singleton π => rfl
  | @cons π₀ _ _ _ _ _ u hhead _ ih =>
    simp only [List.prod_cons] at ih ⊢
    rw [hhead, ih, ← mul_assoc, ← mul_assoc, mul_assoc π₀, Units.mul_inv, mul_one, mul_assoc]

/-- **Theorem 2 (`\label{Fact_thm}`, uniqueness up to unit-migration)**: In a left PID order `H` in
`ℍ[ℚ,-a,-b]` (`a, b > 0`), any two factorizations `πs₁, πs₂` of a primitive quaternion `γ` modeled
on the same norm sequence `ps` are related by unit-migration. -/
theorem unit_migration_of_prime_factorization (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing H]
    {γ : H} (hγ : IsPrimitive γ) {ps : List ℕ}
    {πs₁ πs₂ : List H} (hprod₁ : πs₁.prod = γ) (hprod₂ : πs₂.prod = γ)
    (hmap₁ : πs₁.map (natNorm hH) = ps) (hmap₂ : πs₂.map (natNorm hH) = ps) :
    UnitMigrated πs₁ πs₂ := by
  let _ : IsDomain H := isDomain_of_isOrder ha hb H
  induction ps generalizing γ πs₁ πs₂ with
  | nil =>
    cases πs₁ <;> cases πs₂ <;> simp at hmap₁ hmap₂
    exact UnitMigrated.nil
  | cons p rest ih =>
    cases rest with
    | nil =>
      rcases πs₁ with _ | ⟨π₁, _ | _⟩ <;> simp at hmap₁
      rcases πs₂ with _ | ⟨π₂, _ | _⟩ <;> simp at hmap₂
      simp only [List.prod_singleton] at hprod₁ hprod₂
      rw [hprod₁, ← hprod₂]
      exact UnitMigrated.singleton π₂
    | cons p' rest' =>
      rcases πs₁ with _ | ⟨π₀, _ | ⟨π₁, rs₁⟩⟩ <;> simp only [List.map_nil, List.map_cons,
        reduceCtorEq, List.cons.injEq, and_false] at hmap₁
      rcases πs₂ with _ | ⟨π'₀, _ | ⟨π'₁, rs₂⟩⟩ <;> simp only [List.map_nil, List.map_cons,
        reduceCtorEq, List.cons.injEq, and_false] at hmap₂
      obtain ⟨hp₀, hp₁, hrs₁⟩ := hmap₁
      obtain ⟨hp'₀, hp'₁, hrs₂⟩ := hmap₂
      let δ₁ : H := (π₁ :: rs₁).prod
      let δ₂ : H := (π'₁ :: rs₂).prod
      have hγ₁ : γ = π₀ * δ₁ := by simpa [δ₁, List.prod_cons] using hprod₁.symm
      have hγ₂ : γ = π'₀ * δ₂ := by simpa [δ₂, List.prod_cons] using hprod₂.symm
      have hδ₁_norm : natNorm hH δ₁ = (p' :: rest').prod := by
        rw [natNorm_list_prod ha hb hH]
        simp [hp₁, hrs₁]
      have hδ₂_norm : natNorm hH δ₂ = (p' :: rest').prod := by
        rw [natNorm_list_prod ha hb hH]
        simp [hp'₁, hrs₂]
      have hdvd : (p' :: rest').prod ∣ natNorm hH γ :=
        ⟨natNorm hH π₀, by rw [hγ₁, natNorm_mul ha hb hH, hδ₁_norm, mul_comm]⟩
      obtain ⟨_, _, huniq⟩ := exists_unique_right_divisor_of_dvd_natNorm ha hb hH hγ hdvd
      obtain ⟨u, hu⟩ : IsLeftAssociate δ₁ δ₂ :=
        (huniq δ₁ ⟨π₀, hγ₁⟩ hδ₁_norm).symm.trans (huniq δ₂ ⟨π'₀, hγ₂⟩ hδ₂_norm)
      have hδ₂_ne : δ₂ ≠ 0 := fun h0 ↦ hγ.ne_zero (by rw [h0, mul_zero] at hγ₂; exact hγ₂)
      have hhead : π'₀ = π₀ * (u : H) := by
        apply mul_right_cancel₀ hδ₂_ne
        calc π'₀ * δ₂ = γ := hγ₂.symm
          _ = π₀ * ((u : H) * δ₂) := by rw [hγ₁, hu]
          _ = (π₀ * (u : H)) * δ₂ := (mul_assoc _ _ _).symm
      have hδ₂_prim : IsPrimitive δ₂ := by rw [hγ₂] at hγ; exact hγ.of_mul_left
      let πs₁' : List H := ((u⁻¹ : Hˣ) : H) * π₁ :: rs₁
      have hprod₁' : πs₁'.prod = δ₂ := by
        calc πs₁'.prod = ((u⁻¹ : Hˣ) : H) * (π₁ * rs₁.prod) := by simp [πs₁', mul_assoc]
          _ = ((u⁻¹ : Hˣ) : H) * ((u : H) * δ₂) := by rw [← hu]; rfl
          _ = δ₂ := by simp [← mul_assoc]
      have hmap₁' : πs₁'.map (natNorm hH) = p' :: rest' := by
        simp [πs₁', natNorm_mul ha hb hH, (isUnit_iff_natNorm_eq_one ha hb hH).mp u⁻¹.isUnit,
          hp₁, hrs₁]
      have hmap₂' : (π'₁ :: rs₂).map (natNorm hH) = p' :: rest' := by
        simp [hp'₁, hrs₂]
      exact UnitMigrated.cons u hhead (ih hδ₂_prim hprod₁' rfl hmap₁' hmap₂')

/-- Right-PID version of `unit_migration_of_prime_factorization`. -/
theorem unit_migration_of_prime_factorization_op (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) [IsPrincipalIdealRing Hᵐᵒᵖ]
    {γ : H} (hγ : IsPrimitive γ) {ps : List ℕ}
    {πs₁ πs₂ : List H} (hprod₁ : πs₁.prod = γ) (hprod₂ : πs₂.prod = γ)
    (hmap₁ : πs₁.map (natNorm hH) = ps) (hmap₂ : πs₂.map (natNorm hH) = ps) :
    UnitMigrated πs₁ πs₂ := by
  have _ : IsPrincipalIdealRing H := (isPrincipalIdealRing_iff_mulOpposite hH).mpr inferInstance
  exact unit_migration_of_prime_factorization
    ha hb hH hγ hprod₁ hprod₂ hmap₁ hmap₂

end FactorizationTheorem

end Papers.arxiv_2506_22651
