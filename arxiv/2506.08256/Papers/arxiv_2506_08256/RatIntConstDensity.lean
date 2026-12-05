module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08256.RatIntConstModel

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Density in `𝒞(ℚ_ℤ[X])`, Axiom `A19`, and Independence of `A16` and `A17`

This module completes the verification of the countermodel `𝒞(ℚ_ℤ[X])` from Section 5 of
`arXiv:2506.08256`:

* Between any two elements `a < b` of `𝒞(ℚ_ℤ[X])` with `deg (b - a) ≥ 1`, there exists a
  `π₂`-prime `u` with `a < u < b` (`exists_prime_between_of_diff_deg_pos`).
* Consequently, no three consecutive primes in `𝒞(ℚ_ℤ[X])` can end at a nonstandard prime
  (`no_three_consec_nonstandard_primes`), so `𝒞(ℚ_ℤ[X]) ⊨ A19` follows from `nat_ax19`
  (`models_ax19`).
* Combining `PA⁻`, `A19`, `A20` with the failures of `A16` and `A17` from `RatIntConstModel`
  yields the Section 5 independence results `PA⁻, A19, A20 ⊭ A17` (`independence_ax17`) and
  `PA⁻, A19, A20 ⊭ A16` (`independence_ax16`).

## Main results

* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.exists_prime_between_of_diff_deg_pos`:
  density of nonstandard primes in `𝒞(ℚ_ℤ[X])`.
* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.models_ax19`: `𝒞(ℚ_ℤ[X]) ⊨ A19`.
* `Papers.arxiv_2506_08256.independence_ax17`: `¬(paMinus ∪ {ax19, ax20} ⊨ᵇ ax17)`.
* `Papers.arxiv_2506_08256.independence_ax16`: `¬(paMinus ∪ {ax19, ax20} ⊨ᵇ ax16)`.
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language Polynomial

namespace PosConeRatIntConstPoly

/-- Elementary irreducibility criterion in `ℚ[X]` for `P(X) = D*q + A*X + q * B(X)` with
`B ∈ ℤ[X]` having `deg B ≥ 2`, `B.coeff 0 = B.coeff 1 = 0`, `B.leadingCoeff > 0`, and `q` a
sufficiently large prime not dividing `A`. Used to prove density of primes in `𝒞(ℚ_ℤ[X])`. -/
private theorem irreducible_rat_perturbed {B : ℤ[X]} {D M q : ℕ} {A : ℤ}
    (hdeg : 2 ≤ B.natDegree) (hB0 : B.coeff 0 = 0) (hB1 : B.coeff 1 = 0)
    (hBlc : 0 < B.leadingCoeff) (hD : 0 < D) (hq : Nat.Prime q)
    (hndA : ¬((q : ℤ) ∣ A)) (hA_bdd : |A| ≤ (M : ℤ) * D * q)
    (hq_big : (∑ i ∈ Finset.range B.natDegree, |B.coeff i|) + (M : ℤ) * D + D + B.leadingCoeff <
      (q : ℤ)) :
    Irreducible ((C ((D * q : ℕ) : ℤ) + C A * X + C (q : ℤ) * B).map (Int.castRingHom ℚ)) := by
  let P : ℤ[X] := C ((D * q : ℕ) : ℤ) + C A * X + C (q : ℤ) * B
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range B.natDegree, |B.coeff i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD_pos : (0 : ℤ) < D := by exact_mod_cast hD
  have hMD_nn : (0 : ℤ) ≤ (M : ℤ) * D := by positivity
  have hq_gt_Blc : B.leadingCoeff < q := by linarith
  have hq_gt_D : (D : ℤ) < q := by linarith
  have hndBlc : ¬((q : ℤ) ∣ B.leadingCoeff) := by
    intro ⟨k, hk⟩
    have hk_pos : 0 < k := by nlinarith
    nlinarith
  have hP_coeff : ∀ i, P.coeff i =
      (if i = 0 then ((D * q : ℕ) : ℤ) else 0) + (if i = 1 then A else 0) + q * B.coeff i := by
    intro i
    simp only [P, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    split_ifs <;> omega
  have hP0 : P.coeff 0 = (D : ℤ) * q := by rw [hP_coeff 0, hB0]; simp
  have hP1 : P.coeff 1 = A := by rw [hP_coeff 1, hB1]; simp
  have hP_deg : P.natDegree = B.natDegree := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
      rw [hP_coeff i]
      have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      have hBi : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hi
      simp [hi0, hi1, hBi]
    · apply le_natDegree_of_ne_zero
      rw [hP_coeff B.natDegree]
      have hn0 : B.natDegree ≠ 0 := by omega
      have hn1 : B.natDegree ≠ 1 := by omega
      simp only [hn0, hn1, ↓reduceIte, zero_add]
      exact mul_ne_zero hq_pos.ne' hBlc.ne'
  have hP_lc : P.leadingCoeff = q * B.leadingCoeff := by
    rw [leadingCoeff, hP_deg, hP_coeff B.natDegree]
    have hn0 : B.natDegree ≠ 0 := by omega
    have hn1 : B.natDegree ≠ 1 := by omega
    simp only [hn0, hn1, ↓reduceIte, zero_add]
    rw [leadingCoeff]
  have hP_ne0 : P ≠ 0 := fun h ↦ by simp [h] at hP_deg; omega
  -- Pass to primPart P so we can apply Gauss's lemma.
  let Q : ℤ[X] := P.primPart
  have hQ_prim : Q.IsPrimitive := isPrimitive_primPart P
  have hPQ : C P.content * Q = P := (eq_C_content_mul_primPart P).symm
  have hcont_ne0 : P.content ≠ 0 := content_eq_zero_iff.not.2 hP_ne0
  have hQ_ne0 : Q ≠ 0 := fun h ↦ hP_ne0 (by rw [← hPQ, h, mul_zero])
  have hQ_deg : Q.natDegree = B.natDegree := by
    have h1 := congrArg Polynomial.natDegree hPQ
    rw [natDegree_C_mul hcont_ne0, hP_deg] at h1
    exact h1
  have hnd_cont : ¬((q : ℤ) ∣ P.content) := by
    intro hd
    exact hndA (dvd_trans hd (by rw [← hP1]; exact content_dvd_coeff 1))
  -- It suffices to show Q is irreducible in ℤ[X] (by Gauss's lemma + scaling by P.content).
  suffices hQ_irr : Irreducible Q by
    have hQ_rat : Irreducible (Q.map (Int.castRingHom ℚ)) :=
      (hQ_prim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hQ_irr
    have hmap : P.map (Int.castRingHom ℚ) =
        C (P.content : ℚ) * Q.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [← hPQ]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    rw [hmap]
    have hu : IsUnit (C (P.content : ℚ)) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hcont_ne0))
    exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).1 hQ_rat
  -- Prove Q is irreducible in ℤ[X] by reducing mod q.
  refine ⟨fun hu ↦ ?_, fun g₁ g₂ hfac ↦ ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu; omega
  · by_contra hnot
    push Not at hnot
    have hg1_ne0 : g₁ ≠ 0 := fun h ↦ hQ_ne0 (by rw [hfac, h, zero_mul])
    have hg2_ne0 : g₂ ≠ 0 := fun h ↦ hQ_ne0 (by rw [hfac, h, mul_zero])
    have hdeg_pos : ∀ {g : ℤ[X]}, g ∣ Q → ¬IsUnit g → 1 ≤ g.natDegree := by
      intro g hgd hgnu
      by_contra hlt
      have hd0 : g.natDegree = 0 := by omega
      have hgeq : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      rw [hgeq] at hgd hgnu
      have hcdvd : g.coeff 0 ∣ Q.content := by
        obtain ⟨r, hr⟩ := hgd
        rw [hr, content_C_mul]
        exact dvd_trans (associated_normalize _).dvd (dvd_mul_right _ _)
      rw [hQ_prim.content_eq_one] at hcdvd
      exact hgnu (isUnit_C.2 (isUnit_iff_dvd_one.2 hcdvd))
    have hg1_deg : 1 ≤ g₁.natDegree := hdeg_pos ⟨g₂, hfac⟩ hnot.1
    have hg2_deg : 1 ≤ g₂.natDegree := hdeg_pos ⟨g₁, by rw [mul_comm]; exact hfac⟩ hnot.2
    -- Map to (ZMod q)[X].
    have : Fact (Nat.Prime q) := ⟨hq⟩
    let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
    have hQ_mod : Q.map φ = C (φ P.content)⁻¹ * C (φ A) * X := by
      have hP_mod : P.map φ = C (φ A) * X := by
        ext i
        rw [coeff_map, hP_coeff i, coeff_C_mul_X]
        simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
        split_ifs with h0 h1 <;> simp [φ]
      have hPQ_mod := congrArg (Polynomial.map φ) hPQ
      rw [Polynomial.map_mul, Polynomial.map_C, hP_mod] at hPQ_mod
      have hc_ne : φ P.content ≠ 0 := by
        intro hc
        exact hnd_cont ((ZMod.intCast_zmod_eq_zero_iff_dvd P.content q).1 hc)
      calc
        Q.map φ = C (φ P.content)⁻¹ * (C (φ P.content) * Q.map φ) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        _ = C (φ P.content)⁻¹ * C (φ A) * X := by rw [hPQ_mod, mul_assoc]
    have hcoeff_ne : (φ P.content)⁻¹ * φ A ≠ 0 := by
      apply mul_ne_zero
      · exact inv_ne_zero fun hc ↦ hnd_cont ((ZMod.intCast_zmod_eq_zero_iff_dvd P.content q).1 hc)
      · exact fun hc ↦ hndA ((ZMod.intCast_zmod_eq_zero_iff_dvd A q).1 hc)
    have hQ_mod' : Q.map φ = C ((φ P.content)⁻¹ * φ A) * X := by
      rw [hQ_mod, map_mul]
    have hfac_mod : Q.map φ = g₁.map φ * g₂.map φ := by rw [hfac, Polynomial.map_mul]
    have hQ_mod_ne0 : Q.map φ ≠ 0 := by
      rw [hQ_mod']
      exact mul_ne_zero (C_ne_zero.2 hcoeff_ne) X_ne_zero
    have hg1m_ne0 : g₁.map φ ≠ 0 := fun h ↦ hQ_mod_ne0 (by rw [hfac_mod, h, zero_mul])
    have hg2m_ne0 : g₂.map φ ≠ 0 := fun h ↦ hQ_mod_ne0 (by rw [hfac_mod, h, mul_zero])
    have hsum_deg : (g₁.map φ).natDegree + (g₂.map φ).natDegree = 1 := by
      rw [← natDegree_mul hg1m_ne0 hg2m_ne0, ← hfac_mod, hQ_mod', natDegree_C_mul_X _ hcoeff_ne]
    -- WLOG deg(f₁ mod q) = 1 and deg(f₂ mod q) = 0; extract linear factor f₁.
    have hex_linear : ∃ f₁ f₂ : ℤ[X], Q = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        (f₁.map φ).natDegree = 1 ∧ (f₂.map φ).natDegree = 0 := by
      rcases Nat.eq_zero_or_pos (g₁.map φ).natDegree with h0 | hpos
      · exact ⟨g₂, g₁, by rw [mul_comm]; exact hfac, hg2_deg, hg1_deg, by omega, h0⟩
      · exact ⟨g₁, g₂, hfac, hg1_deg, hg2_deg, by omega, by omega⟩
    obtain ⟨f₁, f₂, hQf12, hf1_deg, hf2_deg, hf1m_deg, hf2m_deg⟩ := hex_linear
    -- Since deg(f₂ mod q) = 0 and deg(f₂) ≥ 1, q divides f₂.leadingCoeff.
    have hq_dvd_f2lc : (q : ℤ) ∣ f₂.leadingCoeff := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 : (f₂.map φ).coeff f₂.natDegree = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simpa only [coeff_map, leadingCoeff, φ, eq_intCast] using h0
    -- Since P.content * f₁.lc * f₂.lc = P.lc = q * B.lc and q ∤ B.lc, q ∤ f₁.lc.
    have hlc_prod : P.content * (f₁.leadingCoeff * f₂.leadingCoeff) = q * B.leadingCoeff := by
      rw [← leadingCoeff_mul, ← hQf12, ← leadingCoeff_C P.content,
        ← leadingCoeff_mul, hPQ, hP_lc]
    have hnd_f1lc : ¬((q : ℤ) ∣ f₁.leadingCoeff) := by
      intro hf1_dvd
      obtain ⟨u, hu⟩ := hf1_dvd
      obtain ⟨v, hv⟩ := hq_dvd_f2lc
      have heq : q * (P.content * (q * (u * v))) = q * B.leadingCoeff := by
        calc
          q * (P.content * (q * (u * v))) = P.content * ((q * u) * (q * v)) := by ring
          _ = P.content * (f₁.leadingCoeff * f₂.leadingCoeff) := by rw [hu, hv]
          _ = q * B.leadingCoeff := hlc_prod
      have hB_eq : P.content * (q * (u * v)) = B.leadingCoeff := mul_left_cancel₀ hq_pos.ne' heq
      exact hndBlc ⟨P.content * (u * v), by linarith⟩
    -- Since deg(f₁ mod q) = 1 and q ∤ f₁.leadingCoeff, f₁.natDegree = 1.
    have hf1_deg1 : f₁.natDegree = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ f₁.natDegree := by omega
      have h0 : (f₁.map φ).coeff f₁.natDegree = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_map, ← leadingCoeff] at h0
      dsimp only [φ] at h0
      rw [eq_intCast] at h0
      exact hnd_f1lc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h0)
    -- Also q ∣ f₁.coeff 0 because (f₁ mod q)(0) * (f₂ mod q)(0) = 0 and f₂ mod q ≠ 0.
    have hq_dvd_f1c0 : (q : ℤ) ∣ f₁.coeff 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hprod0 : (f₁.map φ).coeff 0 * (f₂.map φ).coeff 0 = 0 := by
        rw [← mul_coeff_zero, ← Polynomial.map_mul, ← hQf12, hQ_mod']
        simp
      have hf2m_ne0 : f₂.map φ ≠ 0 := by
        intro h0
        exact hQ_mod_ne0 (by rw [hQf12, Polynomial.map_mul, h0, mul_zero])
      have hf2m0_ne0 : (f₂.map φ).coeff 0 ≠ 0 := by
        intro h0
        apply hf2m_ne0
        rw [eq_C_of_natDegree_eq_zero hf2m_deg, h0, map_zero]
      have h1 : (f₁.map φ).coeff 0 = 0 := (mul_eq_zero.1 hprod0).resolve_right hf2m0_ne0
      simpa only [coeff_map, φ, eq_intCast] using h1
    -- Let ρ = -(f₁.coeff 0) / f₁.leadingCoeff ∈ ℚ; then P(ρ) = 0 and |ρ| ≥ q / B.lc > 1.
    set e₀ : ℤ := f₁.coeff 0
    set e₁ : ℤ := f₁.leadingCoeff
    have hf1_eq : f₁ = C e₁ * X + C e₀ := by
      have h := eq_X_add_C_of_natDegree_le_one (le_of_eq hf1_deg1)
      have hlc1 : f₁.coeff 1 = e₁ := by simp [e₁, leadingCoeff, hf1_deg1]
      rwa [hlc1] at h
    have he0_ne0 : e₀ ≠ 0 := by
      intro h0
      have hP0_eq : P.coeff 0 = P.content * (e₀ * f₂.coeff 0) := by
        conv_lhs => rw [← hPQ, hQf12]
        rw [mul_coeff_zero, coeff_C_zero, mul_coeff_zero]
      rw [h0, zero_mul, mul_zero] at hP0_eq
      rw [hP0] at hP0_eq
      have : (0 : ℤ) < (D : ℤ) * q := mul_pos (by exact_mod_cast hD) hq_pos
      linarith
    have he1_ne0 : e₁ ≠ 0 := fun h0 ↦ hnd_f1lc (h0 ▸ dvd_zero _)
    have hq_le_e0 : (q : ℤ) ≤ |e₀| :=
      Int.le_of_dvd (abs_pos.2 he0_ne0) ((dvd_abs _ _).2 hq_dvd_f1c0)
    have he1_dvd_Blc : e₁ ∣ B.leadingCoeff := by
      have hdvd : e₁ ∣ q * B.leadingCoeff := ⟨P.content * f₂.leadingCoeff, by linarith⟩
      have hcop : IsCoprime e₁ (q : ℤ) := by
        rw [isCoprime_comm]
        exact hqZ.irreducible.coprime_iff_not_dvd.2 hnd_f1lc
      exact hcop.dvd_of_dvd_mul_left hdvd
    have he1_le_Blc : |e₁| ≤ B.leadingCoeff := Int.le_of_dvd hBlc ((abs_dvd _ _).2 he1_dvd_Blc)
    let ρ : ℚ := -(e₀ : ℚ) / (e₁ : ℚ)
    have he1_q_ne0 : (e₁ : ℚ) ≠ 0 := Int.cast_ne_zero.2 he1_ne0
    have hroot_f1 : f₁.eval₂ (Int.castRingHom ℚ) ρ = 0 := by
      rw [hf1_eq, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
      dsimp [ρ]
      field_simp [he1_q_ne0]
      ring
    have hroot_P : P.eval₂ (Int.castRingHom ℚ) ρ = 0 := by
      rw [← hPQ, hQf12, eval₂_mul, eval₂_mul, hroot_f1, zero_mul, mul_zero]
    have habs_rho_ge : (q : ℚ) / (B.leadingCoeff : ℚ) ≤ |ρ| := by
      have he1_abs_pos : (0 : ℚ) < |(e₁ : ℚ)| := abs_pos.2 he1_q_ne0
      have hBlc_q_pos : (0 : ℚ) < (B.leadingCoeff : ℚ) := by exact_mod_cast hBlc
      have he1_le_q : |(e₁ : ℚ)| ≤ (B.leadingCoeff : ℚ) := by exact_mod_cast he1_le_Blc
      have hq_le_q : (q : ℚ) ≤ |(e₀ : ℚ)| := by exact_mod_cast hq_le_e0
      have hrho_abs : |ρ| = |(e₀ : ℚ)| / |(e₁ : ℚ)| := by
        dsimp [ρ]; rw [abs_div, abs_neg]
      rw [hrho_abs, div_le_div_iff₀ hBlc_q_pos he1_abs_pos]
      nlinarith
    have hrho_ge1 : (1 : ℚ) ≤ |ρ| := by
      have hBlc_q_pos : (0 : ℚ) < (B.leadingCoeff : ℚ) := by exact_mod_cast hBlc
      have hq_gt_q : (B.leadingCoeff : ℚ) < (q : ℚ) := by exact_mod_cast hq_gt_Blc
      have : (1 : ℚ) < (q : ℚ) / (B.leadingCoeff : ℚ) := (one_lt_div hBlc_q_pos).2 hq_gt_q
      linarith
    -- Triangle inequality on P(ρ) = 0:
    -- q * B_n * |ρ|^n ≤ (q * ∑_{i < n} |B_i| + |A| + D * q) * |ρ|^(n-1).
    have hP_eval : P.eval₂ (Int.castRingHom ℚ) ρ =
        (P.leadingCoeff : ℚ) * ρ ^ B.natDegree +
          ∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i := by
      rw [eval₂_eq_sum_range, hP_deg, Finset.sum_range_succ, add_comm]
      simp only [eq_intCast, leadingCoeff, hP_deg]
    have hnorm_eq : |(P.leadingCoeff : ℚ) * ρ ^ B.natDegree| =
        |∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i| := by
      have hneg : (P.leadingCoeff : ℚ) * ρ ^ B.natDegree =
          -(∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i) := by linarith
      rw [hneg, abs_neg]
    have hsum_le : |∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i| ≤
        (∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)|) * |ρ| ^ (B.natDegree - 1) := by
      calc
        |∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i|
          ≤ ∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ) * ρ ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)| * |ρ| ^ (B.natDegree - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_pow]
            have hi_le : i ≤ B.natDegree - 1 := by
              rw [Finset.mem_range] at hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrho_ge1 hi_le) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)|) * |ρ| ^ (B.natDegree - 1) := by
            rw [Finset.sum_mul]
    have hP_coeff_sum : ∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)| ≤
        (q : ℚ) * ((∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D) := by
      have h0mem : 0 ∈ Finset.range B.natDegree := Finset.mem_range.2 (by omega)
      have h1mem : 1 ∈ Finset.range B.natDegree := Finset.mem_range.2 (by omega)
      have hpt : ∀ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)| ≤
          (if i = 0 then (D : ℚ) * q else 0) + (if i = 1 then |(A : ℚ)| else 0) +
            (q : ℚ) * |(B.coeff i : ℚ)| := by
        intro i _
        rw [hP_coeff i]
        push_cast
        have htri := abs_add_le
          ((if i = 0 then (D : ℚ) * (q : ℚ) else 0) + (if i = 1 then (A : ℚ) else 0))
          ((q : ℚ) * (B.coeff i : ℚ))
        have htri2 := abs_add_le (if i = 0 then (D : ℚ) * (q : ℚ) else 0)
          (if i = 1 then (A : ℚ) else 0)
        have ha1 : |if i = 0 then (D : ℚ) * (q : ℚ) else 0| =
            if i = 0 then (D : ℚ) * (q : ℚ) else 0 := by
          split_ifs
          · exact abs_of_nonneg (by positivity)
          · exact abs_zero
        have ha2 : |if i = 1 then (A : ℚ) else 0| = if i = 1 then |(A : ℚ)| else 0 := by
          split_ifs <;> simp
        have ha3 : |(q : ℚ) * (B.coeff i : ℚ)| = (q : ℚ) * |(B.coeff i : ℚ)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        have hcast : (((if i = 0 then ((D * q : ℕ) : ℤ) else 0) +
            (if i = 1 then A else 0) + (q : ℤ) * B.coeff i : ℤ) : ℚ) =
            (if i = 0 then (D : ℚ) * (q : ℚ) else 0) + (if i = 1 then (A : ℚ) else 0) +
            (q : ℚ) * (B.coeff i : ℚ) := by
          split_ifs <;> push_cast <;> ring
        linarith [htri, htri2, ha1, ha2, ha3, hcast]
      calc
        ∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)|
          ≤ ∑ i ∈ Finset.range B.natDegree,
              ((if i = 0 then (D : ℚ) * q else 0) + (if i = 1 then |(A : ℚ)| else 0) +
                (q : ℚ) * |(B.coeff i : ℚ)|) := Finset.sum_le_sum hpt
        _ = (D : ℚ) * q + |(A : ℚ)| +
              (q : ℚ) * ∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)| := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h0mem, h1mem, ↓reduceIte,
              Finset.mul_sum]
        _ ≤ (q : ℚ) *
              ((∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D) := by
            have hA_q : |(A : ℚ)| ≤ (M : ℚ) * D * q := by exact_mod_cast hA_bdd
            linarith
    have hrho_pow_pos : (0 : ℚ) < |ρ| ^ (B.natDegree - 1) := pow_pos (by linarith) _
    have hpow_split : |ρ| ^ B.natDegree = |ρ| * |ρ| ^ (B.natDegree - 1) := by
      have hsucc : B.natDegree = (B.natDegree - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ']
    have hPlc_abs : |(P.leadingCoeff : ℚ) * ρ ^ B.natDegree| =
        (q : ℚ) * (B.leadingCoeff : ℚ) * |ρ| * |ρ| ^ (B.natDegree - 1) := by
      rw [abs_mul, abs_pow, hP_lc, hpow_split]
      push_cast
      have hBlc_q : (0 : ℚ) < B.leadingCoeff := by exact_mod_cast hBlc
      rw [abs_of_nonneg (by positivity)]
      ring
    have hfinal : (q : ℚ) * (B.leadingCoeff : ℚ) * |ρ| ≤
        (q : ℚ) * ((∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D) := by
      have hle : (q : ℚ) * (B.leadingCoeff : ℚ) * |ρ| * |ρ| ^ (B.natDegree - 1) ≤
          (q : ℚ) * ((∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D) *
            |ρ| ^ (B.natDegree - 1) := by
        calc
          _ = |(P.leadingCoeff : ℚ) * ρ ^ B.natDegree| := hPlc_abs.symm
          _ = |∑ i ∈ Finset.range B.natDegree, (P.coeff i : ℚ) * ρ ^ i| := hnorm_eq
          _ ≤ (∑ i ∈ Finset.range B.natDegree, |(P.coeff i : ℚ)|) * |ρ| ^ (B.natDegree - 1) :=
              hsum_le
          _ ≤ _ := mul_le_mul_of_nonneg_right hP_coeff_sum hrho_pow_pos.le
      exact le_of_mul_le_mul_right hle hrho_pow_pos
    have hq_q_pos : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hBlc_rho : (B.leadingCoeff : ℚ) * |ρ| ≤
        (∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D :=
      le_of_mul_le_mul_left (by linarith) hq_q_pos
    have hq_le_Blc_rho : (q : ℚ) ≤ (B.leadingCoeff : ℚ) * |ρ| := by
      have hBlc_q_pos : (0 : ℚ) < (B.leadingCoeff : ℚ) := by exact_mod_cast hBlc
      exact (div_le_iff₀ hBlc_q_pos).1 habs_rho_ge |>.trans (le_of_eq (mul_comm _ _))
    have hq_big_q : (∑ i ∈ Finset.range B.natDegree, |(B.coeff i : ℚ)|) + (M : ℚ) * D + D +
        (B.leadingCoeff : ℚ) < (q : ℚ) := by
      have h := (Int.cast_lt (R := ℚ)).2 hq_big
      push_cast at h
      simpa only [Int.cast_abs] using h
    have hBlc_q_pos : (0 : ℚ) < (B.leadingCoeff : ℚ) := by exact_mod_cast hBlc
    linarith

/-- Clearing denominators of a rational polynomial: there exists `D > 0` and `B : ℤ[X]` with
`C (D : ℚ) * F = B.map (Int.castRingHom ℚ)`. -/
private theorem exists_clear_denoms (F : ℚ[X]) :
    ∃ (D : ℕ) (B : ℤ[X]), 0 < D ∧ C (D : ℚ) * F = B.map (Int.castRingHom ℚ) := by
  let D : ℕ := ∏ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (F.coeff i).pos
  let B : ℤ[X] := ∑ i ∈ Finset.range (F.natDegree + 1),
    monomial i ((F.coeff i).num * ((D / (F.coeff i).den : ℕ) : ℤ))
  refine ⟨D, B, hD, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_map]
  by_cases hi : i < F.natDegree + 1
  · have hmem : i ∈ Finset.range (F.natDegree + 1) := Finset.mem_range.2 hi
    have hdvd : (F.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hmem
    have hBi : B.coeff i = (F.coeff i).num * ((D / (F.coeff i).den : ℕ) : ℤ) := by
      simp only [B, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        hmem, ↓reduceIte]
    rw [hBi, map_mul, eq_intCast, eq_intCast, Int.cast_natCast]
    have hden_ne : ((F.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (F.coeff i).den_nz
    have hmul_den : ((F.coeff i).den : ℚ) * ((D / (F.coeff i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    conv_lhs => rw [← Rat.num_div_den (F.coeff i)]
    field_simp [hden_ne]
    rw [← hmul_den]
    ring
  · have h0F : F.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hnot : i ∉ Finset.range (F.natDegree + 1) := by simp [hi]
    have h0B : B.coeff i = 0 := by
      simp only [B, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        hnot, ↓reduceIte]
    simp [h0F, h0B]

/-- Density of primes in `𝒞(ℚ_ℤ[X])`: between any `a < b` with `1 ≤ (b - a).natDegree`, there
exists a `π₂`-prime `u` with `a < u < b`. -/
theorem exists_prime_between_of_diff_deg_pos {a b : PosConeRatIntConstPoly}
    (hab : a < b) (hdiff : 1 ≤ (b.val - a.val).natDegree) :
    ∃ u : PosConeRatIntConstPoly, aPi2 u ∧ a < u ∧ u < b := by
  have hba_pos : 0 < (b.val - a.val).leadingCoeff := (lt_iff a b).1 hab
  have hb_ne0 : b.val ≠ 0 := by
    intro h0
    have hneg : (-a.val).leadingCoeff > 0 := by simpa [h0] using hba_pos
    rcases a.nonneg with ha0 | hapos
    · simp [ha0] at hneg
    · rw [leadingCoeff_neg] at hneg; linarith
  have hb_pos : 0 < b.val.leadingCoeff := b.nonneg.resolve_left hb_ne0
  have ha_le_b_deg : a.val.natDegree ≤ b.val.natDegree := by
    by_contra hgt
    have hpos : 0 < (a.val - b.val).leadingCoeff :=
      polyPos_sub_of_natDegree_lt (by omega)
        (a.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hgt))
    have hneg : (b.val - a.val).leadingCoeff < 0 := by
      rw [show b.val - a.val = -(a.val - b.val) by ring, leadingCoeff_neg]
      linarith
    linarith
  have hk_le_n : (b.val - a.val).natDegree ≤ b.val.natDegree :=
    le_trans (natDegree_sub_le b.val a.val) (max_le le_rfl ha_le_b_deg)
  set n : ℕ := b.val.natDegree
  set k : ℕ := (b.val - a.val).natDegree
  have hck_lt : a.val.coeff k < b.val.coeff k := by
    have hlc : (b.val - a.val).leadingCoeff = b.val.coeff k - a.val.coeff k := by
      rw [leadingCoeff, coeff_sub]
    linarith
  have hcoeff_eq : ∀ i, k < i → a.val.coeff i = b.val.coeff i := by
    intro i hi
    have h0 : (b.val - a.val).coeff i = 0 := coeff_eq_zero_of_natDegree_lt hi
    rw [coeff_sub] at h0
    linarith
  -- Case 1: n = 1 (hence k = 1).
  by_cases hn1 : n = 1
  · have hk1 : k = 1 := by omega
    have ha1_nn : 0 ≤ a.val.coeff 1 := by
      rcases a.nonneg with ha0 | hapos
      · simp [ha0]
      · by_cases ha1 : a.val.natDegree = 1
        · rw [leadingCoeff, ha1] at hapos; linarith
        · have ha0d : a.val.natDegree = 0 := by omega
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    let r : ℚ := (a.val.coeff 1 + b.val.coeff 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; rw [hk1] at hck_lt; linarith
    refine ⟨linearPrime r hr_pos, linearPrime_aPi2 hr_pos, ?_, ?_⟩
    · simp only [lt_iff, linearPrime_val]
      have ha_eq : a.val = C (a.val.coeff 1) * X + C (a.val.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by omega)
      have hsub : (C r * X + 1) - a.val =
          C (r - a.val.coeff 1) * X + C (1 - a.val.coeff 0) := by
        conv_lhs => rw [ha_eq]
        rw [map_sub, map_sub, C.map_one]; ring
      have hne : r - a.val.coeff 1 ≠ 0 := by dsimp [r]; rw [hk1] at hck_lt; linarith
      have hlt : (C (1 - a.val.coeff 0)).degree < (C (r - a.val.coeff 1) * X).degree := by
        rw [degree_C_mul_X hne]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      dsimp [r]; rw [hk1] at hck_lt; linarith
    · simp only [lt_iff, linearPrime_val]
      have hb_eq : b.val = C (b.val.coeff 1) * X + C (b.val.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by omega)
      have hsub : b.val - (C r * X + 1) =
          C (b.val.coeff 1 - r) * X + C (b.val.coeff 0 - 1) := by
        conv_lhs => rw [hb_eq]
        rw [map_sub, map_sub, C.map_one]; ring
      have hne : b.val.coeff 1 - r ≠ 0 := by dsimp [r]; rw [hk1] at hck_lt; linarith
      have hlt : (C (b.val.coeff 0 - 1)).degree < (C (b.val.coeff 1 - r) * X).degree := by
        rw [degree_C_mul_X hne]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      dsimp [r]; rw [hk1] at hck_lt; linarith
  -- Case 2: n ≥ 2. Build F = ∑_{i=2}^n c_i X^i and choose A, q for `irreducible_rat_perturbed`.
  · have hn2 : 2 ≤ n := by omega
    let r_k : ℚ := (a.val.coeff k + b.val.coeff k) / 2
    let F : ℚ[X] := ∑ i ∈ Finset.Icc 2 n,
      monomial i (if i = k then r_k else b.val.coeff i)
    have hF_coeff : ∀ i, F.coeff i =
        if 2 ≤ i ∧ i ≤ n then (if i = k then r_k else b.val.coeff i) else 0 := by
      intro i
      simp only [F, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_Icc]
    have hF0 : F.coeff 0 = 0 := by simp [hF_coeff]
    have hF1 : F.coeff 1 = 0 := by simp [hF_coeff]
    have hFn_pos : 0 < F.coeff n := by
      rw [hF_coeff n]
      simp only [hn2, le_rfl, and_self, ↓reduceIte]
      split_ifs with hnk
      · dsimp [r_k]
        have ha_n_nn : 0 ≤ a.val.coeff n := by
          rcases a.nonneg with ha0 | hapos
          · simp [ha0]
          · by_cases had : a.val.natDegree = n
            · rw [leadingCoeff, had] at hapos; linarith
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        have hb_n_pos : 0 < b.val.coeff n := by rwa [← leadingCoeff]
        rw [← hnk]
        linarith
      · rwa [← leadingCoeff]
    have hF_deg : F.natDegree = n := by
      apply le_antisymm
      · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
        have hnot : ¬(2 ≤ i ∧ i ≤ n) := by omega
        simp only [hF_coeff i, hnot, ↓reduceIte]
      · exact le_natDegree_of_ne_zero hFn_pos.ne'
    obtain ⟨D, B, hD, hDB⟩ := exists_clear_denoms F
    have hD_q_pos : (0 : ℚ) < D := by exact_mod_cast hD
    have hB_coeff_eq : ∀ i, (B.coeff i : ℚ) = (D : ℚ) * F.coeff i := by
      intro i
      have h := congrArg (fun g : ℚ[X] ↦ g.coeff i) hDB
      simpa only [coeff_C_mul, coeff_map, eq_intCast] using h.symm
    have hB0 : B.coeff 0 = 0 := by
      have h : (B.coeff 0 : ℚ) = 0 := by rw [hB_coeff_eq 0, hF0, mul_zero]
      exact_mod_cast h
    have hB1 : B.coeff 1 = 0 := by
      have h : (B.coeff 1 : ℚ) = 0 := by rw [hB_coeff_eq 1, hF1, mul_zero]
      exact_mod_cast h
    have hB_deg : B.natDegree = n := by
      have h1 := congrArg Polynomial.natDegree hDB
      rw [natDegree_C_mul hD_q_pos.ne', natDegree_map_eq_of_injective Int.cast_injective, hF_deg]
        at h1
      exact h1.symm
    have hBlc : 0 < B.leadingCoeff := by
      have h : (B.leadingCoeff : ℚ) = (D : ℚ) * F.coeff n := by
        rw [leadingCoeff, hB_deg, hB_coeff_eq n]
      have hpos : (0 : ℚ) < B.leadingCoeff := by rw [h]; exact mul_pos hD_q_pos hFn_pos
      exact_mod_cast hpos
    -- Choose bound M and prime q, and integer A (1 if k ≥ 2, or in (Dqα, Dqβ) if k = 1).
    let M : ℕ := Nat.ceil (max (|a.val.coeff 1| + |b.val.coeff 1| + 1) 1)
    let bound_base : ℕ :=
      ((∑ i ∈ Finset.range B.natDegree, |B.coeff i|) + (M : ℤ) * D + D + B.leadingCoeff).toNat + 1
    let bound_gap : ℕ := Nat.ceil (3 / ((D : ℚ) * (b.val.coeff k - a.val.coeff k))) + 1
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max bound_base bound_gap + 2)
    have hq_big : (∑ i ∈ Finset.range B.natDegree, |B.coeff i|) + (M : ℤ) * D + D +
        B.leadingCoeff < (q : ℤ) := by
      have h1 : bound_base < q := by omega
      have h2 : (∑ i ∈ Finset.range B.natDegree, |B.coeff i|) + (M : ℤ) * D + D +
          B.leadingCoeff ≤ (bound_base : ℤ) - 1 := by
        dsimp [bound_base]; omega
      omega
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq_prime.pos
    have hDq_pos : (0 : ℚ) < (D : ℚ) * q := mul_pos hD_q_pos hq_pos
    have hA_ex : ∃ A : ℤ, ¬((q : ℤ) ∣ A) ∧ |A| ≤ (M : ℤ) * D * q ∧
        (k = 1 → a.val.coeff 1 < (A : ℚ) / ((D : ℚ) * q) ∧
          (A : ℚ) / ((D : ℚ) * q) < b.val.coeff 1) := by
      by_cases hk1 : k = 1
      · have hgap : (3 : ℚ) < (D : ℚ) * q * (b.val.coeff 1 - a.val.coeff 1) := by
          have h1 : (bound_gap : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : bound_gap ≤ q)
          have h2k : 3 / ((D : ℚ) * (b.val.coeff k - a.val.coeff k)) < (bound_gap : ℚ) := by
            dsimp [bound_gap]
            have hle := Nat.le_ceil (3 / ((D : ℚ) * (b.val.coeff k - a.val.coeff k)))
            push_cast; linarith
          have h2 : 3 / ((D : ℚ) * (b.val.coeff 1 - a.val.coeff 1)) < (bound_gap : ℚ) := by
            rwa [hk1] at h2k
          have hpos_d : 0 < (D : ℚ) * (b.val.coeff 1 - a.val.coeff 1) := by
            rw [← hk1]; exact mul_pos hD_q_pos (sub_pos.2 hck_lt)
          have h3 : 3 / ((D : ℚ) * (b.val.coeff 1 - a.val.coeff 1)) < (q : ℚ) :=
            lt_of_lt_of_le h2 h1
          have h4 := (div_lt_iff₀ hpos_d).1 h3
          linarith
        let m : ℤ := ⌊(D : ℚ) * q * a.val.coeff 1⌋ + 1
        have hm_gt : (D : ℚ) * q * a.val.coeff 1 < (m : ℚ) := by
          dsimp [m]; push_cast; exact Int.lt_floor_add_one _
        have hm1_lt : ((m + 1 : ℤ) : ℚ) < (D : ℚ) * q * b.val.coeff 1 := by
          dsimp [m]; push_cast
          have hfl : (⌊(D : ℚ) * q * a.val.coeff 1⌋ : ℚ) ≤ (D : ℚ) * q * a.val.coeff 1 :=
            Int.floor_le _
          linarith
        have hM_ge : |a.val.coeff 1| + |b.val.coeff 1| + 1 ≤ (M : ℚ) := by
          exact le_trans (le_max_left _ _) (Nat.le_ceil _)
        have hA_bound : ∀ t : ℤ, (D : ℚ) * q * a.val.coeff 1 < (t : ℚ) →
            (t : ℚ) < (D : ℚ) * q * b.val.coeff 1 → |t| ≤ (M : ℤ) * D * q := by
          intro t hlo hhi
          have hq_abs : |(t : ℚ)| ≤ (M : ℚ) * D * q := by
            rw [abs_le]
            have ha_le : -(M : ℚ) ≤ a.val.coeff 1 := by
              linarith [neg_abs_le (a.val.coeff 1), abs_nonneg (b.val.coeff 1)]
            have hb_le : b.val.coeff 1 ≤ (M : ℚ) := by
              linarith [le_abs_self (b.val.coeff 1), abs_nonneg (a.val.coeff 1)]
            have hlo' : -((M : ℚ) * D * q) ≤ (D : ℚ) * q * a.val.coeff 1 := by
              have hmul := mul_le_mul_of_nonneg_left ha_le hDq_pos.le
              linarith
            have hhi' : (D : ℚ) * q * b.val.coeff 1 ≤ (M : ℚ) * D * q := by
              have hmul := mul_le_mul_of_nonneg_left hb_le hDq_pos.le
              linarith
            constructor <;> linarith
          exact_mod_cast hq_abs
        by_cases hqm : (q : ℤ) ∣ m
        · have hnd : ¬((q : ℤ) ∣ m + 1) := by
            intro hqm1
            have h1 : (q : ℤ) ∣ 1 := by
              have := dvd_sub hqm1 hqm
              rwa [add_sub_cancel_left] at this
            have hle1 : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
            have hq2 : 2 ≤ q := hq_prime.two_le
            omega
          refine ⟨m + 1, hnd, hA_bound (m + 1) (by push_cast; linarith) hm1_lt, fun _ ↦ ?_⟩
          exact ⟨(lt_div_iff₀ hDq_pos).2 (by push_cast; linarith),
            (div_lt_iff₀ hDq_pos).2 (by linarith)⟩
        · refine ⟨m, hqm, hA_bound m hm_gt (by push_cast at hm1_lt; linarith), fun _ ↦ ?_⟩
          exact ⟨(lt_div_iff₀ hDq_pos).2 (by linarith),
            (div_lt_iff₀ hDq_pos).2 (by push_cast at hm1_lt; linarith)⟩
      · refine ⟨1, ?_, ?_, fun h ↦ False.elim (hk1 h)⟩
        · intro hq1
          have := Int.le_of_dvd zero_lt_one hq1
          have := hq_prime.two_le
          omega
        · have hM1 : 1 ≤ M := by
            have hle : (1 : ℚ) ≤ M := le_trans (le_max_right _ _) (Nat.le_ceil _)
            exact_mod_cast hle
          have h1 : 1 ≤ M * D * q := Nat.mul_pos (Nat.mul_pos (by omega) hD) hq_prime.pos
          have : (1 : ℤ) ≤ (M : ℤ) * D * q := by exact_mod_cast h1
          simpa using this
    obtain ⟨A, hndA, hA_bdd, hA_int⟩ := hA_ex
    -- Construct u = 1 + (A / (D * q)) * X + F ∈ 𝒞(ℚ_ℤ[X]).
    let uval : ℚ[X] := 1 + C ((A : ℚ) / ((D : ℚ) * q)) * X + F
    have hu_coeff : ∀ i, uval.coeff i =
        (if i = 0 then (1 : ℚ) else 0) + (if i = 1 then (A : ℚ) / ((D : ℚ) * q) else 0) +
          F.coeff i := by
      intro i
      simp only [uval, coeff_add, coeff_one, coeff_C_mul_X]
    have hu0 : uval.coeff 0 = 1 := by rw [hu_coeff 0, hF0]; simp
    have hu_deg : uval.natDegree = n := by
      apply le_antisymm
      · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
        rw [hu_coeff i]
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        have hFi : F.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hi0, hi1, hFi]
      · apply le_natDegree_of_ne_zero
        rw [hu_coeff n]
        have hn0 : n ≠ 0 := by omega
        have hn1' : n ≠ 1 := by omega
        simp [hn0, hn1', hFn_pos.ne']
    have hu_lc : 0 < uval.leadingCoeff := by
      rw [leadingCoeff, hu_deg, hu_coeff n]
      have hn0 : n ≠ 0 := by omega
      have hn1' : n ≠ 1 := by omega
      simpa [hn0, hn1'] using hFn_pos
    let u : PosConeRatIntConstPoly := ⟨uval, ⟨1, by simp [hu0]⟩, Or.inr hu_lc⟩
    -- Prove Irreducible uval by scaling by D * q and applying `irreducible_rat_perturbed`.
    have hu_irr : Irreducible uval := by
      have hscale : C ((D : ℚ) * q) * uval =
          (C ((D * q : ℕ) : ℤ) + C A * X + C (q : ℤ) * B).map (Int.castRingHom ℚ) := by
        ext i
        rw [coeff_C_mul, hu_coeff i, coeff_map, coeff_add, coeff_add, coeff_C, coeff_C_mul,
          coeff_X, coeff_C_mul]
        have hBi := hB_coeff_eq i
        have hDq_ne : (D : ℚ) * q ≠ 0 := hDq_pos.ne'
        by_cases h0 : i = 0
        · subst h0
          simp [hBi]; ring
        · by_cases h1 : i = 1
          · subst h1
            simp [hBi]; field_simp [hDq_ne]
          · have h1' : ¬(1 = i) := fun h ↦ h1 h.symm
            simp [h0, h1, h1', hBi]; ring
      have hirrP := irreducible_rat_perturbed (by omega : 2 ≤ B.natDegree) hB0 hB1 hBlc hD
        hq_prime hndA hA_bdd hq_big
      rw [← hscale] at hirrP
      have hu : IsUnit (C ((D : ℚ) * q)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hDq_pos.ne')
      exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).2 hirrP
    -- Prove a < u and u < b by comparing coefficients at degree ≥ k.
    have hu_gt_a : a < u := by
      simp only [lt_iff, u]
      have htop_eq : ∀ i, k < i → (uval - a.val).coeff i = 0 := by
        intro i hi
        rw [coeff_sub, hu_coeff i, hcoeff_eq i hi, hF_coeff i]
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        have hik : i ≠ k := by omega
        simp only [hi0, hi1, hik, ↓reduceIte, zero_add]
        by_cases hin : i ≤ n
        · have hi2 : 2 ≤ i := by omega
          simp [hi2, hin]
        · have hb0 : b.val.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hin, hb0]
      have hck_pos : 0 < (uval - a.val).coeff k := by
        rw [coeff_sub, hu_coeff k]
        by_cases hk1 : k = 1
        · rw [hk1, hF1]
          simp only [one_ne_zero, ↓reduceIte, zero_add, add_zero]
          linarith [(hA_int hk1).1]
        · have hk2 : 2 ≤ k := by omega
          have hk0 : k ≠ 0 := by omega
          rw [hF_coeff k]
          simp only [hk0, hk1, hk2, hk_le_n, and_self, ↓reduceIte, zero_add]
          dsimp [r_k]
          linarith
      have hd_eq : (uval - a.val).natDegree = k := by
        apply le_antisymm
        · exact natDegree_le_iff_coeff_eq_zero.2 htop_eq
        · exact le_natDegree_of_ne_zero hck_pos.ne'
      rw [leadingCoeff, hd_eq]
      exact hck_pos
    have hu_lt_b : u < b := by
      simp only [lt_iff, u]
      have htop_eq : ∀ i, k < i → (b.val - uval).coeff i = 0 := by
        intro i hi
        rw [coeff_sub, hu_coeff i, hF_coeff i]
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        have hik : i ≠ k := by omega
        simp only [hi0, hi1, hik, ↓reduceIte, zero_add]
        by_cases hin : i ≤ n
        · have hi2 : 2 ≤ i := by omega
          simp [hi2, hin]
        · have hb0 : b.val.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hin, hb0]
      have hck_pos : 0 < (b.val - uval).coeff k := by
        rw [coeff_sub, hu_coeff k]
        by_cases hk1 : k = 1
        · rw [hk1, hF1]
          simp only [one_ne_zero, ↓reduceIte, zero_add, add_zero]
          linarith [(hA_int hk1).2]
        · have hk2 : 2 ≤ k := by omega
          have hk0 : k ≠ 0 := by omega
          rw [hF_coeff k]
          simp only [hk0, hk1, hk2, hk_le_n, and_self, ↓reduceIte, zero_add]
          dsimp [r_k]
          linarith
      have hd_eq : (b.val - uval).natDegree = k := by
        apply le_antisymm
        · exact natDegree_le_iff_coeff_eq_zero.2 htop_eq
        · exact le_natDegree_of_ne_zero hck_pos.ne'
      rw [leadingCoeff, hd_eq]
      exact hck_pos
    exact ⟨u, (aPi2_of_natDegree_pos_iff (show 1 ≤ u.val.natDegree by dsimp [u]; omega)).2
      ⟨Or.inl hu0, hu_irr⟩, hu_gt_a, hu_lt_b⟩

/-- No three consecutive primes in `𝒞(ℚ_ℤ[X])` can end at a nonstandard prime (Section 5). -/
theorem no_three_consec_nonstandard_primes {r p q : PosConeRatIntConstPoly}
    (hrp : aConsecPrime r p) (hpq : aConsecPrime p q) (hq : 1 ≤ q.val.natDegree) : False := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  have hdiff0 : ∀ {a b : PosConeRatIntConstPoly},
      aConsecPrime a b → 1 ≤ b.val.natDegree →
      (b.val - a.val).natDegree = 0 ∧ 1 ≤ a.val.natDegree ∧
      a.val.coeff 0 = -1 ∧ b.val.coeff 0 = 1 := by
    intro a b hab hbdeg
    have hdiff_zero : (b.val - a.val).natDegree = 0 := by
      by_contra hne0
      obtain ⟨u, hu_pi, hau, hub⟩ :=
        exists_prime_between_of_diff_deg_pos ((aLT_arithStructureOf _ _).1 hab.lt) (by omega)
      exact pa_not_lt_of_le (hab.le_of_lt_pi2 ((aLT_arithStructureOf _ _).2 hau) hu_pi)
        ((aLT_arithStructureOf _ _).2 hub)
    have hadeg : 1 ≤ a.val.natDegree := by
      by_contra hlt
      have ha0 : a.val.natDegree = 0 := by omega
      have hsub_deg : (b.val - a.val).natDegree = b.val.natDegree := by
        have hlt_deg : a.val.natDegree < b.val.natDegree := by omega
        exact natDegree_sub_eq_left_of_natDegree_lt hlt_deg
      omega
    have ha_pm1 := ((aPi2_of_natDegree_pos_iff hadeg).1 hab.left_pi2).1
    have hb_pm1 := ((aPi2_of_natDegree_pos_iff hbdeg).1 hab.right_pi2).1
    have hpos : 0 < b.val.coeff 0 - a.val.coeff 0 := by
      have hlc : (b.val - a.val).leadingCoeff = b.val.coeff 0 - a.val.coeff 0 := by
        rw [leadingCoeff, hdiff_zero, coeff_sub]
      rw [← hlc]
      exact (lt_iff a b).1 ((aLT_arithStructureOf _ _).1 hab.lt)
    rcases ha_pm1 with ha1 | ham1 <;> rcases hb_pm1 with hb1 | hbm1
    · linarith
    · linarith
    · exact ⟨hdiff_zero, hadeg, ham1, hb1⟩
    · linarith
  have ⟨_, hpdeg, hp_neg, _⟩ := hdiff0 hpq hq
  have ⟨_, _, _, hp_pos⟩ := hdiff0 hrp hpdeg
  linarith

/-- `𝒞(ℚ_ℤ[X])` satisfies Axiom `A19` (Section 5). -/
theorem models_ax19 : PosConeRatIntConstPoly ⊨ ax19 := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [realize_ax19]
  intro r p q ⟨hq17, hrp, hpq⟩
  by_cases hqdeg : 1 ≤ q.val.natDegree
  · exact False.elim (no_three_consec_nonstandard_primes hrp hpq hqdeg)
  · have hqd0 : q.val.natDegree = 0 := by omega
    have hq_nat : ∃ qn : ℕ, q = aNum qn := by
      obtain ⟨zq, hzq⟩ := q.coeff_zero_int
      have hqeq : q.val = C (zq : ℚ) := by rw [eq_C_of_natDegree_eq_zero hqd0, hzq]
      have hqpos : 0 < zq := by
        have h1q : aLT aZero q := pa_pos_of_pi2 hpq.right_pi2
        have hlc : q.val.leadingCoeff = (zq : ℚ) := by rw [hqeq, leadingCoeff_C]
        have h0 : 0 < (q.val - 0).leadingCoeff := by
          have := (lt_iff _ _).1 ((aLT_arithStructureOf _ _).1 h1q)
          simpa only [aZero_arithStructureOf, zero_val] using this
        rw [sub_zero, hlc] at h0
        exact_mod_cast h0
      refine ⟨zq.toNat, PosConeRatIntConstPoly.ext ?_⟩
      rw [hqeq, aNum_val]
      congr 1
      have : (zq.toNat : ℤ) = zq := Int.toNat_of_nonneg hqpos.le
      exact_mod_cast this.symm
    obtain ⟨qn, rfl⟩ := hq_nat
    obtain ⟨pn, hpn_lt, rfl⟩ := pa_lt_aNum_iff.1 hpq.lt
    obtain ⟨rn, hrn_lt, rfl⟩ := pa_lt_aNum_iff.1 hrp.lt
    have hq17_n : 17 < qn := pa_aNum_lt_iff.1 hq17
    have hr_prime : Nat.Prime rn := by
      by_contra h; exact pa_not_pi2_aNum_of_not_prime h hrp.left_pi2
    have hp_prime : Nat.Prime pn := by
      by_contra h; exact pa_not_pi2_aNum_of_not_prime h hrp.right_pi2
    have hq_prime : Nat.Prime qn := by
      by_contra h; exact pa_not_pi2_aNum_of_not_prime h hpq.right_pi2
    have hmid1 : ∀ u, rn < u → Nat.Prime u → pn ≤ u := fun u hu hup ↦
      pa_aNum_le_iff.1 (hrp.le_of_lt_pi2 (pa_aNum_strictMono hu) (aPi2_aNum_of_prime hup))
    have hmid2 : ∀ u, pn < u → Nat.Prime u → qn ≤ u := fun u hu hup ↦
      pa_aNum_le_iff.1 (hpq.le_of_lt_pi2 (pa_aNum_strictMono hu) (aPi2_aNum_of_prime hup))
    have hlt := nat_ax19 hq17_n hr_prime hp_prime hq_prime hrn_lt hpn_lt hmid1 hmid2
    rw [← pa_aNum_mul, ← pa_aNum_mul, ← pa_aNum_mul]
    exact pa_aNum_strictMono hlt

end PosConeRatIntConstPoly

/-- **Section 5 independence result**: `PA⁻, A19, A20 ⊭ A17` (witnessed by `𝒞(ℚ_ℤ[X])`). -/
theorem independence_ax17 : ¬((paMinus ∪ {ax19, ax20}) ⊨ᵇ ax17) := by
  intro h
  have hM : PosConeRatIntConstPoly ⊨ (paMinus ∪ {ax19, ax20}) := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with hpa | hrest
    · exact PosConeRatIntConstPoly.models_paMinus.realize_of_mem φ hpa
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrest
      rcases hrest with rfl | rfl
      · exact PosConeRatIntConstPoly.models_ax19
      · exact PosConeRatIntConstPoly.models_ax20
  exact PosConeRatIntConstPoly.not_models_ax17 (h.realize_sentence PosConeRatIntConstPoly)

/-- **Section 5 independence result**: `PA⁻, A19, A20 ⊭ A16` (witnessed by `𝒞(ℚ_ℤ[X])`). -/
theorem independence_ax16 : ¬((paMinus ∪ {ax19, ax20}) ⊨ᵇ ax16) := by
  intro h
  have hM : PosConeRatIntConstPoly ⊨ (paMinus ∪ {ax19, ax20}) := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with hpa | hrest
    · exact PosConeRatIntConstPoly.models_paMinus.realize_of_mem φ hpa
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrest
      rcases hrest with rfl | rfl
      · exact PosConeRatIntConstPoly.models_ax19
      · exact PosConeRatIntConstPoly.models_ax20
  exact PosConeRatIntConstPoly.not_models_ax16 (h.realize_sentence PosConeRatIntConstPoly)

end Papers.arxiv_2506_08256
