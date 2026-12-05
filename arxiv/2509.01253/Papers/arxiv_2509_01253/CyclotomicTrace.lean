module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Philippe Chartier, Akash
   Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie,
   Martijn de Vos, Milos Vujasinovic, "Practical and Private Hybrid ML Inference with Fully
   Homomorphic Encryption", arXiv:2509.01253, https://arxiv.org/abs/2509.01253. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Partial Trace Extraction and LWE/RLWE Decryption (`arXiv:2509.01253`)

This module formalizes the algebraic and cryptographic foundations of Sections 2 and 4.4 and
Appendix B of Biswas et al., *"Practical and Private Hybrid ML Inference with Fully Homomorphic
Encryption"* (`arXiv:2509.01253`):

1. **Discrete-torus projection and LWE/RLWE decryption correctness** (Section 2.1):
   `torusProj`, `lwe_decrypt_correct`, and `rlwe_decrypt_correct`.
2. **Prime-power cyclotomic tower and dual basis** (Sections 2.3 and 4.4):
   for a prime `t` and exponent `α ≥ 1` with `M = t ^ α` and `N = φ(M)`, the canonical
   Galois automorphisms `galoisAut`, conjugation `conj`, towering intermediate fields
   `subField`, trace-conjugate inner product `traceInner`, explicit two-term dual basis
   `dualBasis`, biorthogonality (`traceInner_pow_dualBasis`), and coefficient extraction
   (`traceInner_linearComb_dualBasis`).
3. **Partial trace factorization and Lemma 1 (`lem:partial_trace_extraction`)**
   (Section 4.4, `main.tex:386–393`; Appendix B, `main.tex:878–888`):
   the lifted step-trace operators `stepTrace` and cumulative partial traces
   `partialTraceLift`, their exact agreement with Mathlib's `Algebra.trace` on the tower
   subfields (`partialTraceLift_eq_algebraTrace_on_subField`), the full-trace factorization
   `algebraTrace_subField_comp_partialTraceLift`, Lemma 1 (`partial_trace_extraction_gamma_one`,
   `partial_trace_extraction_gamma_two`), fast-packing kernel annihilation
   (`fast_packing_kernel_invariant`), and the `γ = 1` key-switch count bound
   (`keySwitches_gamma_one_bounds`, Section 4.4, `main.tex:443`).

All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_01253

open Polynomial IsCyclotomicExtension

/-! ### Section 2.1: Discrete-torus projection and LWE / RLWE decryption correctness -/

/-- Rounding projection `π_p(ξ) = ⌊p · ξ⌉ / p` onto the discrete torus `T_p = (1 / p) ℤ`
(Section 2.1, `main.tex:255`). -/
noncomputable def torusProj (p : ℕ) (ξ : ℝ) : ℝ :=
  (round ((p : ℝ) * ξ) : ℝ) / (p : ℝ)

/-- Fundamental rounding correctness on the discrete torus: if `μ = m / p` for an integer `m`
and the error satisfies `|e| < 1 / (2p)`, then `π_p(μ + e) = μ` (and shifting by any integer
`k` shifts the projected value by `k`, i.e. preserves the value modulo `1`). -/
theorem torusProj_add_err_eq {p : ℕ} (hp : 0 < p) (m k : ℤ) {e : ℝ}
    (he : |e| < 1 / (2 * (p : ℝ))) :
    torusProj p ((m : ℝ) / (p : ℝ) + (k : ℝ) + e) = (m : ℝ) / (p : ℝ) + (k : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmul : (p : ℝ) * ((m : ℝ) / (p : ℝ) + (k : ℝ) + e) =
      ((m + (p : ℤ) * k : ℤ) : ℝ) + (p : ℝ) * e := by
    push_cast
    field_simp [hpR.ne']
  have hpe : |(p : ℝ) * e| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hpR]
    have h1 := mul_lt_mul_of_pos_left he hpR
    have h2 : (p : ℝ) * (1 / (2 * (p : ℝ))) = 1 / 2 := by field_simp [hpR.ne']
    linarith
  have hpe_bounds := abs_lt.mp hpe
  have hround : round ((p : ℝ) * ((m : ℝ) / (p : ℝ) + (k : ℝ) + e)) = m + (p : ℤ) * k := by
    rw [hmul, round_eq_iff]
    exact ⟨by linarith, by linarith⟩
  unfold torusProj
  rw [hround]
  push_cast
  field_simp [hpR.ne']

/-- **LWE decryption correctness** (Section 2.1, `main.tex:253-255`): for a secret key `s`, mask
`a`, discrete-torus message `μ = m / p`, and ciphertext `b = ∑ i, s_i a_i + μ + e + k` (where
`k ∈ ℤ` accounts for reduction modulo `1`), decryption `π_p(b - ∑ i, s_i a_i)` recovers `μ`
modulo `1` whenever `|e| < 1 / (2p)`. -/
theorem lwe_decrypt_correct {ι : Type*} [Fintype ι] {p : ℕ} (hp : 0 < p)
    (s a : ι → ℝ) (m k : ℤ) {e : ℝ} (he : |e| < 1 / (2 * (p : ℝ))) :
    let μ : ℝ := (m : ℝ) / (p : ℝ)
    let b : ℝ := (∑ i, s i * a i) + μ + e + (k : ℝ)
    torusProj p (b - ∑ i, s i * a i) - (k : ℝ) = μ := by
  dsimp only
  have hsub : ((∑ i, s i * a i) + (m : ℝ) / (p : ℝ) + e + (k : ℝ)) - ∑ i, s i * a i =
      (m : ℝ) / (p : ℝ) + (k : ℝ) + e := by ring
  rw [hsub, torusProj_add_err_eq hp m k he]
  ring

/-- **RLWE decryption correctness** (Section 2.1, `main.tex:258-261`): applying `π_p`
coefficient-wise to `b - s * a = μ + err + k` (modulo `1` per coefficient) recovers every
message coefficient `μ_i = m_i / p` whenever `‖err‖_∞ < 1 / (2p)`. -/
theorem rlwe_decrypt_correct {N : ℕ} {p : ℕ} (hp : 0 < p)
    (sa : Fin N → ℝ) (m k : Fin N → ℤ) (err : Fin N → ℝ)
    (herr : ∀ i, |err i| < 1 / (2 * (p : ℝ))) :
    let μ : Fin N → ℝ := fun i => (m i : ℝ) / (p : ℝ)
    let b : Fin N → ℝ := fun i => sa i + μ i + err i + (k i : ℝ)
    ∀ i, torusProj p (b i - sa i) - (k i : ℝ) = μ i := by
  intro μ b i
  have hsub : b i - sa i = (m i : ℝ) / (p : ℝ) + (k i : ℝ) + err i := by
    simp only [b, μ]; ring
  rw [hsub, torusProj_add_err_eq hp (m i) (k i) (herr i)]
  simp only [μ]; ring

/-! ### Sections 2.3 and 4.4: Prime-power cyclotomic field tower, automorphisms, and dual basis -/

section CyclotomicTower

variable (t α : ℕ) [ht : Fact t.Prime]

private lemma prime_pos : 0 < t := ht.out.pos

private lemma pow_pos_of_prime : 0 < t ^ α := pow_pos (prime_pos t) α

private lemma neZero_pow : NeZero (t ^ α) := ⟨(pow_pos_of_prime t α).ne'⟩

private lemma neZero_pow_rat : NeZero ((t ^ α : ℕ) : ℚ) :=
  ⟨by exact_mod_cast (pow_pos_of_prime t α).ne'⟩

private lemma isCyclotomicExtension_pow :
    IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) := by
  have : NeZero ((t ^ α : ℕ) : ℚ) := neZero_pow_rat t α
  exact CyclotomicField.isCyclotomicExtension (t ^ α) ℚ

private lemma isGalois_pow : IsGalois ℚ (CyclotomicField (t ^ α) ℚ) := by
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  exact IsCyclotomicExtension.isGalois {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ)

/-- Primitive `(t ^ α)`-th root of unity generating `CyclotomicField (t ^ α) ℚ`. -/
noncomputable def zeta : CyclotomicField (t ^ α) ℚ :=
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  IsCyclotomicExtension.zeta (t ^ α) ℚ (CyclotomicField (t ^ α) ℚ)

/-- `zeta t α` is a primitive `(t ^ α)`-th root of unity. -/
theorem zeta_isPrimitiveRoot : IsPrimitiveRoot (zeta t α) (t ^ α) := by
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  exact IsCyclotomicExtension.zeta_spec (t ^ α) ℚ (CyclotomicField (t ^ α) ℚ)

/-- The Galois equivalence `Gal(CyclotomicField (t^α) ℚ / ℚ) ≃* (ZMod (t^α))ˣ`. -/
noncomputable def galoisEquiv :
    (CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ) ≃* (ZMod (t ^ α))ˣ :=
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  IsCyclotomicExtension.autEquivPow (CyclotomicField (t ^ α) ℚ)
    (Polynomial.cyclotomic.irreducible_rat (pow_pos_of_prime t α))

/-- The Galois automorphism `X ↦ X ^ d` of `CyclotomicField (t ^ α) ℚ` associated to any unit
`u : (ZMod (t ^ α))ˣ`. -/
noncomputable def galoisAutUnit (u : (ZMod (t ^ α))ˣ) :
    CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ :=
  (galoisEquiv t α).symm u

/-- The Galois automorphism `P(X) ↦ P(X ^ d)` for any natural number `d` coprime to `t ^ α`. -/
noncomputable def galoisAut (d : ℕ) (hd : Nat.Coprime d (t ^ α)) :
    CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ :=
  have : NeZero (t ^ α) := neZero_pow t α
  galoisAutUnit t α (ZMod.unitOfCoprime d hd)

/-- Action of `galoisAutUnit` on `zeta t α`. -/
theorem galoisAutUnit_zeta (u : (ZMod (t ^ α))ˣ) :
    galoisAutUnit t α u (zeta t α) = (zeta t α) ^ (u : ZMod (t ^ α)).val := by
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  exact IsCyclotomicExtension.autEquivPow_symm_apply_zeta
    (CyclotomicField (t ^ α) ℚ)
    (Polynomial.cyclotomic.irreducible_rat (pow_pos_of_prime t α)) u

/-- Action of `galoisAut d hd` on `zeta t α`: `ζ ↦ ζ ^ d`. -/
theorem galoisAut_zeta (d : ℕ) (hd : Nat.Coprime d (t ^ α)) :
    galoisAut t α d hd (zeta t α) = (zeta t α) ^ d := by
  have : NeZero (t ^ α) := neZero_pow t α
  unfold galoisAut
  rw [galoisAutUnit_zeta]
  have hval : ((ZMod.unitOfCoprime d hd : (ZMod (t ^ α))ˣ) : ZMod (t ^ α)).val = d % (t ^ α) := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  rw [hval]
  have hdiv : (t ^ α) * (d / t ^ α) + d % t ^ α = d := Nat.div_add_mod d (t ^ α)
  conv_rhs => rw [← hdiv, pow_add, pow_mul, (zeta_isPrimitiveRoot t α).pow_eq_one, one_pow, one_mul]

/-- Composition of Galois automorphisms corresponds to multiplication of exponents. -/
theorem galoisAut_mul (d₁ d₂ : ℕ) (h₁ : Nat.Coprime d₁ (t ^ α)) (h₂ : Nat.Coprime d₂ (t ^ α)) :
    galoisAut t α (d₁ * d₂) (h₁.mul_left h₂) = galoisAut t α d₁ h₁ * galoisAut t α d₂ h₂ := by
  have : NeZero (t ^ α) := neZero_pow t α
  apply (galoisEquiv t α).injective
  rw [map_mul]
  simp only [galoisAut, galoisAutUnit, MulEquiv.apply_symm_apply]
  ext
  simp [ZMod.coe_unitOfCoprime]

/-- Application of `galoisAut (d₁ * d₂)` is sequential composition. -/
theorem galoisAut_mul_apply (d₁ d₂ : ℕ) (h₁ : Nat.Coprime d₁ (t ^ α))
    (h₂ : Nat.Coprime d₂ (t ^ α)) (P : CyclotomicField (t ^ α) ℚ) :
    galoisAut t α (d₁ * d₂) (h₁.mul_left h₂) P =
      galoisAut t α d₁ h₁ (galoisAut t α d₂ h₂ P) := by
  rw [galoisAut_mul, AlgEquiv.mul_apply]

/-- Coprimality of `t ^ α - 1` with `t ^ α` (for `α ≥ 0`). -/
theorem coprime_pred_pow : Nat.Coprime (t ^ α - 1) (t ^ α) := by
  have h1 : 1 ≤ t ^ α := pow_pos_of_prime t α
  rw [Nat.coprime_self_sub_left h1]
  exact Nat.coprime_one_left _

/-- Complex conjugation `P(X) ↦ P(X ^ (M - 1))` on `CyclotomicField (t ^ α) ℚ`
(Section 4.4, `main.tex:381`). -/
noncomputable def conj : CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ :=
  galoisAut t α (t ^ α - 1) (coprime_pred_pow t α)

/-- Conjugation sends `ζ` to `ζ ^ (t ^ α - 1) = ζ⁻¹`. -/
theorem conj_zeta : conj t α (zeta t α) = (zeta t α) ^ (t ^ α - 1) :=
  galoisAut_zeta t α (t ^ α - 1) (coprime_pred_pow t α)

/-- Conjugation sends `ζ` to `ζ⁻¹`. -/
theorem conj_zeta_eq_inv : conj t α (zeta t α) = (zeta t α)⁻¹ := by
  rw [conj_zeta]
  have hζ := zeta_isPrimitiveRoot t α
  have hne : zeta t α ≠ 0 := hζ.ne_zero (pow_pos_of_prime t α).ne'
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel₀ hne, ← pow_succ, Nat.sub_add_cancel (pow_pos_of_prime t α), hζ.pow_eq_one]

/-- Conjugation sends `ζ ^ k` to `ζ ^ (-(k : ℤ))`. -/
theorem conj_zeta_pow (k : ℕ) : conj t α ((zeta t α) ^ k) = (zeta t α) ^ (-(k : ℤ)) := by
  rw [map_pow, conj_zeta_eq_inv, zpow_neg, zpow_natCast, inv_pow]

/-- The towering intermediate subfield `K_r = ℚ(ζ ^ (t ^ (α - r)))` for `0 ≤ r ≤ α`
(Section 2.3, `main.tex:276`). -/
noncomputable def subField (r : ℕ) : IntermediateField ℚ (CyclotomicField (t ^ α) ℚ) :=
  IntermediateField.adjoin ℚ {(zeta t α) ^ (t ^ (α - r))}

/-- `K_0 = ℚ` (the bottom intermediate field). -/
theorem subField_zero : subField t α 0 = ⊥ := by
  unfold subField
  rw [Nat.sub_zero, (zeta_isPrimitiveRoot t α).pow_eq_one]
  exact IntermediateField.adjoin_le_iff.mpr (by simp) |>.antisymm bot_le

/-- `K_α = K` (the top intermediate field). -/
theorem subField_self : subField t α α = ⊤ := by
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsCyclotomicExtension {t ^ α} ℚ (CyclotomicField (t ^ α) ℚ) :=
    isCyclotomicExtension_pow t α
  unfold subField
  rw [Nat.sub_self, pow_zero, pow_one]
  rw [eq_top_iff]
  intro x _
  have hmem : x ∈ Algebra.adjoin ℚ ({zeta t α} : Set (CyclotomicField (t ^ α) ℚ)) := by
    have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ)
      (zeta_isPrimitiveRoot t α)
    rw [htop]
    trivial
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ hmem

/-- The cyclotomic tower is monotone: `r ≤ s → K_r ≤ K_s` for `s ≤ α`. -/
theorem subField_mono {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ α) :
    subField t α r ≤ subField t α s := by
  unfold subField
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  have hsub : α - r = (α - s) + (s - r) := by omega
  rw [hsub, pow_add, pow_mul]
  exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _

/-- Geometric sum of an `m`-th root of unity: equals `m` if `ω = 1` and `0` otherwise. -/
private lemma geom_sum_root_of_unity {K : Type*} [Field K] [DecidableEq K]
    {ω : K} {m : ℕ} (hω : ω ^ m = 1) :
    ∑ x ∈ Finset.range m, ω ^ x = if ω = 1 then (m : K) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr h
    have hmul : (ω - 1) * ∑ x ∈ Finset.range m, ω ^ x = 0 := by
      rw [mul_geom_sum, hω, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hsub

/-- Full field trace of `ζ ^ k` (for `k : ℤ`) in `CyclotomicField (t ^ α) ℚ` when `1 ≤ α`:
- `t ^ (α - 1) * (t - 1)` if `t ^ α ∣ k`;
- `-t ^ (α - 1)` if `t ^ (α - 1) ∣ k` and `¬ (t ^ α ∣ k)`;
- `0` if `¬ (t ^ (α - 1) ∣ k)`. -/
theorem trace_zeta_zpow (hα : 1 ≤ α) (k : ℤ) :
    Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ) ((zeta t α) ^ k) =
      if ((t ^ α : ℕ) : ℤ) ∣ k then ((t ^ (α - 1) * (t - 1) : ℕ) : ℚ)
      else if ((t ^ (α - 1) : ℕ) : ℤ) ∣ k then -((t ^ (α - 1) : ℕ) : ℚ)
      else 0 := by
  classical
  have : NeZero (t ^ α) := neZero_pow t α
  have : IsGalois ℚ (CyclotomicField (t ^ α) ℚ) := isGalois_pow t α
  have hζ := zeta_isPrimitiveRoot t α
  have hinj : Function.Injective (algebraMap ℚ (CyclotomicField (t ^ α) ℚ)) :=
    (algebraMap ℚ (CyclotomicField (t ^ α) ℚ)).injective
  apply hinj
  rw [trace_eq_sum_automorphisms]
  have hsum_gal :
      ∑ σ : CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ, σ ((zeta t α) ^ k) =
      ∑ u : (ZMod (t ^ α))ˣ, ((zeta t α) ^ k) ^ (u : ZMod (t ^ α)).val := by
    refine Fintype.sum_equiv (galoisEquiv t α) _ _ fun σ => ?_
    have hσ : σ = galoisAutUnit t α (galoisEquiv t α σ) := by
      simp [galoisAutUnit]
    conv_lhs => rw [hσ]
    rw [map_zpow₀, galoisAutUnit_zeta, ← zpow_natCast (zeta t α), ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast]
    rfl
  rw [hsum_gal]
  set ω : CyclotomicField (t ^ α) ℚ := (zeta t α) ^ k
  have hωM : ω ^ (t ^ α) = 1 := by
    change ((zeta t α) ^ k) ^ (t ^ α) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hM : t ^ α = t * t ^ (α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
  have hunits :
      ∑ u : (ZMod (t ^ α))ˣ, ω ^ (u : ZMod (t ^ α)).val =
      (∑ x ∈ Finset.range (t ^ α), ω ^ x) - ∑ y ∈ Finset.range (t ^ (α - 1)), (ω ^ t) ^ y := by
    have hsplit :
        ∑ x ∈ Finset.range (t ^ α), ω ^ x =
        (∑ x ∈ (Finset.range (t ^ α)).filter (fun x => Nat.Coprime x (t ^ α)), ω ^ x) +
        (∑ x ∈ (Finset.range (t ^ α)).filter (fun x => ¬ Nat.Coprime x (t ^ α)), ω ^ x) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcop_eq :
        ∑ u : (ZMod (t ^ α))ˣ, ω ^ (u : ZMod (t ^ α)).val =
        ∑ x ∈ (Finset.range (t ^ α)).filter (fun x => Nat.Coprime x (t ^ α)), ω ^ x := by
      refine Finset.sum_nbij (fun u : (ZMod (t ^ α))ˣ => (u : ZMod (t ^ α)).val) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
          ZMod.val_coe_unit_coprime u⟩
      · intro u₁ _ u₂ _ heq
        exact Units.ext (ZMod.val_injective (t ^ α) heq)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxlt, hxcop⟩
        refine ⟨ZMod.unitOfCoprime x hxcop, Finset.mem_univ _, ?_⟩
        dsimp only
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hxlt)]
      · intro _ _; rfl
    have hnotcop_eq :
        ∑ x ∈ (Finset.range (t ^ α)).filter (fun x => ¬ Nat.Coprime x (t ^ α)), ω ^ x =
        ∑ y ∈ Finset.range (t ^ (α - 1)), (ω ^ t) ^ y := by
      symm
      refine Finset.sum_nbij (fun y => t * y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_range] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [hM]; exact Nat.mul_lt_mul_of_pos_left hy (prime_pos t)
        · intro hcop
          have hdvd : t ∣ Nat.gcd (t * y) (t ^ α) :=
            Nat.dvd_gcd (dvd_mul_right t y) (dvd_pow_self t (by omega))
          rw [hcop.gcd_eq_one] at hdvd
          exact ht.out.not_dvd_one hdvd
      · intro y₁ _ y₂ _ heq
        exact mul_left_cancel₀ (prime_pos t).ne' heq
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxlt, hncop⟩
        rw [Finset.mem_range] at hxlt
        have ht_dvd_x : t ∣ x := by
          by_contra hndvd
          have hcp : Nat.Coprime t x := ht.out.coprime_iff_not_dvd.mpr hndvd
          exact hncop (hcp.symm.pow_right α)
        rcases ht_dvd_x with ⟨y, rfl⟩
        refine ⟨y, Finset.mem_range.mpr ?_, rfl⟩
        rw [hM] at hxlt
        exact lt_of_mul_lt_mul_left hxlt (Nat.zero_le t)
      · intro y _; rw [pow_mul]
    rw [hcop_eq, eq_sub_iff_add_eq, ← hnotcop_eq, ← hsplit]
  rw [hunits]
  have hωtM : (ω ^ t) ^ (t ^ (α - 1)) = 1 := by
    rw [← pow_mul, ← hM, hωM]
  rw [geom_sum_root_of_unity hωM, geom_sum_root_of_unity hωtM]
  have hω_iff : ω = 1 ↔ ((t ^ α : ℕ) : ℤ) ∣ k := hζ.zpow_eq_one_iff_dvd k
  have hωt_iff : ω ^ t = 1 ↔ ((t ^ (α - 1) : ℕ) : ℤ) ∣ k := by
    change ((zeta t α) ^ k) ^ t = 1 ↔ _
    rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd, hM]
    push_cast
    rw [mul_comm k (t : ℤ)]
    exact mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (prime_pos t).ne')
  simp only [hω_iff, hωt_iff]
  split_ifs with h1 h2 h3
  · have ht1 : 1 ≤ t := prime_pos t
    have hnat : t ^ (α - 1) * (t - 1) + t ^ (α - 1) = t ^ α := by
      have hsub1 : t ^ (α - 1) * (t - 1 + 1) = t ^ (α - 1) * t := by rw [Nat.sub_add_cancel ht1]
      linarith [mul_add (t ^ (α - 1)) (t - 1) 1, mul_one (t ^ (α - 1)), mul_comm t (t ^ (α - 1)),
        hM]
    have hcast : ((t ^ (α - 1) * (t - 1) : ℕ) : CyclotomicField (t ^ α) ℚ) +
        ((t ^ (α - 1) : ℕ) : CyclotomicField (t ^ α) ℚ) =
        ((t ^ α : ℕ) : CyclotomicField (t ^ α) ℚ) := by exact_mod_cast hnat
    have hsub : ((t ^ α : ℕ) : CyclotomicField (t ^ α) ℚ) -
        ((t ^ (α - 1) : ℕ) : CyclotomicField (t ^ α) ℚ) =
        ((t ^ (α - 1) * (t - 1) : ℕ) : CyclotomicField (t ^ α) ℚ) := (eq_sub_of_add_eq hcast).symm
    simpa [Nat.cast_mul, Nat.cast_pow] using hsub
  · exfalso
    exact h2 (dvd_trans (by
      rw [hM]
      push_cast
      exact dvd_mul_left _ _) h1)
  · simp
  · simp

/-- Trace-conjugate inner product `⟨P, Q⟩ = Tr_{K/ℚ}(P · Q̄)` on `CyclotomicField (t ^ α) ℚ`
(Section 4.4, `main.tex:383`). -/
noncomputable def traceInner (P Q : CyclotomicField (t ^ α) ℚ) : ℚ :=
  Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ) (P * conj t α Q)

/-- Explicit canonical dual basis element
`Ω_i^* = (1 / M)(ζ^i - ζ^{(t-1)t^{α-1} + (i mod t^{α-1})})` of the power basis
`(1, ζ, …, ζ^{N-1})` with respect to `traceInner` (Sections 2.1 and 4.4,
`main.tex:257, 383, 397-398`). -/
noncomputable def dualBasis (i : Fin (Nat.totient (t ^ α))) : CyclotomicField (t ^ α) ℚ :=
  algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((t ^ α : ℚ)⁻¹) *
    ((zeta t α) ^ (i : ℕ) - (zeta t α) ^ ((t - 1) * t ^ (α - 1) + (i : ℕ) % t ^ (α - 1)))

/-- **Two-term integer scaling of the dual basis** (Section 4.4, `main.tex:397-398`):
multiplying `Ω_i^*` by `M = t ^ α` clears denominators and yields a difference of two
monomials in `ℤ[ζ]`. -/
theorem pow_mul_dualBasis (i : Fin (Nat.totient (t ^ α))) :
    algebraMap ℚ (CyclotomicField (t ^ α) ℚ) (t ^ α : ℚ) * dualBasis t α i =
      (zeta t α) ^ (i : ℕ) - (zeta t α) ^ ((t - 1) * t ^ (α - 1) + (i : ℕ) % t ^ (α - 1)) := by
  unfold dualBasis
  have hMne : (t ^ α : ℚ) ≠ 0 := by exact_mod_cast (pow_pos_of_prime t α).ne'
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hMne, map_one, one_mul]

/-- **Biorthogonality of the dual basis** (Section 2.1 & Section 4.4, `main.tex:257, 383`):
`⟨ζ^r, Ω_i^*⟩ = Tr_{K/ℚ}(ζ^r · conj(Ω_i^*)) = δ_{r, i}` for all `0 ≤ r, i < φ(t ^ α)`. -/
theorem traceInner_pow_dualBasis (hα : 1 ≤ α) (r i : Fin (Nat.totient (t ^ α))) :
    traceInner t α ((zeta t α) ^ (r : ℕ)) (dualBasis t α i) = if r = i then 1 else 0 := by
  have hN : Nat.totient (t ^ α) = t ^ (α - 1) * (t - 1) := by
    rw [Nat.totient_prime_pow ht.out hα]
  have hr_lt : (r : ℕ) < t ^ (α - 1) * (t - 1) := hN ▸ r.isLt
  have hi_lt : (i : ℕ) < t ^ (α - 1) * (t - 1) := hN ▸ i.isLt
  have hM : t ^ α = t * t ^ (α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
  have hM_gt : t ^ (α - 1) * (t - 1) < t ^ α := by
    have ht1 : 1 ≤ t := prime_pos t
    have hpow_pos : 0 < t ^ (α - 1) := pow_pos (prime_pos t) _
    rw [hM, mul_comm t]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos
  set j : ℕ := (t - 1) * t ^ (α - 1) + (i : ℕ) % t ^ (α - 1)
  have hj_ge : t ^ (α - 1) * (t - 1) ≤ j := by
    dsimp only [j]; rw [mul_comm (t - 1)]; exact Nat.le_add_right _ _
  have hj_lt : j < t ^ α := by
    dsimp only [j]
    have hrem : (i : ℕ) % t ^ (α - 1) < t ^ (α - 1) :=
      Nat.mod_lt _ (pow_pos (prime_pos t) _)
    have ht1 : 1 ≤ t := prime_pos t
    have hmul_eq : (t - 1) * t ^ (α - 1) + t ^ (α - 1) = t ^ α := by
      have : (t - 1 + 1) * t ^ (α - 1) = t * t ^ (α - 1) := by
        rw [Nat.sub_add_cancel ht1]
      linarith [add_mul (t - 1) 1 (t ^ (α - 1)), one_mul (t ^ (α - 1)), hM]
    omega
  have hζne : zeta t α ≠ 0 := (zeta_isPrimitiveRoot t α).ne_zero (pow_pos_of_prime t α).ne'
  have hexpand :
      (zeta t α) ^ (r : ℕ) * conj t α (dualBasis t α i) =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((t ^ α : ℚ)⁻¹) *
        ((zeta t α) ^ ((r : ℤ) - (i : ℤ)) - (zeta t α) ^ ((r : ℤ) - (j : ℤ))) := by
    unfold dualBasis
    rw [map_mul, AlgEquiv.commutes, map_sub, conj_zeta_pow, conj_zeta_pow, mul_left_comm, mul_sub]
    congr 1
    rw [← zpow_natCast (zeta t α) (r : ℕ), ← zpow_add₀ hζne, ← zpow_add₀ hζne,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
  unfold traceInner
  have htr_mul : Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ)
      (algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((t ^ α : ℚ)⁻¹) *
        ((zeta t α) ^ ((r : ℤ) - (i : ℤ)) - (zeta t α) ^ ((r : ℤ) - (j : ℤ)))) =
      ((t ^ α : ℚ)⁻¹) * Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ)
        ((zeta t α) ^ ((r : ℤ) - (i : ℤ)) - (zeta t α) ^ ((r : ℤ) - (j : ℤ))) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hexpand, htr_mul, map_sub, trace_zeta_zpow t α hα, trace_zeta_zpow t α hα]
  have hndvd_b : ¬ (((t ^ α : ℕ) : ℤ) ∣ ((r : ℤ) - (j : ℤ))) := by
    intro hdvd
    have hneg : (r : ℤ) - (j : ℤ) < 0 := by omega
    have hgt : -((t ^ α : ℕ) : ℤ) < (r : ℤ) - (j : ℤ) := by omega
    rcases hdvd with ⟨q, hq⟩
    have hMpos : (0 : ℤ) < (t ^ α : ℕ) := Nat.cast_pos.mpr (pow_pos_of_prime t α)
    have hqlt : q < 0 := by nlinarith
    have hqgt : -1 < q := by nlinarith
    omega
  have hdvd_iff_eq : (((t ^ α : ℕ) : ℤ) ∣ ((r : ℤ) - (i : ℤ))) ↔ r = i := by
    constructor
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hMpos : (0 : ℤ) < (t ^ α : ℕ) := Nat.cast_pos.mpr (pow_pos_of_prime t α)
      have hdiff_lt : (r : ℤ) - (i : ℤ) < (t ^ α : ℕ) := by omega
      have hdiff_gt : -((t ^ α : ℕ) : ℤ) < (r : ℤ) - (i : ℤ) := by omega
      have hq0 : q = 0 := by
        have hlt1 : q < 1 := by nlinarith
        have hgt1 : -1 < q := by nlinarith
        omega
      rw [hq0, mul_zero] at hq
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  have hmod_same :
      (((t ^ (α - 1) : ℕ) : ℤ) ∣ ((r : ℤ) - (j : ℤ))) ↔
      (((t ^ (α - 1) : ℕ) : ℤ) ∣ ((r : ℤ) - (i : ℤ))) := by
    have hj_diff : ((j : ℤ) - (i : ℤ)) =
        ((t ^ (α - 1) : ℕ) : ℤ) * (((t - 1 : ℕ) : ℤ) - (((i : ℕ) / t ^ (α - 1) : ℕ) : ℤ)) := by
      have hdiv := Nat.div_add_mod (i : ℕ) (t ^ (α - 1))
      have hiZ : (i : ℤ) = ((t ^ (α - 1) : ℕ) : ℤ) * (((i : ℕ) / t ^ (α - 1) : ℕ) : ℤ) +
          (((i : ℕ) % t ^ (α - 1) : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
      have hjZ : (j : ℤ) = (((t - 1 : ℕ) : ℤ) * ((t ^ (α - 1) : ℕ) : ℤ)) +
          (((i : ℕ) % t ^ (α - 1) : ℕ) : ℤ) := by
        dsimp only [j]; push_cast; ring
      linarith
    have hsub_dvd : ((t ^ (α - 1) : ℕ) : ℤ) ∣ (((r : ℤ) - (i : ℤ)) - ((r : ℤ) - (j : ℤ))) := by
      have heq : ((r : ℤ) - (i : ℤ)) - ((r : ℤ) - (j : ℤ)) = (j : ℤ) - (i : ℤ) := by ring
      rw [heq, hj_diff]
      exact dvd_mul_right _ _
    exact (Int.dvd_iff_dvd_of_dvd_sub hsub_dvd).symm
  simp only [hndvd_b, ↓reduceIte, hmod_same, hdvd_iff_eq]
  have hMne : (t ^ α : ℚ) ≠ 0 := by exact_mod_cast (pow_pos_of_prime t α).ne'
  split_ifs with hri hdiv
  · simp only [sub_neg_eq_add]
    have ht1 : 1 ≤ t := prime_pos t
    have hsum : ((t ^ (α - 1) * (t - 1) : ℕ) : ℚ) + ((t ^ (α - 1) : ℕ) : ℚ) = (t ^ α : ℚ) := by
      have : t ^ (α - 1) * (t - 1) + t ^ (α - 1) = t ^ α := by
        have h1 : t ^ (α - 1) * (t - 1 + 1) = t ^ (α - 1) * t := by rw [Nat.sub_add_cancel ht1]
        linarith [mul_add (t ^ (α - 1)) (t - 1) 1, mul_one (t ^ (α - 1)), mul_comm t (t ^ (α - 1)),
          hM]
      exact_mod_cast this
    rw [hsum, inv_mul_cancel₀ hMne]
  · exfalso
    subst hri
    exact hdiv (by simp)
  · simp
  · simp

/-- **Coefficient extraction identity** (Section 4.4, `main.tex:383`): for any polynomial
`m(X) = ∑_{r=0}^{N-1} c_r X^r ∈ K`, the `i`-th coefficient satisfies
`c_i = ⟨m, Ω_i^*⟩ = Tr_{K/ℚ}(m · conj(Ω_i^*))`. -/
theorem traceInner_linearComb_dualBasis (hα : 1 ≤ α)
    (c : Fin (Nat.totient (t ^ α)) → ℚ) (i : Fin (Nat.totient (t ^ α))) :
    traceInner t α (∑ r, algebraMap ℚ _ (c r) * (zeta t α) ^ (r : ℕ)) (dualBasis t α i) = c i := by
  unfold traceInner
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ r : Fin (Nat.totient (t ^ α)),
      Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ)
        (algebraMap ℚ _ (c r) * (zeta t α) ^ (r : ℕ) * conj t α (dualBasis t α i)) =
      if r = i then c r else 0 := by
    intro r
    rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    have hbi := traceInner_pow_dualBasis t α hα r i
    unfold traceInner at hbi
    rw [hbi]
    split_ifs <;> simp
  refine (Finset.sum_congr rfl fun r _ => hterm r).trans ?_
  simp

/-! ### Partial trace operators, Galois factorization, and Lemma 1 -/

/-- Coprimality of `k ∈ {1, …, t - 1}` with `t ^ α`. -/
theorem coprime_of_mem_Ico (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < t) : Nat.Coprime k (t ^ α) :=
  ((ht.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk1 hkt)).symm.pow_right α

/-- Coprimality of `j * t ^ s + 1` with `t ^ α` whenever `1 ≤ s`. -/
theorem coprime_mul_pow_add_one (j s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (j * t ^ s + 1) (t ^ α) := by
  refine ((ht.out.coprime_iff_not_dvd).mpr ?_).symm.pow_right α
  intro hdvd
  have ht_dvd_mul : t ∣ j * t ^ s := dvd_mul_of_dvd_right (dvd_pow_self t (by omega)) j
  have ht_dvd_one : t ∣ 1 := (Nat.dvd_add_right ht_dvd_mul).mp hdvd
  exact ht.out.not_dvd_one ht_dvd_one

/-- Coprimality of `k * (j * t + 1)` with `t ^ α` for `1 ≤ k < t`. -/
theorem coprime_mul_succ_mul (k j : ℕ) (hk1 : 1 ≤ k) (hkt : k < t) :
    Nat.Coprime (k * (j * t + 1)) (t ^ α) :=
  (coprime_of_mem_Ico t α k hk1 hkt).mul_left (by
    simpa only [pow_one] using coprime_mul_pow_add_one t α j 1 le_rfl)

/-- The `r`-th lifted partial-trace step operator `T_r : K →ₗ[ℚ] K` (`r ≥ 1`):
- for `r = 1`: `T_1(Q) = ∑_{k=1}^{t-1} σ_k(Q)` (Eq. (23) of Chartier et al., Appendix B);
- for `r ≥ 2`: `T_r(Q) = ∑_{j=0}^{t-1} σ_{j t^{r-1} + 1}(Q)` (Eq. (24) for `r = 2`). -/
noncomputable def stepTrace (r : ℕ) :
    CyclotomicField (t ^ α) ℚ →ₗ[ℚ] CyclotomicField (t ^ α) ℚ :=
  match r with
  | 0 => LinearMap.id
  | 1 =>
    ∑ k ∈ (Finset.Ico 1 t).attach,
      (galoisAut t α k.1 (coprime_of_mem_Ico t α k.1
        (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2)).toLinearMap
  | r' + 2 =>
    ∑ j ∈ Finset.range t,
      (galoisAut t α (j * t ^ (r' + 1) + 1)
        (coprime_mul_pow_add_one t α j (r' + 1) (Nat.succ_pos r'))).toLinearMap

/-- Cumulative lifted partial trace `Tr_{K_γ / K_0}^{lift} = T_γ ∘ ⋯ ∘ T_1 : K →ₗ[ℚ] K`
(Section 4.4, `main.tex:381`, with `γ = 0` being the identity). -/
noncomputable def partialTraceLift :
    ℕ → (CyclotomicField (t ^ α) ℚ →ₗ[ℚ] CyclotomicField (t ^ α) ℚ)
  | 0 => LinearMap.id
  | γ + 1 => (stepTrace t α (γ + 1)).comp (partialTraceLift γ)

/-- Base case `partialTraceLift t α 0 = LinearMap.id`. -/
@[simp]
theorem partialTraceLift_zero : partialTraceLift t α 0 = LinearMap.id := by
  conv_lhs => unfold partialTraceLift

/-- Inductive step `partialTraceLift t α (γ + 1) = stepTrace (γ + 1) ∘ partialTraceLift γ`. -/
theorem partialTraceLift_succ (γ : ℕ) :
    partialTraceLift t α (γ + 1) = (stepTrace t α (γ + 1)).comp (partialTraceLift t α γ) := by
  conv_lhs => unfold partialTraceLift

/-- Explicit expansion of `stepTrace t α 1` (Appendix B, Eq. (1), `main.tex:883`). -/
theorem stepTrace_one_apply (Q : CyclotomicField (t ^ α) ℚ) :
    stepTrace t α 1 Q =
      ∑ k ∈ (Finset.Ico 1 t).attach,
        galoisAut t α k.1 (coprime_of_mem_Ico t α k.1
          (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) Q := by
  simp [stepTrace]

/-- Explicit expansion of `stepTrace t α 2` (Appendix B, Eq. (2), `main.tex:884`). -/
theorem stepTrace_two_apply (Q : CyclotomicField (t ^ α) ℚ) :
    stepTrace t α 2 Q =
      ∑ j ∈ Finset.range t,
        galoisAut t α (j * t + 1)
          (by simpa only [pow_one] using coprime_mul_pow_add_one t α j 1 le_rfl) Q := by
  simp [stepTrace]

/-- Explicit expansion of `partialTraceLift t α 1`. -/
theorem partialTraceLift_one_apply (Q : CyclotomicField (t ^ α) ℚ) :
    partialTraceLift t α 1 Q =
      ∑ k ∈ (Finset.Ico 1 t).attach,
        galoisAut t α k.1 (coprime_of_mem_Ico t α k.1
          (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) Q := by
  simp [partialTraceLift, stepTrace]

/-- Explicit expansion of `partialTraceLift t α 2`. -/
theorem partialTraceLift_two_apply (Q : CyclotomicField (t ^ α) ℚ) :
    partialTraceLift t α 2 Q =
      ∑ j ∈ Finset.range t, ∑ k ∈ (Finset.Ico 1 t).attach,
        galoisAut t α (k.1 * (j * t + 1))
          (coprime_mul_succ_mul t α k.1 j
            (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) Q := by
  rw [partialTraceLift_succ, LinearMap.comp_apply, stepTrace_two_apply, partialTraceLift_one_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := coprime_of_mem_Ico t α k.1 (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2
  have h2 : Nat.Coprime (j * t + 1) (t ^ α) := by
    simpa only [pow_one] using coprime_mul_pow_add_one t α j 1 le_rfl
  have hcomm : galoisAut t α (j * t + 1) h2 * galoisAut t α k.1 h1 =
      galoisAut t α (k.1 * (j * t + 1)) (coprime_mul_succ_mul t α k.1 j
        (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) := by
    rw [← galoisAut_mul t α (j * t + 1) k.1 h2 h1]
    have hmul : (j * t + 1) * k.1 = k.1 * (j * t + 1) := mul_comm _ _
    have : NeZero (t ^ α) := neZero_pow t α
    unfold galoisAut galoisAutUnit
    exact congrArg (galoisEquiv t α).symm (Units.ext (by simp [ZMod.coe_unitOfCoprime, hmul]))
  exact AlgEquiv.congr_fun hcomm Q

/-- **Lemma 1 (`lem:partial_trace_extraction`), `γ = 1` case**
(Section 4.4, `main.tex:386-390`; Appendix B, `main.tex:878-888`):
for all `P ∈ K` and `0 ≤ i < φ(t ^ α)`,
`Tr_{K_1 / K_0}^{lift}(P(X) · conj(Ω_i^*(X))) = ∑_{k=1}^{t-1} P(X^k) · conj(Ω_i^*(X^k))`. -/
theorem partial_trace_extraction_gamma_one (P : CyclotomicField (t ^ α) ℚ)
    (i : Fin (Nat.totient (t ^ α))) :
    partialTraceLift t α 1 (P * conj t α (dualBasis t α i)) =
      ∑ k ∈ (Finset.Ico 1 t).attach,
        galoisAut t α k.1 (coprime_of_mem_Ico t α k.1
          (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) P *
        galoisAut t α k.1 (coprime_of_mem_Ico t α k.1
          (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) (conj t α (dualBasis t α i)) := by
  rw [partialTraceLift_one_apply]
  refine Finset.sum_congr rfl fun k _ => map_mul _ P _

/-- **Lemma 1 (`lem:partial_trace_extraction`), `γ = 2` case**
(Section 4.4, `main.tex:386-393`; Appendix B, `main.tex:878-888`):
for all `P ∈ K` and `0 ≤ i < φ(t ^ α)`,
`Tr_{K_2/K_0}^{lift}(P(X) conj(Ω_i^*(X))) = ∑_{j=0}^{t-1} ∑_{k=1}^{t-1} P(X^{k(jt+1)})`
`· conj(Ω_i^*(X^{k(jt+1)}))`. -/
theorem partial_trace_extraction_gamma_two (P : CyclotomicField (t ^ α) ℚ)
    (i : Fin (Nat.totient (t ^ α))) :
    partialTraceLift t α 2 (P * conj t α (dualBasis t α i)) =
      ∑ j ∈ Finset.range t, ∑ k ∈ (Finset.Ico 1 t).attach,
        galoisAut t α (k.1 * (j * t + 1))
          (coprime_mul_succ_mul t α k.1 j
            (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2) P *
        galoisAut t α (k.1 * (j * t + 1))
          (coprime_mul_succ_mul t α k.1 j
            (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2)
          (conj t α (dualBasis t α i)) := by
  rw [partialTraceLift_two_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => map_mul _ P _

/-! ### Genuine Galois-theoretic justification: exact connection to `Algebra.trace` -/

/-- The finite set of units in `(ZMod (t ^ α))ˣ` congruent to `1` modulo `t ^ γ`, which
corresponds to `Gal(K / K_γ)` under `galoisEquiv`. -/
def fixingUnits (γ : ℕ) : Finset (ZMod (t ^ α))ˣ :=
  Finset.univ.filter fun u => ((u : ZMod (t ^ α)).val % t ^ γ) = 1 % t ^ γ

/-- Powers of `zeta t α` agree if and only if their exponents are congruent modulo `t ^ α`. -/
private lemma zeta_pow_eq_pow_iff_modEq (a b : ℕ) :
    (zeta t α) ^ a = (zeta t α) ^ b ↔ a ≡ b [MOD t ^ α] := by
  have hζ := zeta_isPrimitiveRoot t α
  have hne : zeta t α ≠ 0 := hζ.ne_zero (pow_pos_of_prime t α).ne'
  constructor
  · intro heq
    have h1 : (zeta t α) ^ ((a : ℤ) - (b : ℤ)) = 1 := by
      rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, heq, div_self (pow_ne_zero b hne)]
    have hdvd : ((t ^ α : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd))
  · intro hmod
    have hdvd : ((t ^ α : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod))
    have h1 : (zeta t α) ^ ((a : ℤ) - (b : ℤ)) = 1 := (hζ.zpow_eq_one_iff_dvd _).mpr hdvd
    rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_eq_one_iff_eq (pow_ne_zero b hne)] at h1
    exact h1

/-- An automorphism `σ = galoisAutUnit t α u` fixes `subField t α γ` if and only if
`u.val ≡ 1 (mod t ^ γ)` (for `γ ≤ α`). -/
private lemma galoisAutUnit_fixes_subField_iff {γ : ℕ} (hγα : γ ≤ α) (u : (ZMod (t ^ α))ˣ) :
    (∀ x ∈ subField t α γ, galoisAutUnit t α u x = x) ↔ u ∈ fixingUnits t α γ := by
  have hpow_mul : t ^ γ * t ^ (α - γ) = t ^ α := by
    rw [← pow_add, Nat.add_sub_of_le hγα]
  set v : ℕ := (u : ZMod (t ^ α)).val
  constructor
  · intro hfix
    have hgen : galoisAutUnit t α u ((zeta t α) ^ (t ^ (α - γ))) = (zeta t α) ^ (t ^ (α - γ)) :=
      hfix _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    rw [map_pow, galoisAutUnit_zeta, ← pow_mul] at hgen
    have hmod : v * t ^ (α - γ) ≡ 1 * t ^ (α - γ) [MOD t ^ α] :=
      (zeta_pow_eq_pow_iff_modEq t α _ _).mp (by simpa only [one_mul, v] using hgen)
    have hmod' : v ≡ 1 [MOD t ^ γ] := by
      rw [Nat.ModEq] at hmod ⊢
      have hpos : 0 < t ^ (α - γ) := pow_pos (prime_pos t) _
      rw [← hpow_mul, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmod
      exact mul_right_cancel₀ hpos.ne' hmod
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod'⟩
  · intro hu x hx
    have hmod : v ≡ 1 [MOD t ^ γ] := (Finset.mem_filter.mp hu).2
    have hgen : galoisAutUnit t α u ((zeta t α) ^ (t ^ (α - γ))) = (zeta t α) ^ (t ^ (α - γ)) := by
      rw [map_pow, galoisAutUnit_zeta, ← pow_mul]
      have hmod' : v * t ^ (α - γ) ≡ 1 * t ^ (α - γ) [MOD t ^ α] := by
        rw [Nat.ModEq, ← hpow_mul, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
        exact congrArg (· * t ^ (α - γ)) hmod
      have h := (zeta_pow_eq_pow_iff_modEq t α _ _).mpr hmod'
      simpa only [one_mul, v] using h
    have hpow_fix : ∀ n : ℤ,
        ((galoisAutUnit t α u ^ n) ((zeta t α) ^ (t ^ (α - γ)))) = (zeta t α) ^ (t ^ (α - γ)) := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one]
        change (galoisAutUnit t α u ^ (k : ℤ)) (galoisAutUnit t α u _) = _
        rw [hgen]
        exact ih
      | pred k ih =>
        have hinv : (galoisAutUnit t α u)⁻¹ ((zeta t α) ^ (t ^ (α - γ))) =
            (zeta t α) ^ (t ^ (α - γ)) := by
          apply (galoisAutUnit t α u).injective
          change (galoisAutUnit t α u) ((galoisAutUnit t α u).symm _) = _
          rw [AlgEquiv.apply_symm_apply, hgen]
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
        change (galoisAutUnit t α u ^ (-(k : ℤ))) ((galoisAutUnit t α u)⁻¹ _) = _
        rw [hinv]
        exact ih
    let E : IntermediateField ℚ (CyclotomicField (t ^ α) ℚ) :=
      IntermediateField.fixedField (Subgroup.zpowers (galoisAutUnit t α u))
    have hle : subField t α γ ≤ E := by
      unfold subField
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      intro ⟨σ, hσ⟩
      rcases Subgroup.mem_zpowers_iff.mp hσ with ⟨n, rfl⟩
      exact hpow_fix n
    have hmemE : x ∈ E := hle hx
    exact hmemE ⟨galoisAutUnit t α u, Subgroup.mem_zpowers _⟩

/-- Relative trace `Tr_{K / K_γ}(Q)` expressed as the sum of Galois automorphisms in
`fixingUnits t α γ`. -/
theorem algebraTrace_subField_eq_sum {γ : ℕ} (hγα : γ ≤ α) (Q : CyclotomicField (t ^ α) ℚ) :
    ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) Q :
        subField t α γ) : CyclotomicField (t ^ α) ℚ) =
      ∑ u ∈ fixingUnits t α γ, galoisAutUnit t α u Q := by
  have : IsGalois ℚ (CyclotomicField (t ^ α) ℚ) := isGalois_pow t α
  have : IsGalois (subField t α γ) (CyclotomicField (t ^ α) ℚ) :=
    IsGalois.tower_top_of_isGalois ℚ (subField t α γ) (CyclotomicField (t ^ α) ℚ)
  have htr := trace_eq_sum_automorphisms (K := subField t α γ)
    (L := CyclotomicField (t ^ α) ℚ) Q
  change ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) Q :
      subField t α γ) : CyclotomicField (t ^ α) ℚ) = _ at htr
  rw [htr]
  refine Finset.sum_nbij (fun σ : CyclotomicField (t ^ α) ℚ ≃ₐ[subField t α γ]
      CyclotomicField (t ^ α) ℚ => galoisEquiv t α (σ.restrictScalars ℚ)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [← galoisAutUnit_fixes_subField_iff t α hγα]
    intro x hx
    change (galoisEquiv t α).symm (galoisEquiv t α (σ.restrictScalars ℚ)) x = x
    rw [MulEquiv.symm_apply_apply]
    exact σ.commutes ⟨x, hx⟩
  · intro σ₁ _ σ₂ _ heq
    have hres := (galoisEquiv t α).injective heq
    ext x
    exact AlgEquiv.congr_fun hres x
  · intro u hu
    have hfix := (galoisAutUnit_fixes_subField_iff t α hγα u).mpr hu
    let σ : CyclotomicField (t ^ α) ℚ ≃ₐ[subField t α γ] CyclotomicField (t ^ α) ℚ :=
      { galoisAutUnit t α u with
        commutes' := fun ⟨x, hx⟩ => hfix x hx }
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    dsimp only
    have hres : σ.restrictScalars ℚ = galoisAutUnit t α u := by
      ext x; rfl
    rw [hres, galoisAutUnit, MulEquiv.apply_symm_apply]
  · intro σ _
    change σ Q = (galoisEquiv t α).symm (galoisEquiv t α (σ.restrictScalars ℚ)) Q
    rw [MulEquiv.symm_apply_apply]
    rfl

/-- Canonical coset representatives `R_γ` of `(ZMod (t ^ α))ˣ / fixingUnits t α γ`, indexed
inductively to match `partialTraceLift t α γ`. -/
private def cosetReps : ℕ → Finset (ZMod (t ^ α))ˣ
  | 0 => {1}
  | 1 =>
    have : NeZero (t ^ α) := neZero_pow t α
    (Finset.Ico 1 t).attach.image fun k =>
      ZMod.unitOfCoprime k.1 (coprime_of_mem_Ico t α k.1
        (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2)
  | r' + 2 =>
    have : NeZero (t ^ α) := neZero_pow t α
    (Finset.range t).biUnion fun j =>
      (cosetReps (r' + 1)).image fun v =>
        ZMod.unitOfCoprime (j * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j (r' + 1) (Nat.succ_pos r')) * v

/-- Helper: value modulo `d` of `ZMod.unitOfCoprime m h` when `d ∣ t ^ α`. -/
private lemma val_unitOfCoprime_mod {d m : ℕ} (hd : d ∣ t ^ α) (hm : Nat.Coprime m (t ^ α)) :
    have : NeZero (t ^ α) := neZero_pow t α
    ((ZMod.unitOfCoprime m hm : (ZMod (t ^ α))ˣ) : ZMod (t ^ α)).val % d = m % d := by
  have : NeZero (t ^ α) := neZero_pow t α
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd]

/-- Every `v ∈ cosetReps t α γ` reduces modulo `t ^ γ` to a distinct unit of `ZMod (t ^ γ)`, and
`(u, v) ↦ u * v` is a bijection `fixingUnits t α γ × cosetReps t α γ ≃ (ZMod (t ^ α))ˣ`. -/
private lemma cosetReps_props (γ : ℕ) (hγα : γ ≤ α) :
    (∀ Q : CyclotomicField (t ^ α) ℚ,
      partialTraceLift t α γ Q = ∑ v ∈ cosetReps t α γ, galoisAutUnit t α v Q) ∧
    (∀ w : (ZMod (t ^ α))ˣ, ∃! p : (ZMod (t ^ α))ˣ × (ZMod (t ^ α))ˣ,
      p.1 ∈ fixingUnits t α γ ∧ p.2 ∈ cosetReps t α γ ∧ p.1 * p.2 = w) := by
  have : NeZero (t ^ α) := neZero_pow t α
  induction γ with
  | zero =>
    constructor
    · intro Q
      simp [partialTraceLift, cosetReps, galoisAutUnit]
    · intro w
      refine ⟨(w, 1), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Nat.mod_one]⟩,
        Finset.mem_singleton_self 1, mul_one w⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨_, hv, huv⟩
      dsimp only at hv huv
      rw [Finset.mem_singleton.mp hv] at huv ⊢
      rw [mul_one] at huv
      exact Prod.ext huv rfl
  | succ γ ih =>
    cases γ with
    | zero =>
      have h1α : 1 ≤ α := hγα
      have ht_dvd_M : t ∣ t ^ α := dvd_pow_self t (by omega)
      have hinj1 : Set.InjOn
          (fun k : {x // x ∈ Finset.Ico 1 t} =>
            ZMod.unitOfCoprime k.1 (coprime_of_mem_Ico t α k.1
              (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2))
          (Finset.Ico 1 t).attach := by
        intro k₁ _ k₂ _ heq
        have hval := congrArg (fun u : (ZMod (t ^ α))ˣ => (u : ZMod (t ^ α)).val % t) heq
        simp only [val_unitOfCoprime_mod t α ht_dvd_M] at hval
        rw [Nat.mod_eq_of_lt (Finset.mem_Ico.mp k₁.2).2,
          Nat.mod_eq_of_lt (Finset.mem_Ico.mp k₂.2).2] at hval
        exact Subtype.ext hval
      constructor
      · intro Q
        rw [partialTraceLift_one_apply, cosetReps, Finset.sum_image hinj1]
        rfl
      · intro w
        set r := (w : ZMod (t ^ α)).val % t
        have hr_lt : r < t := Nat.mod_lt _ (prime_pos t)
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          have hdvd : t ∣ (w : ZMod (t ^ α)).val := Nat.dvd_of_mod_eq_zero hr0
          have hcop := ZMod.val_coe_unit_coprime w
          have h1 : t ∣ Nat.gcd (w : ZMod (t ^ α)).val (t ^ α) := Nat.dvd_gcd hdvd ht_dvd_M
          rw [hcop.gcd_eq_one] at h1
          exact ht.out.not_dvd_one h1
        let v : (ZMod (t ^ α))ˣ := ZMod.unitOfCoprime r (coprime_of_mem_Ico t α r hr_pos hr_lt)
        let u : (ZMod (t ^ α))ˣ := w * v⁻¹
        have hv_mem : v ∈ cosetReps t α 1 := by
          rw [cosetReps]
          exact Finset.mem_image.mpr ⟨⟨r, Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hu_mem : u ∈ fixingUnits t α 1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [pow_one]
          have huv : (u : ZMod (t ^ α)) * (v : ZMod (t ^ α)) = (w : ZMod (t ^ α)) := by
            simp [u]
          have hmod_mul : ((u : ZMod (t ^ α)).val * (v : ZMod (t ^ α)).val) % t =
              (w : ZMod (t ^ α)).val % t := by
            have := congrArg (fun z : ZMod (t ^ α) => z.val % t) huv
            simpa [ZMod.val_mul, Nat.mod_mod_of_dvd _ ht_dvd_M] using this
          have hv_mod : (v : ZMod (t ^ α)).val % t = r := by
            dsimp only [v]
            rw [val_unitOfCoprime_mod t α ht_dvd_M, Nat.mod_eq_of_lt hr_lt]
          have hmul' : ((u : ZMod (t ^ α)).val * r) % t = (1 * r) % t := by
            have hstep : ((u : ZMod (t ^ α)).val * r) % t =
                ((u : ZMod (t ^ α)).val * (v : ZMod (t ^ α)).val) % t := by
              rw [← hv_mod, Nat.mul_mod_mod]
            rw [hstep, hmod_mul, one_mul, Nat.mod_eq_of_lt hr_lt]
          have hcop_r : Nat.Coprime t r :=
            (ht.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)
          exact Nat.ModEq.cancel_right_of_coprime hcop_r hmul'
        refine ⟨(u, v), ⟨hu_mem, hv_mem, by simp [u]⟩, ?_⟩
        rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
        dsimp only at hu' hv' huv'
        rw [cosetReps, Finset.mem_image] at hv'
        rcases hv' with ⟨⟨k, hk⟩, _, rfl⟩
        have hkv : ((ZMod.unitOfCoprime k (coprime_of_mem_Ico t α k
            (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2) : (ZMod (t ^ α))ˣ) :
            ZMod (t ^ α)).val % t = k := by
          rw [val_unitOfCoprime_mod t α ht_dvd_M, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hk).2]
        have hu'mod : (u' : ZMod (t ^ α)).val % t = 1 % t := by
          simpa [pow_one] using (Finset.mem_filter.mp hu').2
        have hwmod : (w : ZMod (t ^ α)).val % t = k := by
          have := congrArg (fun z : ZMod (t ^ α) => z.val % t) (congrArg Units.val huv')
          simp only [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ ht_dvd_M] at this
          rw [← this, Nat.mul_mod, hu'mod, hkv, Nat.mod_mul_mod, one_mul,
            Nat.mod_eq_of_lt (Finset.mem_Ico.mp hk).2]
        have hkr : k = r := hwmod.symm
        have hv_eq : ZMod.unitOfCoprime k (coprime_of_mem_Ico t α k
            (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2) = v := by
          subst hkr; rfl
        have hu_eq : u' = u := by
          rw [hv_eq] at huv'
          calc u' = (u' * v) * v⁻¹ := by simp
            _ = w * v⁻¹ := by rw [huv']
        exact Prod.ext hu_eq hv_eq
    | succ r' =>
      obtain ⟨ih_sum, ih_uniq⟩ := ih (by omega)
      have hpow_dvd : t ^ (r' + 2) ∣ t ^ α := Nat.pow_dvd_pow t hγα
      have hpow1_dvd : t ^ (r' + 1) ∣ t ^ (r' + 2) := Nat.pow_dvd_pow t (Nat.le_succ _)
      have hpow1_dvd_M : t ^ (r' + 1) ∣ t ^ α := dvd_trans hpow1_dvd hpow_dvd
      have hpow_succ : t ^ (r' + 2) = t * t ^ (r' + 1) := by rw [pow_succ']
      have hlt_step : ∀ j < t, j * t ^ (r' + 1) + 1 < t ^ (r' + 2) := by
        intro j hj
        have hpow_gt : 1 < t ^ (r' + 1) := one_lt_pow₀ ht.out.one_lt (Nat.succ_ne_zero r')
        have h1 : (j + 1) * t ^ (r' + 1) ≤ t * t ^ (r' + 1) := Nat.mul_le_mul_right _ hj
        have h2 : j * t ^ (r' + 1) + t ^ (r' + 1) = (j + 1) * t ^ (r' + 1) := by ring
        rw [hpow_succ]
        omega
      have hdisj :
          ∀ j₁ ∈ Finset.range t, ∀ j₂ ∈ Finset.range t, j₁ ≠ j₂ →
            Disjoint
              ((cosetReps t α (r' + 1)).image fun v =>
                ZMod.unitOfCoprime (j₁ * t ^ (r' + 1) + 1)
                  (coprime_mul_pow_add_one t α j₁ (r' + 1) (Nat.succ_pos r')) * v)
              ((cosetReps t α (r' + 1)).image fun v =>
                ZMod.unitOfCoprime (j₂ * t ^ (r' + 1) + 1)
                  (coprime_mul_pow_add_one t α j₂ (r' + 1) (Nat.succ_pos r')) * v) := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨v₂, hv₂, heq⟩
        set a₁ := ZMod.unitOfCoprime (j₁ * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j₁ (r' + 1) (Nat.succ_pos r'))
        set a₂ := ZMod.unitOfCoprime (j₂ * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j₂ (r' + 1) (Nat.succ_pos r'))
        have ha1_fix : a₁ ∈ fixingUnits t α (r' + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [a₁]
          rw [val_unitOfCoprime_mod t α hpow1_dvd_M, Nat.mul_add_mod_self_right]
        have ha2_fix : a₂ ∈ fixingUnits t α (r' + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [a₂]
          rw [val_unitOfCoprime_mod t α hpow1_dvd_M, Nat.mul_add_mod_self_right]
        have hpair := (ih_uniq (a₁ * v₁)).unique (y₁ := (a₁, v₁)) (y₂ := (a₂, v₂))
          ⟨ha1_fix, hv₁, rfl⟩ ⟨ha2_fix, hv₂, heq⟩
        have ha_eq : a₁ = a₂ := (Prod.ext_iff.mp hpair).1
        have hmod := congrArg (fun u : (ZMod (t ^ α))ˣ => (u : ZMod (t ^ α)).val % t ^ (r' + 2))
          ha_eq
        dsimp only [a₁, a₂] at hmod
        rw [val_unitOfCoprime_mod t α hpow_dvd, val_unitOfCoprime_mod t α hpow_dvd,
          Nat.mod_eq_of_lt (hlt_step j₁ (Finset.mem_range.mp hj₁)),
          Nat.mod_eq_of_lt (hlt_step j₂ (Finset.mem_range.mp hj₂))] at hmod
        have hjeq : j₁ = j₂ :=
          mul_right_cancel₀ (pow_pos (prime_pos t) (r' + 1)).ne' (Nat.succ.inj hmod)
        exact hne hjeq
      constructor
      · intro Q
        rw [partialTraceLift_succ, LinearMap.comp_apply]
        change (∑ j ∈ Finset.range t, (galoisAut t α (j * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j (r' + 1) (Nat.succ_pos r'))).toLinearMap)
            (partialTraceLift t α (r' + 1) Q) = _
        rw [LinearMap.sum_apply, ih_sum Q, cosetReps, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [AlgEquiv.toLinearMap_apply, map_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun v _ => ?_
          change galoisAutUnit t α _ (galoisAutUnit t α v Q) =
            galoisAutUnit t α (_ * v) Q
          unfold galoisAutUnit
          rw [map_mul]
          rfl
        · intro v₁ _ v₂ _ heq
          exact mul_left_cancel heq
      · intro w
        obtain ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁, huv₁⟩, huniq₁⟩ := ih_uniq w
        have hu1_mod : (u₁ : ZMod (t ^ α)).val % t ^ (r' + 1) = 1 % t ^ (r' + 1) :=
          (Finset.mem_filter.mp hu₁).2
        have hpow1_gt1 : 1 < t ^ (r' + 1) := one_lt_pow₀ ht.out.one_lt (Nat.succ_ne_zero r')
        have hu1_ge1 : 1 ≤ (u₁ : ZMod (t ^ α)).val := by
          have h1mod : 1 % t ^ (r' + 1) = 1 := Nat.mod_eq_of_lt hpow1_gt1
          rw [h1mod] at hu1_mod
          by_contra h0
          have : (u₁ : ZMod (t ^ α)).val = 0 := by omega
          rw [this, Nat.zero_mod] at hu1_mod
          omega
        set q := ((u₁ : ZMod (t ^ α)).val - 1) / t ^ (r' + 1)
        have hu1_decomp : (u₁ : ZMod (t ^ α)).val = q * t ^ (r' + 1) + 1 := by
          have h1mod : 1 % t ^ (r' + 1) = 1 := Nat.mod_eq_of_lt hpow1_gt1
          rw [h1mod] at hu1_mod
          have hdvd : t ^ (r' + 1) ∣ (u₁ : ZMod (t ^ α)).val - 1 := by
            have := Nat.div_add_mod (u₁ : ZMod (t ^ α)).val (t ^ (r' + 1))
            rw [hu1_mod] at this
            exact ⟨(u₁ : ZMod (t ^ α)).val / t ^ (r' + 1), by omega⟩
          have hmul : q * t ^ (r' + 1) = (u₁ : ZMod (t ^ α)).val - 1 := Nat.div_mul_cancel hdvd
          omega
        set j := q % t
        have hj_lt : j < t := Nat.mod_lt q (prime_pos t)
        let a : (ZMod (t ^ α))ˣ := ZMod.unitOfCoprime (j * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j (r' + 1) (Nat.succ_pos r'))
        let v : (ZMod (t ^ α))ˣ := a * v₁
        let u : (ZMod (t ^ α))ˣ := u₁ * a⁻¹
        have hv_mem : v ∈ cosetReps t α (r' + 2) := by
          rw [cosetReps]
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
            Finset.mem_image.mpr ⟨v₁, hv₁, rfl⟩⟩
        have hu_mem : u ∈ fixingUnits t α (r' + 2) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hua : (u : ZMod (t ^ α)) * (a : ZMod (t ^ α)) = (u₁ : ZMod (t ^ α)) := by
            simp [u]
          have hmod_ua : ((u : ZMod (t ^ α)).val * (a : ZMod (t ^ α)).val) % t ^ (r' + 2) =
              (u₁ : ZMod (t ^ α)).val % t ^ (r' + 2) := by
            have := congrArg (fun z : ZMod (t ^ α) => z.val % t ^ (r' + 2)) hua
            simpa [ZMod.val_mul, Nat.mod_mod_of_dvd _ hpow_dvd] using this
          have hu1_eq_a : (u₁ : ZMod (t ^ α)).val % t ^ (r' + 2) =
              (a : ZMod (t ^ α)).val % t ^ (r' + 2) := by
            have ha_mod : (a : ZMod (t ^ α)).val % t ^ (r' + 2) =
                (j * t ^ (r' + 1) + 1) % t ^ (r' + 2) :=
              val_unitOfCoprime_mod t α hpow_dvd _
            rw [ha_mod, hu1_decomp]
            have hq_eq : q = t * (q / t) + j := (Nat.div_add_mod q t).symm
            rw [hq_eq, add_mul, mul_assoc, mul_comm (q / t), ← mul_assoc, ← hpow_succ, add_assoc,
              add_comm (t ^ (r' + 2) * _), Nat.add_mul_mod_self_left]
          have hcop_a : Nat.Coprime (t ^ (r' + 2)) (a : ZMod (t ^ α)).val :=
            ((ZMod.val_coe_unit_coprime a).coprime_dvd_right hpow_dvd).symm
          have hmod_cancel : ((u : ZMod (t ^ α)).val * (a : ZMod (t ^ α)).val) % t ^ (r' + 2) =
              (1 * (a : ZMod (t ^ α)).val) % t ^ (r' + 2) := by
            rw [hmod_ua, hu1_eq_a, one_mul]
          exact Nat.ModEq.cancel_right_of_coprime hcop_a hmod_cancel
        have huv_eq : u * v = w := by
          simp [u, v, mul_assoc, huv₁]
        refine ⟨(u, v), ⟨hu_mem, hv_mem, huv_eq⟩, ?_⟩
        rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
        rw [cosetReps, Finset.mem_biUnion] at hv'
        rcases hv' with ⟨j', hj', hv'img⟩
        rcases Finset.mem_image.mp hv'img with ⟨v₁', hv₁', rfl⟩
        set a' : (ZMod (t ^ α))ˣ := ZMod.unitOfCoprime (j' * t ^ (r' + 1) + 1)
          (coprime_mul_pow_add_one t α j' (r' + 1) (Nat.succ_pos r'))
        have ha'_fix : a' ∈ fixingUnits t α (r' + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [a']
          rw [val_unitOfCoprime_mod t α hpow1_dvd_M, Nat.mul_add_mod_self_right]
        have hu'_fix1 : u' ∈ fixingUnits t α (r' + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmod2 := (Finset.mem_filter.mp hu').2
          have := congrArg (· % t ^ (r' + 1)) hmod2
          simpa [Nat.mod_mod_of_dvd _ hpow1_dvd] using this
        have hu'a'_fix1 : u' * a' ∈ fixingUnits t α (r' + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 := (Finset.mem_filter.mp hu'_fix1).2
          have h2 := (Finset.mem_filter.mp ha'_fix).2
          have hmul : ((u' * a' : (ZMod (t ^ α))ˣ) : ZMod (t ^ α)).val % t ^ (r' + 1) =
              ((u' : ZMod (t ^ α)).val * (a' : ZMod (t ^ α)).val) % t ^ (r' + 1) := by
            simp [ZMod.val_mul, Nat.mod_mod_of_dvd _ hpow1_dvd_M]
          rw [hmul, Nat.mul_mod, h1, h2, ← Nat.mul_mod, one_mul]
        have hpair1 := huniq₁ (u' * a', v₁') ⟨hu'a'_fix1, hv₁', by simpa [mul_assoc] using huv'⟩
        have hv1_eq : v₁' = v₁ := (Prod.ext_iff.mp hpair1).2
        have hu1_eq : u' * a' = u₁ := (Prod.ext_iff.mp hpair1).1
        have ha'_mod2 : (a' : ZMod (t ^ α)).val % t ^ (r' + 2) =
            (u₁ : ZMod (t ^ α)).val % t ^ (r' + 2) := by
          have := congrArg (fun z : (ZMod (t ^ α))ˣ => (z : ZMod (t ^ α)).val % t ^ (r' + 2))
            hu1_eq
          simp only [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ hpow_dvd] at this
          rw [← this, Nat.mul_mod, (Finset.mem_filter.mp hu').2, ← Nat.mul_mod, one_mul]
        have ha_mod2 : (a : ZMod (t ^ α)).val % t ^ (r' + 2) =
            (u₁ : ZMod (t ^ α)).val % t ^ (r' + 2) := by
          have hua : u * a = u₁ := by simp [u]
          have := congrArg (fun z : (ZMod (t ^ α))ˣ => (z : ZMod (t ^ α)).val % t ^ (r' + 2)) hua
          simp only [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ hpow_dvd] at this
          rw [← this, Nat.mul_mod, (Finset.mem_filter.mp hu_mem).2, ← Nat.mul_mod, one_mul]
        have hmod_aa' : (j' * t ^ (r' + 1) + 1) % t ^ (r' + 2) =
            (j * t ^ (r' + 1) + 1) % t ^ (r' + 2) := by
          have h1 : (a' : ZMod (t ^ α)).val % t ^ (r' + 2) =
              (j' * t ^ (r' + 1) + 1) % t ^ (r' + 2) :=
            val_unitOfCoprime_mod t α hpow_dvd _
          have h2 : (a : ZMod (t ^ α)).val % t ^ (r' + 2) =
              (j * t ^ (r' + 1) + 1) % t ^ (r' + 2) :=
            val_unitOfCoprime_mod t α hpow_dvd _
          rw [← h1, ← h2, ha'_mod2, ha_mod2]
        rw [Nat.mod_eq_of_lt (hlt_step j' (Finset.mem_range.mp hj')),
          Nat.mod_eq_of_lt (hlt_step j hj_lt)] at hmod_aa'
        have hj_eq : j' = j :=
          mul_right_cancel₀ (pow_pos (prime_pos t) (r' + 1)).ne' (Nat.succ.inj hmod_aa')
        have ha_eq : a' = a := by
          simp only [a', a, hj_eq]
        have hv_eq : a' * v₁' = v := by rw [ha_eq, hv1_eq]
        have hu_eq : u' = u := by
          rw [ha_eq] at hu1_eq
          calc u' = (u' * a) * a⁻¹ := by simp
            _ = u₁ * a⁻¹ := by rw [hu1_eq]
        exact Prod.ext hu_eq hv_eq

/-- **Full-trace factorization through partial trace extraction** (Section 4.4, `main.tex:383-384`):
for EVERY `Q ∈ K` and `0 ≤ γ ≤ α`, composing the genuine Galois field trace `Tr_{K / K_γ}`
with the lifted partial trace `partialTraceLift t α γ` recovers the full field trace
`Tr_{K / ℚ}(Q)`. -/
theorem algebraTrace_subField_comp_partialTraceLift {γ : ℕ} (hγα : γ ≤ α)
    (Q : CyclotomicField (t ^ α) ℚ) :
    ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ)
        (partialTraceLift t α γ Q) : subField t α γ) : CyclotomicField (t ^ α) ℚ) =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ)
        (Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ) Q) := by
  have : IsGalois ℚ (CyclotomicField (t ^ α) ℚ) := isGalois_pow t α
  obtain ⟨hsum, huniq⟩ := cosetReps_props t α γ hγα
  rw [algebraTrace_subField_eq_sum t α hγα, hsum, trace_eq_sum_automorphisms]
  have hlhs :
      ∑ u ∈ fixingUnits t α γ, galoisAutUnit t α u
        (∑ v ∈ cosetReps t α γ, galoisAutUnit t α v Q) =
      ∑ p ∈ fixingUnits t α γ ×ˢ cosetReps t α γ, galoisAutUnit t α (p.1 * p.2) Q := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold galoisAutUnit
    rw [map_mul]
    rfl
  rw [hlhs]
  have hrhs :
      ∑ σ : CyclotomicField (t ^ α) ℚ ≃ₐ[ℚ] CyclotomicField (t ^ α) ℚ, σ Q =
      ∑ w : (ZMod (t ^ α))ˣ, galoisAutUnit t α w Q := by
    refine Fintype.sum_equiv (galoisEquiv t α) _ _ fun σ => ?_
    change σ Q = (galoisEquiv t α).symm (galoisEquiv t α σ) Q
    rw [MulEquiv.symm_apply_apply]
  rw [hrhs]
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
    exact (huniq (p₁.1 * p₁.2)).unique ⟨hu₁, hv₁, rfl⟩ ⟨hu₂, hv₂, heq.symm⟩
  · intro w _
    obtain ⟨p, ⟨hu, hv, hp⟩, _⟩ := huniq w
    exact ⟨p, Finset.mem_product.mpr ⟨hu, hv⟩, hp⟩
  · intro _ _; rfl

/-- **Agreement of `partialTraceLift` with Mathlib's `Algebra.trace` on `K_γ`**
(Appendix B, `main.tex:881-887`): for every `Q ∈ K_γ` (`γ ≤ α`), `partialTraceLift t α γ Q`
equals the exact field trace `Algebra.trace ℚ K_γ Q`. -/
theorem partialTraceLift_eq_algebraTrace_on_subField {γ : ℕ} (hγα : γ ≤ α)
    {Q : CyclotomicField (t ^ α) ℚ} (hQ : Q ∈ subField t α γ) :
    partialTraceLift t α γ Q =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ)
        (Algebra.trace ℚ (subField t α γ) ⟨Q, hQ⟩) := by
  have : NeZero (t ^ α) := neZero_pow t α
  have htr_self :
      ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) Q :
          subField t α γ) : CyclotomicField (t ^ α) ℚ) =
        algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((fixingUnits t α γ).card : ℚ) * Q := by
    rw [algebraTrace_subField_eq_sum t α hγα]
    have hconst : ∀ u ∈ fixingUnits t α γ, galoisAutUnit t α u Q = Q := fun u hu =>
      (galoisAutUnit_fixes_subField_iff t α hγα u).mpr hu Q hQ
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, map_natCast]
  have hcard_pos : 0 < (fixingUnits t α γ).card := by
    refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 : ((1 : (ZMod (t ^ α))ˣ) : ZMod (t ^ α)).val = 1 % t ^ α := by
      have : ((1 : (ZMod (t ^ α))ˣ) : ZMod (t ^ α)) = ((1 : ℕ) : ZMod (t ^ α)) := by simp
      rw [this, ZMod.val_natCast]
    rw [h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow t hγα)]
  have hcard_ne :
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((fixingUnits t α γ).card : ℚ) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcomm :
      ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ)
          (partialTraceLift t α γ Q) : subField t α γ) : CyclotomicField (t ^ α) ℚ) =
        algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((fixingUnits t α γ).card : ℚ) *
          partialTraceLift t α γ Q := by
    rw [algebraTrace_subField_eq_sum t α hγα]
    have hpt_fix : ∀ u ∈ fixingUnits t α γ,
        galoisAutUnit t α u (partialTraceLift t α γ Q) = partialTraceLift t α γ Q := by
      intro u hu
      obtain ⟨hsum, _⟩ := cosetReps_props t α γ hγα
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have huv_comm : galoisAutUnit t α u * galoisAutUnit t α v =
          galoisAutUnit t α v * galoisAutUnit t α u := by
        unfold galoisAutUnit
        rw [← map_mul, ← map_mul, mul_comm]
      have hact := AlgEquiv.congr_fun huv_comm Q
      change galoisAutUnit t α u (galoisAutUnit t α v Q) =
        galoisAutUnit t α v (galoisAutUnit t α u Q) at hact
      rw [hact, (galoisAutUnit_fixes_subField_iff t α hγα u).mpr hu Q hQ]
    rw [Finset.sum_congr rfl hpt_fix, Finset.sum_const, nsmul_eq_mul, map_natCast]
  have htower :
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ)
        (Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ) Q) =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ) ((fixingUnits t α γ).card : ℚ) *
        algebraMap ℚ (CyclotomicField (t ^ α) ℚ)
          (Algebra.trace ℚ (subField t α γ) ⟨Q, hQ⟩) := by
    have hcomp := LinearMap.congr_fun
      (Algebra.trace_comp_trace (R := ℚ) (S := subField t α γ)
        (T := CyclotomicField (t ^ α) ℚ)) Q
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hcomp
    rw [← hcomp]
    have htr_sub : Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) Q =
        algebraMap ℚ (subField t α γ) ((fixingUnits t α γ).card : ℚ) *
          (⟨Q, hQ⟩ : subField t α γ) := by
      apply Subtype.ext
      rw [htr_self, IntermediateField.coe_mul]
      rfl
    have htr_smul : Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) Q =
        ((fixingUnits t α γ).card : ℚ) • (⟨Q, hQ⟩ : subField t α γ) := by
      rw [htr_sub, ← Algebra.smul_def]
    rw [htr_smul, map_smul, smul_eq_mul, map_mul]
  have hfac := algebraTrace_subField_comp_partialTraceLift t α hγα Q
  rw [hcomm, htower] at hfac
  exact mul_left_cancel₀ hcard_ne hfac

/-- **End-to-end coefficient extraction via partial trace** (Section 4.4, `main.tex:383-384`):
applying `Tr_{K / K_γ}` to the partial-trace extraction `partialTraceLift t α γ (m * conj(Ω_i^*))`
recovers the exact coefficient `c_i` of `m(X) = ∑_r c_r X^r`. -/
theorem extract_coeff_via_partialTraceLift (hα : 1 ≤ α) {γ : ℕ} (hγα : γ ≤ α)
    (c : Fin (Nat.totient (t ^ α)) → ℚ) (i : Fin (Nat.totient (t ^ α))) :
    ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ)
        (partialTraceLift t α γ
          ((∑ r, algebraMap ℚ _ (c r) * (zeta t α) ^ (r : ℕ)) * conj t α (dualBasis t α i))) :
        subField t α γ) : CyclotomicField (t ^ α) ℚ) =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ) (c i) := by
  rw [algebraTrace_subField_comp_partialTraceLift t α hγα]
  congr 1
  exact traceInner_linearComb_dualBasis t α hα c i

/-- **Fast-packing kernel invariance** (Section 4.4, `main.tex:417-419`): adding any element
`B ∈ ker(Tr_{K / K_γ})` before `partialTraceLift t α γ` leaves the subsequent `Tr_{K / K_γ}`
unchanged, recovering the packed message scalar `m'`. -/
theorem fast_packing_kernel_invariant (hα : 1 ≤ α) {γ : ℕ} (hγα : γ ≤ α)
    (m' : ℚ) (B : CyclotomicField (t ^ α) ℚ)
    (hB : Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ) B = 0) :
    ((Algebra.trace (subField t α γ) (CyclotomicField (t ^ α) ℚ)
        (partialTraceLift t α γ
          (algebraMap ℚ _ m' *
            conj t α (dualBasis t α ⟨0, Nat.totient_pos.mpr (pow_pos ht.out.pos α)⟩) + B)) :
        subField t α γ) : CyclotomicField (t ^ α) ℚ) =
      algebraMap ℚ (CyclotomicField (t ^ α) ℚ) m' := by
  rw [map_add, map_add, IntermediateField.coe_add,
    algebraTrace_subField_comp_partialTraceLift t α hγα,
    algebraTrace_subField_comp_partialTraceLift t α hγα]
  have htrB : Algebra.trace ℚ (CyclotomicField (t ^ α) ℚ) B = 0 := by
    have hcomp := LinearMap.congr_fun
      (Algebra.trace_comp_trace (R := ℚ) (S := subField t α γ)
        (T := CyclotomicField (t ^ α) ℚ)) B
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hcomp
    rw [← hcomp, hB, map_zero]
  rw [htrB, map_zero, add_zero]
  congr 1
  have hi0 := traceInner_pow_dualBasis t α hα
    ⟨0, Nat.totient_pos.mpr (pow_pos ht.out.pos α)⟩
    ⟨0, Nat.totient_pos.mpr (pow_pos ht.out.pos α)⟩
  simp only [traceInner, pow_zero, one_mul, ↓reduceIte] at hi0
  rw [← Algebra.smul_def, map_smul, hi0, smul_eq_mul, mul_one]

omit ht in
/-- **Key-switch count bound at `γ = 1`** (Section 2.4 & Section 4.4, `main.tex:283, 443`):
skipping `Tr_{K_1 / K_0}` leaves `∑_{i=0}^{α-1} t^{-i}` key switches per packed coefficient,
which lies in `[1, 3 / 2)` for every odd prime `t ≥ 3` and every `α ≥ 1`. -/
theorem keySwitches_gamma_one_bounds (ht3 : 3 ≤ t) (hα : 1 ≤ α) :
    (1 : ℝ) ≤ (∑ i ∈ Finset.range α, (1 / (t : ℝ)) ^ i) ∧
      (∑ i ∈ Finset.range α, (1 / (t : ℝ)) ^ i) < 3 / 2 := by
  have htR : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht3
  have hq0 : (0 : ℝ) < 1 / (t : ℝ) := by positivity
  have hq1 : (1 / (t : ℝ)) ≤ 1 / 3 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact htR
  have hgeom : ∑ i ∈ Finset.range α, (1 / (t : ℝ)) ^ i =
      (1 - (1 / (t : ℝ)) ^ α) / (1 - 1 / (t : ℝ)) := by
    have hne : (1 / (t : ℝ)) ≠ 1 := by linarith
    have h := geom_sum_eq hne α
    rw [h]
    have h1 : (1 / (t : ℝ)) - 1 = -(1 - 1 / (t : ℝ)) := by ring
    have h2 : (1 / (t : ℝ)) ^ α - 1 = -(1 - (1 / (t : ℝ)) ^ α) := by ring
    rw [h1, h2, neg_div_neg_eq]
  constructor
  · have hmem : (0 : ℕ) ∈ Finset.range α := Finset.mem_range.mpr hα
    calc (1 : ℝ) = (1 / (t : ℝ)) ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range α, (1 / (t : ℝ)) ^ i :=
        Finset.single_le_sum (fun i _ => pow_nonneg hq0.le i) hmem
  · rw [hgeom]
    have hpow_pos : (0 : ℝ) < (1 / (t : ℝ)) ^ α := pow_pos hq0 α
    have hden : (2 / 3 : ℝ) ≤ 1 - 1 / (t : ℝ) := by linarith
    calc (1 - (1 / (t : ℝ)) ^ α) / (1 - 1 / (t : ℝ))
        < 1 / (1 - 1 / (t : ℝ)) :=
          div_lt_div_of_pos_right (by linarith) (by linarith)
      _ ≤ 1 / (2 / 3 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) hden
      _ = 3 / 2 := by norm_num

end CyclotomicTower

/-- Joint non-vacuity witness for Lemma 1 (`lem:partial_trace_extraction`) and end-to-end
coefficient extraction on a concrete non-degenerate prime-power cyclotomic field (`t = 3`,
`α = 2`, `M = 9`, `N = φ(9) = 6`, with a non-constant message polynomial). -/
theorem partial_trace_extraction_nonvacuous :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let c : Fin (Nat.totient (3 ^ 2)) → ℚ :=
      fun r => if r.1 = 1 then 1 else if r.1 = 3 then 2 else 0
    let m : CyclotomicField (3 ^ 2) ℚ :=
      ∑ r, algebraMap ℚ (CyclotomicField (3 ^ 2) ℚ) (c r) * (zeta 3 2) ^ (r : ℕ)
    let i : Fin (Nat.totient (3 ^ 2)) := ⟨1, by decide⟩
    ((Algebra.trace (subField 3 2 2) (CyclotomicField (3 ^ 2) ℚ)
        (partialTraceLift 3 2 2 (m * conj 3 2 (dualBasis 3 2 i))) :
        subField 3 2 2) : CyclotomicField (3 ^ 2) ℚ) =
      algebraMap ℚ (CyclotomicField (3 ^ 2) ℚ) 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using extract_coeff_via_partialTraceLift 3 2 (by omega) (γ := 2) le_rfl
    (fun r => if r.1 = 1 then 1 else if r.1 = 3 then 2 else 0) ⟨1, by decide⟩

end Papers.arxiv_2509_01253
