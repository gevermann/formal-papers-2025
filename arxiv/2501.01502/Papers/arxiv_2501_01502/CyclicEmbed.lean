module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01502.MainTheorem

/-!
# Cyclic Subgroup Embedding and Reciprocal Factorization (`arXiv:2501.01502v1`)

This module formalizes the cyclic subgroup algebra embedding $\Omega$ and reciprocal
cyclotomic factorization from Section 3 of Nadja Willenborg, *"Block components of generalized
quaternion group codes"* (`arXiv:2501.01502v1`):

1. **Cyclic subgroup algebra embedding $\Omega$**: `Papers.arxiv_2501_01502.cyclicEmbedHom`
   realizing $\Omega : F[\hat{x}]/(\hat{x}^{2n/\ell} - 1) \hookrightarrow F[Q_{4n}]$
   ($\hat{x} \mapsto x^\ell$), together with its injectivity
   (`Papers.arxiv_2501_01502.cyclicEmbedHom_injective`) and compatibility with generating
   idempotents (`Papers.arxiv_2501_01502.cyclicEmbedHom_genIdem`).
2. **Reciprocal substitution & idempotent expansion**:
   `Papers.arxiv_2501_01502.reciprocal_comp_X_pow` and
   `Papers.arxiv_2501_01502.cyclicToQAlg_genIdem_eq_sum`.
3. **Reciprocal factorization of $\hat{x}^m - 1$**:
   `Papers.arxiv_2501_01502.CyclicReciprocalSplit`,
   `Papers.arxiv_2501_01502.CyclicReciprocalSplit.ofReciprocalCyclotomicSplit`, and
   `Papers.arxiv_2501_01502.nonempty_cyclicReciprocalSplit`.

## Main declarations

- `Papers.arxiv_2501_01502.cyclicEmbedHom`,
  `Papers.arxiv_2501_01502.cyclicEmbedHom_injective`,
  `Papers.arxiv_2501_01502.cyclicEmbedHom_genIdem`.
- `Papers.arxiv_2501_01502.reciprocal_comp_X_pow`,
  `Papers.arxiv_2501_01502.cyclicToQAlg_genIdem_eq_sum`.
- `Papers.arxiv_2501_01502.CyclicReciprocalSplit`,
  `Papers.arxiv_2501_01502.CyclicReciprocalSplit.ofReciprocalCyclotomicSplit`,
  `Papers.arxiv_2501_01502.nonempty_cyclicReciprocalSplit`.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 3 (embedding $\Omega$): `Papers.arxiv_2501_01502.cyclicEmbedHom`,
    `Papers.arxiv_2501_01502.cyclicEmbedHom_injective`,
    `Papers.arxiv_2501_01502.cyclicEmbedHom_genIdem`.
  - Section 3 (reciprocal factorization of $\hat{x}^{2n/\ell} - 1$):
    `Papers.arxiv_2501_01502.CyclicReciprocalSplit`,
    `Papers.arxiv_2501_01502.nonempty_cyclicReciprocalSplit`.
-/

@[expose] public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section CyclicEmbedding

/-- Canonical $F$-algebra embedding
$\Omega : F[\hat{x}]/(\hat{x}^{2n/\ell} - 1) \to_a[F] F[Q_{4n}]$ sending $\hat{x} \mapsto x^\ell$
for any divisor $\ell \mid 2n$. -/
noncomputable def cyclicEmbedHom (F : Type*) [Field F] {n ℓ : ℕ} (hℓ : ℓ ∣ 2 * n) :
    CyclicQuotAlgebra F (2 * n / ℓ) →ₐ[F] QGroupAlg F n :=
  Ideal.Quotient.liftₐ (Ideal.span ({(Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1} : Set F[X]))
    (Polynomial.aeval ((qRot F n) ^ ℓ)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      have hpow : ((qRot F n) ^ ℓ) ^ (2 * n / ℓ) = 1 := by
        rw [← pow_mul, Nat.mul_div_cancel' hℓ, qRot_pow_two_mul]
      simp [map_mul, map_sub, map_pow, hpow]

@[simp]
theorem cyclicEmbedHom_cyclicMk (F : Type*) [Field F] {n ℓ : ℕ} (hℓ : ℓ ∣ 2 * n) (p : F[X]) :
    cyclicEmbedHom F hℓ (cyclicMk F (2 * n / ℓ) p) = Polynomial.aeval ((qRot F n) ^ ℓ) p := rfl

theorem cyclicEmbedHom_eq_cyclicToQAlg_comp (F : Type*) [Field F] {n ℓ : ℕ} (hℓ : ℓ ∣ 2 * n)
    (p : F[X]) :
    cyclicEmbedHom F hℓ (cyclicMk F (2 * n / ℓ) p) =
      cyclicToQAlg F n (cyclicMk F (2 * n) (p.comp (Polynomial.X ^ ℓ))) := by
  rw [cyclicEmbedHom_cyclicMk, cyclicToQAlg_cyclicMk]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, Polynomial.add_comp, map_add]
  | monomial k c => simp [Polynomial.aeval_monomial, Polynomial.monomial_comp]

private lemma qRot_pow_eq_of (F : Type*) [Field F] (n k : ℕ) :
    (qRot F n) ^ k =
      MonoidAlgebra.of F (QuaternionGroup n) (QuaternionGroup.a (k : ZMod (2 * n))) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, QuaternionGroup.a_zero, map_one]
  | succ k ih =>
    calc (qRot F n) ^ (k + 1) = (qRot F n) ^ k * qRot F n := pow_succ _ _
      _ = MonoidAlgebra.of F (QuaternionGroup n) (QuaternionGroup.a (k : ZMod (2 * n))) *
            MonoidAlgebra.of F (QuaternionGroup n) (QuaternionGroup.a 1) := by rw [ih]; rfl
      _ = _ := by rw [← map_mul, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]

private lemma aeval_qRot_coeff_of_natDegree_lt {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    (r : F[X]) (hr : r.natDegree < 2 * n) (k : ℕ) (hk : k < 2 * n) :
    (Polynomial.aeval (qRot F n) r).coeff (QuaternionGroup.a (k : ZMod (2 * n))) = r.coeff k := by
  classical
  have : NeZero (2 * n) := ⟨by omega⟩
  conv_lhs => rw [r.as_sum_range]
  rw [map_sum, MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom (QuaternionGroup.a (k : ZMod (2 * n))))
    (∑ i ∈ Finset.range (r.natDegree + 1),
      (Polynomial.aeval (qRot F n) (Polynomial.monomial i (r.coeff i))).coeff) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  have hterm : ∀ i ∈ Finset.range (r.natDegree + 1),
      (Polynomial.aeval (qRot F n) (Polynomial.monomial i (r.coeff i))).coeff
        (QuaternionGroup.a (k : ZMod (2 * n))) =
      if i = k then r.coeff i else 0 := by
    intro i hi
    have hi_lt : i < 2 * n := by
      have := Finset.mem_range.mp hi
      omega
    rw [Polynomial.aeval_monomial, qRot_pow_eq_of, ← Algebra.smul_def, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul]
    have ha_iff : (QuaternionGroup.a (i : ZMod (2 * n)) : QuaternionGroup n) =
        QuaternionGroup.a (k : ZMod (2 * n)) ↔ i = k := by
      rw [QuaternionGroup.a.injEq, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hk]
    by_cases hik : i = k
    · rw [ite_eq_left (ha_iff.mpr hik), ite_eq_left hik, mul_one]
    · rw [ite_eq_right (mt ha_iff.mp hik), ite_eq_right hik, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hkr : k ∈ Finset.range (r.natDegree + 1)
  · rw [ite_eq_left hkr]
  · rw [ite_eq_right hkr]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have := Finset.mem_range.not.mp hkr; omega)).symm

/-- Polynomial evaluation at $x \in F[Q_{4n}]$ vanishes iff $X^{2n} - 1$ divides the polynomial. -/
theorem aeval_qRot_eq_zero_iff_dvd {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (p : F[X]) :
    Polynomial.aeval (qRot F n) p = 0 ↔ Polynomial.X ^ (2 * n) - 1 ∣ p := by
  let M : F[X] := Polynomial.X ^ (2 * n) - 1
  have hM : M.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hM_deg : M.natDegree = 2 * n := by
    dsimp [M]; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hM_ne1 : M ≠ 1 := by
    intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [hM_deg, Polynomial.natDegree_one] at hd
    omega
  have hM_aeval : Polynomial.aeval (qRot F n) M = 0 := by
    simp [M, qRot_pow_two_mul]
  constructor
  · intro hp
    let r : F[X] := p %ₘ M
    have hdiv : r + M * (p /ₘ M) = p := Polynomial.modByMonic_add_div p M
    have hr_aeval : Polynomial.aeval (qRot F n) r = 0 := by
      have h := congrArg (Polynomial.aeval (qRot F n)) hdiv
      rw [map_add, map_mul, hM_aeval, zero_mul, add_zero, hp] at h
      exact h
    have hr_deg : r.natDegree < 2 * n := by
      rw [← hM_deg]
      exact Polynomial.natDegree_modByMonic_lt p hM hM_ne1
    have hr0 : r = 0 := by
      ext k
      by_cases hk : k < 2 * n
      · have hcoeff := congrArg
          (fun x : QGroupAlg F n => x.coeff (QuaternionGroup.a (k : ZMod (2 * n)))) hr_aeval
        rwa [aeval_qRot_coeff_of_natDegree_lt hn r hr_deg k hk, MonoidAlgebra.coeff_zero,
          Finsupp.zero_apply] at hcoeff
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
    rw [hr0, zero_add] at hdiv
    exact ⟨p /ₘ M, hdiv.symm⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, hM_aeval, zero_mul]

/-- The canonical homomorphism $F[X]/(X^{2n} - 1) \to_a[F] F[Q_{4n}]$ is injective. -/
theorem cyclicToQAlg_injective {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) :
    Function.Injective (cyclicToQAlg F n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← cyclicMk_def, cyclicToQAlg_cyclicMk, aeval_qRot_eq_zero_iff_dvd hn] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hz)

/-- The cyclic subgroup embedding $\Omega : F[\hat{x}]/(\hat{x}^{2n/\ell} - 1) \to_a[F] F[Q_{4n}]$
is injective for every positive divisor $\ell \mid 2n$. -/
theorem cyclicEmbedHom_injective {F : Type*} [Field F] {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) :
    Function.Injective (cyclicEmbedHom F hℓ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← cyclicMk_def] at hz ⊢
  let m : ℕ := 2 * n / ℓ
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  let M : F[X] := Polynomial.X ^ m - 1
  have hM : M.Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hM_deg : M.natDegree = m := by
    dsimp [M]; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hM_ne1 : M ≠ 1 := by
    intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [hM_deg, Polynomial.natDegree_one] at hd
    omega
  let r : F[X] := p %ₘ M
  have hmk_eq : cyclicMk F m p = cyclicMk F m r := by
    rw [cyclicMk_def, cyclicMk_def, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv : r + M * (p /ₘ M) = p := Polynomial.modByMonic_add_div p M
    refine ⟨p /ₘ M, ?_⟩
    linear_combination -hdiv
  rw [hmk_eq] at hz ⊢
  rw [cyclicEmbedHom_eq_cyclicToQAlg_comp, cyclicToQAlg_cyclicMk,
    aeval_qRot_eq_zero_iff_dvd hn] at hz
  by_cases hr0 : r = 0
  · rw [hr0, map_zero]
  · exfalso
    have hcomp_ne : r.comp (Polynomial.X ^ ℓ) ≠ 0 := by
      intro hc
      rcases Polynomial.comp_eq_zero_iff.mp hc with hr' | ⟨_, hX⟩
      · exact hr0 hr'
      · have hd := congrArg Polynomial.natDegree hX
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd
        omega
    have hdeg_le := Polynomial.natDegree_le_of_dvd hz hcomp_ne
    have hdeg_rhs : ((Polynomial.X : F[X]) ^ (2 * n) - 1).natDegree = 2 * n := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    rw [hdeg_rhs, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg_le
    have hr_lt : r.natDegree < m := by
      rw [← hM_deg]
      exact Polynomial.natDegree_modByMonic_lt p hM hM_ne1
    have hmul_lt : r.natDegree * ℓ < m * ℓ := Nat.mul_lt_mul_of_pos_right hr_lt hℓ0
    have hml : m * ℓ = 2 * n := Nat.div_mul_cancel hℓ
    omega

/-- Compatibility of $\Omega$ with generating idempotents: for $h \mid \hat{x}^{2n/\ell} - 1$,
$\Omega(\hat{e}_h(\hat{x})) = e_{h(x^\ell)}(x)$. -/
theorem cyclicEmbedHom_genIdem {F : Type*} [Field F] {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0) {h : F[X]}
    (hh : h ∣ Polynomial.X ^ (2 * n / ℓ) - 1) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) h) =
      cyclicToQAlg F n (genIdem F (2 * n) (h.comp (Polynomial.X ^ ℓ))) := by
  let m : ℕ := 2 * n / ℓ
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hlm : ℓ * m = 2 * n := Nat.mul_div_cancel' hℓ
  have h2n_eq : ((2 * n : ℕ) : F) = (ℓ : F) * (m : F) := by rw [← hlm, Nat.cast_mul]
  have hℓF : (ℓ : F) ≠ 0 := left_ne_zero_of_mul (h2n_eq ▸ h2n)
  have hmF : (m : F) ≠ 0 := right_ne_zero_of_mul (h2n_eq ▸ h2n)
  have hXm_ne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hh_ne : h ≠ 0 := fun h0 ↦ hXm_ne (by obtain ⟨q, hq⟩ := hh; rw [hq, h0, zero_mul])
  let Q : F[X] := (Polynomial.X ^ m - 1) / h
  have hmul : h * Q = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hh_ne hh
  have hcomp_mul :
      (h.comp (Polynomial.X ^ ℓ)) * (Q.comp (Polynomial.X ^ ℓ)) = Polynomial.X ^ (2 * n) - 1 := by
    rw [← Polynomial.mul_comp, hmul, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, ← pow_mul, hlm]
  have hcomp_ne : h.comp (Polynomial.X ^ ℓ) ≠ 0 := by
    intro hc
    rcases Polynomial.comp_eq_zero_iff.mp hc with h0 | ⟨_, hX⟩
    · exact hh_ne h0
    · have hd := congrArg Polynomial.natDegree hX
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd
      omega
  have hdiv : ((Polynomial.X : F[X]) ^ (2 * n) - 1) / (h.comp (Polynomial.X ^ ℓ)) =
      Q.comp (Polynomial.X ^ ℓ) := by
    rw [← hcomp_mul, mul_div_cancel_left₀ _ hcomp_ne]
  have hder : (h.comp (Polynomial.X ^ ℓ)).derivative =
      h.derivative.comp (Polynomial.X ^ ℓ) * (Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1)) := by
    rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow, mul_comm]
  have hXpow : Polynomial.X * (Polynomial.X : F[X]) ^ (ℓ - 1) = Polynomial.X ^ ℓ := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hℓ0]
  have hinv_eq : ((2 * n : ℕ) : F)⁻¹ * (ℓ : F) = (m : F)⁻¹ := by
    rw [h2n_eq, mul_inv, mul_comm (ℓ : F)⁻¹ (m : F)⁻¹, mul_assoc, inv_mul_cancel₀ hℓF, mul_one]
  rw [genIdem_def, genIdem_def, cyclicEmbedHom_eq_cyclicToQAlg_comp, hdiv, hder]
  congr 2
  have hpoly : (Polynomial.C (m : F)⁻¹ * (Polynomial.X * h.derivative) * Q).comp
      (Polynomial.X ^ ℓ) =
      Polynomial.C (m : F)⁻¹ * (Polynomial.X ^ ℓ * h.derivative.comp (Polynomial.X ^ ℓ)) *
        Q.comp (Polynomial.X ^ ℓ) := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [hpoly, ← hinv_eq, Polynomial.C_mul]
  calc Polynomial.C ((2 * n : ℕ) : F)⁻¹ * Polynomial.C (ℓ : F) *
          (Polynomial.X ^ ℓ * h.derivative.comp (Polynomial.X ^ ℓ)) * Q.comp (Polynomial.X ^ ℓ)
      = Polynomial.C ((2 * n : ℕ) : F)⁻¹ *
          ((Polynomial.X * Polynomial.X ^ (ℓ - 1)) * Polynomial.C (ℓ : F) *
            h.derivative.comp (Polynomial.X ^ ℓ)) * Q.comp (Polynomial.X ^ ℓ) := by
        rw [hXpow]; ring
    _ = _ := by ring

end CyclicEmbedding

section ReciprocalAndExpansion

variable {F : Type*} [Field F]

private lemma genIdem_C_mul {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {c : F} (hc : c ≠ 0)
    {g : F[X]} (hg : g ∣ Polynomial.X ^ m - 1) :
    genIdem F m (Polynomial.C c * g) = genIdem F m g := by
  have hdvd : Polynomial.C c * g ∣ Polynomial.X ^ m - 1 :=
    (Polynomial.C_mul_dvd hc).mpr hg
  have he1 : IsIdempotentElem (genIdem F m (Polynomial.C c * g)) :=
    genIdem_isIdempotentElem hm hmF hdvd
  have he2 : IsIdempotentElem (genIdem F m g) := genIdem_isIdempotentElem hm hmF hg
  apply eq_of_isIdempotentElem_of_ideal_span_eq he1 he2
  rw [ideal_span_genIdem hm hmF hdvd, ideal_span_genIdem hm hmF hg]
  have hXm_ne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg_ne : g ≠ 0 := fun h0 ↦ hXm_ne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  have hcg_ne : Polynomial.C c * g ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hg_ne
  let R₁ : F[X] := (Polynomial.X ^ m - 1) / (Polynomial.C c * g)
  let R₂ : F[X] := (Polynomial.X ^ m - 1) / g
  have hrel : Polynomial.C c * R₁ = R₂ := by
    apply mul_left_cancel₀ hg_ne
    calc g * (Polynomial.C c * R₁) = (Polynomial.C c * g) * R₁ := by ring
      _ = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hcg_ne hdvd
      _ = g * R₂ := (EuclideanDomain.mul_div_cancel' hg_ne hg).symm
  dsimp only [R₁, R₂] at hrel
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨cyclicMk F m (Polynomial.C c⁻¹), ?_⟩
    rw [← map_mul, ← hrel]
    congr 1
    calc (Polynomial.X ^ m - 1) / (Polynomial.C c * g)
        = ((Polynomial.X ^ m - 1) / (Polynomial.C c * g)) *
            (Polynomial.C c * Polynomial.C c⁻¹) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, mul_one]
      _ = Polynomial.C c * ((Polynomial.X ^ m - 1) / (Polynomial.C c * g)) *
            Polynomial.C c⁻¹ := by ring
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨cyclicMk F m (Polynomial.C c), ?_⟩
    rw [← map_mul, mul_comm _ (Polynomial.C c), hrel]

private lemma filter_prod_dvd {M : Type*} [CommMonoid M] (p : M → Bool) :
    ∀ (L : List M), (L.filter p).prod ∣ L.prod
  | [] => dvd_refl 1
  | a :: L => by
    by_cases h : p a = true
    · simp only [List.filter_cons_of_pos h, List.prod_cons]
      exact mul_dvd_mul_left a (filter_prod_dvd p L)
    · simp only [List.filter_cons_of_neg h, List.prod_cons]
      exact dvd_mul_of_dvd_right (filter_prod_dvd p L) a

private lemma exists_unit_mul_filter_prod_of_dvd :
    ∀ (L : List F[X]), (∀ q ∈ L, q.Monic ∧ Irreducible q) → L.Nodup →
      ∀ {P : F[X]} (p : F[X] → Bool), (∀ q ∈ L, p q = true ↔ q ∣ P) →
        P ∣ L.prod → ∃ c : F, c ≠ 0 ∧ P = Polynomial.C c * (L.filter p).prod
  | [], _, _, P, _, _, hdvd => by
    rw [List.prod_nil] at hdvd
    obtain ⟨c, hc0, rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    exact ⟨c, hc0.ne_zero, by simp⟩
  | q :: L', hinfo, hnodup, P, p, hp, hdvd => by
    have hq_mon : q.Monic := (hinfo q List.mem_cons_self).1
    have hq_irr : Irreducible q := (hinfo q List.mem_cons_self).2
    have hinfo' : ∀ r ∈ L', r.Monic ∧ Irreducible r := fun r hr ↦
      hinfo r (List.mem_cons_of_mem q hr)
    obtain ⟨hq_not_mem, hnodup'⟩ := List.nodup_cons.mp hnodup
    rw [List.prod_cons] at hdvd
    by_cases hqP : q ∣ P
    · obtain ⟨P', rfl⟩ := hqP
      have hP'dvd : P' ∣ L'.prod := (mul_dvd_mul_iff_left hq_irr.ne_zero).mp hdvd
      have hp' : ∀ r ∈ L', p r = true ↔ r ∣ P' := fun r hr ↦ by
        have hr_mon : r.Monic := (hinfo' r hr).1
        have hr_irr : Irreducible r := (hinfo' r hr).2
        have hr_ne_q : r ≠ q := fun heq ↦ hq_not_mem (heq ▸ hr)
        have hr_ndvd_q : ¬ (r ∣ q) := by
          intro hd
          rcases hq_irr.dvd_iff.mp hd with hu | hassoc
          · exact hr_irr.not_isUnit hu
          · exact hr_ne_q (Polynomial.eq_of_monic_of_associated hr_mon hq_mon hassoc.symm)
        rw [hp r (List.mem_cons_of_mem q hr)]
        exact ⟨fun hd ↦ (hr_irr.prime.dvd_mul.mp hd).resolve_left hr_ndvd_q,
          fun hd ↦ dvd_mul_of_dvd_right hd q⟩
      obtain ⟨c, hc0, hP'eq⟩ := exists_unit_mul_filter_prod_of_dvd L' hinfo' hnodup' p hp' hP'dvd
      have hpq : p q = true := (hp q List.mem_cons_self).mpr (dvd_mul_right q P')
      refine ⟨c, hc0, ?_⟩
      rw [List.filter_cons_of_pos hpq, List.prod_cons]
      calc q * P' = q * (Polynomial.C c * (L'.filter p).prod) := by rw [hP'eq]
        _ = Polynomial.C c * (q * (L'.filter p).prod) := by ring
    · have hcop : IsCoprime P q := (hq_irr.coprime_iff_not_dvd.mpr hqP).symm
      have hPdvd : P ∣ L'.prod := hcop.dvd_of_dvd_mul_left hdvd
      have hp' : ∀ r ∈ L', p r = true ↔ r ∣ P := fun r hr ↦ hp r (List.mem_cons_of_mem q hr)
      obtain ⟨c, hc0, hPeq⟩ := exists_unit_mul_filter_prod_of_dvd L' hinfo' hnodup' p hp' hPdvd
      have hpq : ¬ (p q = true) := fun h ↦ hqP ((hp q List.mem_cons_self).mp h)
      refine ⟨c, hc0, ?_⟩
      rw [List.filter_cons_of_neg hpq]
      exact hPeq

private lemma genIdem_filter_prod {m : ℕ} (hm : 0 < m) (p : F[X] → Bool) :
    ∀ (L : List F[X]), L.prod ∣ Polynomial.X ^ m - 1 →
      genIdem F m (L.filter p).prod = (L.map (fun q => if p q then genIdem F m q else 0)).sum
  | [], _ => by simp
  | q :: L', hdvd => by
    rw [List.prod_cons] at hdvd
    have hL'dvd : L'.prod ∣ Polynomial.X ^ m - 1 := dvd_trans (dvd_mul_left L'.prod q) hdvd
    have hsub_dvd : (L'.filter p).prod ∣ L'.prod := filter_prod_dvd p L'
    simp only [List.map_cons, List.sum_cons]
    by_cases hpq : p q = true
    · rw [List.filter_cons_of_pos hpq, ite_eq_left hpq, List.prod_cons]
      have hmul_dvd : q * (L'.filter p).prod ∣ Polynomial.X ^ m - 1 :=
        dvd_trans (mul_dvd_mul_left q hsub_dvd) hdvd
      rw [genIdem_mul hm hmul_dvd, genIdem_filter_prod hm p L' hL'dvd]
    · rw [List.filter_cons_of_neg hpq, ite_eq_right hpq, zero_add]
      exact genIdem_filter_prod hm p L' hL'dvd

/-- Expansion of $e_P(x) \in F[Q_{4n}]$ for any divisor $P \mid X^{2n} - 1$ as the sum of the
primitive cyclotomic idempotents $e_{f_j}, e_{f_j^*}, e_{g_i}, e_{g_i^*}$ dividing $P$. -/
theorem cyclicToQAlg_genIdem_eq_sum {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {P : F[X]} (hP : P ∣ Polynomial.X ^ (2 * n) - 1) :
    cyclicToQAlg F n (genIdem F (2 * n) P) =
      (∑ j : Fin (S.r + S.s), @ite _ (S.f j ∣ P) (Classical.propDecidable _) (idemF S j) 0) +
      (∑ j : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣ P)
          (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ i : Fin (S.t + S.k), @ite _ (S.g i ∣ P) (Classical.propDecidable _) (idemG S i) 0) +
      (∑ i : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣ P)
          (Classical.propDecidable _) (idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) := by
  classical
  have hm : 0 < 2 * n := by omega
  have hP' : P ∣ (allFactorsList S).prod := by rwa [allFactorsList_prod S]
  let pred : F[X] → Bool := fun q => @decide (q ∣ P) (Classical.propDecidable _)
  have hpred : ∀ q ∈ allFactorsList S, pred q = true ↔ q ∣ P := fun q _ ↦
    (@decide_eq_true_eq (q ∣ P) (Classical.propDecidable _)).to_iff
  obtain ⟨c, hc0, hPeq⟩ := exists_unit_mul_filter_prod_of_dvd (allFactorsList S)
    (fun q hq ↦ allFactorsList_monic_and_irreducible hn S hq)
    (allFactorsList_nodup hn h2n S) pred hpred hP'
  have hfilt_dvd : ((allFactorsList S).filter pred).prod ∣ Polynomial.X ^ (2 * n) - 1 := by
    rw [← allFactorsList_prod S]
    exact filter_prod_dvd _ _
  have hgen : genIdem F (2 * n) P =
      ((allFactorsList S).map (fun q => if pred q then genIdem F (2 * n) q else 0)).sum := by
    conv_lhs => rw [hPeq]
    rw [genIdem_C_mul hm h2n hc0 hfilt_dvd,
      genIdem_filter_prod hm pred (allFactorsList S) (by rw [allFactorsList_prod S])]
  rw [hgen, allFactorsList_def]
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    map_add, map_sum, apply_ite (cyclicToQAlg F n), map_zero, pred, decide_eq_true_eq]
  have hf_split :
      (∑ j : Fin (S.r + S.s), if S.f j ∣ P then idemF S j else 0) =
      (∑ j : Fin S.r, if S.f ⟨j, Nat.lt_add_right S.s j.2⟩ ∣ P then
        idemF S ⟨j, Nat.lt_add_right S.s j.2⟩ else 0) +
      (∑ j : Fin S.s, if S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣ P then
        idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ else 0) :=
    Fin.sum_univ_add _
  have hg_split :
      (∑ i : Fin (S.t + S.k), if S.g i ∣ P then idemG S i else 0) =
      (∑ i : Fin S.t, if S.g ⟨i, Nat.lt_add_right S.k i.2⟩ ∣ P then
        idemG S ⟨i, Nat.lt_add_right S.k i.2⟩ else 0) +
      (∑ i : Fin S.k, if S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣ P then
        idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ else 0) :=
    Fin.sum_univ_add _
  rw [hf_split, hg_split]
  simp only [idemF_def, idemFRec_def, idemG_def, idemGRec_def]
  abel_nf

end ReciprocalAndExpansion

/-- Reciprocal irreducible factorization of $\hat{x}^m - 1$ into self-reciprocal factors
$(\hat{f}_j, \hat{g}_i)$ and reciprocal pairs $(\hat{f}_j, \hat{f}_j^*)$ and
$(\hat{g}_i, \hat{g}_i^*)$ as in Section 3 of the paper. -/
structure CyclicReciprocalSplit (F : Type*) [Field F] (m : ℕ) where
  /-- Number of self-reciprocal factors in the first group. -/
  rHat : ℕ
  /-- Number of reciprocal pairs in the first group. -/
  sHat : ℕ
  /-- Number of self-reciprocal factors in the second group. -/
  tHat : ℕ
  /-- Number of reciprocal pairs in the second group. -/
  kHat : ℕ
  /-- First family of monic irreducible factors. -/
  fHat : Fin (rHat + sHat) → F[X]
  /-- Second family of monic irreducible factors. -/
  gHat : Fin (tHat + kHat) → F[X]
  /-- Each $\hat{f}_j$ is monic. -/
  fHat_monic : ∀ j, (fHat j).Monic
  /-- Each $\hat{f}_j$ is irreducible. -/
  fHat_irreducible : ∀ j, Irreducible (fHat j)
  /-- The first $\hat{r}$ factors $\hat{f}_j$ are self-reciprocal. -/
  fHat_selfReciprocal : ∀ j : Fin (rHat + sHat), (j : ℕ) < rHat → IsSelfReciprocal (fHat j)
  /-- Each $\hat{g}_i$ is monic. -/
  gHat_monic : ∀ i, (gHat i).Monic
  /-- Each $\hat{g}_i$ is irreducible. -/
  gHat_irreducible : ∀ i, Irreducible (gHat i)
  /-- The first $\hat{t}$ factors $\hat{g}_i$ are self-reciprocal. -/
  gHat_selfReciprocal : ∀ i : Fin (tHat + kHat), (i : ℕ) < tHat → IsSelfReciprocal (gHat i)
  /-- Reciprocal factorization of $\hat{x}^m - 1$. -/
  prod_eq :
    ((∏ j : Fin rHat, fHat ⟨j, Nat.lt_add_right sHat j.2⟩) *
      (∏ j : Fin sHat, fHat ⟨rHat + j, Nat.add_lt_add_left j.2 rHat⟩ *
        reciprocal (fHat ⟨rHat + j, Nat.add_lt_add_left j.2 rHat⟩))) *
    ((∏ i : Fin tHat, gHat ⟨i, Nat.lt_add_right kHat i.2⟩) *
      (∏ i : Fin kHat, gHat ⟨tHat + i, Nat.add_lt_add_left i.2 tHat⟩ *
        reciprocal (gHat ⟨tHat + i, Nat.add_lt_add_left i.2 tHat⟩))) =
    Polynomial.X ^ m - 1

section CyclicSplitAux

variable {F : Type*} [Field F]

private lemma exists_monic_irreducible_factor_aux {P : F[X]} (hdeg : 0 < P.natDegree) :
    ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p ∣ P := by
  obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero
  refine ⟨Polynomial.C q.leadingCoeff⁻¹ * q, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  · exact (associated_unit_mul_left q _
      (Polynomial.isUnit_C.mpr (inv_ne_zero hlc).isUnit)).irreducible_iff.mpr hq_irr
  · obtain ⟨r, rfl⟩ := hq_dvd
    refine ⟨Polynomial.C q.leadingCoeff * r, ?_⟩
    calc q * r = (Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff) * (q * r) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, one_mul]
      _ = Polynomial.C q.leadingCoeff⁻¹ * q * (Polynomial.C q.leadingCoeff * r) := by ring

private lemma squarefree_reciprocal_factors_aux2 :
    ∀ (d : ℕ) (P : F[X]), P.natDegree ≤ d → P.Monic → Squarefree P →
      P.coeff 0 ≠ 0 → reciprocal P = P →
      ∃ (selfList pairList : List F[X]),
        (∀ p ∈ selfList, p.Monic ∧ Irreducible p ∧ IsSelfReciprocal p) ∧
        (∀ p ∈ pairList, p.Monic ∧ Irreducible p ∧ ¬ IsSelfReciprocal p) ∧
        selfList.prod * (pairList.map fun p => p * reciprocal p).prod = P := by
  intro d
  induction d with
  | zero =>
    intro P hdeg hmon _ _ _
    have h0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
    exact ⟨[], [], by simp, by simp,
      by rw [List.prod_nil, List.map_nil, List.prod_nil, one_mul,
        Polynomial.eq_one_of_monic_natDegree_zero hmon h0]⟩
  | succ d ih =>
    intro P hdeg hmon hsq hP0 hPrec
    by_cases h0 : P.natDegree = 0
    · exact ⟨[], [], by simp, by simp,
        by rw [List.prod_nil, List.map_nil, List.prod_nil, one_mul,
          Polynomial.eq_one_of_monic_natDegree_zero hmon h0]⟩
    · obtain ⟨p, hp_mon, hp_irr, hp_dvd⟩ :=
        exists_monic_irreducible_factor_aux (Nat.pos_of_ne_zero h0)
      have hp0 : p.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hp_dvd hP0
      have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
      obtain ⟨Q, hPQ⟩ := hp_dvd
      have hQ_mon : Q.Monic := by
        have hm := hmon; rw [hPQ] at hm; exact hp_mon.of_mul_monic_left hm
      have hQ_sq : Squarefree Q := hsq.squarefree_of_dvd ⟨p, by rw [hPQ, mul_comm]⟩
      have hQ0 : Q.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨p, by rw [hPQ, mul_comm]⟩ hP0
      have hQ_deg : Q.natDegree ≤ d := by
        have hd := congrArg Polynomial.natDegree hPQ
        rw [Polynomial.natDegree_mul hp_mon.ne_zero hQ_mon.ne_zero] at hd
        omega
      by_cases hpself : IsSelfReciprocal p
      · have hQ_rec : reciprocal Q = Q := by
          have h1 := congrArg reciprocal hPQ
          rw [hPrec, reciprocal_mul, hpself, hPQ] at h1
          exact mul_left_cancel₀ hp_mon.ne_zero h1.symm
        obtain ⟨sL, pL, hsL, hpL, hprod⟩ := ih Q hQ_deg hQ_mon hQ_sq hQ0 hQ_rec
        refine ⟨p :: sL, pL, ?_, hpL, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp_mon, hp_irr, hpself⟩
          · exact hsL x hx'
        · rw [List.prod_cons, mul_assoc, hprod, ← hPQ]
      · set q := reciprocal p
        have hq_mon : q.Monic := monic_reciprocal hp0
        have hq_irr : Irreducible q := irreducible_reciprocal hp_irr hp0
        have hq0 : q.coeff 0 ≠ 0 := by rw [coeff_zero_reciprocal hp_mon]; exact inv_ne_zero hp0
        have hqp : q ≠ p := hpself
        have hq_dvd_P : q ∣ P := by
          rw [← hPrec, reciprocal_dvd_reciprocal_iff hp0 hP0]
          exact ⟨Q, hPQ⟩
        have hq_dvd_Q : q ∣ Q := by
          rw [hPQ] at hq_dvd_P
          rcases hq_irr.prime.dvd_or_dvd hq_dvd_P with hqp_dvd | hqQ
          · exfalso
            rcases hp_irr.dvd_iff.mp hqp_dvd with hu | hassoc
            · exact hq_irr.not_isUnit hu
            · exact hqp (Polynomial.eq_of_monic_of_associated hp_mon hq_mon hassoc).symm
          · exact hqQ
        obtain ⟨R, hQR⟩ := hq_dvd_Q
        have hR_mon : R.Monic := by
          have hm := hQ_mon; rw [hQR] at hm; exact hq_mon.of_mul_monic_left hm
        have hR_sq : Squarefree R := hQ_sq.squarefree_of_dvd ⟨q, by rw [hQR, mul_comm]⟩
        have hR0 : R.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨q, by rw [hQR, mul_comm]⟩ hQ0
        have hR_deg : R.natDegree ≤ d := by
          have hd := congrArg Polynomial.natDegree hQR
          rw [Polynomial.natDegree_mul hq_mon.ne_zero hR_mon.ne_zero] at hd
          omega
        have hP_eq : (p * q) * R = P := by rw [mul_assoc, ← hQR, ← hPQ]
        have hpq_rec : reciprocal (p * q) = p * q := by
          rw [reciprocal_mul, reciprocal_reciprocal hp_mon hp0, mul_comm]
        have hR_rec : reciprocal R = R := by
          have h1 := congrArg reciprocal hP_eq
          rw [hPrec, reciprocal_mul, hpq_rec, ← hP_eq] at h1
          exact mul_left_cancel₀ (mul_ne_zero hp_mon.ne_zero hq_mon.ne_zero) h1
        obtain ⟨sL, pL, hsL, hpL, hprod⟩ := ih R hR_deg hR_mon hR_sq hR0 hR_rec
        refine ⟨sL, p :: pL, hsL, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp_mon, hp_irr, hpself⟩
          · exact hpL x hx'
        · calc sL.prod * ((p :: pL).map fun p => p * reciprocal p).prod
              = (p * q) * (sL.prod * (pL.map fun p => p * reciprocal p).prod) := by
                simp only [List.map_cons, List.prod_cons, q]; ring
            _ = (p * q) * R := by rw [hprod]
            _ = P := hP_eq

end CyclicSplitAux

/-- Constructive existence of a reciprocal factorization of $\hat{x}^m - 1$ whenever $m > 0$ and
$(m : F) \neq 0$ (both even and odd $m$, in any characteristic coprime to $m$). -/
theorem nonempty_cyclicReciprocalSplit (F : Type*) [Field F] (m : ℕ) (hm : 0 < m)
    (hmF : (m : F) ≠ 0) :
    Nonempty (CyclicReciprocalSplit F m) := by
  have hsep : Polynomial.Separable ((Polynomial.X : F[X]) ^ m - 1) :=
    Polynomial.separable_X_pow_sub_C (1 : F) hmF one_ne_zero
  have hsq : Squarefree ((Polynomial.X : F[X]) ^ m - 1) := hsep.squarefree
  have hmon : ((Polynomial.X : F[X]) ^ m - 1).Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have h0 : ((Polynomial.X : F[X]) ^ m - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hrec : reciprocal ((Polynomial.X : F[X]) ^ m - 1) = Polynomial.X ^ m - 1 :=
    reciprocal_X_pow_sub_one hm
  have hdeg_le : ((Polynomial.X : F[X]) ^ m - 1).natDegree ≤ m := by
    have hd : ((Polynomial.X : F[X]) ^ m - 1).natDegree = m := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    omega
  obtain ⟨sL, pL, hsL, hpL, hprod⟩ :=
    squarefree_reciprocal_factors_aux2 m _ hdeg_le hmon hsq h0 hrec
  let rHat := sL.length
  let sHat := pL.length
  let fHat : Fin (rHat + sHat) → F[X] := fun j ↦
    if hj : (j : ℕ) < rHat then sL[j]'(hj) else pL[(j : ℕ) - rHat]'(by omega)
  refine ⟨{
    rHat := rHat, sHat := sHat, tHat := 0, kHat := 0,
    fHat := fHat, gHat := Fin.elim0,
    fHat_monic := fun j ↦ by
      dsimp only [fHat]; split_ifs with hj
      · exact (hsL _ (List.getElem_mem hj)).1
      · exact (hpL _ (List.getElem_mem _)).1
    fHat_irreducible := fun j ↦ by
      dsimp only [fHat]; split_ifs with hj
      · exact (hsL _ (List.getElem_mem hj)).2.1
      · exact (hpL _ (List.getElem_mem _)).2.1
    fHat_selfReciprocal := fun j hj ↦ by
      dsimp only [fHat]; rw [dite_eq_left hj]
      exact (hsL _ (List.getElem_mem hj)).2.2
    gHat_monic := fun i ↦ Fin.elim0 i
    gHat_irreducible := fun i ↦ Fin.elim0 i
    gHat_selfReciprocal := fun i ↦ Fin.elim0 i
    prod_eq := by
      have h1 : (∏ j : Fin rHat, fHat ⟨j, Nat.lt_add_right sHat j.2⟩) = sL.prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [rHat]) fun i hi1 hi2 ↦ ?_
        simp [fHat, rHat]
      have h2 : (∏ j : Fin sHat, fHat ⟨rHat + j, Nat.add_lt_add_left j.2 rHat⟩ *
          reciprocal (fHat ⟨rHat + j, Nat.add_lt_add_left j.2 rHat⟩)) =
          (pL.map fun p => p * reciprocal p).prod := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [sHat]) fun i hi1 hi2 ↦ ?_
        simp [fHat, rHat]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [h1, h2, hprod]
  }⟩


/-- Canonical embedding of a `ReciprocalCyclotomicSplit F k` (splitting $X^k - 1$ and $X^k + 1$)
into a `CyclicReciprocalSplit F (2 * k)` (splitting $X^{2k} - 1 = (X^k - 1)(X^k + 1)$). -/
def CyclicReciprocalSplit.ofReciprocalCyclotomicSplit {F : Type*} [Field F] {k : ℕ}
    (S : ReciprocalCyclotomicSplit F k) : CyclicReciprocalSplit F (2 * k) where
  rHat := S.r
  sHat := S.s
  tHat := S.t
  kHat := S.k
  fHat := S.f
  gHat := S.g
  fHat_monic := S.f_monic
  fHat_irreducible := S.f_irreducible
  fHat_selfReciprocal := S.f_selfReciprocal
  gHat_monic := S.g_monic
  gHat_irreducible := S.g_irreducible
  gHat_selfReciprocal := S.g_selfReciprocal
  prod_eq := by
    rw [S.prod_f_eq, S.prod_g_eq, two_mul, pow_add]
    ring

end Papers.arxiv_2501_01502
