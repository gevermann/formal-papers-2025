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

public import Papers.arxiv_2501_01502.CyclicEmbed

/-!
# Cyclic-Induced Quaternion Group Codes (`arXiv:2501.01502v1`)

This module formalizes Lemma 3.1 and Theorem 3.2 from Section 3
(*"Application to induced codes"*) of Nadja Willenborg, *"Block components of generalized quaternion
group codes"* (`arXiv:2501.01502v1`):

1. **Idempotent expansion (Lemma 3.1)**:
   `Papers.arxiv_2501_01502.lem_idem_f_self`, `Papers.arxiv_2501_01502.lem_idem_f_pair`,
   `Papers.arxiv_2501_01502.lem_idem_g_self`, `Papers.arxiv_2501_01502.lem_idem_g_pair`.
2. **Theorem 3.2 (Block decomposition of cyclic-induced codes)**:
   `Papers.arxiv_2501_01502.inducedCyclicCode`, the index sets
   `Papers.arxiv_2501_01502.inducedS1`..`Papers.arxiv_2501_01502.inducedS6`, and
   `Papers.arxiv_2501_01502.induced_code_theorem`, plus concrete non-vacuity verification on
   $\mathbb{F}_5[Q_8]$.

## Main declarations

- `Papers.arxiv_2501_01502.lem_idem_f_self`, `Papers.arxiv_2501_01502.lem_idem_f_pair`,
  `Papers.arxiv_2501_01502.lem_idem_g_self`, `Papers.arxiv_2501_01502.lem_idem_g_pair`.
- `Papers.arxiv_2501_01502.inducedCyclicCode`, `Papers.arxiv_2501_01502.inducedS1` ..
  `Papers.arxiv_2501_01502.inducedS6`, `Papers.arxiv_2501_01502.induced_code_theorem`.
- `Papers.arxiv_2501_01502.nonvacuity_induced_code_zmod5_two`.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 3 (Lemma 3.1): `Papers.arxiv_2501_01502.lem_idem_f_self`,
    `Papers.arxiv_2501_01502.lem_idem_f_pair`, `Papers.arxiv_2501_01502.lem_idem_g_self`,
    `Papers.arxiv_2501_01502.lem_idem_g_pair`.
  - Section 3 (Theorem 3.2): `Papers.arxiv_2501_01502.inducedCyclicCode`,
    `Papers.arxiv_2501_01502.inducedS1` .. `Papers.arxiv_2501_01502.inducedS6`,
    `Papers.arxiv_2501_01502.induced_code_theorem`.

## Formalization Notes

- In Lemma 3.1 (item 4, lines 491–492), the second display for $\hat{e}_{\hat{g}_i^*}(x^\ell)$
  simultaneously swaps $e_{f_j} \leftrightarrow e_{f_j^*}$ and $e_{g_j} \leftrightarrow e_{g_j^*}$
  while also replacing $\hat{g}_i(x^\ell)$ by $\hat{g}_i^*(x^\ell)$ in the divisibility predicates
  (reproducing $\hat{e}_{\hat{g}_i}(x^\ell)$ instead of $\hat{e}_{\hat{g}_i^*}(x^\ell)$);
  `Papers.arxiv_2501_01502.lem_idem_g_pair` keeps $\hat{g}_i(x^\ell)$ in the divisibility
  predicates, matching item 2 (lines 477–478).
-/

@[expose] public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section LemmaIdem

variable {F : Type*} [Field F]

private lemma fHat_dvd {m : ℕ} (SHat : CyclicReciprocalSplit F m)
    (j : Fin (SHat.rHat + SHat.sHat)) :
    SHat.fHat j ∣ Polynomial.X ^ m - 1 := by
  rw [← SHat.prod_eq]
  by_cases hj : (j : ℕ) < SHat.rHat
  · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨j, hj⟩ : Fin SHat.rHat))
  · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    let u : Fin SHat.sHat := ⟨(j : ℕ) - SHat.rHat, by omega⟩
    have hu : (⟨SHat.rHat + u, Nat.add_lt_add_left u.2 SHat.rHat⟩ :
        Fin (SHat.rHat + SHat.sHat)) = j := by
      ext; dsimp [u]; omega
    rw [← hu]
    exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))

private lemma fHat_mul_reciprocal_dvd {m : ℕ} (SHat : CyclicReciprocalSplit F m)
    (j : Fin (SHat.rHat + SHat.sHat)) (hj : SHat.rHat ≤ (j : ℕ)) :
    SHat.fHat j * reciprocal (SHat.fHat j) ∣ Polynomial.X ^ m - 1 := by
  rw [← SHat.prod_eq]
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
  let u : Fin SHat.sHat := ⟨(j : ℕ) - SHat.rHat, by omega⟩
  have hu : (⟨SHat.rHat + u, Nat.add_lt_add_left u.2 SHat.rHat⟩ :
      Fin (SHat.rHat + SHat.sHat)) = j := by
    ext; dsimp [u]; omega
  rw [← hu]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ u)

private lemma gHat_dvd {m : ℕ} (SHat : CyclicReciprocalSplit F m)
    (i : Fin (SHat.tHat + SHat.kHat)) :
    SHat.gHat i ∣ Polynomial.X ^ m - 1 := by
  rw [← SHat.prod_eq]
  by_cases hi : (i : ℕ) < SHat.tHat
  · refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin SHat.tHat))
  · refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
    let u : Fin SHat.kHat := ⟨(i : ℕ) - SHat.tHat, by omega⟩
    have hu : (⟨SHat.tHat + u, Nat.add_lt_add_left u.2 SHat.tHat⟩ :
        Fin (SHat.tHat + SHat.kHat)) = i := by
      ext; dsimp [u]; omega
    rw [← hu]
    exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))

private lemma gHat_mul_reciprocal_dvd {m : ℕ} (SHat : CyclicReciprocalSplit F m)
    (i : Fin (SHat.tHat + SHat.kHat)) (hi : SHat.tHat ≤ (i : ℕ)) :
    SHat.gHat i * reciprocal (SHat.gHat i) ∣ Polynomial.X ^ m - 1 := by
  rw [← SHat.prod_eq]
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
  let u : Fin SHat.kHat := ⟨(i : ℕ) - SHat.tHat, by omega⟩
  have hu : (⟨SHat.tHat + u, Nat.add_lt_add_left u.2 SHat.tHat⟩ :
      Fin (SHat.tHat + SHat.kHat)) = i := by
    ext; dsimp [u]; omega
  rw [← hu]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ u)

private lemma comp_X_pow_dvd_X_pow_sub_one {n ℓ : ℕ} (hℓ : ℓ ∣ 2 * n) {P : F[X]}
    (hP : P ∣ Polynomial.X ^ (2 * n / ℓ) - 1) :
    P.comp (Polynomial.X ^ ℓ) ∣ Polynomial.X ^ (2 * n) - 1 := by
  obtain ⟨Q, hQ⟩ := hP
  refine ⟨Q.comp (Polynomial.X ^ ℓ), ?_⟩
  rw [← Polynomial.mul_comp, ← hQ, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp, ← pow_mul, Nat.mul_div_cancel' hℓ]

private lemma coeff_zero_comp_X_pow {ℓ : ℕ} (hℓ : 0 < ℓ) (p : F[X]) :
    (p.comp (Polynomial.X ^ ℓ)).coeff 0 = p.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hℓ.ne']

private lemma dvd_comp_X_pow_iff_reciprocal {ℓ : ℕ} (hℓ : 0 < ℓ) {q P : F[X]}
    (hq0 : q.coeff 0 ≠ 0) (hP0 : P.coeff 0 ≠ 0) :
    reciprocal q ∣ P.comp (Polynomial.X ^ ℓ) ↔ q ∣ (reciprocal P).comp (Polynomial.X ^ ℓ) := by
  have hqne : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
  have hrq0 : (reciprocal q).coeff 0 ≠ 0 := by
    rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero hq0) hlc
  have hPcomp0 : (P.comp (Polynomial.X ^ ℓ)).coeff 0 ≠ 0 := by
    rwa [coeff_zero_comp_X_pow hℓ P]
  rw [← reciprocal_dvd_reciprocal_iff hrq0 hPcomp0, reciprocal_reciprocal_eq_C_mul hq0,
    reciprocal_comp_X_pow hℓ, Polynomial.C_mul_dvd (inv_ne_zero hlc)]

private lemma lem_idem_self_aux {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {P : F[X]}
    (hP_dvd : P ∣ Polynomial.X ^ (2 * n / ℓ) - 1) (hP_self : IsSelfReciprocal P) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) P) =
      (∑ i : Fin S.r,
        @ite _ (S.f ⟨i, Nat.lt_add_right S.s i.2⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨i, Nat.lt_add_right S.s i.2⟩) 0) +
      (∑ i : Fin S.s,
        @ite _ (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ +
            idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩)
          0) +
      (∑ i : Fin S.t,
        @ite _ (S.g ⟨i, Nat.lt_add_right S.k i.2⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨i, Nat.lt_add_right S.k i.2⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
            idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)
          0) := by
  classical
  have hm : 0 < 2 * n / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hXm0 : ((Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hP0 : P.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hP_dvd hXm0
  have hcomp_dvd : P.comp (Polynomial.X ^ ℓ) ∣ Polynomial.X ^ (2 * n) - 1 :=
    comp_X_pow_dvd_X_pow_sub_one hℓ hP_dvd
  rw [cyclicEmbedHom_genIdem hn hℓ0 hℓ h2n hP_dvd, cyclicToQAlg_genIdem_eq_sum hn h2n S hcomp_dvd,
    Fin.sum_univ_add, Fin.sum_univ_add]
  have hf_rec : ∀ i : Fin S.s,
      (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣ P.comp (Polynomial.X ^ ℓ)) ↔
        (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣ P.comp (Polynomial.X ^ ℓ)) := fun i ↦ by
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (f_coeff_zero_ne_zero hn S _) hP0, hP_self]
  have hg_rec : ∀ i : Fin S.k,
      (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣ P.comp (Polynomial.X ^ ℓ)) ↔
        (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣ P.comp (Polynomial.X ^ ℓ)) := fun i ↦ by
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (g_coeff_zero_ne_zero hn S _) hP0, hP_self]
  have hf_pair :
      (∑ i : Fin S.s,
        if S.f (Fin.natAdd S.r i) ∣ P.comp (Polynomial.X ^ ℓ) then
          idemF S (Fin.natAdd S.r i)
        else 0) +
      (∑ i : Fin S.s,
        if reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣ P.comp (Polynomial.X ^ ℓ) then
          idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩
        else 0) =
      ∑ i : Fin S.s,
        if S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣ P.comp (Polynomial.X ^ ℓ) then
          idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ +
            idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hf_rec i]
    have hi : Fin.natAdd S.r i = ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ := rfl
    rw [hi]
    split_ifs <;> simp
  have hg_pair :
      (∑ i : Fin S.k,
        if S.g (Fin.natAdd S.t i) ∣ P.comp (Polynomial.X ^ ℓ) then
          idemG S (Fin.natAdd S.t i)
        else 0) +
      (∑ i : Fin S.k,
        if reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣ P.comp (Polynomial.X ^ ℓ) then
          idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩
        else 0) =
      ∑ i : Fin S.k,
        if S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣ P.comp (Polynomial.X ^ ℓ) then
          idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
            idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hg_rec i]
    have hi : Fin.natAdd S.t i = ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ := rfl
    rw [hi]
    split_ifs <;> simp
  have hfr : (∑ i : Fin S.r,
      if S.f (Fin.castAdd S.s i) ∣ P.comp (Polynomial.X ^ ℓ) then
        idemF S (Fin.castAdd S.s i)
      else 0) =
      ∑ i : Fin S.r,
        if S.f ⟨i, Nat.lt_add_right S.s i.2⟩ ∣ P.comp (Polynomial.X ^ ℓ) then
          idemF S ⟨i, Nat.lt_add_right S.s i.2⟩
        else 0 := rfl
  have hgt : (∑ i : Fin S.t,
      if S.g (Fin.castAdd S.k i) ∣ P.comp (Polynomial.X ^ ℓ) then
        idemG S (Fin.castAdd S.k i)
      else 0) =
      ∑ i : Fin S.t,
        if S.g ⟨i, Nat.lt_add_right S.k i.2⟩ ∣ P.comp (Polynomial.X ^ ℓ) then
          idemG S ⟨i, Nat.lt_add_right S.k i.2⟩
        else 0 := rfl
  have hassoc : ∀ a b c d e f : QGroupAlg F n,
      (((a + b) + c) + (d + e)) + f = a + (b + c) + d + (e + f) := fun _ _ _ _ _ _ ↦ by abel
  rw [hfr, hgt, hassoc, hf_pair, hg_pair]

private lemma lem_idem_pair_aux {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {P : F[X]}
    (hP_irr : Irreducible P) (hPPrec_dvd : P * reciprocal P ∣ Polynomial.X ^ (2 * n / ℓ) - 1) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) P) =
      (∑ i : Fin S.s,
        @ite _ (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣
            P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣ P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣
            P.comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) := by
  classical
  have hm : 0 < 2 * n / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hlm : ℓ * (2 * n / ℓ) = 2 * n := Nat.mul_div_cancel' hℓ
  have h2n_eq : ((2 * n : ℕ) : F) = (ℓ : F) * ((2 * n / ℓ : ℕ) : F) := by
    conv_lhs => rw [← hlm, Nat.cast_mul]
  have hmF : ((2 * n / ℓ : ℕ) : F) ≠ 0 := right_ne_zero_of_mul (h2n_eq ▸ h2n)
  have hsq : Squarefree ((Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1) :=
    (Polynomial.separable_X_pow_sub_C (1 : F) hmF one_ne_zero).squarefree
  have hP_dvd : P ∣ Polynomial.X ^ (2 * n / ℓ) - 1 := dvd_trans (dvd_mul_right _ _) hPPrec_dvd
  have hXm0 : ((Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hP0 : P.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hP_dvd hXm0
  have hcop : IsCoprime P (reciprocal P) := by
    rcases hP_irr.isCoprime_or_dvd (reciprocal P) with hc | hd
    · exact hc
    · exfalso
      exact hP_irr.not_isUnit (hsq P (dvd_trans (mul_dvd_mul_left P hd) hPPrec_dvd))
  have hcop_comp : IsCoprime (P.comp (Polynomial.X ^ ℓ))
      ((reciprocal P).comp (Polynomial.X ^ ℓ)) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u.comp (Polynomial.X ^ ℓ), v.comp (Polynomial.X ^ ℓ), ?_⟩
    have hc := congrArg (·.comp (Polynomial.X ^ ℓ)) huv
    simpa only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using hc
  have hnot_self : ∀ {q : F[X]}, Irreducible q → q.coeff 0 ≠ 0 → IsSelfReciprocal q →
      ¬ (q ∣ P.comp (Polynomial.X ^ ℓ)) := by
    intro q hq_irr hq0 hq_self hdvd1
    have hdvd2 : q ∣ (reciprocal P).comp (Polynomial.X ^ ℓ) := by
      have h := (dvd_comp_X_pow_iff_reciprocal hℓ0 hq0 hP0).mp (by rwa [hq_self])
      exact h
    obtain ⟨u, v, huv⟩ := hcop_comp
    have hdvd_one : q ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hdvd2 _)
    exact hq_irr.not_isUnit (isUnit_of_dvd_one hdvd_one)
  have hcomp_dvd : P.comp (Polynomial.X ^ ℓ) ∣ Polynomial.X ^ (2 * n) - 1 :=
    comp_X_pow_dvd_X_pow_sub_one hℓ hP_dvd
  rw [cyclicEmbedHom_genIdem hn hℓ0 hℓ h2n hP_dvd, cyclicToQAlg_genIdem_eq_sum hn h2n S hcomp_dvd,
    Fin.sum_univ_add, Fin.sum_univ_add]
  have hf_zero : (∑ i : Fin S.r,
      if S.f (Fin.castAdd S.s i) ∣ P.comp (Polynomial.X ^ ℓ) then
        idemF S (Fin.castAdd S.s i)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right (hnot_self (S.f_irreducible _) (f_coeff_zero_ne_zero hn S _)
      (S.f_selfReciprocal _ i.2))]
  have hg_zero : (∑ i : Fin S.t,
      if S.g (Fin.castAdd S.k i) ∣ P.comp (Polynomial.X ^ ℓ) then
        idemG S (Fin.castAdd S.k i)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right (hnot_self (S.g_irreducible _) (g_coeff_zero_ne_zero hn S _)
      (S.g_selfReciprocal _ i.2))]
  rw [hf_zero, zero_add, hg_zero, zero_add]
  rfl

/-- **Lemma 3.1 (item 1)**: expansion of $\hat{e}_{\hat{f}_j}(x^\ell)$ for
self-reciprocal $\hat{f}_j$ ($1 \le j \le \hat{r}$). -/
theorem lem_idem_f_self {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (SHat : CyclicReciprocalSplit F (2 * n / ℓ))
    (j : Fin (SHat.rHat + SHat.sHat)) (hj : (j : ℕ) < SHat.rHat) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (SHat.fHat j)) =
      (∑ i : Fin S.r,
        @ite _ (S.f ⟨i, Nat.lt_add_right S.s i.2⟩ ∣ (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨i, Nat.lt_add_right S.s i.2⟩) 0) +
      (∑ i : Fin S.s,
        @ite _ (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ +
            idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩)
          0) +
      (∑ i : Fin S.t,
        @ite _ (S.g ⟨i, Nat.lt_add_right S.k i.2⟩ ∣ (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨i, Nat.lt_add_right S.k i.2⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
            idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)
          0) :=
  lem_idem_self_aux hn hℓ0 hℓ h2n S (fHat_dvd SHat j) (SHat.fHat_selfReciprocal j hj)

/-- **Lemma 3.1 (item 2)**: expansion of $\hat{e}_{\hat{f}_j}(x^\ell)$ and
$\hat{e}_{\hat{f}_j^*}(x^\ell)$ for non-self-reciprocal pairs ($\hat{r} + 1 \le j \le
\hat{r} + \hat{s}$). -/
theorem lem_idem_f_pair {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (SHat : CyclicReciprocalSplit F (2 * n / ℓ))
    (j : Fin (SHat.rHat + SHat.sHat)) (hj : SHat.rHat ≤ (j : ℕ)) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (SHat.fHat j)) =
      (∑ i : Fin S.s,
        @ite _ (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) ∧
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (reciprocal (SHat.fHat j))) =
      (∑ i : Fin S.s,
        @ite _ (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) +
      (∑ i : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣
            (SHat.fHat j).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) 0) := by
  classical
  have hm : 0 < 2 * n / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hXm0 : ((Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hf0 : (SHat.fHat j).coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd (fHat_dvd SHat j) hXm0
  have hpair := fHat_mul_reciprocal_dvd SHat j hj
  refine ⟨lem_idem_pair_aux hn hℓ0 hℓ h2n S (SHat.fHat_irreducible j) hpair, ?_⟩
  have hrec_irr : Irreducible (reciprocal (SHat.fHat j)) :=
    irreducible_reciprocal (SHat.fHat_irreducible j) hf0
  have hrec_pair : reciprocal (SHat.fHat j) * reciprocal (reciprocal (SHat.fHat j)) ∣
      Polynomial.X ^ (2 * n / ℓ) - 1 := by
    rwa [reciprocal_reciprocal (SHat.fHat_monic j) hf0, mul_comm]
  rw [lem_idem_pair_aux hn hℓ0 hℓ h2n S hrec_irr hrec_pair]
  have hf1 : ∀ i : Fin S.s,
      (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣
        (reciprocal (SHat.fHat j)).comp (Polynomial.X ^ ℓ)) ↔
      (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣
        (SHat.fHat j).comp (Polynomial.X ^ ℓ)) := fun i ↦
    (dvd_comp_X_pow_iff_reciprocal hℓ0 (f_coeff_zero_ne_zero hn S _) hf0).symm
  have hf2 : ∀ i : Fin S.s,
      (reciprocal (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩) ∣
        (reciprocal (SHat.fHat j)).comp (Polynomial.X ^ ℓ)) ↔
      (S.f ⟨S.r + i, Nat.add_lt_add_left i.2 S.r⟩ ∣
        (SHat.fHat j).comp (Polynomial.X ^ ℓ)) := fun i ↦ by
    have hrf0 : (reciprocal (SHat.fHat j)).coeff 0 ≠ 0 := by
      rw [coeff_zero_reciprocal (SHat.fHat_monic j)]; exact inv_ne_zero hf0
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (f_coeff_zero_ne_zero hn S _) hrf0,
      reciprocal_reciprocal (SHat.fHat_monic j) hf0]
  have hg1 : ∀ i : Fin S.k,
      (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣
        (reciprocal (SHat.fHat j)).comp (Polynomial.X ^ ℓ)) ↔
      (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣
        (SHat.fHat j).comp (Polynomial.X ^ ℓ)) := fun i ↦
    (dvd_comp_X_pow_iff_reciprocal hℓ0 (g_coeff_zero_ne_zero hn S _) hf0).symm
  have hg2 : ∀ i : Fin S.k,
      (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ∣
        (reciprocal (SHat.fHat j)).comp (Polynomial.X ^ ℓ)) ↔
      (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ ∣
        (SHat.fHat j).comp (Polynomial.X ^ ℓ)) := fun i ↦ by
    have hrf0 : (reciprocal (SHat.fHat j)).coeff 0 ≠ 0 := by
      rw [coeff_zero_reciprocal (SHat.fHat_monic j)]; exact inv_ne_zero hf0
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (g_coeff_zero_ne_zero hn S _) hrf0,
      reciprocal_reciprocal (SHat.fHat_monic j) hf0]
  simp_rw [hf1, hf2, hg1, hg2]
  abel

/-- **Lemma 3.1 (item 3)**: expansion of $\hat{e}_{\hat{g}_i}(x^\ell)$ for
self-reciprocal $\hat{g}_i$ ($1 \le i \le \hat{t}$). -/
theorem lem_idem_g_self {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (SHat : CyclicReciprocalSplit F (2 * n / ℓ))
    (i : Fin (SHat.tHat + SHat.kHat)) (hi : (i : ℕ) < SHat.tHat) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (SHat.gHat i)) =
      (∑ j : Fin S.r,
        @ite _ (S.f ⟨j, Nat.lt_add_right S.s j.2⟩ ∣ (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨j, Nat.lt_add_right S.s j.2⟩) 0) +
      (∑ j : Fin S.s,
        @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
            idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)
          0) +
      (∑ j : Fin S.t,
        @ite _ (S.g ⟨j, Nat.lt_add_right S.k j.2⟩ ∣ (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨j, Nat.lt_add_right S.k j.2⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _)
          (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ +
            idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩)
          0) :=
  lem_idem_self_aux hn hℓ0 hℓ h2n S (gHat_dvd SHat i) (SHat.gHat_selfReciprocal i hi)

/-- **Lemma 3.1 (item 4, repaired)**: expansion of
$\hat{e}_{\hat{g}_i}(x^\ell)$ and $\hat{e}_{\hat{g}_i^*}(x^\ell)$ for non-self-reciprocal pairs
($\hat{t} + 1 \le i \le \hat{t} + \hat{k}$). -/
theorem lem_idem_g_pair {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (SHat : CyclicReciprocalSplit F (2 * n / ℓ))
    (i : Fin (SHat.tHat + SHat.kHat)) (hi : SHat.tHat ≤ (i : ℕ)) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (SHat.gHat i)) =
      (∑ j : Fin S.s,
        @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) ∧
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (reciprocal (SHat.gHat i))) =
      (∑ j : Fin S.s,
        @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) := by
  classical
  have hm : 0 < 2 * n / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hXm0 : ((Polynomial.X : F[X]) ^ (2 * n / ℓ) - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hg0 : (SHat.gHat i).coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd (gHat_dvd SHat i) hXm0
  have hpair := gHat_mul_reciprocal_dvd SHat i hi
  refine ⟨lem_idem_pair_aux hn hℓ0 hℓ h2n S (SHat.gHat_irreducible i) hpair, ?_⟩
  have hrec_irr : Irreducible (reciprocal (SHat.gHat i)) :=
    irreducible_reciprocal (SHat.gHat_irreducible i) hg0
  have hrec_pair : reciprocal (SHat.gHat i) * reciprocal (reciprocal (SHat.gHat i)) ∣
      Polynomial.X ^ (2 * n / ℓ) - 1 := by
    rwa [reciprocal_reciprocal (SHat.gHat_monic i) hg0, mul_comm]
  rw [lem_idem_pair_aux hn hℓ0 hℓ h2n S hrec_irr hrec_pair]
  have hf1 : ∀ j : Fin S.s,
      (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
        (reciprocal (SHat.gHat i)).comp (Polynomial.X ^ ℓ)) ↔
      (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
        (SHat.gHat i).comp (Polynomial.X ^ ℓ)) := fun j ↦
    (dvd_comp_X_pow_iff_reciprocal hℓ0 (f_coeff_zero_ne_zero hn S _) hg0).symm
  have hf2 : ∀ j : Fin S.s,
      (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
        (reciprocal (SHat.gHat i)).comp (Polynomial.X ^ ℓ)) ↔
      (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
        (SHat.gHat i).comp (Polynomial.X ^ ℓ)) := fun j ↦ by
    have hrg0 : (reciprocal (SHat.gHat i)).coeff 0 ≠ 0 := by
      rw [coeff_zero_reciprocal (SHat.gHat_monic i)]; exact inv_ne_zero hg0
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (f_coeff_zero_ne_zero hn S _) hrg0,
      reciprocal_reciprocal (SHat.gHat_monic i) hg0]
  have hg1 : ∀ j : Fin S.k,
      (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
        (reciprocal (SHat.gHat i)).comp (Polynomial.X ^ ℓ)) ↔
      (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
        (SHat.gHat i).comp (Polynomial.X ^ ℓ)) := fun j ↦
    (dvd_comp_X_pow_iff_reciprocal hℓ0 (g_coeff_zero_ne_zero hn S _) hg0).symm
  have hg2 : ∀ j : Fin S.k,
      (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
        (reciprocal (SHat.gHat i)).comp (Polynomial.X ^ ℓ)) ↔
      (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
        (SHat.gHat i).comp (Polynomial.X ^ ℓ)) := fun j ↦ by
    have hrg0 : (reciprocal (SHat.gHat i)).coeff 0 ≠ 0 := by
      rw [coeff_zero_reciprocal (SHat.gHat_monic i)]; exact inv_ne_zero hg0
    rw [dvd_comp_X_pow_iff_reciprocal hℓ0 (g_coeff_zero_ne_zero hn S _) hrg0,
      reciprocal_reciprocal (SHat.gHat_monic i) hg0]
  simp_rw [hf1, hf2, hg1, hg2]
  abel

end LemmaIdem

section InducedTheorem

/-- The cyclic-induced code $C = F[Q_{4n}]\Omega(\hat{C}_h) \subseteq F[Q_{4n}]$ generated by the
image of the principal cyclic code $\hat{C}_h = (h) \subseteq F[\hat{x}]/(\hat{x}^{2n/\ell} - 1)$
under $\Omega : \hat{x} \mapsto x^\ell$. -/
noncomputable def inducedCyclicCode (F : Type*) [Field F] {n ℓ : ℕ} (hℓ : ℓ ∣ 2 * n)
    (h : F[X]) : Ideal (QGroupAlg F n) :=
  Ideal.span ((cyclicEmbedHom F hℓ) ''
    (Ideal.span ({cyclicMk F (2 * n / ℓ) h} : Set (CyclicQuotAlgebra F (2 * n / ℓ))) :
      Set (CyclicQuotAlgebra F (2 * n / ℓ))))

variable {F : Type*} [Field F]

/-- Index set $S_1$ of Theorem 3.2: indices $j$ with $f_j(x) \nmid h(x^\ell)$ and
$f_j^*(x) \nmid h(x^\ell)$. -/
def inducedS1 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.r + S.s)) :=
  {j | ¬ (S.f j ∣ h.comp (Polynomial.X ^ ℓ)) ∧
    ¬ (reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ))}

/-- Index set $S_2$ of Theorem 3.2: indices $j \ge \delta(n)$ with $f_j(x) \nmid h(x^\ell)$ and
$f_j^*(x) \mid h(x^\ell)$. -/
def inducedS2 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.r + S.s)) :=
  {j | ¬ ((j : ℕ) < delta n) ∧ ¬ (S.f j ∣ h.comp (Polynomial.X ^ ℓ)) ∧
    reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ)}

/-- Index set $S_3$ of Theorem 3.2: indices $j \ge \delta(n)$ with $f_j(x) \mid h(x^\ell)$ and
$f_j^*(x) \nmid h(x^\ell)$. -/
def inducedS3 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.r + S.s)) :=
  {j | ¬ ((j : ℕ) < delta n) ∧ S.f j ∣ h.comp (Polynomial.X ^ ℓ) ∧
    ¬ (reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ))}

/-- Index set $S_4$ of Theorem 3.2: indices $i$ with $g_i(x) \nmid h(x^\ell)$ and
$g_i^*(x) \nmid h(x^\ell)$. -/
def inducedS4 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.t + S.k)) :=
  {i | ¬ (S.g i ∣ h.comp (Polynomial.X ^ ℓ)) ∧
    ¬ (reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ))}

/-- Index set $S_5$ of Theorem 3.2: indices $i \ge \mu(n)$ with $g_i(x) \nmid h(x^\ell)$ and
$g_i^*(x) \mid h(x^\ell)$. -/
def inducedS5 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.t + S.k)) :=
  {i | ¬ ((i : ℕ) < mu n) ∧ ¬ (S.g i ∣ h.comp (Polynomial.X ^ ℓ)) ∧
    reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ)}

/-- Index set $S_6$ of Theorem 3.2: indices $i \ge \mu(n)$ with $g_i(x) \mid h(x^\ell)$ and
$g_i^*(x) \nmid h(x^\ell)$. -/
def inducedS6 {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (ℓ : ℕ) (h : F[X]) :
    Set (Fin (S.t + S.k)) :=
  {i | ¬ ((i : ℕ) < mu n) ∧ S.g i ∣ h.comp (Polynomial.X ^ ℓ) ∧
    ¬ (reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ))}

private lemma genIdem_mul_genIdem_of_irreducible {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0)
    (h2 : (2 : F) ≠ 0) {P q : F[X]} (hP : P ∣ Polynomial.X ^ m - 1)
    (hq_irr : Irreducible q) (hq : q ∣ Polynomial.X ^ m - 1) :
    genIdem F m P * genIdem F m q =
      @ite _ (q ∣ P) (Classical.propDecidable _) (genIdem F m q) 0 := by
  classical
  by_cases hdvd : q ∣ P
  · obtain ⟨R, rfl⟩ := hdvd
    have hqP : q ∣ q * R := ⟨R, rfl⟩
    rw [ite_eq_left hqP, genIdem_mul hm hP, add_mul,
      (genIdem_isIdempotentElem hm hmF hq).eq,
      genIdem_mul_eq_zero_of_mul_dvd hm hmF h2 (by rw [mul_comm]; exact hP), add_zero]
  · rw [ite_eq_right hdvd]
    have hcop : IsCoprime P q := (hq_irr.coprime_iff_not_dvd.mpr hdvd).symm
    exact genIdem_mul_eq_zero_of_mul_dvd hm hmF h2 (hcop.mul_dvd hP hq)

private lemma exists_idempotent_gen_cyclic {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0)
    (h : F[X]) :
    ∃ g d u v : F[X], g * d = Polynomial.X ^ m - 1 ∧ IsCoprime g d ∧ g ∣ h ∧
      h * u + (Polynomial.X ^ m - 1) * v = g ∧
      Ideal.span ({cyclicMk F m h} : Set (CyclicQuotAlgebra F m)) =
        Ideal.span ({genIdem F m d} : Set (CyclicQuotAlgebra F m)) := by
  classical
  let M : F[X] := Polynomial.X ^ m - 1
  have hM_ne : M ≠ 0 := X_pow_sub_one_ne_zero hm
  have hsq : Squarefree M := (Polynomial.separable_X_pow_sub_C (1 : F) hmF one_ne_zero).squarefree
  let g : F[X] := EuclideanDomain.gcd h M
  have hg_h : g ∣ h := EuclideanDomain.gcd_dvd_left h M
  have hg_M : g ∣ M := EuclideanDomain.gcd_dvd_right h M
  have hg_ne : g ≠ 0 := fun h0 ↦ hM_ne (by obtain ⟨q, hq⟩ := hg_M; rw [hq, h0, zero_mul])
  let d : F[X] := M / g
  have hgd : g * d = M := EuclideanDomain.mul_div_cancel' hg_ne hg_M
  have hd_M : d ∣ M := ⟨g, by rw [mul_comm, hgd]⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ hM_ne (by rw [← hgd, h0, mul_zero])
  have hquot_d : M / d = g := by rw [← hgd, mul_comm g d, mul_div_cancel_left₀ g hd_ne]
  have hbez_h : h * EuclideanDomain.gcdA h M + M * EuclideanDomain.gcdB h M = g :=
    (EuclideanDomain.gcd_eq_gcd_ab h M).symm
  have hspan_hg : Ideal.span ({cyclicMk F m h} : Set (CyclicQuotAlgebra F m)) =
      Ideal.span ({cyclicMk F m g} : Set (CyclicQuotAlgebra F m)) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ := hg_h
      exact ⟨cyclicMk F m q, by rw [hq, map_mul, mul_comm]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨cyclicMk F m (EuclideanDomain.gcdA h M), ?_⟩
      have hmk := congrArg (cyclicMk F m) hbez_h
      have hM0 : cyclicMk F m M = 0 := by
        rw [cyclicMk_def, ← map_zero (Ideal.Quotient.mk _), Ideal.Quotient.eq, sub_zero]
        exact Ideal.mem_span_singleton_self M
      rw [map_add, map_mul, map_mul, hM0, zero_mul, add_zero] at hmk
      exact hmk.symm
  have hcop_gd : IsCoprime g d := by
    let c := EuclideanDomain.gcd g d
    have hcdvd : c * c ∣ M := by
      rw [← hgd]
      exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left g d) (EuclideanDomain.gcd_dvd_right g d)
    obtain ⟨u, hu⟩ := hsq c hcdvd
    refine ⟨EuclideanDomain.gcdA g d * (u⁻¹ : F[X]ˣ),
      EuclideanDomain.gcdB g d * (u⁻¹ : F[X]ˣ), ?_⟩
    calc EuclideanDomain.gcdA g d * (u⁻¹ : F[X]ˣ) * g +
            EuclideanDomain.gcdB g d * (u⁻¹ : F[X]ˣ) * d
        = (g * EuclideanDomain.gcdA g d + d * EuclideanDomain.gcdB g d) * (u⁻¹ : F[X]ˣ) := by
          ring
      _ = (u : F[X]) * (u⁻¹ : F[X]ˣ) := by
          rw [← EuclideanDomain.gcd_eq_gcd_ab g d]
          change c * (u⁻¹ : F[X]ˣ) = (u : F[X]) * (u⁻¹ : F[X]ˣ)
          rw [← hu]
      _ = 1 := Units.mul_inv u
  refine ⟨g, d, EuclideanDomain.gcdA h M, EuclideanDomain.gcdB h M, hgd, hcop_gd, hg_h, hbez_h, ?_⟩
  rw [hspan_hg, ideal_span_genIdem hm hmF hd_M, hquot_d]

private lemma aeval_poly_of_cyclicMk_eq_genIdem {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {q u : F[X]} (hq : q ∣ Polynomial.X ^ m - 1)
    {α : E} (hαm : α ^ m = 1) (hαq : Polynomial.aeval α q = 0)
    (hu : cyclicMk F m u = genIdem F m q) :
    Polynomial.aeval α u = 1 := by
  rw [← evalCyclicQuot_cyclicMk α hαm u, hu,
    evalCyclicQuot_genIdem_of_aeval_eq_zero hm hmF hq hαm hαq]

/-- **Theorem 3.2 (Block decomposition of cyclic-induced codes)**: for any positive divisor
$\ell \mid 2n$ and any polynomial $h \in F[X]$, the induced code
$C = F[Q_{4n}]\Omega(\hat{C}_h) \subseteq F[Q_{4n}]$ decomposes into Wedderburn block components
$C_j \subseteq A_j$ and $C'_i \subseteq B_i$ indexed by $S_1, \dots, S_6$. -/
theorem induced_code_theorem [Finite F] {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (h : F[X]) :
    let C := inducedCyclicCode F hℓ h
    (Nonempty (C ≃ₗ[F]
      ((j : Fin (S.r + S.s)) → codeBlockA hn h2n S C j) ×
      ((i : Fin (S.t + S.k)) → codeBlockB hn h2n S C i))) ∧
    (∀ j : Fin (S.r + S.s),
      (j ∈ inducedS1 S ℓ h → codeBlockA hn h2n S C j = ⊤) ∧
      (j ∈ inducedS2 S ℓ h →
        codeBlockA hn h2n S C j = leftIdealI S j
          (algebraMap F (blockFieldF S j) 0) (algebraMap F (blockFieldF S j) 1)) ∧
      (j ∈ inducedS3 S ℓ h →
        codeBlockA hn h2n S C j = leftIdealI S j
          (algebraMap F (blockFieldF S j) 1) (algebraMap F (blockFieldF S j) 0)) ∧
      (j ∉ inducedS1 S ℓ h ∪ inducedS2 S ℓ h ∪ inducedS3 S ℓ h →
        codeBlockA hn h2n S C j = ⊥)) ∧
    (∀ i : Fin (S.t + S.k),
      (i ∈ inducedS4 S ℓ h → codeBlockB hn h2n S C i = ⊤) ∧
      (i ∈ inducedS5 S ℓ h →
        codeBlockB hn h2n S C i = leftIdealJ S i
          (algebraMap F (blockFieldL S i) 0) (algebraMap F (blockFieldL S i) 1)) ∧
      (i ∈ inducedS6 S ℓ h →
        codeBlockB hn h2n S C i = leftIdealJ S i
          (algebraMap F (blockFieldL S i) 1) (algebraMap F (blockFieldL S i) 0)) ∧
      (i ∉ inducedS4 S ℓ h ∪ inducedS5 S ℓ h ∪ inducedS6 S ℓ h →
        codeBlockB hn h2n S C i = ⊥)) := by
  classical
  intro C
  have h2 : (2 : F) ≠ 0 :=
    @left_ne_zero_of_mul F _ (2 : F) (n : F) (by simpa [Nat.cast_mul] using h2n)
  have hm : 0 < 2 * n / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) hℓ0
  have hlm : ℓ * (2 * n / ℓ) = 2 * n := Nat.mul_div_cancel' hℓ
  have h2n_eq : ((2 * n : ℕ) : F) = (ℓ : F) * ((2 * n / ℓ : ℕ) : F) := by
    conv_lhs => rw [← hlm, Nat.cast_mul]
  have hmF : ((2 * n / ℓ : ℕ) : F) ≠ 0 :=
    @right_ne_zero_of_mul F _ (ℓ : F) ((2 * n / ℓ : ℕ) : F) (h2n_eq ▸ h2n)
  obtain ⟨g, d, u0, v0, hgd, hcop_gd, hg_h, hbez_h, hspan_hat⟩ :=
    exists_idempotent_gen_cyclic hm hmF h
  have hd_dvd : d ∣ Polynomial.X ^ (2 * n / ℓ) - 1 := ⟨g, by rw [mul_comm d g, hgd]⟩
  let G : F[X] := g.comp (Polynomial.X ^ ℓ)
  let D : F[X] := d.comp (Polynomial.X ^ ℓ)
  have hGD : G * D = Polynomial.X ^ (2 * n) - 1 := by
    rw [← Polynomial.mul_comp, hgd, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, ← pow_mul, hlm]
  have hD_dvd : D ∣ Polynomial.X ^ (2 * n) - 1 := ⟨G, by rw [mul_comm D G, hGD]⟩
  have hcop_GD : IsCoprime G D := by
    obtain ⟨u, v, huv⟩ := hcop_gd
    refine ⟨u.comp (Polynomial.X ^ ℓ), v.comp (Polynomial.X ^ ℓ), ?_⟩
    have hc := congrArg (·.comp (Polynomial.X ^ ℓ)) huv
    simpa only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using hc
  let lam : QGroupAlg F n := cyclicToQAlg F n (genIdem F (2 * n) D)
  have hlam : IsIdempotentElem lam :=
    (genIdem_isIdempotentElem (by omega) h2n hD_dvd).map (cyclicToQAlg F n)
  have hC_eq : C = Ideal.span ({lam} : Set (QGroupAlg F n)) := by
    have hlam_eq : lam = cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) d) :=
      (cyclicEmbedHom_genIdem hn hℓ0 hℓ h2n hd_dvd).symm
    dsimp only [C, inducedCyclicCode]
    rw [hlam_eq]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro y ⟨z, hz, rfl⟩
      change z ∈ Ideal.span ({cyclicMk F (2 * n / ℓ) h} : Set (CyclicQuotAlgebra F (2 * n / ℓ)))
        at hz
      rw [hspan_hat, Ideal.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      rw [mul_comm (genIdem F (2 * n / ℓ) d) r, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨genIdem F (2 * n / ℓ) d,
        hspan_hat ▸ Ideal.subset_span (Set.mem_singleton _), rfl⟩
  have hq_iff : ∀ {q : F[X]}, Irreducible q → q ∣ Polynomial.X ^ (2 * n) - 1 →
      (q ∣ D ↔ ¬ (q ∣ h.comp (Polynomial.X ^ ℓ))) := by
    intro q hq_irr hq_dvd
    have hq_GD : q ∣ G ↔ ¬ (q ∣ D) := by
      constructor
      · intro hqG hqD
        obtain ⟨u, v, huv⟩ := hcop_GD
        have hdvd1 : q ∣ 1 := by
          rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right hqG _) (dvd_mul_of_dvd_right hqD _)
        exact hq_irr.not_isUnit (isUnit_of_dvd_one hdvd1)
      · intro hnqD
        have hmul : q ∣ G * D := hGD.symm ▸ hq_dvd
        exact (hq_irr.prime.dvd_mul.mp hmul).resolve_right hnqD
    have hq_Gh : q ∣ G ↔ q ∣ h.comp (Polynomial.X ^ ℓ) := by
      constructor
      · intro hqG
        obtain ⟨r, rfl⟩ := hg_h
        exact dvd_trans hqG ⟨r.comp (Polynomial.X ^ ℓ), Polynomial.mul_comp _ _ _⟩
      · intro hqh
        have hMhat_comp : (Polynomial.X ^ (2 * n / ℓ) - 1 : F[X]).comp (Polynomial.X ^ ℓ) =
            Polynomial.X ^ (2 * n) - 1 := by
          rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
            ← pow_mul, hlm]
        have hbez_comp := congrArg (·.comp (Polynomial.X ^ ℓ)) hbez_h
        simp only [Polynomial.add_comp, Polynomial.mul_comp, hMhat_comp] at hbez_comp
        change _ = G at hbez_comp
        rw [← hbez_comp]
        exact dvd_add (dvd_mul_of_dvd_left hqh _) (dvd_mul_of_dvd_left hq_dvd _)
    rw [← not_iff_not, ← hq_GD, hq_Gh, not_not]
  have hphi_val : ∀ j : Fin (S.r + S.s),
      codePhi lam S j = if ¬ (S.f j ∣ h.comp (Polynomial.X ^ ℓ)) then idemF S j else 0 := by
    intro j
    rw [codePhi_def, idemF_def, ← map_mul,
      genIdem_mul_genIdem_of_irreducible (by omega) h2n h2 hD_dvd (S.f_irreducible j)
        (S.f_dvd_X_pow_two_mul_sub_one j),
      hq_iff (S.f_irreducible j) (S.f_dvd_X_pow_two_mul_sub_one j)]
    split_ifs <;> simp
  have hphiTilde_val : ∀ j : Fin (S.r + S.s), S.r ≤ (j : ℕ) →
      codePhiTilde lam S j =
        if ¬ (reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ)) then idemFRec S j else 0 := by
    intro j hj
    have hrf_mem := reciprocal_f_mem_allFactorsList S j hj
    have hrf_irr := (allFactorsList_monic_and_irreducible hn S hrf_mem).2
    have hrf_dvd := allFactorsList_dvd_X_pow_sub_one S hrf_mem
    rw [codePhiTilde_def, idemFRec_def, ← map_mul,
      genIdem_mul_genIdem_of_irreducible (by omega) h2n h2 hD_dvd hrf_irr hrf_dvd,
      hq_iff hrf_irr hrf_dvd]
    split_ifs <;> simp
  have hpsi_val : ∀ i : Fin (S.t + S.k),
      codePsi lam S i = if ¬ (S.g i ∣ h.comp (Polynomial.X ^ ℓ)) then idemG S i else 0 := by
    intro i
    rw [codePsi_def, idemG_def, ← map_mul,
      genIdem_mul_genIdem_of_irreducible (by omega) h2n h2 hD_dvd (S.g_irreducible i)
        (S.g_dvd_X_pow_two_mul_sub_one i),
      hq_iff (S.g_irreducible i) (S.g_dvd_X_pow_two_mul_sub_one i)]
    split_ifs <;> simp
  have hpsiTilde_val : ∀ i : Fin (S.t + S.k), S.t ≤ (i : ℕ) →
      codePsiTilde lam S i =
        if ¬ (reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ)) then idemGRec S i else 0 := by
    intro i hi
    have hrg_mem := reciprocal_g_mem_allFactorsList S i hi
    have hrg_irr := (allFactorsList_monic_and_irreducible hn S hrg_mem).2
    have hrg_dvd := allFactorsList_dvd_X_pow_sub_one S hrg_mem
    rw [codePsiTilde_def, idemGRec_def, ← map_mul,
      genIdem_mul_genIdem_of_irreducible (by omega) h2n h2 hD_dvd hrg_irr hrg_dvd,
      hq_iff hrg_irr hrg_dvd]
    split_ifs <;> simp
  refine ⟨⟨code_wedderburn_decomp hn h2n S C⟩, ?_, ?_⟩
  · intro j
    by_cases hj1 : (j : ℕ) < delta n
    · have hjr : (j : ℕ) < S.r := lt_of_lt_of_le hj1 S.delta_le_r
      have hself : reciprocal (S.f j) = S.f j := S.f_selfReciprocal j hjr
      have hmp := (main_theorem_part1 hn h2n S lam hlam j hj1).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨hn1, _⟩
        rw [hC_eq, ← hmp.2.2.2, hphi_val j, ite_eq_left hn1]
      · rintro ⟨hcontra, _⟩; exact (hcontra hj1).elim
      · rintro ⟨hcontra, _⟩; exact (hcontra hj1).elim
      · intro hnot
        have hdvd1 : S.f j ∣ h.comp (Polynomial.X ^ ℓ) := by
          by_contra hndvd
          exact hnot (Or.inl (Or.inl ⟨hndvd, by rwa [hself]⟩))
        rw [hC_eq, ← hmp.2.2.1, hphi_val j, ite_eq_right (not_not.mpr hdvd1)]
    · by_cases hj2 : (j : ℕ) < S.r
      · have hself : reciprocal (S.f j) = S.f j := S.f_selfReciprocal j hj2
        have hmp := main_theorem_part2 hn h2n S lam hlam j hj1 hj2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, _⟩
          rw [hC_eq, ← hmp.2.1, hphi_val j, ite_eq_left hn1]
        · rintro ⟨_, hn1, h2'⟩; rw [hself] at h2'; exact (hn1 h2').elim
        · rintro ⟨_, h1', hn2⟩; rw [hself] at hn2; exact (hn2 h1').elim
        · intro hnot
          have hdvd1 : S.f j ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_contra hndvd
            exact hnot (Or.inl (Or.inl ⟨hndvd, by rwa [hself]⟩))
          rw [hC_eq, ← hmp.1, hphi_val j, ite_eq_right (not_not.mpr hdvd1)]
      · have hjr : S.r ≤ (j : ℕ) := not_lt.mp hj2
        have hα0 : rootF S j ≠ 0 := rootF_ne_zero hn S j
        have hα2n_split : (rootF S j) ^ (2 * n) = 1 := by
          rw [pow_mul', rootF_pow_n hn S j, one_pow]
        let α : blockFieldF S j := ⟨rootF S j, by
          rw [blockFieldF_of_r_le S j hjr]
          exact IntermediateField.mem_adjoin_simple_self F _⟩
        have hα2n : α ^ (2 * n) = 1 := Subtype.ext hα2n_split
        have hαinv2n : (α⁻¹) ^ (2 * n) = 1 := by rw [inv_pow, hα2n, inv_one]
        have hαf : Polynomial.aeval α (S.f j) = 0 := by
          apply (blockFieldF S j).val.injective
          rw [map_zero]
          change (blockFieldF S j).val (Polynomial.aeval α (S.f j)) = 0
          have hval : ∀ p : F[X], (blockFieldF S j).val (Polynomial.aeval α p) =
              Polynomial.aeval (rootF S j) p := fun p ↦ by
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
            | monomial k c =>
              simp only [Polynomial.aeval_monomial, map_mul, map_pow]
              rfl
          rw [hval, aeval_rootF hn S j]
        have hαinvf : Polynomial.aeval α⁻¹ (reciprocal (S.f j)) = 0 := by
          rw [aeval_reciprocal_eq_zero_iff (f_coeff_zero_ne_zero hn S j) (inv_ne_zero (by
            intro h0; exact hα0 (congrArg Subtype.val h0))), inv_inv, hαf]
        have hrf_dvd : reciprocal (S.f j) ∣ Polynomial.X ^ (2 * n) - 1 :=
          allFactorsList_dvd_X_pow_sub_one S (reciprocal_f_mem_allFactorsList S j hjr)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, hn2⟩
          rw [hC_eq, full_blockA_iff_pair_eq_idem hn h2n S lam hlam j hjr,
            hphi_val j, ite_eq_left hn1, hphiTilde_val j hjr, ite_eq_left hn2]
          exact ⟨rfl, rfl⟩
        · rintro ⟨_, hn1, hd2⟩
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (genIdem F (2 * n) (S.f j))
          rw [← cyclicMk_def] at hu
          have hphi_u : codePhi lam S j =
              Polynomial.aeval (qRot F n) u +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphi_val j, ite_eq_left hn1, idemF_def, ← hu, cyclicToQAlg_cyclicMk]
            simp
          have hphiT_0 : codePhiTilde lam S j =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphiTilde_val j hjr, ite_eq_right (not_not.mpr hd2)]
            simp
          have hu_val : Polynomial.aeval α u = 1 :=
            aeval_poly_of_cyclicMk_eq_genIdem (by omega) h2n
              (S.f_dvd_X_pow_two_mul_sub_one j) hα2n hαf hu
          have hmp := (main_theorem_part3 hn h2n S lam hlam j hjr u 0 0 0 hphi_u hphiT_0).1
          have hdet0 : Polynomial.aeval α u * Polynomial.aeval α⁻¹ (0 : F[X]) -
              Polynomial.aeval α⁻¹ (0 : F[X]) * Polynomial.aeval α (0 : F[X]) = 0 := by simp
          have hne0 : (Polynomial.aeval α⁻¹ (0 : F[X]), Polynomial.aeval α u) ≠ (0, 0) := by
            rw [map_zero, hu_val]
            intro h0
            exact one_ne_zero (Prod.mk.inj h0).2
          rw [hC_eq, hmp hdet0 hne0, map_zero, hu_val, map_zero, map_one,
            leftIdealI_of_not_lt_delta S j hj1, leftIdealI_of_not_lt_delta S j hj1]
          congr 1
          simpa using (matLeftIdeal_neg (0 : blockFieldF S j) (1 : blockFieldF S j))
        · rintro ⟨_, hd1, hn2⟩
          obtain ⟨uT, huT⟩ := Ideal.Quotient.mk_surjective
            (genIdem F (2 * n) (reciprocal (S.f j)))
          rw [← cyclicMk_def] at huT
          have hphi_0 : codePhi lam S j =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphi_val j, ite_eq_right (not_not.mpr hd1)]
            simp
          have hphiT_u : codePhiTilde lam S j =
              Polynomial.aeval (qRot F n) uT +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphiTilde_val j hjr, ite_eq_left hn2, idemFRec_def, ← huT, cyclicToQAlg_cyclicMk]
            simp
          have huT_val : Polynomial.aeval α⁻¹ uT = 1 :=
            aeval_poly_of_cyclicMk_eq_genIdem (by omega) h2n hrf_dvd hαinv2n hαinvf huT
          have hmp := (main_theorem_part3 hn h2n S lam hlam j hjr 0 0 uT 0 hphi_0 hphiT_u).2.1
          have hne0 : (Polynomial.aeval α⁻¹ uT, Polynomial.aeval α (0 : F[X])) ≠ (0, 0) := by
            rw [huT_val, map_zero]
            intro h0
            exact one_ne_zero (Prod.mk.inj h0).1
          rw [hC_eq, hmp (by simp) (by simp) hne0, huT_val, map_zero, neg_zero, map_one, map_zero]
        · intro hnot
          have hcases : S.f j ∣ h.comp (Polynomial.X ^ ℓ) ∧
              reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_cases hd1 : S.f j ∣ h.comp (Polynomial.X ^ ℓ)
            · by_cases hd2 : reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ)
              · exact ⟨hd1, hd2⟩
              · exfalso; exact hnot (Or.inr ⟨hj1, hd1, hd2⟩)
            · by_cases hd2 : reciprocal (S.f j) ∣ h.comp (Polynomial.X ^ ℓ)
              · exfalso; exact hnot (Or.inl (Or.inr ⟨hj1, hd1, hd2⟩))
              · exfalso; exact hnot (Or.inl (Or.inl ⟨hd1, hd2⟩))
          have hphi_0 : codePhi lam S j =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphi_val j, ite_eq_right (not_not.mpr hcases.1)]; simp
          have hphiT_0 : codePhiTilde lam S j =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hphiTilde_val j hjr, ite_eq_right (not_not.mpr hcases.2)]; simp
          have hmp := (main_theorem_part3 hn h2n S lam hlam j hjr 0 0 0 0 hphi_0 hphiT_0).2.2.1
          rw [hC_eq, hmp (by simp) (by simp) (by simp) (by simp)]
  · intro i
    by_cases hi1 : (i : ℕ) < mu n
    · have hit : (i : ℕ) < S.t := lt_of_lt_of_le hi1 S.mu_le_t
      have hself : reciprocal (S.g i) = S.g i := S.g_selfReciprocal i hit
      by_cases hq : IsSquare (-1 : F)
      · have hmp := (main_theorem_part4_of_isSquare hn h2n S lam hlam i hi1 hq).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, _⟩
          rw [hC_eq, ← hmp.2.2.2, hpsi_val i, ite_eq_left hn1]
        · rintro ⟨hcontra, _⟩; exact (hcontra hi1).elim
        · rintro ⟨hcontra, _⟩; exact (hcontra hi1).elim
        · intro hnot
          have hdvd1 : S.g i ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_contra hndvd
            exact hnot (Or.inl (Or.inl ⟨hndvd, by rwa [hself]⟩))
          rw [hC_eq, ← hmp.2.2.1, hpsi_val i, ite_eq_right (not_not.mpr hdvd1)]
      · have hmp := (main_theorem_part4_of_not_isSquare hn h2n S lam hlam i hi1 hq).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, _⟩
          rw [hC_eq, ← hmp.2, hpsi_val i, ite_eq_left hn1]
        · rintro ⟨hcontra, _⟩; exact (hcontra hi1).elim
        · rintro ⟨hcontra, _⟩; exact (hcontra hi1).elim
        · intro hnot
          have hdvd1 : S.g i ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_contra hndvd
            exact hnot (Or.inl (Or.inl ⟨hndvd, by rwa [hself]⟩))
          rw [hC_eq, ← hmp.1, hpsi_val i, ite_eq_right (not_not.mpr hdvd1)]
    · by_cases hi2 : (i : ℕ) < S.t
      · have hself : reciprocal (S.g i) = S.g i := S.g_selfReciprocal i hi2
        have hmp := main_theorem_part5 hn h2n S lam hlam i hi1 hi2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, _⟩
          rw [hC_eq, ← hmp.2.1, hpsi_val i, ite_eq_left hn1]
        · rintro ⟨_, hn1, h2'⟩; rw [hself] at h2'; exact (hn1 h2').elim
        · rintro ⟨_, h1', hn2⟩; rw [hself] at hn2; exact (hn2 h1').elim
        · intro hnot
          have hdvd1 : S.g i ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_contra hndvd
            exact hnot (Or.inl (Or.inl ⟨hndvd, by rwa [hself]⟩))
          rw [hC_eq, ← hmp.1, hpsi_val i, ite_eq_right (not_not.mpr hdvd1)]
      · have hit : S.t ≤ (i : ℕ) := not_lt.mp hi2
        have hβ0 : rootG S i ≠ 0 := rootG_ne_zero hn S i
        have hβ2n_split : (rootG S i) ^ (2 * n) = 1 := by
          rw [pow_mul', rootG_pow_n hn S i, neg_one_sq]
        let β : blockFieldL S i := ⟨rootG S i, by
          rw [blockFieldL_of_t_le S i hit]
          exact IntermediateField.mem_adjoin_simple_self F _⟩
        have hβ2n : β ^ (2 * n) = 1 := Subtype.ext hβ2n_split
        have hβinv2n : (β⁻¹) ^ (2 * n) = 1 := by rw [inv_pow, hβ2n, inv_one]
        have hβg : Polynomial.aeval β (S.g i) = 0 := by
          apply (blockFieldL S i).val.injective
          rw [map_zero]
          change (blockFieldL S i).val (Polynomial.aeval β (S.g i)) = 0
          have hval : ∀ p : F[X], (blockFieldL S i).val (Polynomial.aeval β p) =
              Polynomial.aeval (rootG S i) p := fun p ↦ by
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
            | monomial k c =>
              simp only [Polynomial.aeval_monomial, map_mul, map_pow]
              rfl
          rw [hval, aeval_rootG hn S i]
        have hβinvg : Polynomial.aeval β⁻¹ (reciprocal (S.g i)) = 0 := by
          rw [aeval_reciprocal_eq_zero_iff (g_coeff_zero_ne_zero hn S i) (inv_ne_zero (by
            intro h0; exact hβ0 (congrArg Subtype.val h0))), inv_inv, hβg]
        have hrg_dvd : reciprocal (S.g i) ∣ Polynomial.X ^ (2 * n) - 1 :=
          allFactorsList_dvd_X_pow_sub_one S (reciprocal_g_mem_allFactorsList S i hit)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hn1, hn2⟩
          rw [hC_eq, full_blockB_iff_pair_eq_idem hn h2n S lam hlam i hit,
            hpsi_val i, ite_eq_left hn1, hpsiTilde_val i hit, ite_eq_left hn2]
          exact ⟨rfl, rfl⟩
        · rintro ⟨_, hn1, hd2⟩
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (genIdem F (2 * n) (S.g i))
          rw [← cyclicMk_def] at hu
          have hpsi_u : codePsi lam S i =
              Polynomial.aeval (qRot F n) u +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsi_val i, ite_eq_left hn1, idemG_def, ← hu, cyclicToQAlg_cyclicMk]
            simp
          have hpsiT_0 : codePsiTilde lam S i =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsiTilde_val i hit, ite_eq_right (not_not.mpr hd2)]
            simp
          have hu_val : Polynomial.aeval β u = 1 :=
            aeval_poly_of_cyclicMk_eq_genIdem (by omega) h2n
              (S.g_dvd_X_pow_two_mul_sub_one i) hβ2n hβg hu
          have hmp := (main_theorem_part6 hn h2n S lam hlam i hit u 0 0 0 hpsi_u hpsiT_0).1
          have hdet0 : Polynomial.aeval β u * Polynomial.aeval β⁻¹ (0 : F[X]) +
              Polynomial.aeval β⁻¹ (0 : F[X]) * Polynomial.aeval β (0 : F[X]) = 0 := by simp
          have hne0 : (Polynomial.aeval β⁻¹ (0 : F[X]), Polynomial.aeval β u) ≠ (0, 0) := by
            rw [map_zero, hu_val]
            intro h0
            exact one_ne_zero (Prod.mk.inj h0).2
          rw [hC_eq, hmp hdet0 hne0, map_zero, hu_val, map_zero, map_one]
        · rintro ⟨_, hd1, hn2⟩
          obtain ⟨uT, huT⟩ := Ideal.Quotient.mk_surjective
            (genIdem F (2 * n) (reciprocal (S.g i)))
          rw [← cyclicMk_def] at huT
          have hpsi_0 : codePsi lam S i =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsi_val i, ite_eq_right (not_not.mpr hd1)]
            simp
          have hpsiT_u : codePsiTilde lam S i =
              Polynomial.aeval (qRot F n) uT +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsiTilde_val i hit, ite_eq_left hn2, idemGRec_def, ← huT, cyclicToQAlg_cyclicMk]
            simp
          have huT_val : Polynomial.aeval β⁻¹ uT = 1 :=
            aeval_poly_of_cyclicMk_eq_genIdem (by omega) h2n hrg_dvd hβinv2n hβinvg huT
          have hmp := (main_theorem_part6 hn h2n S lam hlam i hit 0 0 uT 0 hpsi_0 hpsiT_u).2.1
          have hne0 : (Polynomial.aeval β⁻¹ uT, Polynomial.aeval β (0 : F[X])) ≠ (0, 0) := by
            rw [huT_val, map_zero]
            intro h0
            exact one_ne_zero (Prod.mk.inj h0).1
          rw [hC_eq, hmp (by simp) (by simp) hne0, huT_val, map_zero, neg_zero, map_one, map_zero]
        · intro hnot
          have hcases : S.g i ∣ h.comp (Polynomial.X ^ ℓ) ∧
              reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ) := by
            by_cases hd1 : S.g i ∣ h.comp (Polynomial.X ^ ℓ)
            · by_cases hd2 : reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ)
              · exact ⟨hd1, hd2⟩
              · exfalso; exact hnot (Or.inr ⟨hi1, hd1, hd2⟩)
            · by_cases hd2 : reciprocal (S.g i) ∣ h.comp (Polynomial.X ^ ℓ)
              · exfalso; exact hnot (Or.inl (Or.inr ⟨hi1, hd1, hd2⟩))
              · exfalso; exact hnot (Or.inl (Or.inl ⟨hd1, hd2⟩))
          have hpsi_0 : codePsi lam S i =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsi_val i, ite_eq_right (not_not.mpr hcases.1)]; simp
          have hpsiT_0 : codePsiTilde lam S i =
              Polynomial.aeval (qRot F n) (0 : F[X]) +
                qRef F n * Polynomial.aeval (qRot F n) (0 : F[X]) := by
            rw [hpsiTilde_val i hit, ite_eq_right (not_not.mpr hcases.2)]; simp
          have hmp := (main_theorem_part6 hn h2n S lam hlam i hit 0 0 0 0 hpsi_0 hpsiT_0).2.2.1
          rw [hC_eq, hmp (by simp) (by simp) (by simp) (by simp)]

/-- Non-vacuity instantiation of Theorem 3.2 on $\mathbb{F}_5[Q_8]$ ($n = 2$, $\ell = 2$,
$h(\hat{x}) = \hat{x} - 1$): the induced code $C = \mathbb{F}_5[Q_8]\Omega((\hat{x} - 1))$ has
$C_1 = 0$ (since $f_1(x) = x - 1 \mid x^2 - 1 = h(x^2)$) and $C_2 = 0$ (since $f_2(x) = x + 1 \mid
x^2 - 1 = h(x^2)$). -/
theorem nonvacuity_induced_code_zmod5_two :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 2),
      let hℓ : (2 : ℕ) ∣ 2 * 2 := ⟨2, rfl⟩
      let h : (ZMod 5)[X] := Polynomial.X - 1
      let C := inducedCyclicCode (ZMod 5) hℓ h
      Nonempty (C ≃ₗ[ZMod 5]
        ((j : Fin (S.r + S.s)) → codeBlockA (by omega) (by decide) S C j) ×
        ((i : Fin (S.t + S.k)) → codeBlockB (by omega) (by decide) S C i)) ∧
      (∀ j : Fin (S.r + S.s), (j : ℕ) < delta 2 →
        codeBlockA (by omega) (by decide) S C j = ⊥) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨S⟩ := nonempty_split_zmod5_two
  let hℓ : (2 : ℕ) ∣ 2 * 2 := ⟨2, rfl⟩
  let h : (ZMod 5)[X] := Polynomial.X - 1
  have h2n : ((2 * 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hthm := induced_code_theorem (by omega) (by omega) hℓ h2n S h
  refine ⟨S, hthm.1, fun j hj ↦ ?_⟩
  have hcomp : h.comp ((Polynomial.X : (ZMod 5)[X]) ^ 2) = Polynomial.X ^ 2 - 1 := by
    simp [h]
  have hdvd : S.f j ∣ h.comp ((Polynomial.X : (ZMod 5)[X]) ^ 2) := by
    rw [hcomp]
    exact S.f_dvd_X_pow_sub_one j
  have hnot : j ∉ inducedS1 S 2 h ∪ inducedS2 S 2 h ∪ inducedS3 S 2 h := by
    rintro ((⟨h1, _⟩ | ⟨hcontra, _⟩) | ⟨hcontra, _⟩)
    · exact h1 hdvd
    · exact hcontra hj
    · exact hcontra hj
  exact (hthm.2.1 j).2.2.2 hnot

end InducedTheorem

end Papers.arxiv_2501_01502
