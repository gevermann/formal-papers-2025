module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_02412.TobiSimplicityCurve

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Generic Simple Spectrum of the Whitened Sample TOBI Matrix

This module establishes the almost-sure separability of the characteristic polynomial and
almost-sure uniqueness (up to sign) of the leading unit eigenvector of
$\hat{\mathbf{T}}(\hat{\mathbf{x}}_w)$ under i.i.d. two-component Gaussian location mixtures
whenever $p = 0$, $p = 1 \wedge n \ge 2$, or $p \ge 2 \wedge n \ge p + 2$.

Combined with the sharp $n = p + 1$ ($p \ge 2$) regular-simplex counterexample in
`TobiSampleRegularity`, these exact dimension/sample-size conditions characterize almost-sure
affine equivariance of `tobiSampleEstimator`.

## Source correspondence

Formalizes the almost-sure simple-eigenvalue step in the proof of `\label{lem:tobi_ae}`
(Section 5 and Appendix A, `main.tex` lines 356–363 and 1530–1534 of `arXiv:2508.02412v1`).

## Formalization Notes

See `TobiSampleRegularity` and `README.md#formalization-notes` (Erratum #2:
`\label{lem:tobi_ae}` requires $n \ge p + 2$ when $p \ge 2$).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators MatrixOrder Polynomial

section EigenvaluePerturbation

private lemma charpoly_MA_eval {p : ℕ} (t : ℝ)
    (ht : ∀ k : Fin p, t ≠ dEigCurve p k) :
    let M_A : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (dEigCurve p) + Matrix.vecMulVec aCurve (uCurve p)
    M_A.charpoly.eval t =
      (∏ k : Fin p, (t - dEigCurve p k)) -
        ∑ k : Fin p, aCurve k * ∏ j ∈ Finset.univ.erase k, (t - dEigCurve p j) := by
  intro M_A
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun k ↦ t - dEigCurve p k
  let c : Fin p → ℝ := fun k ↦ (t - dEigCurve p k)⁻¹ * aCurve k
  have hfac : Matrix.scalar (Fin p) t - M_A =
      D * (1 + (-1 : ℝ) • Matrix.vecMulVec c (uCurve p)) := by
    ext r s
    simp only [Matrix.sub_apply, Matrix.scalar_apply, M_A, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, D, c,
      smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · have hne : t - dEigCurve p r ≠ 0 := sub_ne_zero.mpr (ht r)
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte, uCurve_apply]
        field_simp [hne]; ring
      · simp only [hrs, ↓reduceIte, uCurve_apply]
        field_simp [hne]; ring
    · intro k _ hkr; simp only [hkr.symm, ↓reduceIte, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [Matrix.eval_charpoly, hfac, Matrix.det_mul, Matrix.det_diagonal,
    det_add_smul_vecMulVec_adjugate, Matrix.det_one, Matrix.adjugate_one, mul_add, mul_one]
  congr 1
  simp only [neg_mul, mul_neg, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.one_apply_eq, one_mul, uCurve_apply, mul_one, c, neg_inj]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ t - dEigCurve p j) (Finset.mem_univ k)]
    have hne : t - dEigCurve p k ≠ 0 := sub_ne_zero.mpr (ht k)
    field_simp [hne]
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma charpoly_MA_eq {p : ℕ} :
    let M_A : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (dEigCurve p) + Matrix.vecMulVec aCurve (uCurve p)
    M_A.charpoly =
      (∏ k : Fin p, (Polynomial.X - Polynomial.C (dEigCurve p k))) -
        ∑ k : Fin p, Polynomial.C (aCurve k) *
          ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (dEigCurve p j)) := by
  intro M_A
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  let S : Set ℝ := (Finset.image (dEigCurve p) Finset.univ : Set ℝ)
  have hS : Set.Infinite Sᶜ := (Finset.finite_toSet _).infinite_compl
  refine hS.mono fun t ht ↦ ?_
  have htk : ∀ k : Fin p, t ≠ dEigCurve p k := fun k hk ↦
    ht (hk ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hev := charpoly_MA_eval t htk
  dsimp only at hev
  change M_A.charpoly.eval t = _ at hev
  change M_A.charpoly.eval t = _
  rw [← Polynomial.coe_evalRingHom, map_sub, map_prod, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval_C]
  exact hev

private lemma dEigCurve_strictAnti {p : ℕ} : StrictAnti (dEigCurve p) := by
  intro r s hrs
  rw [dEigCurve_apply, dEigCurve_apply, aCurve_apply, aCurve_apply]
  have hd0 : 0 < d0Curve p := d0Curve_pos p
  have hrs_r : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hrs
  nlinarith

private lemma charpoly_MA_alternating {p : ℕ} (hp : 2 ≤ p) :
    let M_A : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (dEigCurve p) + Matrix.vecMulVec aCurve (uCurve p)
    ∃ q : Fin (p + 1) → ℝ, StrictMono q ∧
      ∀ k : Fin p,
        M_A.charpoly.eval (q k.castSucc) * M_A.charpoly.eval (q k.succ) < 0 := by
  intro M_A
  have hp_pos : 0 < p := by omega
  let Mmax : ℝ := dEigCurve p ⟨0, hp_pos⟩ + 1 + sCurve p
  let q : Fin (p + 1) → ℝ := fun k ↦
    if h : (k : ℕ) < p then dEigCurve p ⟨p - 1 - k.1, by omega⟩ else Mmax
  have hq_mono : StrictMono q := by
    intro i j hij
    dsimp only [q]
    split_ifs with hi hj hj
    · exact dEigCurve_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    · have hle : dEigCurve p ⟨p - 1 - i.1, by omega⟩ ≤ dEigCurve p ⟨0, hp_pos⟩ :=
        dEigCurve_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hs : 0 < sCurve p := sCurve_pos (by omega)
      linarith
    · exfalso; omega
    · exfalso; omega
  have hev_d (r : Fin p) :
      M_A.charpoly.eval (dEigCurve p r) =
        -aCurve r * ∏ j ∈ Finset.univ.erase r, (dEigCurve p r - dEigCurve p j) := by
    rw [charpoly_MA_eq, ← Polynomial.coe_evalRingHom]
    simp only [map_sub, map_prod, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C]
    have hp0 : ∏ k : Fin p, (dEigCurve p r - dEigCurve p k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
    have hsum : ∑ k : Fin p, aCurve k * ∏ j ∈ Finset.univ.erase k, (dEigCurve p r - dEigCurve p j) =
        aCurve r * ∏ j ∈ Finset.univ.erase r, (dEigCurve p r - dEigCurve p j) := by
      rw [Finset.sum_eq_single r]
      · intro k _ hkr
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ r⟩) (sub_self _),
          mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hp0, zero_sub, hsum]; ring
  have hev_d_sign (r : Fin p) :
      ∃ c : ℝ, 0 < c ∧ M_A.charpoly.eval (dEigCurve p r) = (-1 : ℝ) ^ (r.1 + 1) * c := by
    have hprod_split :
        ∏ j ∈ Finset.univ.erase r, (dEigCurve p r - dEigCurve p j) =
          (-1 : ℝ) ^ r.1 *
            ∏ j ∈ Finset.univ.erase r, |dEigCurve p r - dEigCurve p j| := by
      have hcard : #{j ∈ Finset.univ.erase r | dEigCurve p r - dEigCurve p j < 0} = r.1 := by
        have hset : {j ∈ Finset.univ.erase r | dEigCurve p r - dEigCurve p j < 0} =
            Finset.univ.filter (fun j : Fin p ↦ j < r) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hne, hlt⟩
            by_contra! hle
            have hanti := dEigCurve_strictAnti.antitone hle
            linarith
          · intro hj
            exact ⟨hj.ne, sub_neg.mpr (dEigCurve_strictAnti hj)⟩
        rw [hset]
        have hcard_lt : (Finset.univ.filter (fun j : Fin p ↦ j < r)).card = r.1 := by
          let emb : Fin r.1 → Fin p := fun m ↦ ⟨m.1, by omega⟩
          have hemb : Function.Injective emb := fun a b h ↦
            Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
          have hbij : Finset.univ.filter (fun j : Fin p ↦ j < r) =
              Finset.image emb Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ Fin.mk_lt_mk.mpr m.isLt⟩
          rw [hbij, Finset.card_image_of_injective Finset.univ hemb,
            Finset.card_univ, Fintype.card_fin]
        exact hcard_lt
      have hterm (j : Fin p) (hj : j ∈ Finset.univ.erase r) :
          dEigCurve p r - dEigCurve p j =
            (if dEigCurve p r - dEigCurve p j < 0 then (-1 : ℝ) else 1) *
              |dEigCurve p r - dEigCurve p j| := by
        split_ifs with hlt
        · rw [abs_of_neg hlt]; ring
        · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
      calc ∏ j ∈ Finset.univ.erase r, (dEigCurve p r - dEigCurve p j)
          = ∏ j ∈ Finset.univ.erase r,
              (if dEigCurve p r - dEigCurve p j < 0 then (-1 : ℝ) else 1) *
                |dEigCurve p r - dEigCurve p j| := Finset.prod_congr rfl hterm
        _ = (∏ j ∈ Finset.univ.erase r,
              if dEigCurve p r - dEigCurve p j < 0 then (-1 : ℝ) else 1) *
              ∏ j ∈ Finset.univ.erase r, |dEigCurve p r - dEigCurve p j| := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ r.1 * ∏ j ∈ Finset.univ.erase r, |dEigCurve p r - dEigCurve p j| := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard]
    have hc_pos : 0 < aCurve r * ∏ j ∈ Finset.univ.erase r, |dEigCurve p r - dEigCurve p j| := by
      refine mul_pos (aCurve_pos r) (Finset.prod_pos fun j hj ↦ ?_)
      have hne : j ≠ r := (Finset.mem_erase.mp hj).1
      exact abs_pos.mpr (sub_ne_zero.mpr (dEigCurve_strictAnti.injective.ne hne.symm))
    refine ⟨_, hc_pos, ?_⟩
    rw [hev_d, hprod_split, pow_succ]; ring
  have hev_M_pos : 0 < M_A.charpoly.eval Mmax := by
    rw [charpoly_MA_eq, ← Polynomial.coe_evalRingHom]
    simp only [map_sub, map_prod, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C]
    set P : ℝ := ∏ k : Fin p, (Mmax - dEigCurve p k)
    let Q : Fin p → ℝ := fun k ↦ ∏ j ∈ Finset.univ.erase k, (Mmax - dEigCurve p j)
    have hM0_eq : Mmax - dEigCurve p ⟨0, hp_pos⟩ = 1 + sCurve p := by dsimp only [Mmax]; ring
    have hM_ge (k : Fin p) : 1 + sCurve p ≤ Mmax - dEigCurve p k := by
      have hle : dEigCurve p k ≤ dEigCurve p ⟨0, hp_pos⟩ :=
        dEigCurve_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
      linarith
    have hs_pos : 0 < sCurve p := sCurve_pos (by omega)
    have hM0_pos : 0 < Mmax - dEigCurve p ⟨0, hp_pos⟩ := by linarith
    have hQ_pos (k : Fin p) : 0 < Q k := Finset.prod_pos fun j _ ↦ by linarith [hM_ge j]
    have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ by linarith [hM_ge j]
    have hPQ (k : Fin p) : (Mmax - dEigCurve p ⟨0, hp_pos⟩) * Q k ≤ P := by
      calc (Mmax - dEigCurve p ⟨0, hp_pos⟩) * Q k
          ≤ (Mmax - dEigCurve p k) * Q k :=
            mul_le_mul_of_nonneg_right (by linarith [hM_ge k]) (hQ_pos k).le
        _ = P := Finset.mul_prod_erase Finset.univ
            (fun j ↦ Mmax - dEigCurve p j) (Finset.mem_univ k)
    have hsum_bd : (Mmax - dEigCurve p ⟨0, hp_pos⟩) * ∑ k : Fin p, aCurve k * Q k ≤
        sCurve p * P := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin p, (Mmax - dEigCurve p ⟨0, hp_pos⟩) * (aCurve k * Q k)
          = ∑ k : Fin p, aCurve k * ((Mmax - dEigCurve p ⟨0, hp_pos⟩) * Q k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k : Fin p, aCurve k * P :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hPQ k) (aCurve_pos k).le
        _ = sCurve p * P := by rw [← Finset.sum_mul, sCurve_def]
    have hmul_lt : (Mmax - dEigCurve p ⟨0, hp_pos⟩) * ∑ k : Fin p, aCurve k * Q k <
        (Mmax - dEigCurve p ⟨0, hp_pos⟩) * P := by
      have : sCurve p * P < (1 + sCurve p) * P := by nlinarith
      linarith
    have hlt : ∑ k : Fin p, aCurve k * Q k < P :=
      (mul_lt_mul_iff_right₀ hM0_pos).mp hmul_lt
    linarith
  refine ⟨q, hq_mono, fun k ↦ ?_⟩
  by_cases hk : (k : ℕ) + 1 < p
  · have hq1 : q k.castSucc = dEigCurve p ⟨p - 1 - k.1, by omega⟩ := by
      simp [q, k.isLt]
    have hq2 : q k.succ = dEigCurve p ⟨p - 1 - (k.1 + 1), by omega⟩ := by
      simp [q, hk]
    rw [hq1, hq2]
    obtain ⟨c1, hc1, he1⟩ := hev_d_sign ⟨p - 1 - k.1, by omega⟩
    obtain ⟨c2, hc2, he2⟩ := hev_d_sign ⟨p - 1 - (k.1 + 1), by omega⟩
    rw [he1, he2]
    have hpow : (-1 : ℝ) ^ ((p - 1 - k.1) + 1) * (-1 : ℝ) ^ ((p - 1 - (k.1 + 1)) + 1) = -1 := by
      set m : ℕ := (p - 1 - (k.1 + 1)) + 1
      have hexp : (p - 1 - k.1) + 1 = m + 1 := by omega
      rw [hexp, pow_succ, mul_right_comm, ← mul_pow]
      norm_num
    calc (-1 : ℝ) ^ ((p - 1 - k.1) + 1) * c1 * ((-1 : ℝ) ^ ((p - 1 - (k.1 + 1)) + 1) * c2)
        = ((-1 : ℝ) ^ ((p - 1 - k.1) + 1) * (-1 : ℝ) ^ ((p - 1 - (k.1 + 1)) + 1)) * (c1 * c2) := by
          ring
      _ = -(c1 * c2) := by rw [hpow]; ring
      _ < 0 := neg_lt_zero.mpr (mul_pos hc1 hc2)
  · have hk_eq : (k : ℕ) = p - 1 := by omega
    have hq1 : q k.castSucc = dEigCurve p ⟨0, hp_pos⟩ := by
      simp [q, k.isLt, show p - 1 - (k : ℕ) = 0 by omega]
    have hq2 : q k.succ = Mmax := by
      simp [q, show ¬ (k : ℕ) + 1 < p by omega]
    rw [hq1, hq2]
    obtain ⟨c1, hc1, he1⟩ := hev_d_sign ⟨0, hp_pos⟩
    rw [he1]
    simp only [zero_add, pow_one]
    nlinarith

private lemma exists_curve_eval_separable {p n : ℕ} (hp : 2 ≤ p) (hpn : p + 2 ≤ n) :
    ∃ x : Fin n → Fin p → ℝ,
      ((tobiNumPoly p n).map (MvPolynomial.eval (Function.uncurry x))).charpoly.Separable := by
  have hp_pos : 0 < p := by omega
  have hn_pos : 0 < n := by omega
  let M_A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal (dEigCurve p) + Matrix.vecMulVec aCurve (uCurve p)
  let n0 : ℝ := ((p : ℝ) ^ 2 - 1) * d0Curve p
  let kappa : ℝ := 3 * (2 * sCurve p) * ((p : ℝ) ^ 2 - 1)
  let N := tobiCurveMat p n
  let E_T : Matrix (Fin p) (Fin p) ℝ[X] := Matrix.of fun r s ↦ (N r s).divX.divX
  have hN_split (t : ℝ) :
      N.map (Polynomial.eval t) =
        n0 • (1 : Matrix (Fin p) (Fin p) ℝ) +
          t • (kappa • (1 : Matrix (Fin p) (Fin p) ℝ) + (4 * d0Curve p) • M_A) +
          t ^ 2 • E_T.map (Polynomial.eval t) := by
    obtain ⟨h0, h1⟩ := tobiCurveMat_coeffs hpn
    have h0' (a b : Fin p) :
        (N a b).coeff 0 = (n0 • (1 : Matrix (Fin p) (Fin p) ℝ)) a b := h0 a b
    have h1' (a b : Fin p) : (N a b).coeff 1 =
        (kappa • (1 : Matrix (Fin p) (Fin p) ℝ) + (4 * d0Curve p) • M_A) a b := h1 a b
    ext r s
    have hpoly : N r s = Polynomial.C ((N r s).coeff 0) +
        Polynomial.X * Polynomial.C ((N r s).coeff 1) + Polynomial.X ^ 2 * E_T r s := by
      have hA := Polynomial.X_mul_divX_add (N r s)
      have hB := Polynomial.X_mul_divX_add (N r s).divX
      have hc : (N r s).divX.coeff 0 = (N r s).coeff 1 := by simp
      nth_rw 1 [← hA]
      nth_rw 1 [← hB]
      rw [hc]
      dsimp only [E_T]; rw [Matrix.of_apply]; ring
    have hev := congrArg (Polynomial.eval t) hpoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, h0' r s, h1' r s] at hev
    simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hev
  obtain ⟨q, hq_mono, hq_alt⟩ := charpoly_MA_alternating hp
  let P_t : ℝ → ℝ[X] := fun t ↦
    (M_A + (t / (4 * d0Curve p)) • E_T.map (Polynomial.eval t)).charpoly
  have hf_cont (y : ℝ) : Continuous (fun t : ℝ ↦ (P_t t).eval y) := by
    have hsum_cont {α : Type} (s : Finset α) {f : α → ℝ → ℝ}
        (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hprod_cont {α : Type} (s : Finset α) {f : α → ℝ → ℝ}
        (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t ↦ ∏ a ∈ s, f a t) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).mul
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hdet : (fun t : ℝ ↦ (P_t t).eval y) = fun t ↦
        (Matrix.scalar (Fin p) y -
          (M_A + (t / (4 * d0Curve p)) • E_T.map (Polynomial.eval t))).det := by
      ext t; exact Matrix.eval_charpoly _ y
    rw [hdet]; simp_rw [Matrix.det_apply']
    refine hsum_cont (Finset.univ : Finset (Equiv.Perm (Fin p))) fun σ _ ↦
      continuous_const.mul ?_
    refine hprod_cont (Finset.univ : Finset (Fin p)) fun i _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    exact continuous_const.sub (continuous_const.add
      ((continuous_id.div_const _).mul (E_T (σ i) i).continuous))
  have hP_zero : P_t 0 = M_A.charpoly := by
    simp [P_t]
  have hev_neg (k : Fin p) : ∀ᶠ t in 𝓝 (0 : ℝ),
      (P_t t).eval (q k.castSucc) * (P_t t).eval (q k.succ) < 0 := by
    have hcont : ContinuousAt (fun t ↦ (P_t t).eval (q k.castSucc) * (P_t t).eval (q k.succ)) 0 :=
      ((hf_cont (q k.castSucc)).mul (hf_cont (q k.succ))).continuousAt
    refine hcont.eventually_lt continuousAt_const ?_
    simpa [hP_zero] using hq_alt k
  let curveC : Matrix (Fin p) (Fin p) ℝ[X] :=
    ∑ i : Fin n, Matrix.vecMulVec (curveVec p n i) (curveVec p n i)
  have hdet_ev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < curveC.det.eval t := by
    have hcont : ContinuousAt (fun t ↦ curveC.det.eval t) 0 := curveC.det.continuous.continuousAt
    refine continuousAt_const.eventually_lt hcont ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero, (curveC_coeffs_and_det hpn).2.1]
    exact d0Curve_pos p
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < curveC.det.eval t ∧
        ∀ k : Fin p, (P_t t).eval (q k.castSucc) * (P_t t).eval (q k.succ) < 0 :=
    hdet_ev_pos.and (Filter.eventually_all.mpr hev_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  let t0 : ℝ := δ / 2
  have ht0_pos : 0 < t0 := half_pos hδ_pos
  have ht0_ball := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0_pos]; dsimp only [t0]; linarith)
  have hdet_t0_pos : 0 < curveC.det.eval t0 := ht0_ball.1
  have ht0_mem : ∀ k : Fin p,
      (P_t t0).eval (q k.castSucc) * (P_t t0).eval (q k.succ) < 0 := ht0_ball.2
  have hroots : ∀ k : Fin p,
      ∃ s : ℝ, s ∈ Set.Ioo (q k.castSucc) (q k.succ) ∧ (P_t t0).eval s = 0 := by
    intro k
    have hmul := ht0_mem k
    have hlt : q k.castSucc < q k.succ := hq_mono Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun s ↦ (P_t t0).eval s) (Set.Icc (q k.castSucc) (q k.succ)) :=
      (P_t t0).continuous.continuousOn
    rcases lt_or_ge ((P_t t0).eval (q k.castSucc)) 0 with ha | ha
    · have hb : 0 < (P_t t0).eval (q k.succ) := by nlinarith
      exact intermediate_value_Ioo hlt.le hcont ⟨ha, hb⟩
    · have ha_pos : 0 < (P_t t0).eval (q k.castSucc) := by
        rcases eq_or_lt_of_le ha with h0 | hpos
        · exfalso; simp [← h0] at hmul
        · exact hpos
      have hb : (P_t t0).eval (q k.succ) < 0 := by nlinarith
      exact intermediate_value_Ioo' hlt.le hcont ⟨hb, ha_pos⟩
  choose s hs_mem hs_root using hroots
  have hs_mono : StrictMono s := by
    intro i j hij
    have hi_le : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have hqi : q i.succ ≤ q j.castSucc :=
      hq_mono.monotone (Fin.mk_le_mk.mpr hi_le)
    exact (hs_mem i).2.trans_le (hqi.trans (hs_mem j).1.le)
  let N0 : Matrix (Fin p) (Fin p) ℝ := N.map (Polynomial.eval t0)
  let c1 : ℝ := n0 + t0 * kappa
  let c2 : ℝ := t0 * (4 * d0Curve p)
  have hc2_pos : 0 < c2 := mul_pos ht0_pos (mul_pos (by norm_num) (d0Curve_pos p))
  have hN0_eq : N0 = c1 • (1 : Matrix (Fin p) (Fin p) ℝ) +
      c2 • (M_A + (t0 / (4 * d0Curve p)) • E_T.map (Polynomial.eval t0)) := by
    dsimp only [N0]; rw [hN_split t0]
    ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, c1, c2]
    have hd0_ne : d0Curve p ≠ 0 := (d0Curve_pos p).ne'
    field_simp [hd0_ne]; ring
  have hN0_sep : N0.charpoly.Separable := by
    refine Polynomial.separable_of_natDegree_le_card_roots (Matrix.charpoly_monic N0).ne_zero ?_
    let r : Fin p → ℝ := fun k ↦ c1 + c2 * s k
    have hr_inj : Function.Injective r := fun i j hij ↦ by
      have heq : c2 * s i = c2 * s j := by dsimp only [r] at hij; linarith
      exact hs_mono.injective (mul_left_cancel₀ hc2_pos.ne' heq)
    have hr_root (k : Fin p) : N0.charpoly.eval (r k) = 0 := by
      rw [Matrix.eval_charpoly, hN0_eq]
      have hsc : Matrix.scalar (Fin p) (r k) - (c1 • (1 : Matrix (Fin p) (Fin p) ℝ) +
            c2 • (M_A + (t0 / (4 * d0Curve p)) • E_T.map (Polynomial.eval t0))) =
          c2 • (Matrix.scalar (Fin p) (s k) -
            (M_A + (t0 / (4 * d0Curve p)) • E_T.map (Polynomial.eval t0))) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, r] <;> ring
      rw [hsc, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly]
      change c2 ^ p * (P_t t0).eval (s k) = 0
      rw [hs_root k, mul_zero]
    have hsub : Finset.image r Finset.univ ⊆ N0.charpoly.roots.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic N0).ne_zero]
      exact hr_root k
    have hcard : p ≤ #N0.charpoly.roots.toFinset := by
      calc p = #(Finset.univ : Finset (Fin p)) := (Fintype.card_fin p).symm
        _ = #(Finset.image r Finset.univ) := (Finset.card_image_of_injective _ hr_inj).symm
        _ ≤ #N0.charpoly.roots.toFinset := Finset.card_le_card hsub
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let x : Fin n → Fin p → ℝ := fun i r ↦ (curveVec p n i r).eval t0
  let φ := MvPolynomial.eval (Function.uncurry x)
  let xe : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (x i)
  have hmean0 : (sampleMeanVec xe).ofLp = 0 := by
    ext r
    have hsum_zero : ∑ j : Fin n, x j r = 0 := by
      have h0 := congrArg (Polynomial.evalRingHom t0) (sum_curveVec_eq_zero hpn r)
      simpa only [map_sum, map_zero, Polynomial.coe_evalRingHom, x] using h0
    simp [xe, sampleMeanVec_apply, hsum_zero]
  have hxc_x (i : Fin n) (r : Fin p) : φ (xcPoly p n i r) = (n : ℝ) * x i r := by
    have hev := eval_xcPoly hn_pos xe i r
    simpa only [xe, hmean0, Pi.zero_apply, sub_zero] using hev
  let curveC_eval : Matrix (Fin p) (Fin p) ℝ := curveC.map (Polynomial.eval t0)
  have hcov_x : (covNumPoly p n).map φ = (n : ℝ) ^ 2 • curveC_eval := by
    have hev := eval_covNumPoly hn_pos xe
    have hcov_xe : sampleCovMatrix xe = (n : ℝ)⁻¹ • curveC_eval := by
      have hxe (i : Fin n) : (xe i - sampleMeanVec xe).ofLp = x i := by
        rw [WithLp.ofLp_sub, hmean0, sub_zero]
      rw [sampleCovMatrix_def]
      ext r s
      simp only [curveC_eval, curveC, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, hxe, ← Polynomial.coe_evalRingHom, map_sum, map_mul]
      exact rfl
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc (covNumPoly p n).map φ = (n : ℝ) ^ 3 • sampleCovMatrix xe := hev
      _ = (n : ℝ) ^ 3 • ((n : ℝ)⁻¹ • curveC_eval) := by rw [hcov_xe]
      _ = (n : ℝ) ^ 2 • curveC_eval := by
          rw [smul_smul]; congr 1; field_simp [hn_ne]
  have hT_eq : (tobiNumPoly p n).map φ = ((n : ℝ) ^ (6 * p)) • N0 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hC0_det : curveC_eval.det ≠ 0 := by
      have hdet_eq : (Polynomial.evalRingHom t0) curveC.det = curveC_eval.det := by
        simpa [curveC_eval] using (Polynomial.evalRingHom t0).map_det curveC
      change curveC.det.eval t0 = curveC_eval.det at hdet_eq
      rw [← hdet_eq]; exact hdet_t0_pos.ne'
    let adjC_eval : Matrix (Fin p) (Fin p) ℝ := curveC_eval.adjugate
    have hadjC_eval : adjC_eval = curveC.adjugate.map (Polynomial.eval t0) := by
      have hmap := (Polynomial.evalRingHom t0).map_adjugate curveC
      simpa [adjC_eval, curveC_eval] using hmap.symm
    have hadj_x : (covNumPoly p n).adjugate.map φ = (n : ℝ) ^ (2 * (p - 1)) • adjC_eval := by
      have hmap := φ.map_adjugate (covNumPoly p n)
      change (covNumPoly p n).adjugate.map φ = ((covNumPoly p n).map φ).adjugate at hmap
      rw [hmap, hcov_x, adjugate_smul_of_det_ne_zero (by omega) (pow_ne_zero 2 hn_ne) hC0_det,
        ← pow_mul]
    have hxc_fn (i : Fin n) : (fun r ↦ φ (xcPoly p n i r)) = (n : ℝ) • x i := by
      ext r; exact hxc_x i r
    have htobi_x : (tobiNumPoly p n).map φ =
        (∑ i : Fin n, ∑ j : Fin n,
          ((dotProduct (fun r ↦ φ (xcPoly p n i r))
            (((covNumPoly p n).adjugate.map φ) *ᵥ (fun r ↦ φ (xcPoly p n j r)))) ^ 2) •
          Matrix.vecMulVec (fun r ↦ φ (xcPoly p n i r)) (fun r ↦ φ (xcPoly p n j r))) *
        ((covNumPoly p n).adjugate.map φ) := by
      rw [tobiNumPoly_def, ← φ.mapMatrix_apply, map_mul, φ.mapMatrix_apply, φ.mapMatrix_apply]
      congr 1; ext a b
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Matrix.map_apply]
    have hN0_ev : N0 =
        (∑ i : Fin n, ∑ j : Fin n,
          ((dotProduct (x i) (adjC_eval *ᵥ x j)) ^ 2) • Matrix.vecMulVec (x i) (x j)) *
        adjC_eval := by
      dsimp only [N0, N]
      rw [tobiCurveMat_def, ← Polynomial.coe_evalRingHom t0,
        ← (Polynomial.evalRingHom t0).mapMatrix_apply, map_mul,
        (Polynomial.evalRingHom t0).mapMatrix_apply, (Polynomial.evalRingHom t0).mapMatrix_apply]
      rw [Polynomial.coe_evalRingHom, ← hadjC_eval]
      congr 1; ext a b
      rw [← Polynomial.coe_evalRingHom]
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hx_ev (k : Fin n) (r : Fin p) :
          (Polynomial.evalRingHom t0) (curveVec p n k r) = x k r := rfl
      have hadj_ev (r s : Fin p) :
          (Polynomial.evalRingHom t0)
            ((∑ a : Fin n, Matrix.vecMulVec (curveVec p n a) (curveVec p n a)).adjugate r s) =
            adjC_eval r s := by
        rw [hadjC_eval, Matrix.map_apply, Polynomial.coe_evalRingHom]
      simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hx_ev, hadj_ev]
    have hexp1 : 2 * (p - 1) + 2 = 2 * p := by omega
    have hexp2 : 2 * (2 * p) + 2 + 2 * (p - 1) = 6 * p := by omega
    have hterm (i j : Fin n) :
        ((dotProduct ((n : ℝ) • x i)
            (((n : ℝ) ^ (2 * (p - 1)) • adjC_eval) *ᵥ ((n : ℝ) • x j))) ^ 2) •
          Matrix.vecMulVec ((n : ℝ) • x i) ((n : ℝ) • x j) =
        ((n : ℝ) ^ (4 * p + 2) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)) ^ 2) •
          Matrix.vecMulVec (x i) (x j) := by
      have hdot : dotProduct ((n : ℝ) • x i)
            (((n : ℝ) ^ (2 * (p - 1)) • adjC_eval) *ᵥ ((n : ℝ) • x j)) =
          (n : ℝ) ^ (2 * p) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)) := by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        calc (n : ℝ) * ((n : ℝ) ^ (2 * (p - 1)) * (n : ℝ) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)))
            = ((n : ℝ) ^ (2 * (p - 1)) * (n : ℝ) ^ 2) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)) := by ring
          _ = (n : ℝ) ^ (2 * (p - 1) + 2) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)) := by rw [← pow_add]
          _ = (n : ℝ) ^ (2 * p) * (x i ⬝ᵥ (adjC_eval *ᵥ x j)) := by rw [hexp1]
      rw [hdot, mul_pow, ← pow_mul, show 2 * p * 2 = 4 * p by ring]
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    rw [htobi_x, hadj_x]
    simp_rw [hxc_fn, hterm, mul_smul, ← Finset.smul_sum]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
      show 4 * p + 2 + 2 * (p - 1) = 6 * p by omega, ← hN0_ev]
  refine ⟨x, ?_⟩
  rw [hT_eq]
  exact (separable_charpoly_smul_iff (by omega)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn_pos.ne')) N0).mpr hN0_sep

end EigenvaluePerturbation

/-! ### 4. Main Theorems: Almost-Sure Separability and Simple Leading Eigenvector -/

section MainTheorems

/-- **Almost-sure simple spectrum of sample TOBI**: under any i.i.d. two-component Gaussian
location mixture with $S > 0$, whenever $p = 0$, $p = 1 \wedge n \ge 2$, or $p \ge 2 \wedge
n \ge p + 2$, the characteristic polynomial of $\hat{\mathbf{T}}(\hat{\mathbf{x}}_w)$ is
almost surely separable. -/
theorem ae_separable_charpoly_sampleTobiMatrix {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hdim : p = 0 ∨ (p = 1 ∧ 2 ≤ n) ∨ (2 ≤ p ∧ p + 2 ≤ n))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    ∀ᵐ ω ∂P,
      (sampleTobiMatrix (whitenSample (fun i : Fin n ↦ X i.1 ω))).charpoly.Separable := by
  rcases hdim with rfl | ⟨rfl, hn⟩ | ⟨hp, hpn⟩
  · refine ae_of_all P fun ω ↦ ?_
    rw [Matrix.charpoly_isEmpty]
    exact Polynomial.separable_one
  · refine ae_of_all P fun ω ↦ ?_
    let M := sampleTobiMatrix (whitenSample (fun i : Fin n ↦ X i.1 ω))
    have hM : M.charpoly = Polynomial.X - Polynomial.C (M 0 0) := by
      have hdiag : M = Matrix.diagonal (fun _ ↦ M 0 0) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hdiag, Matrix.charpoly_diagonal]; simp
    rw [hM]; exact Polynomial.separable_X_sub_C
  · have hn_cov : p = 0 ∨ p + 1 ≤ n := Or.inr (by omega)
    have hCov_ae := sampleCovMatrix_posDef_ae hα₁ hα₂ hsum μ₁ μ₂ hS hn_cov hX
    obtain ⟨x0, hx0_sep⟩ := exists_curve_eval_separable hp hpn
    let P_discr : MvPolynomial (Fin n × Fin p) ℝ := (tobiNumPoly p n).charpoly.discr
    have hP_ne : P_discr ≠ 0 := by
      have hev0 : MvPolynomial.eval (Function.uncurry x0) P_discr ≠ 0 := by
        dsimp only [P_discr]
        have hmap_cp :
            ((tobiNumPoly p n).charpoly).map (MvPolynomial.eval (Function.uncurry x0)) =
              ((tobiNumPoly p n).map (MvPolynomial.eval (Function.uncurry x0))).charpoly :=
          (Matrix.charpoly_map (tobiNumPoly p n) (MvPolynomial.eval (Function.uncurry x0))).symm
        rw [← (Matrix.charpoly_monic _).discr_map, hmap_cp]
        exact (Matrix.charpoly_monic _).discr_ne_zero_iff.mpr hx0_sep
      intro h0
      exact hev0 (by rw [h0, map_zero])
    filter_upwards [hCov_ae, ae_eval_ne_zero_iid hS hX hP_ne] with ω hC hdiscr
    obtain ⟨c, hc_pos, hchar⟩ := eval_tobiNumPoly (by omega) (by omega)
      (fun i : Fin n ↦ X i.1 ω) hC
    set φ := MvPolynomial.eval (Function.uncurry fun (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r)
    have hmap_cp : ((tobiNumPoly p n).charpoly).map φ = ((tobiNumPoly p n).map φ).charpoly :=
      (Matrix.charpoly_map (tobiNumPoly p n) φ).symm
    have hsep_num : ((tobiNumPoly p n).map φ).charpoly.Separable := by
      rw [← (Matrix.charpoly_monic _).discr_ne_zero_iff, ← hmap_cp,
        (Matrix.charpoly_monic _).discr_map φ]
      exact hdiscr
    rw [hchar] at hsep_num
    exact separable_of_charpoly_smul (by omega) hc_pos.ne' hsep_num

/-- **Almost-sure simple leading eigenvector of sample TOBI**: under any i.i.d. two-component
Gaussian location mixture with $S > 0$, whenever $p = 0$, $p = 1 \wedge n \ge 2$, or
$p \ge 2 \wedge n \ge p + 2$, $\hat{\mathbf{T}}(\hat{\mathbf{x}}_w)$ almost surely has a unique
leading unit eigenvector up to sign. -/
theorem ae_hasSimpleLeadingEigenvector_sampleTobiMatrix {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hdim : p = 0 ∨ (p = 1 ∧ 2 ≤ n) ∨ (2 ≤ p ∧ p + 2 ≤ n))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    ∀ᵐ ω ∂P,
      HasSimpleLeadingEigenvector (sampleTobiMatrix (whitenSample (fun i : Fin n ↦ X i.1 ω))) := by
  filter_upwards [ae_separable_charpoly_sampleTobiMatrix hα₁ hα₂ hsum μ₁ μ₂ hS hdim hX]
    with ω hsep
  exact hasSimpleLeadingEigenvector_of_separable_charpoly
    (isSymm_sampleTobiMatrix _) hsep

end MainTheorems

end Papers.arxiv_2508_02412
