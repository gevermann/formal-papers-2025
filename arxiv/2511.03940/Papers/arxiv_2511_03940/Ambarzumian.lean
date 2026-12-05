module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.PartialFermiSeparability
import PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Ambarzumian-Type Rigidity and Liu's Separability Theorem (`arXiv:2511.03940`)

This module formalizes the Ambarzumian-type theorem (lines 626–645 of `cly-Fermi-final.tex`),
its zero-potential corollary (lines 646–648), and Part I of Liu's theorem
(`Theorem \ref{theoliucpam}` (I), lines 115–121 & 487–491) from Jifeng Chu, Kang Lyu, and
Chuan-Fu Yang, *Weak separability and partial Fermi isospectrality of discrete periodic Schrödinger
operators* (`arXiv:2511.03940v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

variable {d : ℕ} {q : Fin d → ℕ}

private lemma eq_of_infinite_exp_real_eval_eq (P Q : Polynomial ℂ)
    (h : ∀ r : ℝ, P.eval ((Real.exp r : ℝ) : ℂ) = Q.eval ((Real.exp r : ℝ) : ℂ)) :
    P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_range_of_injective
      (Complex.ofReal_injective.comp Real.exp_injective)).mono
        (by rintro _ ⟨r, rfl⟩; exact h r))

private lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

private lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]

private lemma shiftFundDomEquiv_apply (hq : ∀ j, 0 < q j) (l n : FundDom q) :
    shiftFundDomEquiv hq l n = intToFundDom hq (fundDomToInt n + fundDomToInt l) := by
  ext j; simp only [shiftFundDomEquiv_apply_val, intToFundDom_apply, Pi.add_apply,
    fundDomToInt_apply]
  rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]

private def liftThreeCoord (s t u : Fin d) (z₃ : Fin 3 → ℂ) : Fin d → ℂ :=
  fun j ↦ if j = s then z₃ 0 else if j = t then z₃ 1 else if j = u then z₃ 2 else 0

private lemma alpha_liftThreeCoord_zero_one_z {S : Finset (Fin d)} {s t u : Fin d}
    (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (z : ℂ) (m : FundDom q) :
    alpha q S (liftThreeCoord s t u ![0, 1, z]) m =
      rho q t (m t : ℕ) + rho q u (m u : ℕ) * z := by
  simp only [alpha_apply, liftThreeCoord, mul_ite, mul_zero]
  rw [← Finset.add_sum_erase S _ hs,
    ← Finset.add_sum_erase (S.erase s) _ (Finset.mem_erase.mpr ⟨hst.symm, ht⟩),
    ← Finset.add_sum_erase ((S.erase s).erase t) _
      (Finset.mem_erase.mpr ⟨htu.symm, Finset.mem_erase.mpr ⟨hsu.symm, hu⟩⟩)]
  simp only [↓reduceIte, hst.symm, hsu.symm, htu.symm, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  have hrest : (∑ j ∈ ((S.erase s).erase t).erase u,
      if j = s then rho q j (m j : ℕ) * 0 else if j = t then rho q j (m j : ℕ) * 1
      else if j = u then rho q j (m j : ℕ) * z else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjs : j ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      simp [hjs, hjt, hju]
  rw [hrest]; ring

private noncomputable def twoCoordShiftPoly (q : Fin d → ℕ) (t u : Fin d) (m : FundDom q) :
    Polynomial ℂ :=
  C (rho q t (m t : ℕ) - rho q u (m u : ℕ)) + C (rho q u (m u : ℕ)) * X

private lemma eval_twoCoordShiftPoly (q : Fin d → ℕ) (t u : Fin d) (m : FundDom q) (x : ℂ) :
    (twoCoordShiftPoly q t u m).eval x = rho q t (m t : ℕ) + rho q u (m u : ℕ) * (-1 + x) := by
  simp only [twoCoordShiftPoly, eval_add, eval_mul, eval_C, eval_X]; ring

private lemma natDegree_prod_twoCoordShiftPoly_le (q : Fin d → ℕ) (t u : Fin d)
    (M : Finset (FundDom q)) :
    (∏ m ∈ M, twoCoordShiftPoly q t u m).natDegree ≤ M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert m M hm ih =>
      rw [Finset.prod_insert hm, Finset.card_insert_of_notMem hm]
      exact (Polynomial.natDegree_mul_le).trans (by
        have h1 : (twoCoordShiftPoly q t u m).natDegree ≤ 1 := by
          dsimp [twoCoordShiftPoly]; compute_degree!
        omega)

private lemma coeff_prod_twoCoordShiftPoly_eq_zero_of_lt (q : Fin d → ℕ) (t u : Fin d)
    (M : Finset (FundDom q)) {r : ℕ}
    (hr : r < (M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card) :
    (∏ m ∈ M, twoCoordShiftPoly q t u m).coeff r = 0 := by
  classical
  induction M using Finset.induction_on generalizing r with
  | empty => simp at hr
  | @insert m M hm ih =>
      rw [Finset.prod_insert hm]
      rw [Finset.filter_insert] at hr
      split_ifs at hr with h0
      · rw [Finset.card_insert_of_notMem (by simp [hm])] at hr
        have hmt : (m t : ℕ) = 0 := h0.1
        have hmu : (m u : ℕ) = 0 := h0.2
        have hlin : twoCoordShiftPoly q t u m = X := by
          simp [twoCoordShiftPoly, hmt, hmu]
        rw [hlin]
        cases r with
        | zero => simp
        | succ r => rw [coeff_X_mul]; exact ih (by omega)
      · rw [show twoCoordShiftPoly q t u m =
            C (rho q t (m t : ℕ) - rho q u (m u : ℕ)) + C (rho q u (m u : ℕ)) * X from rfl,
          add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, ih hr, mul_zero, zero_add]
        cases r with
        | zero => simp
        | succ r => rw [coeff_X_mul, ih (by omega), mul_zero]

private lemma coeff_prod_twoCoordShiftPoly_eq (q : Fin d → ℕ) (t u : Fin d)
    (M : Finset (FundDom q)) :
    (∏ m ∈ M, twoCoordShiftPoly q t u m).coeff
        ((M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card) =
      ∏ m ∈ M \ M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0),
        (rho q t (m t : ℕ) - rho q u (m u : ℕ)) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert m M hm ih =>
      rw [Finset.prod_insert hm]
      have hfilt : (insert m M).filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0) =
          if (m t : ℕ) = 0 ∧ (m u : ℕ) = 0 then
            insert m (M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0))
          else M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0) :=
        Finset.filter_insert _ _ _
      split_ifs at hfilt with h0
      · have hcard : ((insert m M).filter
            (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card =
            (M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem (by simp [hm])]
        have hlin : twoCoordShiftPoly q t u m = X := by
          simp [twoCoordShiftPoly, h0.1, h0.2]
        rw [hcard, hlin, coeff_X_mul, ih]
        congr 1; ext x
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨Finset.mem_insert.mpr (Or.inr hx1),
            fun ⟨_, hx3⟩ ↦ hx2 ⟨hx1, hx3⟩⟩,
          fun ⟨hx1, hx2⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hx1 with rfl | hx1
        · exact False.elim (hx2 ⟨Finset.mem_insert_self _ _, h0⟩)
        · exact ⟨hx1, fun ⟨_, hx3⟩ ↦ hx2 ⟨Finset.mem_insert.mpr (Or.inr hx1), hx3⟩⟩
      · have hcard : ((insert m M).filter
            (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card =
            (M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)).card := by
          rw [hfilt]
        have hsdiff : insert m M \ M.filter (fun x : FundDom q ↦ (x t : ℕ) = 0 ∧ (x u : ℕ) = 0) =
            insert m (M \ M.filter (fun x : FundDom q ↦ (x t : ℕ) = 0 ∧ (x u : ℕ) = 0)) := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
          refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases hx1 with rfl | hx1
            · exact Or.inl rfl
            · exact Or.inr ⟨hx1, hx2⟩
          · rcases hx with rfl | ⟨hx1, hx2⟩
            · exact ⟨Or.inl rfl, fun ⟨_, h⟩ ↦ h0 h⟩
            · exact ⟨Or.inr hx1, hx2⟩
        rw [hcard, hfilt, hsdiff, Finset.prod_insert (by simp [hm])]
        rw [show twoCoordShiftPoly q t u m =
            C (rho q t (m t : ℕ) - rho q u (m u : ℕ)) + C (rho q u (m u : ℕ)) * X from rfl,
          add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, ih]
        rcases hrc : (M.filter (fun x : FundDom q ↦ (x t : ℕ) = 0 ∧ (x u : ℕ) = 0)).card with _ | r
        · simp
        · rw [coeff_X_mul, coeff_prod_twoCoordShiftPoly_eq_zero_of_lt q t u M (r := r) (by omega),
            mul_zero, add_zero]

private lemma rho_nat_eq_one_iff_zero {hq : ∀ j, 0 < q j} (t : Fin d) (m : FundDom q) :
    rho q t (m t : ℕ) = 1 ↔ (m t : ℕ) = 0 := by
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [rho_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq0 : ((q t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq t).ne'
  have hmul : (2 * ↑Real.pi * Complex.I) * ((m t : ℕ) : ℂ) =
      (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * ((q t : ℕ) : ℂ)) := by
    have := congrArg (· * ((q t : ℕ) : ℂ)) hk
    field_simp [hq0] at this
    linear_combination (2 * ↑Real.pi * Complex.I) * this
  have hcast : (((m t : ℕ) : ℤ) : ℂ) = ((k * ((q t : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; exact mul_left_cancel₀ hpi hmul
  have hint : ((m t : ℕ) : ℤ) = k * ((q t : ℕ) : ℤ) := Int.cast_injective hcast
  have h0le : (0 : ℤ) ≤ ((m t : ℕ) : ℤ) := Int.natCast_nonneg _
  have hlt : ((m t : ℕ) : ℤ) < ((q t : ℕ) : ℤ) := Int.ofNat_lt.mpr (m t).isLt
  have hqt : (0 : ℤ) < ((q t : ℕ) : ℤ) := Int.ofNat_lt.mpr (hq t)
  rcases le_or_gt k 0 with hk0 | hk1
  · nlinarith
  · nlinarith

private lemma rho_nat_pow_period_eq_one {hq : ∀ j, 0 < q j} (t : Fin d) (m : FundDom q) :
    (rho q t (m t : ℕ)) ^ q t = 1 := by
  have hq0 : ((q t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq t).ne'
  rw [rho_def, ← Complex.exp_nat_mul]
  have hmul : ((q t : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((m t : ℕ) : ℤ) / ↑(q t)) =
      ((m t : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp [hq0]
  rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma rho_sub_rho_eq_zero_iff {hq : ∀ j, 0 < q j}
    {t u : Fin d} (hcop : Nat.Coprime (q t) (q u)) (m : FundDom q) :
    rho q t (m t : ℕ) - rho q u (m u : ℕ) = 0 ↔ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0 := by
  refine ⟨fun hsub ↦ ?_, fun ⟨ht0, hu0⟩ ↦ by simp [ht0, hu0]⟩
  have heq : rho q t (m t : ℕ) = rho q u (m u : ℕ) := sub_eq_zero.mp hsub
  have hpow_t : (rho q t (m t : ℕ)) ^ q t = 1 := rho_nat_pow_period_eq_one (hq := hq) t m
  have hpow_u : (rho q t (m t : ℕ)) ^ q u = 1 :=
    heq ▸ rho_nat_pow_period_eq_one (hq := hq) u m
  have h1 : rho q t (m t : ℕ) = 1 :=
    rootsOfUnity.eq_one_of_pow_eq_one_of_coprime hpow_t hpow_u hcop
  have h2 : rho q u (m u : ℕ) = 1 := heq.symm.trans h1
  exact ⟨(rho_nat_eq_one_iff_zero (hq := hq) t m).mp h1,
    (rho_nat_eq_one_iff_zero (hq := hq) u m).mp h2⟩

/-- Ambarzumian-type theorem (lines 626–645 of `cly-Fermi-final.tex`): if `V₀` is a real
`Γ`-periodic potential on `ℤ^d` (`d ≥ 3`) that is generalized partially Fermi isospectral to a
constant potential `Y₀ ∈ ℝ` on some `S = S(s, t)` with `s, t ∈ S` and `#S ≥ 3` for every pair
`1 ≤ s < t ≤ d`, then `V₀` is constant with `V₀ ≡ [V₀] = Y₀ + λ₁(s, t) - λ₂(s, t)`. -/
theorem isConst_of_isGenPartialFermiIsospectral_const
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {V₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀) (Y₀ : ℝ)
    (hpair : ∀ s t : Fin d, s < t →
      ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
        IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ (Y₀ : ℂ))
          S lam1 lam2) :
    (∀ n : Fin d → ℤ, (V₀ n : ℂ) = latticeAvg q (fun m ↦ (V₀ m : ℂ))) ∧
    (∀ (s t : Fin d), s < t → ∀ (lam1 lam2 : ℂ) (S : Finset (Fin d)),
      s ∈ S → t ∈ S → 3 ≤ S.card →
      IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ (Y₀ : ℂ)) S lam1 lam2 →
      latticeAvg q (fun m ↦ (V₀ m : ℂ)) = (Y₀ : ℂ) + lam1 - lam2) := by
  have havg_eq : ∀ (s t : Fin d), s < t → ∀ (lam1 lam2 : ℂ) (S : Finset (Fin d)),
      s ∈ S → t ∈ S → 3 ≤ S.card →
      IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ (Y₀ : ℂ)) S lam1 lam2 →
      latticeAvg q (fun m ↦ (V₀ m : ℂ)) = (Y₀ : ℂ) + lam1 - lam2 := by
    intro s t _ lam1 lam2 S _ _ hS3 hiso
    have h := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop (by omega) hiso
    rw [latticeAvg_const hq] at h; linear_combination h
  refine ⟨?_, havg_eq⟩
  have hY_per : IsLatticePeriodic q (fun _ : Fin d → ℤ ↦ Y₀) :=
    (isLatticePeriodic_def q _).mpr fun _ _ ↦ rfl
  have hY_sep : IsBlockSeparable (b := fun _ : Fin d ↦ 1) (by simp)
      (fun _ : Fin d → ℤ ↦ (Y₀ : ℂ)) := by
    rw [isBlockSeparable_ones_iff_sum_univ]
    refine ⟨fun j _ ↦ if (j : ℕ) = 0 then (Y₀ : ℂ) else 0, fun _ ↦ ?_⟩
    have hj0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hj0]
    simp [Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((Finset.mem_erase.mp hx).1 (Fin.ext h)))]
  have hV_sep : IsBlockSeparable (b := fun _ : Fin d ↦ 1) (by simp)
      (fun n ↦ (V₀ n : ℂ)) := by
    refine isCompleteSeparable_of_isGenPartialFermiIsospectral hq hq_cop hd hY_per hV hY_sep ?_
    intro s t hst
    obtain ⟨lam1, lam2, S, hs, ht, hS3, hiso⟩ := hpair s t hst
    rw [isGenPartialFermiIsospectral_def] at hiso
    refine ⟨lam2, lam1, S, hs, ht, hS3, ?_⟩
    rw [isGenPartialFermiIsospectral_def]
    exact ⟨hiso.1, hiso.2.choose, fun k hk ↦ (hiso.2.choose_spec k hk).symm⟩
  have hbi_ones : ∀ (hb : ∑ _ : Fin d, (1 : ℕ) = d) (j : Fin d) (k : Fin 1),
      blockIndex hb j k = j := by
    intro hb j k; ext
    rw [blockIndex_apply, Fin.eq_zero k, Fin.val_zero, add_zero, blockStart_def]
    have hfilt : Finset.univ.filter (· < j) = Finset.Iio j := by ext x; simp
    simp [hfilt]
  have hdft_zero : ∀ l : FundDom q, l ≠ zeroFundDom hq →
      dftCoeff q (fun m ↦ (V₀ m : ℂ)) (fundDomToInt l) = 0 := by
    intro l hl
    obtain ⟨s, hs_ne⟩ : ∃ s : Fin d, (l s : ℕ) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hl (funext fun j ↦ Fin.ext (by simpa using hall j))
    by_cases htwo : ∃ t : Fin d, t ≠ s ∧ (l t : ℕ) ≠ 0
    · obtain ⟨t, hts, ht_ne⟩ := htwo
      have hpair_sep := (isBlockSeparable_iff_pairwise_isPairSeparable hq (by simp)
        (by omega : 2 ≤ d) hV.ofReal).mp hV_sep
      rcases lt_or_gt_of_ne hts with hlt | hgt
      · have hst := hpair_sep t s hlt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
        rw [hbi_ones, hbi_ones] at hst
        exact (isPairSeparable_iff_dftCoeff_eq_zero hq hV.ofReal).mp hst l ht_ne hs_ne
      · have hst := hpair_sep s t hgt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
        rw [hbi_ones, hbi_ones] at hst
        exact (isPairSeparable_iff_dftCoeff_eq_zero hq hV.ofReal).mp hst l hs_ne ht_ne
    · push Not at htwo
      let t : Fin d := if (s : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hst : s ≠ t := by
        intro h; have hv := congrArg Fin.val h; dsimp [t] at hv
        split_ifs at hv with hs0
        · rw [hs0] at hv; exact Nat.zero_ne_add_one 0 hv
        · exact hs0 hv
      obtain ⟨lam1, lam2, S, hsS, htS, hS3, hiso⟩ :
          ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
            IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ (Y₀ : ℂ))
              S lam1 lam2 := by
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · exact hpair s t hlt
        · obtain ⟨lam1, lam2, S, htS, hsS, hS3, hiso⟩ := hpair t s hgt
          exact ⟨lam1, lam2, S, hsS, htS, hS3, hiso⟩
      have hsub_ne : (S \ {s, t}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hinter : ({s, t} ∩ S).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_insert_le s {t})
        omega
      obtain ⟨u, hu_mem⟩ := hsub_ne
      rcases Finset.mem_sdiff.mp hu_mem with ⟨huS, hu_not⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
      have hsu : s ≠ u := Ne.symm hu_not.1; have htu : t ≠ u := Ne.symm hu_not.2
      have hcop_tu : Nat.Coprime (q t) (q u) := hq_cop htu
      let Z_tu : Finset (FundDom q) :=
        Finset.univ.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0)
      have h0_in_Z : zeroFundDom hq ∈ Z_tu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      have hl_in_Z : l ∈ Z_tu := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, htwo t (Ne.symm hst), htwo u (Ne.symm hsu)⟩
      have hK2 : 2 ≤ Z_tu.card := by
        have hsub : ({zeroFundDom hq, l} : Finset (FundDom q)) ⊆ Z_tu := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub; rwa [Finset.card_pair hl.symm] at h2
      have hpoly_all :=
        fourier_sq_poly_eq_of_isGenPartialFermiIsospectral hq hq_cop (by omega) hiso
      have hpoly_x :
          (∑ n : FundDom q, ∑ l' : FundDom q,
            C (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l')) : ℂ) *
              ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l' n),
                twoCoordShiftPoly q t u m) =
          (∑ n : FundDom q, ∑ l' : FundDom q,
            C (Complex.normSq (dftCoeff q (fun _ ↦ (Y₀ : ℂ) - lam2) (fundDomToInt l')) : ℂ) *
              ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l' n),
                twoCoordShiftPoly q t u m) :=
        eq_of_infinite_exp_real_eval_eq _ _ fun r ↦ by
          simp only [eval_sum_eq, eval_mul, eval_C, eval_prod, eval_twoCoordShiftPoly]
          have h := hpoly_all (liftThreeCoord s t u ![0, 1, -1 + ((Real.exp r : ℝ) : ℂ)])
          simp_rw [← alpha_apply, ← shiftFundDomEquiv_apply,
            alpha_liftThreeCoord_zero_one_z hsS htS huS hst hsu htu] at h
          exact h
      have hcoeff_x := congrArg (fun P : Polynomial ℂ ↦ P.coeff (Z_tu.card - 2)) hpoly_x
      simp only [coeff_sum_eq, coeff_C_mul] at hcoeff_x
      have hterm : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ) (n l' : FundDom q),
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l' n),
              twoCoordShiftPoly q t u m).coeff (Z_tu.card - 2) =
          if n ∈ Z_tu ∧ l' ∈ Z_tu.erase (zeroFundDom hq) then
            (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) *
              (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ)
          else 0 := by
        intro W₀ lam n l'
        let M := (Finset.univ.erase n).erase (shiftFundDomEquiv hq l' n)
        have hinter_eq : M ∩ Z_tu = (Z_tu.erase n).erase (shiftFundDomEquiv hq l' n) := by
          ext m; simp [M, and_left_comm]
        split_ifs with hcond
        · obtain ⟨hnZ, hl'Z⟩ := hcond
          have hl'0 : l' ≠ zeroFundDom hq := (Finset.mem_erase.mp hl'Z).1
          have hns := (Finset.mem_filter.mp hnZ).2
          have hl's := (Finset.mem_filter.mp (Finset.mem_erase.mp hl'Z).2).2
          have hn'_ne : shiftFundDomEquiv hq l' n ≠ n :=
            fun h ↦ hl'0 ((shiftFundDomEquiv_eq_self_iff hq l' n).mp h)
          have hn'_Z : shiftFundDomEquiv hq l' n ∈ Z_tu := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by rw [shiftFundDomEquiv_apply_val]; simp [hns.1, hl's.1],
             by rw [shiftFundDomEquiv_apply_val]; simp [hns.2, hl's.2]⟩⟩
          have hcard : (M ∩ Z_tu).card = Z_tu.card - 2 := by
            rw [hinter_eq, Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨hn'_ne, hn'_Z⟩), Finset.card_erase_of_mem hnZ]; omega
          have hsdiff : M \ Z_tu = Finset.univ \ Z_tu := by
            ext m; simp only [M, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun h1 ↦ h (h1 ▸ hn'_Z), fun h2 ↦ h (h2 ▸ hnZ)⟩, h⟩⟩
          have hfilt_M : M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0) =
              M ∩ Z_tu := by
            ext m; simp [Z_tu, Finset.mem_inter, Finset.mem_filter]
          have hc := coeff_prod_twoCoordShiftPoly_eq q t u M
          rw [hfilt_M, Finset.sdiff_inter_self_left, hcard, hsdiff] at hc; rw [hc, mul_comm]
        · have hge : Z_tu.card - 1 ≤ (M ∩ Z_tu).card := by
            rw [hinter_eq]; by_cases hnZ : n ∈ Z_tu
            · by_cases hn'_in : shiftFundDomEquiv hq l' n ∈ Z_tu.erase n
              · exfalso; apply hcond; refine ⟨hnZ, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
                · exact fun hl'0 ↦ (Finset.mem_erase.mp hn'_in).1
                    ((shiftFundDomEquiv_eq_self_iff hq l' n).mpr hl'0)
                · have hns := (Finset.mem_filter.mp hnZ).2
                  have hn's := (Finset.mem_filter.mp (Finset.mem_erase.mp hn'_in).2).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ⟨(shiftFundDomEquiv_coord_eq_iff hq l' n t).mp ((hn's.1).trans (hns.1).symm),
                     (shiftFundDomEquiv_coord_eq_iff hq l' n u).mp ((hn's.2).trans (hns.2).symm)⟩⟩
              · rw [Finset.erase_eq_of_notMem hn'_in, Finset.card_erase_of_mem hnZ]
            · rw [Finset.erase_eq_of_notMem hnZ]; by_cases hn'_Z : shiftFundDomEquiv hq l' n ∈ Z_tu
              · rw [Finset.card_erase_of_mem hn'_Z]
              · rw [Finset.erase_eq_of_notMem hn'_Z]; omega
          have hfilt_M : M.filter (fun m : FundDom q ↦ (m t : ℕ) = 0 ∧ (m u : ℕ) = 0) =
              M ∩ Z_tu := by
            ext m; simp [Z_tu, Finset.mem_inter, Finset.mem_filter]
          rw [coeff_prod_twoCoordShiftPoly_eq_zero_of_lt q t u M (r := Z_tu.card - 2) (by
            rw [hfilt_M]; omega), mul_zero]
      simp_rw [hterm] at hcoeff_x
      have hrearr : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
          (∑ n : FundDom q, ∑ l' : FundDom q,
            if n ∈ Z_tu ∧ l' ∈ Z_tu.erase (zeroFundDom hq) then
              (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ)
            else 0) =
          (Z_tu.card : ℂ) *
            (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) *
            ∑ l' ∈ Z_tu.erase (zeroFundDom hq),
              (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ) := by
        intro W₀ lam; rw [Finset.sum_comm]
        have hinner : ∀ l' : FundDom q,
            (∑ n : FundDom q, if n ∈ Z_tu ∧ l' ∈ Z_tu.erase (zeroFundDom hq) then
              (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ)
            else 0) =
            if l' ∈ Z_tu.erase (zeroFundDom hq) then
              (Z_tu.card : ℂ) *
                (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) *
                (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l')) : ℂ)
            else 0 := by
          intro l'; split_ifs with hl'
          · simp only [hl', and_true, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
          · simp [hl']
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.mul_sum]
      rw [hrearr V₀ lam1, hrearr (fun _ ↦ Y₀) lam2] at hcoeff_x
      have hK0 : (Z_tu.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hC0 : (∏ m ∈ Finset.univ \ Z_tu, (rho q t (m t : ℕ) - rho q u (m u : ℕ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (rho_sub_rho_eq_zero_iff (hq := hq) hcop_tu m).mp h0⟩)
      have hsum_eq := mul_left_cancel₀ (mul_ne_zero hK0 hC0) hcoeff_x
      have hY_sum_zero :
          (∑ l' ∈ Z_tu.erase (zeroFundDom hq),
            (Complex.normSq (dftCoeff q (fun _ : Fin d → ℤ ↦ (Y₀ : ℂ) - lam2)
              (fundDomToInt l')) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun l' hl' ↦ by
          have hl'0 : l' ≠ zeroFundDom hq := (Finset.mem_erase.mp hl').1
          rw [dftCoeff_const_fundDom hq, ite_eq_right_iff.mpr (fun h ↦ absurd h hl'0)]; simp
      rw [hY_sum_zero] at hsum_eq
      have hV_real_zero :
          ∑ l' ∈ Z_tu.erase (zeroFundDom hq),
            Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l')) = 0 :=
        Complex.ofReal_injective (by simpa using hsum_eq)
      have hl_term_zero :
          Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ Complex.normSq_nonneg _).mp hV_real_zero l
          (Finset.mem_erase.mpr ⟨hl, hl_in_Z⟩)
      have hdft_sub_zero :
          dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l) = 0 :=
        Complex.normSq_eq_zero.mp hl_term_zero
      rwa [dftCoeff_sub_const_eq_of_ne_zero hq _ lam1 hl] at hdft_sub_zero
  intro n
  rw [← fourier_inversion hq hV.ofReal n,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroFundDom hq))]
  have herase_zero :
      (∑ l ∈ Finset.univ.erase (zeroFundDom hq),
        dftCoeff q (fun m ↦ (V₀ m : ℂ)) (fundDomToInt l) *
          ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ))) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [hdft_zero l (Finset.mem_erase.mp hl).1, zero_mul]
  rw [herase_zero, add_zero, fundDomToInt_zeroFundDom, dftCoeff_zero]
  have hrho1 : (∏ j : Fin d, rho q j (n j * ((zeroFundDom hq j : ℕ) : ℤ))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp
  rw [hrho1, mul_one]

/-- Zero-potential Ambarzumian corollary (lines 646–648 of `cly-Fermi-final.tex`): if `V₀` is a
real `Γ`-periodic potential on `ℤ^d` (`d ≥ 3`) that is partially Fermi isospectral to the zero
potential on some `S = S(s, t)` with `s, t ∈ S` and `#S ≥ 3` for every pair `1 ≤ s < t ≤ d`,
then `V₀ ≡ 0`. -/
theorem eq_zero_of_isPartialFermiIsospectral_zero
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {V₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀)
    (hpair : ∀ s t : Fin d, s < t →
      ∃ (lam : ℂ) (S : Finset (Fin d)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
        IsPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ 0) S lam) :
    ∀ n : Fin d → ℤ, V₀ n = 0 := by
  have hgen : ∀ s t : Fin d, s < t →
      ∃ (lam1 lam2 : ℂ) (S : Finset (Fin d)), s ∈ S ∧ t ∈ S ∧ 3 ≤ S.card ∧
        IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun _ ↦ ((0 : ℝ) : ℂ))
          S lam1 lam2 := by
    intro s t hst
    obtain ⟨lam, S, hs, ht, hS3, hiso⟩ := hpair s t hst
    exact ⟨lam, lam, S, hs, ht, hS3, by simpa [isPartialFermiIsospectral_def] using hiso⟩
  obtain ⟨hconst, havg⟩ := isConst_of_isGenPartialFermiIsospectral_const hq hq_cop hd hV 0 hgen
  let s₀ : Fin d := ⟨0, by omega⟩
  let t₀ : Fin d := ⟨1, by omega⟩
  have hst₀ : s₀ < t₀ := by simp [s₀, t₀, Fin.lt_def]
  obtain ⟨lam1, lam2, S₀, hs₀, ht₀, hS₀, hiso₀⟩ := hgen s₀ t₀ hst₀
  have havg0 := havg s₀ t₀ hst₀ lam1 lam2 S₀ hs₀ ht₀ hS₀ hiso₀
  intro n
  have hn : (V₀ n : ℂ) = 0 := by
    rw [hconst n, havg0]
    have hlam : lam1 = lam2 := by
      have hp := hpair s₀ t₀ hst₀
      obtain ⟨lam, S₁, hs₁, ht₁, hS₁, hiso₁⟩ := hp
      have h1 := havg s₀ t₀ hst₀ lam lam S₁ hs₁ ht₁ hS₁
        (by simpa [isPartialFermiIsospectral_def] using hiso₁)
      linear_combination h1 - havg0
    subst hlam; simp
  exact Complex.ofReal_eq_zero.mp hn

/-- Theorem `\ref{theoliucpam}` (I) (lines 115–121 & 487–491 of `cly-Fermi-final.tex`): if real
`Γ`-periodic potentials `V₀` and `Y₀` on `ℤ^d` (`d ≥ 3`) are Fermi isospectral and `V₀` is
`(d₁, ..., dᵣ)`-separable (`r ≥ 2`), then `Y₀` is `(d₁, ..., dᵣ)`-separable. -/
theorem liu_cpam_part1_of_theofer1
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    {V₀ Y₀ : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V₀) (hY : IsLatticePeriodic q Y₀)
    (hsep : IsBlockSeparable hb (fun n ↦ (V₀ n : ℂ)))
    (hfermi : ∃ lam : ℂ, IsFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) lam) :
    IsBlockSeparable hb (fun n ↦ (Y₀ n : ℂ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨lam, hlam⟩ := hfermi
  have hpart : IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ))
      Finset.univ lam lam := by
    rw [← isPartialFermiIsospectral_def]
    exact hlam.isPartialFermiIsospectral Finset.univ_nonempty
  exact isBlockSeparable_of_isGenPartialFermiIsospectral hq hq_cop hb hr hV hY hsep
    fun _ _ _ _ _ ↦ ⟨lam, lam, Finset.univ, Finset.mem_univ _, Finset.mem_univ _,
      by simpa using hd, hpart⟩

end Papers.arxiv_2511_03940
