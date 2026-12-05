module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2505_14947.Defs

/-!
# Crystalline Path-Sum Expansion and Local Frequency Finiteness

This module develops the algebraic path-sum Fourier expansion and local frequency finiteness
for the crystalline unitary matrix family `crystallineUnitary ℓ S k = diag(e^{i k ℓ_r}) S` from
Example 2.1 of Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`):

* `crystallineIndexSet`, `crystallineCoeff`: same-sign integer multi-indices summing to `m` and
  the corresponding path-sum Fourier coefficients;
* `trace_crystallineUnitary_zpow_mul`: exact path-sum Fourier expansion of `tr(U(k)^m A)`;
* `finite_crystalline_frequencies_le`: local finiteness of `{∑ a, ν a * ℓ a}` on `[-R, R]` when
  all `ℓ r > 0`;
* `weightedTraceDist_crystallineUnitary_eq`: distributional rewrite of `weightedTraceDist` as a
  crystalline exponential sum.

## Main declarations

* `Papers.«arxiv-2505.14947».crystallineIndexSet`
* `Papers.«arxiv-2505.14947».crystallineCoeff`
* `Papers.«arxiv-2505.14947».trace_crystallineUnitary_zpow_mul`
* `Papers.«arxiv-2505.14947».finite_crystalline_frequencies_le`
* `Papers.«arxiv-2505.14947».weightedTraceDist_crystallineUnitary_eq`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 2, Example 2.1 (lines 209–222).
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix

namespace Papers.arxiv_2505_14947

section CrystallineExpansion

/-- The finite set of same-sign integer multi-indices `ν : n → ℤ` summing to `m`. -/
def crystallineIndexSet (n : Type*) [Fintype n] [DecidableEq n] (m : ℤ) : Finset (n → ℤ) :=
  (Fintype.piFinset fun _ : n ↦ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ)).filter
    fun ν ↦ (∑ a : n, ν a = m) ∧ if 0 ≤ m then ∀ a : n, 0 ≤ ν a else ∀ a : n, ν a ≤ 0

theorem crystallineIndexSet_def (n : Type*) [Fintype n] [DecidableEq n] (m : ℤ) :
    crystallineIndexSet n m =
      (Fintype.piFinset fun _ : n ↦ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ)).filter
        fun ν ↦ (∑ a : n, ν a = m) ∧ if 0 ≤ m then ∀ a : n, 0 ≤ ν a else ∀ a : n, ν a ≤ 0 := by
  rfl

@[simp]
theorem mem_crystallineIndexSet_iff {n : Type*} [Fintype n] [DecidableEq n] {m : ℤ}
    {ν : n → ℤ} :
    ν ∈ crystallineIndexSet n m ↔
      (∑ a : n, ν a = m) ∧ if 0 ≤ m then ∀ a : n, 0 ≤ ν a else ∀ a : n, ν a ≤ 0 := by
  rw [crystallineIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hsum, hsign⟩ ↦ ⟨fun a ↦ Finset.mem_Icc.mpr ?_, hsum, hsign⟩⟩
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte] at hsign
    have ha_nn : 0 ≤ ν a := hsign a
    have ha_le : ν a ≤ ∑ b : n, ν b :=
      Finset.single_le_sum (fun b _ ↦ hsign b) (Finset.mem_univ a)
    have hm_eq : m = (m.natAbs : ℤ) := (Int.natAbs_of_nonneg hm).symm
    omega
  · have hm_lt : m < 0 := lt_of_not_ge hm
    simp only [hm, ↓reduceIte] at hsign
    have ha_np : ν a ≤ 0 := hsign a
    have hneg_le : -ν a ≤ ∑ b : n, -ν b :=
      Finset.single_le_sum (fun b _ ↦ neg_nonneg.mpr (hsign b)) (Finset.mem_univ a)
    rw [Finset.sum_neg_distrib] at hneg_le
    have hm_eq : -m = (m.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hm_lt.le).symm ▸ rfl
    omega

/-- Explicit path-sum Fourier coefficient `c(ν)` for `(crystallineUnitary ℓ S k ^ m * A).trace`
at frequency multi-index `ν : n → ℤ`. -/
def crystallineCoeff {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℂ) (m : ℤ) (ν : n → ℤ) : ℂ :=
  if 0 ≤ m then
    let p := m.toNat
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Fin (p + 1) → n ↦
          (fun a ↦ ((Finset.univ.filter fun r : Fin p ↦ σ r.castSucc = a).card : ℤ)) = ν),
      (∏ r : Fin p, S (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0)
  else
    let p := m.natAbs
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Fin (p + 1) → n ↦
          (fun a ↦ -((Finset.univ.filter fun r : Fin p ↦ σ r.succ = a).card : ℤ)) = ν),
      (∏ r : Fin p, Sᴴ (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0)

theorem crystallineCoeff_def {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℂ) (m : ℤ) (ν : n → ℤ) :
    crystallineCoeff S A m ν =
      if 0 ≤ m then
        let p := m.toNat
        ∑ σ ∈ Finset.univ.filter
            (fun σ : Fin (p + 1) → n ↦
              (fun a ↦ ((Finset.univ.filter fun r : Fin p ↦ σ r.castSucc = a).card : ℤ)) = ν),
          (∏ r : Fin p, S (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0)
      else
        let p := m.natAbs
        ∑ σ ∈ Finset.univ.filter
            (fun σ : Fin (p + 1) → n ↦
              (fun a ↦ -((Finset.univ.filter fun r : Fin p ↦ σ r.succ = a).card : ℤ)) = ν),
          (∏ r : Fin p, Sᴴ (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0) := by
  rfl

private def snocPathEquiv {n : Type*} (p : ℕ) : (Fin (p + 1) → n) × n ≃ (Fin (p + 2) → n) where
  toFun q := Fin.snoc q.1 q.2
  invFun τ := (Fin.init τ, τ (Fin.last (p + 1)))
  left_inv q := by ext i <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv τ := Fin.snoc_init_self τ

private lemma trace_pow_mul_eq_sum_paths {n : Type*} [Fintype n] [DecidableEq n]
    (M A : Matrix n n ℂ) (p : ℕ) :
    (M ^ p * A).trace =
      ∑ σ : Fin (p + 1) → n,
        (∏ r : Fin p, M (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0) := by
  induction p generalizing A with
  | zero =>
    rw [pow_zero, one_mul, Matrix.trace]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) n) _ _ fun σ ↦ ?_).symm
    simp [Fin.last_zero]
  | succ p ih =>
    rw [pow_succ, mul_assoc, ih (M * A)]
    have hsplit :
        (∑ σ : Fin (p + 1) → n,
          (∏ r : Fin p, M (σ r.castSucc) (σ r.succ)) * (M * A) (σ (Fin.last p)) (σ 0)) =
        ∑ q : (Fin (p + 1) → n) × n,
          ((∏ r : Fin p, M (q.1 r.castSucc) (q.1 r.succ)) * M (q.1 (Fin.last p)) q.2) *
            A q.2 (q.1 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit]
    refine Fintype.sum_equiv (snocPathEquiv p) _ _ fun ⟨σ, x⟩ ↦ ?_
    have hsnoc : (snocPathEquiv p) (σ, x) = Fin.snoc (α := fun _ ↦ n) σ x := rfl
    rw [hsnoc]
    have h0 : (Fin.snoc (α := fun _ ↦ n) σ x) 0 = σ 0 := by
      change (Fin.snoc (α := fun _ ↦ n) σ x) (0 : Fin (p + 1)).castSucc = σ 0
      rw [Fin.snoc_castSucc]
    have hlast : (Fin.snoc (α := fun _ ↦ n) σ x) (Fin.last (p + 1)) = x := by simp
    have hprod :
        ∏ r : Fin (p + 1),
          M ((Fin.snoc (α := fun _ ↦ n) σ x) r.castSucc)
            ((Fin.snoc (α := fun _ ↦ n) σ x) r.succ) =
          (∏ r : Fin p, M (σ r.castSucc) (σ r.succ)) * M (σ (Fin.last p)) x := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [h0, hlast, hprod]

private lemma sum_paths_fiber_exp {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ : n → ℝ) (k : ℝ) (m : ℤ) (p : ℕ) (B A : Matrix n n ℂ)
    (g : (Fin (p + 1) → n) → Fin p → n) (sgn : ℤ)
    (fν : (Fin (p + 1) → n) → (n → ℤ))
    (hfν_def : ∀ σ a,
      fν σ a = sgn * ((Finset.univ.filter fun r : Fin p ↦ g σ r = a).card : ℤ))
    (hfν_mem : ∀ σ ∈ (Finset.univ : Finset (Fin (p + 1) → n)), fν σ ∈ crystallineIndexSet n m) :
    (∑ σ : Fin (p + 1) → n,
      (∏ r : Fin p,
        B (σ r.castSucc) (σ r.succ) *
          Complex.exp ((sgn : ℂ) * Complex.I * (k : ℂ) * (ℓ (g σ r) : ℂ))) *
        A (σ (Fin.last p)) (σ 0)) =
    ∑ ν ∈ crystallineIndexSet n m,
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin (p + 1) → n ↦ fν σ = ν),
        (∏ r : Fin p, B (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0)) *
      Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ)) := by
  have hterm : ∀ σ : Fin (p + 1) → n,
      (∏ r : Fin p,
        B (σ r.castSucc) (σ r.succ) *
          Complex.exp ((sgn : ℂ) * Complex.I * (k : ℂ) * (ℓ (g σ r) : ℂ))) *
        A (σ (Fin.last p)) (σ 0) =
      ((∏ r : Fin p, B (σ r.castSucc) (σ r.succ)) * A (σ (Fin.last p)) (σ 0)) *
        Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (fν σ a : ℝ) * ℓ a : ℝ) : ℂ)) := by
    intro σ
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hfib :
        ∑ r : Fin p, (sgn : ℂ) * (ℓ (g σ r) : ℂ) =
          ∑ a : n, (fν σ a : ℂ) * (ℓ a : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin p)))
        (t := (Finset.univ : Finset n)) (g := g σ) (fun r _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hin : ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ g σ r = a),
          (sgn : ℂ) * (ℓ (g σ r) : ℂ) =
          ∑ _r ∈ Finset.univ.filter (fun r : Fin p ↦ g σ r = a), (sgn : ℂ) * (ℓ a : ℂ) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hin, Finset.sum_const, nsmul_eq_mul, hfν_def σ a]
      push_cast
      ring
    have hsum_exp :
        ∑ r : Fin p, (sgn : ℂ) * Complex.I * (k : ℂ) * (ℓ (g σ r) : ℂ) =
        Complex.I * (k : ℂ) * ((∑ a : n, (fν σ a : ℝ) * ℓ a : ℝ) : ℂ) := by
      have hpull :
          ∑ r : Fin p, (sgn : ℂ) * Complex.I * (k : ℂ) * (ℓ (g σ r) : ℂ) =
            Complex.I * (k : ℂ) * ∑ r : Fin p, (sgn : ℂ) * (ℓ (g σ r) : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hpull, hfib]
      push_cast
      rfl
    rw [hsum_exp]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to hfν_mem]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [(Finset.mem_filter.mp hσ).2]

/-- Exact algebraic path-sum Fourier expansion of `tr(U(k)^m A)` for
`U(k) = crystallineUnitary ℓ S k` (`Example 2.1` of `arXiv:2505.14947v1`). -/
theorem trace_crystallineUnitary_zpow_mul {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ : n → ℝ) {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (m : ℤ) (k : ℝ) :
    ((crystallineUnitary ℓ S k) ^ m * A).trace =
      ∑ ν ∈ crystallineIndexSet n m,
        crystallineCoeff S A m ν *
          Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ)) := by
  by_cases hm : 0 ≤ m
  · let p := m.toNat
    have hp_eq : (p : ℤ) = m := Int.toNat_of_nonneg hm
    have hzpow : crystallineUnitary ℓ S k ^ m = crystallineUnitary ℓ S k ^ p := by
      rw [← hp_eq, zpow_natCast]
    rw [hzpow, trace_pow_mul_eq_sum_paths]
    let fν : (Fin (p + 1) → n) → (n → ℤ) := fun σ a ↦
      ((Finset.univ.filter fun r : Fin p ↦ σ r.castSucc = a).card : ℤ)
    have hfν_mem : ∀ σ ∈ (Finset.univ : Finset (Fin (p + 1) → n)),
        fν σ ∈ crystallineIndexSet n m := fun σ _ ↦ by
      rw [mem_crystallineIndexSet_iff]
      refine ⟨?_, ?_⟩
      · have hcard : ∑ a : n, (Finset.univ.filter fun r : Fin p ↦ σ r.castSucc = a).card = p := by
          simpa using Finset.sum_card_fiberwise_eq_card_filter
            (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset n))
            (g := fun r : Fin p ↦ σ r.castSucc)
        have hsum : ∑ a : n, fν σ a = (p : ℤ) := by dsimp only [fν]; exact_mod_cast hcard
        exact hsum.trans hp_eq
      · simp only [hm, ↓reduceIte]
        exact fun a ↦ Int.natCast_nonneg _
    have hU_entry : ∀ u v : n, crystallineUnitary ℓ S k u v =
        S u v * Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (k : ℂ) * (ℓ u : ℂ)) := fun u v ↦ by
      rw [crystallineUnitary_def, Matrix.mul_apply,
        Finset.sum_eq_single u (fun x _ hxu ↦ by simp [crystallineDiag_apply, hxu.symm])
          (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
      simp [crystallineDiag_apply, mul_comm]
    simp_rw [hU_entry]
    rw [sum_paths_fiber_exp ℓ k m p S A (fun σ r ↦ σ r.castSucc) 1 fν
      (fun σ a ↦ by simp [fν]) hfν_mem]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [crystallineCoeff_def]
    simp only [hm, ↓reduceIte]
    rfl
  · have hm_lt : m < 0 := lt_of_not_ge hm
    let p := m.natAbs
    have hp_eq : -(p : ℤ) = m := (Int.ofNat_natAbs_of_nonpos hm_lt.le).symm ▸ neg_neg m
    have hinv : (crystallineUnitary ℓ S k)⁻¹ = (crystallineUnitary ℓ S k)ᴴ :=
      Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem
        (crystallineUnitary_mem_unitaryGroup ℓ hS k))
    have hzpow : crystallineUnitary ℓ S k ^ m = (crystallineUnitary ℓ S k)ᴴ ^ p := by
      rw [← hp_eq, Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv]
    rw [hzpow, trace_pow_mul_eq_sum_paths]
    let fν : (Fin (p + 1) → n) → (n → ℤ) := fun σ a ↦
      -((Finset.univ.filter fun r : Fin p ↦ σ r.succ = a).card : ℤ)
    have hfν_mem : ∀ σ ∈ (Finset.univ : Finset (Fin (p + 1) → n)),
        fν σ ∈ crystallineIndexSet n m := fun σ _ ↦ by
      rw [mem_crystallineIndexSet_iff]
      refine ⟨?_, ?_⟩
      · have hcard : ∑ a : n, (Finset.univ.filter fun r : Fin p ↦ σ r.succ = a).card = p := by
          simpa using Finset.sum_card_fiberwise_eq_card_filter
            (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset n))
            (g := fun r : Fin p ↦ σ r.succ)
        have hsumZ : ∑ a : n, fν σ a = -((∑ a : n,
            (Finset.univ.filter fun r : Fin p ↦ σ r.succ = a).card : ℕ) : ℤ) := by
          simp only [fν, Finset.sum_neg_distrib, Nat.cast_sum]
        rw [hsumZ, hcard, hp_eq]
      · simp only [hm, ↓reduceIte]
        exact fun a ↦ neg_nonpos.mpr (Int.natCast_nonneg _)
    have hU_entry : ∀ u v : n, (crystallineUnitary ℓ S k)ᴴ u v =
        Sᴴ u v * Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (k : ℂ) * (ℓ v : ℂ)) := fun u v ↦ by
      rw [crystallineUnitary_def, Matrix.conjTranspose_mul, Matrix.mul_apply,
        Finset.sum_eq_single v (fun x _ hxv ↦ by simp [Matrix.conjTranspose_apply,
          crystallineDiag_apply, hxv.symm]) (fun hv ↦ (hv (Finset.mem_univ v)).elim)]
      simp only [Matrix.conjTranspose_apply, crystallineDiag_apply, ↓reduceIte,
        Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; congr 1; push_cast; ring
    simp_rw [hU_entry]
    rw [sum_paths_fiber_exp ℓ k m p Sᴴ A (fun σ r ↦ σ r.succ) (-1) fν
      (fun σ a ↦ by simp [fν]) hfν_mem]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [crystallineCoeff_def]
    simp only [hm, ↓reduceIte]
    rfl

/-- Local finiteness of the crystalline frequency spectrum `{∑ a, ν a * ℓ a}` on `[-R, R]` when
every fundamental frequency `ℓ r` is strictly positive. -/
theorem finite_crystalline_frequencies_le {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r) (R : ℝ) :
    {w : ℝ | |w| ≤ R ∧ ∃ m : ℤ, ∃ ν ∈ crystallineIndexSet n m,
      w = ∑ a : n, (ν a : ℝ) * ℓ a}.Finite := by
  let B : n → ℤ := fun a ↦ Int.ceil (max R 0 / ℓ a)
  let box : Finset (n → ℤ) := Fintype.piFinset fun a : n ↦ Finset.Icc (-B a) (B a)
  refine (box.image fun ν ↦ ∑ a : n, (ν a : ℝ) * ℓ a).finite_toSet.subset ?_
  rintro w ⟨hwR, m, ν, hν, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨ν, ?_, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro a
  rw [mem_crystallineIndexSet_iff] at hν
  have habs_term : |(ν a : ℝ) * ℓ a| ≤ max R 0 := by
    by_cases hm : 0 ≤ m
    · have hsign : ∀ b : n, 0 ≤ ν b := by simpa [hm] using hν.2
      have hterm_nn : ∀ b : n, 0 ≤ (ν b : ℝ) * ℓ b := fun b ↦
        mul_nonneg (Int.cast_nonneg (hsign b)) (hℓ b).le
      have hle_sum : (ν a : ℝ) * ℓ a ≤ ∑ b : n, (ν b : ℝ) * ℓ b :=
        Finset.single_le_sum (fun b _ ↦ hterm_nn b) (Finset.mem_univ a)
      rw [abs_of_nonneg (hterm_nn a)]
      exact hle_sum.trans ((le_abs_self _).trans (hwR.trans (le_max_left R 0)))
    · have hsign : ∀ b : n, ν b ≤ 0 := by simpa [hm] using hν.2
      have hterm_np : ∀ b : n, (ν b : ℝ) * ℓ b ≤ 0 := fun b ↦
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsign b) (hℓ b).le
      have hneg_sum : -((ν a : ℝ) * ℓ a) ≤ ∑ b : n, -((ν b : ℝ) * ℓ b) :=
        Finset.single_le_sum (fun b _ ↦ neg_nonneg.mpr (hterm_np b)) (Finset.mem_univ a)
      rw [Finset.sum_neg_distrib] at hneg_sum
      rw [abs_of_nonpos (hterm_np a)]
      exact hneg_sum.trans ((neg_le_abs _).trans (hwR.trans (le_max_left R 0)))
  rw [abs_mul, abs_of_pos (hℓ a)] at habs_term
  have hle_div : |(ν a : ℝ)| ≤ (B a : ℝ) :=
    ((le_div_iff₀ (hℓ a)).mpr habs_term).trans (Int.le_ceil _)
  rw [Finset.mem_Icc]
  have habs_le := abs_le.mp hle_div
  exact ⟨by exact_mod_cast habs_le.1, by exact_mod_cast habs_le.2⟩

/-- Distributional rewrite of `weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m` as a
crystalline exponential sum. -/
theorem weightedTraceDist_crystallineUnitary_eq {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ : n → ℝ) {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (m : ℤ) :
    weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m =
      boundedFunToTemperedDist (fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet n m,
        crystallineCoeff S A m ν *
          Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ))) := by
  rw [weightedTraceDist_def]
  congr 1
  funext k
  exact trace_crystallineUnitary_zpow_mul ℓ hS A m k

end CrystallineExpansion

end Papers.arxiv_2505_14947

end

end
