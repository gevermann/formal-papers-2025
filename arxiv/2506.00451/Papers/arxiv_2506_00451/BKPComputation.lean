module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.FockDoubling
public import Papers.arxiv_2506_00451.KPCorrelators

/-!
# BKP Connected Bosonic $n$-Point Functions via KP Embedding

This module formalizes Section 3 of `Zhang_Type_B.tex` (`\label{ComputaionBKP}`, lines 427--568),
computing the connected bosonic $n$-point functions of a BKP tau-function directly from the KP
formula via the DJKM82 doubling identity, the sign-averaging operator $\mathcal{E}$, and Glauber
reduction:

1. **Free-Energy Doubling and Odd-Mode Correlators**: `oddRestrict_tauBKP`, `oddRestrict_formalLog`,
   `oddRestrict_logTauBKP`, and `nPointSeriesOdd_logTauBKP_eq_half` (both conditionally for any
   `aKP` satisfying `oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2` and unconditionally for
   `affKPOfBKP K aBKP`).
2. **Sign Evaluation and Averaging Operator $\mathcal{E}$**: defines `unitsIntToUnits` and the
   $K$-algebra automorphism `signEval`, proves `avgE_eq_sum_signEval`, `avgE_nPointSeries`, and
   `avgE_kpTwoPtCorrection`.
3. **Explicit KP Generating Series for `affKPOfBKP`**: proves `genSeriesKP_affKPOfBKP`,
   `coeff_genSeriesKP_affKPOfBKP`, and `thm_CNPFBKP_part1` (`\eqref{affKPBKP}`).
4. **Connected Bosonic $n$-Point Formula for BKP**: proves
   `nPointSeriesOdd_logTauBKP_of_oddRestrict`, `thm_CNPFBKP_part3` (`n ≥ 1`), and
   `thm_CNPFBKP_part3_two_le` (`n ≥ 2`) matching `\eqref{NPFBKPKPs}` / `\eqref{NPFBKPKP}`.
5. **Alexandrov Scaling Remark**: proves `pderiv_two_rescale_half` and
   `constantCoeff_pderiv_two_rescale_half` relating second logarithmic derivatives under
   $t_k \mapsto t_k / 2$.

## Main declarations

* `Papers.«arxiv-2506.00451».oddRestrict_logTauBKP`,
  `Papers.«arxiv-2506.00451».nPointSeriesOdd_logTauBKP_eq_half`,
  `Papers.«arxiv-2506.00451».nPointSeriesOdd_logTauBKP_eq_half_affKPOfBKP`: free-energy doubling
  and odd-mode correlator halving.
* `Papers.«arxiv-2506.00451».unitsIntToUnits`, `Papers.«arxiv-2506.00451».signEval`,
  `Papers.«arxiv-2506.00451».avgE_eq_sum_signEval`,
  `Papers.«arxiv-2506.00451».avgE_nPointSeries`,
  `Papers.«arxiv-2506.00451».avgE_kpTwoPtCorrection`: sign-averaging algebra and two-point
  correction identity.
* `Papers.«arxiv-2506.00451».genSeriesKP_affKPOfBKP`,
  `Papers.«arxiv-2506.00451».coeff_genSeriesKP_affKPOfBKP`,
  `Papers.«arxiv-2506.00451».thm_CNPFBKP_part1`: explicit KP generating series for `affKPOfBKP`.
* `Papers.«arxiv-2506.00451».nPointSeriesOdd_logTauBKP_of_oddRestrict`,
  `Papers.«arxiv-2506.00451».thm_CNPFBKP_part3`,
  `Papers.«arxiv-2506.00451».thm_CNPFBKP_part3_two_le`: BKP connected $n$-point function formulas.
* `Papers.«arxiv-2506.00451».pderiv_two_rescale_half`,
  `Papers.«arxiv-2506.00451».constantCoeff_pderiv_two_rescale_half`: Alexandrov half-scaling
  identity for second logarithmic derivatives.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 1
  (`Theorem \ref{CNPFBKPi}` (1), (3), lines 165--204) and Section 3 `\label{ComputaionBKP}`
  (lines 427--568, `Theorem \ref{CNPFBKP}` (1), (3)).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries MvPowerSeries HahnSeries Equiv

/-! ### Section 1: Free-Energy Doubling and Odd-Mode Correlators -/

section FreeEnergyDoubling

@[simp, grind =]
lemma constantCoeff_oddRestrict (K : Type*) [CommRing K] (f : MvPowerSeries ℕ+ K) :
    MvPowerSeries.constantCoeff (oddRestrict K f) = MvPowerSeries.constantCoeff f := by
  change MvPowerSeries.coeff 0 (oddRestrict K f) = MvPowerSeries.coeff 0 f
  rw [coeff_oddRestrict, ite_eq_left (by simp)]

/-- Restricting `tauBKP` to odd time variables leaves it unchanged. -/
@[simp, grind =]
theorem oddRestrict_tauBKP (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) :
    oddRestrict K (tauBKP K aBKP) = tauBKP K aBKP := by
  ext α
  rw [coeff_oddRestrict, coeff_tauBKP]
  by_cases hodd : ∀ k ∈ α.support, Odd (k : ℕ)
  · rw [ite_eq_left hodd, ite_eq_left hodd]
  · rw [ite_eq_right hodd, ite_eq_right hodd]

private lemma oddRestrict_powerSeriesSubst {K : Type*} [CommRing K] (φ : PowerSeries K)
    {v : MvPowerSeries ℕ+ K} (hv : MvPowerSeries.constantCoeff v = 0) :
    oddRestrict K (φ.subst v) = φ.subst (oddRestrict K v) := by
  have hv1 : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero hv
  have hv2 : PowerSeries.HasSubst (oddRestrict K v) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [constantCoeff_oddRestrict, hv])
  ext α
  rw [coeff_oddRestrict, PowerSeries.coeff_subst hv1, PowerSeries.coeff_subst hv2]
  by_cases hodd : ∀ k ∈ α.support, Odd (k : ℕ)
  · rw [ite_eq_left hodd]
    refine finsum_congr fun d ↦ ?_
    rw [← map_pow, coeff_oddRestrict, ite_eq_left hodd]
  · rw [ite_eq_right hodd]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [← map_pow, coeff_oddRestrict, ite_eq_right hodd, smul_zero]

/-- `oddRestrict` commutes with `MvPowerSeries.formalLog` on power series with constant term `1`. -/
theorem oddRestrict_formalLog (K : Type*) [Field K] [CharZero K] {u : MvPowerSeries ℕ+ K}
    (hu : MvPowerSeries.constantCoeff u = 1) :
    oddRestrict K (MvPowerSeries.formalLog u) = MvPowerSeries.formalLog (oddRestrict K u) := by
  have hu0 : MvPowerSeries.constantCoeff (u - 1) = 0 := by
    rw [map_sub, map_one, hu, sub_self]
  rw [MvPowerSeries.formalLog_def, MvPowerSeries.formalLog_def,
    oddRestrict_powerSeriesSubst _ hu0, map_sub, map_one]

/-- Restricting the BKP free energy `logTauBKP` to odd time variables leaves it unchanged. -/
@[simp, grind =]
theorem oddRestrict_logTauBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) :
    oddRestrict K (logTauBKP K aBKP) = logTauBKP K aBKP := by
  rw [logTauBKP_def, oddRestrict_formalLog K (constantCoeff_tauBKP K aBKP), oddRestrict_tauBKP]

/-- Whenever `oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2`, restricting `logTauKP K aKP` to
odd time variables equals `2 • logTauBKP K aBKP`. -/
theorem oddRestrict_logTauKP_of_oddRestrict (K : Type*) [Field K] [CharZero K]
    (aBKP aKP : ℕ → ℕ → K) (hKP : oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2) :
    oddRestrict K (logTauKP K aKP) = (2 : K) • logTauBKP K aBKP := by
  rw [logTauKP_def, oddRestrict_formalLog K (constantCoeff_tauKP K aKP), hKP, sq,
    MvPowerSeries.formalLog_mul (constantCoeff_tauBKP K aBKP) (constantCoeff_tauBKP K aBKP),
    ← two_smul K, logTauBKP_def]

/-- Differentiating with respect to an odd variable `k : ℕ+` commutes with `oddRestrict`. -/
lemma pderiv_oddRestrict_of_odd {K : Type*} [CommRing K] {k : ℕ+} (hk : Odd (k : ℕ))
    (F : MvPowerSeries ℕ+ K) :
    MvPowerSeries.pderiv k (oddRestrict K F) = oddRestrict K (MvPowerSeries.pderiv k F) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_oddRestrict, coeff_oddRestrict, MvPowerSeries.coeff_pderiv]
  have hsupp : (∀ j : ℕ+, j ∈ (α + Finsupp.single k 1).support → Odd (j : ℕ)) ↔
      ∀ j : ℕ+, j ∈ α.support → Odd (j : ℕ) := by
    refine ⟨fun h j hj ↦ h j ?_, fun h j hj ↦ ?_⟩
    · rw [Finsupp.mem_support_iff] at hj ⊢
      rw [Finsupp.add_apply]
      omega
    · rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj1 | hj2
      · exact h j hj1
      · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hj2)]
  by_cases hodd : ∀ j : ℕ+, j ∈ α.support → Odd (j : ℕ)
  · rw [ite_eq_left hodd, ite_eq_left (hsupp.mpr hodd)]
  · rw [ite_eq_right hodd, ite_eq_right (mt hsupp.mp hodd), zero_mul]

/-- Evaluating an iterated odd-variable derivative at `t = 0` is unchanged by `oddRestrict`. -/
lemma constantCoeff_foldr_pderiv_oddRestrict {K : Type*} [CommRing K] {n : ℕ}
    (m : Fin n → ℕ+) (hm : ∀ r : Fin n, Odd (m r : ℕ)) (F : MvPowerSeries ℕ+ K) :
    MvPowerSeries.constantCoeff
        ((List.finRange n).foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) (oddRestrict K F)) =
      MvPowerSeries.constantCoeff
        ((List.finRange n).foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) F) := by
  have hfold : ∀ l : List (Fin n),
      l.foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) (oddRestrict K F) =
        oddRestrict K (l.foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) F) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => simp only [List.foldr_cons, ih, pderiv_oddRestrict_of_odd (hm k)]
  rw [hfold, constantCoeff_oddRestrict]

private lemma foldr_pderiv_smul {K : Type*} [CommRing K] {n : ℕ} (m : Fin n → ℕ+) (c : K)
    (F : MvPowerSeries ℕ+ K) :
    (List.finRange n).foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) (c • F) =
      c • (List.finRange n).foldr (fun k s ↦ MvPowerSeries.pderiv (m k) s) F := by
  induction List.finRange n with
  | nil => rfl
  | cons k l ih => simp only [List.foldr_cons, ih, Derivation.map_smul]

@[simp, grind =]
lemma nPointSeries_smul (K : Type*) [CommRing K] (c : K) (F : MvPowerSeries ℕ+ K) (n : ℕ) :
    nPointSeries K (c • F) n = c • nPointSeries K F n := by
  ext g
  rw [coeff_nPointSeries, HahnSeries.coeff_smul, smul_eq_mul, coeff_nPointSeries]
  split_ifs with h
  · have hEq := foldr_pderiv_smul
      (fun k : Fin n ↦ (⟨(ofLex g k - 1).toNat, Int.lt_toNat.mpr (by have := h k; omega)⟩ : ℕ+))
      c F
    have hc := congrArg MvPowerSeries.constantCoeff hEq
    rw [MvPowerSeries.constantCoeff_smul, smul_eq_mul] at hc
    exact hc
  · rw [mul_zero]

@[simp, grind =]
lemma nPointSeriesOdd_smul (K : Type*) [CommRing K] (c : K) (F : MvPowerSeries ℕ+ K) (n : ℕ) :
    nPointSeriesOdd K (c • F) n = c • nPointSeriesOdd K F n := by
  ext g
  rw [coeff_nPointSeriesOdd, HahnSeries.coeff_smul, smul_eq_mul, coeff_nPointSeriesOdd,
    nPointSeries_smul, HahnSeries.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
lemma nPointSeriesOdd_oddRestrict (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ) :
    nPointSeriesOdd K (oddRestrict K F) n = nPointSeriesOdd K F n := by
  ext g
  rw [coeff_nPointSeriesOdd, coeff_nPointSeriesOdd]
  split_ifs with h
  · have h2 : ∀ k : Fin n, 2 ≤ ofLex g k := fun k ↦ (h k).1
    rw [coeff_nPointSeries, coeff_nPointSeries, dite_eq_left h2, dite_eq_left h2]
    exact constantCoeff_foldr_pderiv_oddRestrict
      (fun k ↦ ⟨(ofLex g k - 1).toNat, Int.lt_toNat.mpr (by have := h2 k; omega)⟩)
      (fun k ↦ (h k).2) F
  · rfl

/-- Free-energy halving on odd-mode bosonic $n$-point functions: if `aKP` satisfies
`oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2`, then
`nPointSeriesOdd K (logTauBKP K aBKP) n = (2⁻¹ : K) • nPointSeriesOdd K (logTauKP K aKP) n`. -/
theorem nPointSeriesOdd_logTauBKP_eq_half (K : Type*) [Field K] [CharZero K]
    (aBKP aKP : ℕ → ℕ → K) (hKP : oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2) (n : ℕ) :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      (2⁻¹ : K) • nPointSeriesOdd K (logTauKP K aKP) n := by
  have hlog : logTauBKP K aBKP = (2⁻¹ : K) • oddRestrict K (logTauKP K aKP) := by
    rw [oddRestrict_logTauKP_of_oddRestrict K aBKP aKP hKP, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hlog, nPointSeriesOdd_smul, nPointSeriesOdd_oddRestrict]

/-- Unconditional free-energy halving on odd-mode bosonic $n$-point functions for
`aKP = affKPOfBKP K aBKP` under skew-symmetry of `aBKP`. -/
theorem nPointSeriesOdd_logTauBKP_eq_half_affKPOfBKP (K : Type*) [Field K] [CharZero K]
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      (2⁻¹ : K) • nPointSeriesOdd K (logTauKP K (affKPOfBKP K aBKP)) n :=
  nPointSeriesOdd_logTauBKP_eq_half K aBKP (affKPOfBKP K aBKP)
    (oddRestrict_tauKP_affKPOfBKP K aBKP hskew) n

end FreeEnergyDoubling

/-! ### Section 2: Sign Evaluation and Averaging Operator $\mathcal{E}$ -/

section AveragingE

/-- Canonical embedding of `ℤˣ` into `Kˣ` for any ring `K`. -/
def unitsIntToUnits (K : Type*) [Ring K] (u : ℤˣ) : Kˣ :=
  Units.map (Int.castRingHom K).toMonoidHom u

/-- Definitional unfolding of `unitsIntToUnits`. -/
lemma unitsIntToUnits_def (K : Type*) [Ring K] (u : ℤˣ) :
    unitsIntToUnits K u = Units.map (Int.castRingHom K).toMonoidHom u := by rfl

@[simp, grind =]
lemma coe_unitsIntToUnits (K : Type*) [Ring K] (u : ℤˣ) :
    ((unitsIntToUnits K u : Kˣ) : K) = ((u : ℤ) : K) := by
  rw [unitsIntToUnits_def]
  rfl

@[simp, grind =]
lemma unitsIntToUnits_one (K : Type*) [Ring K] : unitsIntToUnits K 1 = 1 := by
  rw [unitsIntToUnits_def, map_one]

@[simp, grind =]
lemma unitsIntToUnits_neg (K : Type*) [Ring K] (u : ℤˣ) :
    unitsIntToUnits K (-u) = -unitsIntToUnits K u := by
  ext
  simp

@[simp, grind =]
lemma unitsIntToUnits_mul (K : Type*) [Ring K] (u v : ℤˣ) :
    unitsIntToUnits K (u * v) = unitsIntToUnits K u * unitsIntToUnits K v := by
  simp only [unitsIntToUnits_def, map_mul]

lemma unitsIntToUnits_inv (K : Type*) [Ring K] (u : ℤˣ) :
    (unitsIntToUnits K u)⁻¹ = unitsIntToUnits K u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · ext; simp

private def signWeight (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (g : Lex (Fin n →₀ ℤ)) : Kˣ :=
  ∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k)

private lemma signWeight_zero (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) :
    signWeight K ε 0 = 1 := by
  simp [signWeight]

private lemma signWeight_add (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (a b : Lex (Fin n →₀ ℤ)) :
    signWeight K ε (a + b) = signWeight K ε a * signWeight K ε b := by
  simp only [signWeight, ofLex_add, Finsupp.add_apply, zpow_add, Finset.prod_mul_distrib]

private def signEvalFun (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (f : LSeries K n) : LSeries K n where
  coeff g := (signWeight K ε g : K) * f.coeff g
  isPWO_support' := f.isPWO_support.mono fun g hg ↦
    (HahnSeries.mem_support f g).mpr fun h0 ↦
      (Function.mem_support).mp hg (by rw [h0, mul_zero])

private lemma coeff_signEvalFun (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (f : LSeries K n) (g : Lex (Fin n →₀ ℤ)) :
    (signEvalFun K ε f).coeff g = (signWeight K ε g : K) * f.coeff g := by
  rfl

/-- Sign-twist `K`-algebra automorphism on `LSeries K n` sending $z_k \mapsto \varepsilon_k z_k$
for `ε : Fin n → ℤˣ`. -/
def signEval (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) :
    LSeries K n →ₐ[K] LSeries K n where
  toFun := signEvalFun K ε
  map_one' := by
    ext g
    rw [coeff_signEvalFun, HahnSeries.coeff_one]
    by_cases hg : g = 0
    · subst hg; simp [signWeight_zero]
    · simp [hg]
  map_mul' f₁ f₂ := by
    classical
    ext g
    rw [coeff_signEvalFun, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    simp_rw [coeff_signEvalFun]
    rw [Finset.mul_sum]
    have hsub : Finset.antidiagonal (signEvalFun K ε f₁).isPWO_support
          (signEvalFun K ε f₂).isPWO_support g ⊆
        Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support g := by
      intro ij hij
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hij ⊢
      refine ⟨?_, ?_, hij.2.2⟩
      · intro h0; apply hij.1; rw [coeff_signEvalFun, h0, mul_zero]
      · intro h0; apply hij.2.1; rw [coeff_signEvalFun, h0, mul_zero]
    calc ∑ ij ∈ Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support g,
          (signWeight K ε g : K) * (f₁.coeff ij.1 * f₂.coeff ij.2)
        = ∑ ij ∈ Finset.antidiagonal (signEvalFun K ε f₁).isPWO_support
              (signEvalFun K ε f₂).isPWO_support g,
            (signWeight K ε g : K) * (f₁.coeff ij.1 * f₂.coeff ij.2) := by
          refine (Finset.sum_subset hsub fun ij hij hnot ↦ ?_).symm
          rw [Finset.mem_antidiagonal] at hij
          by_cases h1 : f₁.coeff ij.1 = 0
          · simp [h1]
          · have h2 : f₂.coeff ij.2 = 0 := by
              by_contra h2'
              apply hnot
              rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support]
              exact ⟨by rw [coeff_signEvalFun, ne_eq, Units.mul_right_eq_zero]; exact h1,
                by rw [coeff_signEvalFun, ne_eq, Units.mul_right_eq_zero]; exact h2', hij.2.2⟩
            simp [h2]
      _ = ∑ ij ∈ Finset.antidiagonal (signEvalFun K ε f₁).isPWO_support
              (signEvalFun K ε f₂).isPWO_support g,
            ((signWeight K ε ij.1 : K) * f₁.coeff ij.1) *
              ((signWeight K ε ij.2 : K) * f₂.coeff ij.2) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [Finset.mem_antidiagonal] at hij
          rw [← hij.2.2, signWeight_add, Units.val_mul]; ring
  map_zero' := by ext g; simp [coeff_signEvalFun]
  map_add' f₁ f₂ := by ext g; simp [coeff_signEvalFun, mul_add]
  commutes' c := by
    ext g
    rw [coeff_signEvalFun, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hg : g = 0
    · subst hg; simp [signWeight_zero]
    · simp [hg]

@[simp, grind =]
lemma coeff_signEval (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) (f : LSeries K n)
    (g : Lex (Fin n →₀ ℤ)) :
    (signEval K ε f).coeff g =
      ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K) * f.coeff g := by
  rfl

private lemma signWeight_single_int (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (k : Fin n) (m : ℤ) :
    signWeight K ε (toLex (Finsupp.single k m)) = unitsIntToUnits K (ε k) ^ m := by
  rw [signWeight, Finset.prod_eq_single k]
  · simp
  · intro r _ hrk; simp [hrk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Action of `signEval` on coordinate variables `zVar K n k`. -/
@[simp, grind =]
lemma signEval_zVar (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) (k : Fin n) :
    signEval K ε (zVar K n k) = ((ε k : ℤ) : K) • zVar K n k := by
  ext g
  rw [zVar_def, coeff_signEval, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single]
  split_ifs with hg
  · subst hg
    have hsw : ((∏ i : Fin n, unitsIntToUnits K (ε i) ^
          (ofLex (toLex (Finsupp.single k (-1 : ℤ))) i) : Kˣ) : K) = ((ε k : ℤ) : K) := by
      have h := signWeight_single_int K ε k (-1)
      rw [signWeight] at h
      rw [h, zpow_neg_one, unitsIntToUnits_inv, coe_unitsIntToUnits]
    rw [hsw, mul_one]
  · simp

/-- Action of `signEval` on inverse coordinate variables `zInv K n k`. -/
@[simp, grind =]
lemma signEval_zInv (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) (k : Fin n) :
    signEval K ε (zInv K n k) = ((ε k : ℤ) : K) • zInv K n k := by
  ext g
  rw [zInv_def, coeff_signEval, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single]
  split_ifs with hg
  · subst hg
    have hsw : ((∏ i : Fin n, unitsIntToUnits K (ε i) ^
          (ofLex (toLex (Finsupp.single k (1 : ℤ))) i) : Kˣ) : K) = ((ε k : ℤ) : K) := by
      have h := signWeight_single_int K ε k 1
      rw [signWeight] at h
      rw [h, zpow_one, coe_unitsIntToUnits]
    rw [hsw, mul_one]
  · simp

/-- Action of `signEval` on bivariate nonnegative series `bivNonnegSeries`. -/
lemma signEval_bivNonnegSeries (K : Type*) [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (c : ℕ → ℕ → K) (i j : Fin n) (u v : K) :
    signEval K ε (bivNonnegSeries K c i j u v) =
      bivNonnegSeries K c i j (u * ((ε i : ℤ) : K)) (v * ((ε j : ℤ) : K)) := by
  ext g
  rw [coeff_signEval, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hcond : toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g
    · rw [ite_eq_left hcond, ite_eq_left hcond, ← hcond]
      have hsw : ((∏ k : Fin n, unitsIntToUnits K (ε k) ^
            (ofLex (toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ))) k) : Kˣ) : K) =
          ((ε i : ℤ) : K) ^ m * ((ε j : ℤ) : K) ^ p := by
        have h : signWeight K ε (toLex (Finsupp.single i (m : ℤ)) +
            toLex (Finsupp.single j (p : ℤ))) =
            unitsIntToUnits K (ε i) ^ (m : ℤ) * unitsIntToUnits K (ε j) ^ (p : ℤ) := by
          rw [signWeight_add, signWeight_single_int, signWeight_single_int]
        rw [signWeight] at h
        have hval := congrArg (Units.val : Kˣ → K) h
        simpa [zpow_natCast, coe_unitsIntToUnits] using hval
      rw [hsw, mul_pow, mul_pow]
      ring
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]

/-- Action of `signEval` on the KP generating series `genSeriesKP`. -/
lemma signEval_genSeriesKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (genSeriesKP K aKP i j u v) =
      genSeriesKP K aKP i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [genSeriesKP_def, genSeriesKP_def, map_mul, map_mul, map_smul, map_smul,
    signEval_zInv, signEval_zInv, signEval_bivNonnegSeries]
  have hi : (((u * unitsIntToUnits K (ε i))⁻¹ : Kˣ) : K) =
      ((u⁻¹ : Kˣ) : K) * ((ε i : ℤ) : K) := by
    rw [mul_inv, Units.val_mul, unitsIntToUnits_inv, coe_unitsIntToUnits]
  have hj : (((v * unitsIntToUnits K (ε j))⁻¹ : Kˣ) : K) =
      ((v⁻¹ : Kˣ) : K) * ((ε j : ℤ) : K) := by
    rw [mul_inv, Units.val_mul, unitsIntToUnits_inv, coe_unitsIntToUnits]
  rw [hi, hj, smul_smul, smul_smul, mul_comm (((u⁻¹ : Kˣ) : K)), mul_comm (((v⁻¹ : Kˣ) : K))]

/-- Action of `signEval` on `invSubExpansion`. -/
lemma signEval_invSubExpansion (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (i j : Fin n) (u v : Kˣ) :
    signEval K ε (invSubExpansion K i j u v) =
      invSubExpansion K i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [invSubExpansion_def, invSubExpansion_def]
  split_ifs with hij
  · exact map_zero _
  · change (signEval K ε).toRingHom ((u : K) • zVar K n i - (v : K) • zVar K n j)⁻¹ = _
    rw [map_inv₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul,
      map_smul, signEval_zVar, signEval_zVar, smul_smul, smul_smul, Units.val_mul,
      Units.val_mul, coe_unitsIntToUnits, coe_unitsIntToUnits]

/-- Action of `signEval` on the modified KP generating series `hatAKP`. -/
@[simp, grind =]
lemma signEval_hatAKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (hatAKP K aKP i j u v) =
      hatAKP K aKP i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [hatAKP_def, hatAKP_def, map_add, signEval_invSubExpansion, signEval_genSeriesKP]

private lemma sum_unitsInt_zpow (K : Type*) [CommRing K] (m : ℤ) :
    (∑ u : ℤˣ, ((unitsIntToUnits K u ^ m : Kˣ) : K)) = if Even m then (2 : K) else 0 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
    ext
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, neg_one_sq]
  rw [huniv, Finset.sum_pair (by decide), unitsIntToUnits_one, one_zpow, Units.val_one,
    unitsIntToUnits_neg, unitsIntToUnits_one]
  by_cases hm : Even m
  · obtain ⟨r, rfl⟩ := hm
    have hpow : (-1 : Kˣ) ^ (r + r) = 1 := by
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    rw [ite_eq_left ⟨r, rfl⟩, hpow, Units.val_one, one_add_one_eq_two]
  · obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.mp hm
    have hpow : (-1 : Kˣ) ^ (2 * r + 1) = -1 := by
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    rw [ite_eq_right hm, hpow, Units.val_neg, Units.val_one, add_neg_cancel]

/-- Sum-over-signs formula for the averaging operator `avgE` (`Zhang_Type_B.tex` lines 436--445):
$\mathcal{E}(f) = \sum_{\varepsilon \in \{\pm 1\}^n} \mathrm{signEval}_\varepsilon(f)$. -/
theorem avgE_eq_sum_signEval (K : Type*) [CommRing K] (n : ℕ) (f : LSeries K n) :
    avgE K n f = ∑ ε : Fin n → ℤˣ, signEval K ε f := by
  ext g
  rw [coeff_avgE, HahnSeries.coeff_sum]
  simp_rw [coeff_signEval]
  rw [← Finset.sum_mul]
  have hprod : (∑ ε : Fin n → ℤˣ,
        ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K)) =
      if ∀ k : Fin n, Even (ofLex g k) then (2 ^ n : K) else 0 := by
    simp only [Units.coe_prod]
    rw [← Fintype.prod_sum fun (k : Fin n) (u : ℤˣ) ↦
      ((unitsIntToUnits K u ^ (ofLex g k) : Kˣ) : K)]
    simp_rw [sum_unitsInt_zpow]
    by_cases hev : ∀ k : Fin n, Even (ofLex g k)
    · rw [ite_eq_left hev]
      calc ∏ k : Fin n, (if Even (ofLex g k) then (2 : K) else 0)
          = ∏ _k : Fin n, (2 : K) := Finset.prod_congr rfl fun k _ ↦ ite_eq_left (hev k)
        _ = (2 ^ n : K) := by simp
    · rw [ite_eq_right hev]
      push Not at hev
      obtain ⟨k₀, hk₀⟩ := hev
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Int.not_even_iff_odd.mpr hk₀))
  rw [hprod]
  split_ifs <;> simp

/-- `avgE` projects the full $n$-point correlator series `nPointSeries` onto the odd-mode
$n$-point series `nPointSeriesOdd` multiplied by $2^n$ (`Zhang_Type_B.tex` line 448). -/
theorem avgE_nPointSeries (K : Type*) [CommRing K] (n : ℕ) (F : MvPowerSeries ℕ+ K) :
    avgE K n (nPointSeries K F n) = (2 ^ n : K) • nPointSeriesOdd K F n := by
  ext g
  rw [coeff_avgE, HahnSeries.coeff_smul, smul_eq_mul, coeff_nPointSeriesOdd]
  have hiff : ∀ k : Fin n, 2 ≤ ofLex g k → (Even (ofLex g k) ↔ Odd (ofLex g k - 1).toNat) :=
    fun k hk ↦ by
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨(r - 1).toNat, ?_⟩
        omega
      · rintro ⟨r, hr⟩
        refine ⟨(r : ℤ) + 1, ?_⟩
        omega
  by_cases hg2 : ∀ k : Fin n, 2 ≤ ofLex g k
  · by_cases hev : ∀ k : Fin n, Even (ofLex g k)
    · have hodd : ∀ k : Fin n, 2 ≤ ofLex g k ∧ Odd (ofLex g k - 1).toNat :=
        fun k ↦ ⟨hg2 k, (hiff k (hg2 k)).mp (hev k)⟩
      rw [ite_eq_left hev, ite_eq_left hodd]
    · have hnot : ¬ ∀ k : Fin n, 2 ≤ ofLex g k ∧ Odd (ofLex g k - 1).toNat := fun h ↦
        hev fun k ↦ (hiff k (h k).1).mpr (h k).2
      rw [ite_eq_right hev, ite_eq_right hnot, mul_zero]
  · have hnot : ¬ ∀ k : Fin n, 2 ≤ ofLex g k ∧ Odd (ofLex g k - 1).toNat :=
      fun h ↦ hg2 fun k ↦ (h k).1
    rw [coeff_nPointSeries, dite_eq_right hg2, ite_eq_right hnot, mul_zero, ite_self]

/-- Averaging the two-point KP correction term yields `8 • bkpTwoPtCorrection K`
(`Zhang_Type_B.tex` lines 454 and 519). -/
theorem avgE_kpTwoPtCorrection (K : Type*) [Field K] [CharZero K] :
    avgE K 2 (kpTwoPtCorrection K) = (8 : K) • bkpTwoPtCorrection K := by
  rw [avgE_eq_sum_signEval]
  have hne : toLex (Finsupp.single (0 : Fin 2) (-1 : ℤ)) ≠
      toLex (Finsupp.single (1 : Fin 2) (-1 : ℤ)) := by
    intro heq
    have h := congrArg (fun x : Lex (Fin 2 →₀ ℤ) ↦ ofLex x 0) heq
    simp at h
  have hsub : zVar K 2 0 - zVar K 2 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSeries K 2 ↦ f.coeff (toLex (Finsupp.single 0 (-1 : ℤ)))) h0
    rw [HahnSeries.coeff_sub, zVar_def, zVar_def, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne hne, sub_zero, HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  have hadd : zVar K 2 0 + zVar K 2 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSeries K 2 ↦ f.coeff (toLex (Finsupp.single 0 (-1 : ℤ)))) h0
    rw [HahnSeries.coeff_add, zVar_def, zVar_def, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne hne, add_zero, HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  have h2_ne : (2 : LSeries K 2) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSeries K 2 ↦ f.coeff 0) h0
    rw [show (2 : LSeries K 2) = HahnSeries.single 0 (2 : K) from
      (HahnSeries.single_zero_natCast 2).symm, HahnSeries.coeff_single_same,
      HahnSeries.coeff_zero] at hc
    exact two_ne_zero hc
  have hsign : ∀ ε : Fin 2 → ℤˣ, signEval K ε (kpTwoPtCorrection K) =
      if ε 0 = ε 1 then ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹
      else ((zVar K 2 0 + zVar K 2 1) ^ 2)⁻¹ := by
    intro ε
    rw [kpTwoPtCorrection_def]
    change (signEval K ε).toRingHom ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹ = _
    rw [map_inv₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, map_sub, signEval_zVar,
      signEval_zVar]
    rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
      simp only [h0, h1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
        neg_smul, ↓reduceIte, sub_neg_eq_add]
    · rw [ite_eq_right (by decide : ¬ (1 : ℤˣ) = -1)]
    · rw [ite_eq_right (by decide : ¬ (-1 : ℤˣ) = 1),
        show (-zVar K 2 0 - zVar K 2 1) = -(zVar K 2 0 + zVar K 2 1) by abel, neg_sq]
    · rw [show (-zVar K 2 0 + zVar K 2 1) = -(zVar K 2 0 - zVar K 2 1) by abel, neg_sq]
  simp_rw [hsign]
  let e : (Fin 2 → ℤˣ) ≃ ℤˣ × ℤˣ :=
    { toFun := fun ε ↦ (ε 0, ε 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun ε ↦ by
        ext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum : (∑ ε : Fin 2 → ℤˣ,
        if ε 0 = ε 1 then ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹
        else ((zVar K 2 0 + zVar K 2 1) ^ 2)⁻¹) =
      ∑ p : ℤˣ × ℤˣ,
        if p.1 = p.2 then ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹
        else ((zVar K 2 0 + zVar K 2 1) ^ 2)⁻¹ :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  simp only [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), ↓reduceIte]
  rw [ite_eq_right (by decide : ¬ (1 : ℤˣ) = -1), ite_eq_right (by decide : ¬ (-1 : ℤˣ) = 1)]
  have h8 : (8 : K) • ((zVar K 2 0 ^ 2 + zVar K 2 1 ^ 2) /
        ((2 : K) • (zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2) ^ 2)) =
      (8 : LSeries K 2) * ((zVar K 2 0 ^ 2 + zVar K 2 1 ^ 2) /
        ((2 : LSeries K 2) * (zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2) ^ 2)) := by
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, show (8 : K) = ((8 : ℕ) : K) from by norm_num,
      HahnSeries.single_zero_natCast, Nat.cast_ofNat]
    congr 2
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, show (2 : K) = ((2 : ℕ) : K) from by norm_num,
      HahnSeries.single_zero_natCast, Nat.cast_ofNat]
  rw [bkpTwoPtCorrection_def, h8]
  have hsq_diff : zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hadd hsub
  have hden1 : (zVar K 2 0 - zVar K 2 1) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hden2 : (zVar K 2 0 + zVar K 2 1) ^ 2 ≠ 0 := pow_ne_zero 2 hadd
  have hden3 : (2 : LSeries K 2) * (zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero h2_ne (pow_ne_zero 2 hsq_diff)
  simp only [inv_eq_one_div]
  field_simp [hden1, hden2, hden3]
  ring

end AveragingE

/-! ### Section 3: Explicit Generating Series for `affKPOfBKP` -/

section AffKPOfBKPSeries

private lemma genSeriesKP_add (K : Type*) [Field K] {n : ℕ} (a₁ a₂ : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    genSeriesKP K (fun m p ↦ a₁ m p + a₂ m p) i j u v =
      genSeriesKP K a₁ i j u v + genSeriesKP K a₂ i j u v := by
  have hbiv : bivNonnegSeries K (fun m p ↦ a₁ m p + a₂ m p) i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) =
      bivNonnegSeries K a₁ i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) +
        bivNonnegSeries K a₂ i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
    ext g
    rw [HahnSeries.coeff_add, coeff_bivNonnegSeries, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
    by_cases hg : ∀ k, 0 ≤ ofLex g k
    · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    · simp [hg]
  rw [genSeriesKP_def, genSeriesKP_def, genSeriesKP_def, hbiv, mul_add, mul_add]

private lemma genSeriesKP_smul (K : Type*) [Field K] {n : ℕ} (c : K) (a : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    genSeriesKP K (fun m p ↦ c * a m p) i j u v = c • genSeriesKP K a i j u v := by
  have hbiv : bivNonnegSeries K (fun m p ↦ c * a m p) i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) =
      c • bivNonnegSeries K a i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
    ext g
    rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_bivNonnegSeries, coeff_bivNonnegSeries]
    by_cases hg : ∀ k, 0 ≤ ofLex g k
    · rw [ite_eq_left hg, ite_eq_left hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    · simp [hg]
  rw [genSeriesKP_def, genSeriesKP_def, hbiv, mul_smul_comm, mul_smul_comm]

/-- Explicit coefficient formula for `genSeriesKP K aKP i j u v`. -/
lemma coeff_genSeriesKP (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) (g : Lex (Fin n →₀ ℤ)) :
    (genSeriesKP K aKP i j u v).coeff g =
      if ∀ k, 0 ≤ ofLex g k then
        ∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
          ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
            if toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) +
                Finsupp.single j ((p + 1 : ℕ) : ℤ)) = g then
              aKP m p * ((u⁻¹ : Kˣ) : K) ^ (m + 1) * ((v⁻¹ : Kˣ) : K) ^ (p + 1)
            else 0
      else 0 := by
  let gij : Lex (Fin n →₀ ℤ) := toLex (Finsupp.single i (1 : ℤ) + Finsupp.single j (1 : ℤ))
  have hsingle : ((u⁻¹ : Kˣ) : K) • zInv K n i * (((v⁻¹ : Kˣ) : K) • zInv K n j) =
      HahnSeries.single gij (((u⁻¹ : Kˣ) : K) * ((v⁻¹ : Kˣ) : K)) := by
    rw [zInv_def, zInv_def, ← HahnSeries.single_zero_mul_eq_smul,
      ← HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    simp only [zero_add, mul_one, gij]
    rfl
  rw [genSeriesKP_def, ← mul_assoc, hsingle, HahnSeries.coeff_single_mul, coeff_bivNonnegSeries]
  have hcond_eq (m p : ℕ) :
      toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g - gij ↔
        toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j ((p + 1 : ℕ) : ℤ)) = g := by
    rw [eq_sub_iff_add_eq]
    constructor <;> intro h <;> apply ofLex.injective <;> ext r <;>
      have hr := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x r) h <;>
      simp only [gij, ofLex_add, ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply,
        Nat.cast_add, Nat.cast_one] at hr ⊢ <;> omega
  have hle_of_nonneg (k : Fin n) (h : ∀ r, 0 ≤ ofLex (g - gij) r) :
      (ofLex (g - gij) k).toNat ≤ (ofLex g k).toNat := by
    have hk := h k
    simp only [gij, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply] at hk ⊢
    omega
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg]
    by_cases hsub : ∀ k, 0 ≤ ofLex (g - gij) k
    · rw [ite_eq_left hsub, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (hle_of_nonneg i hsub) 1))]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum,
          ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (hle_of_nonneg j hsub) 1))]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases h1 : toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g - gij
          · rw [ite_eq_left h1, ite_eq_left ((hcond_eq m p).mp h1), pow_succ', pow_succ']; ring
          · rw [ite_eq_right h1, ite_eq_right (mt (hcond_eq m p).mpr h1), mul_zero]
        · intro p _ hpnot
          refine ite_eq_right fun heq ↦ hpnot ?_
          rw [Finset.mem_range]
          have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x j) ((hcond_eq m p).mpr heq)
          simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply] at hv
          have hj0 := hsub j
          split_ifs at hv <;> omega
      · intro m _ hmnot
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun heq ↦ hmnot ?_
        rw [Finset.mem_range]
        have hv := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x i) ((hcond_eq m p).mpr heq)
        simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply] at hv
        have hi0 := hsub i
        split_ifs at hv <;> omega
    · rw [ite_eq_right hsub, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun heq ↦ ?_
      apply hsub
      intro k
      have hk := congrArg (fun x : Lex (Fin n →₀ ℤ) ↦ ofLex x k) ((hcond_eq m p).mpr heq)
      rw [← hk]
      simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
  · rw [ite_eq_right hg]
    have hnot : ¬ ∀ k, 0 ≤ ofLex (g - gij) k := fun h ↦ by
      apply hg
      intro k
      have hk := h k
      simp only [gij, ofLex_sub, ofLex_toLex, Finsupp.sub_apply, Finsupp.add_apply,
        Finsupp.single_apply] at hk
      split_ifs at hk <;> omega
    rw [ite_eq_right hnot, mul_zero]

/-- Explicit KP generating series of `affKPOfBKP K aBKP` (`Theorem \ref{CNPFBKP}` (1),
`\eqref{affKPBKP}`, `Zhang_Type_B.tex` lines 173--175, 491--494, 505--509). -/
theorem genSeriesKP_affKPOfBKP (K : Type*) [Field K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    genSeriesKP K (affKPOfBKP K aBKP) i j u v =
      (2 : K) •
        (genSeriesKP K (fun m p ↦ if p = 0 then (-1 : K) ^ (m + 1) * aBKP (m + 1) 0 else 0)
            i j u v +
          genSeriesKP K (fun m p ↦ if p = 0 then 0
              else (-1 : K) ^ (m + 1) * (aBKP (m + 1) p + aBKP (m + 1) 0 * aBKP 0 p))
            i j u v) := by
  have haff : affKPOfBKP K aBKP = fun m p ↦
      2 * ((if p = 0 then (-1 : K) ^ (m + 1) * aBKP (m + 1) 0 else 0) +
        (if p = 0 then 0
          else (-1 : K) ^ (m + 1) * (aBKP (m + 1) p + aBKP (m + 1) 0 * aBKP 0 p))) := by
    funext m p
    have hsign : (((m : ℤ) + 1).negOnePow : K) = (-1 : K) ^ (m + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast]
    cases p with
    | zero => rw [affKPOfBKP_zero, hsign]; simp; ring
    | succ p' => rw [affKPOfBKP_succ, hsign]; simp; ring
  rw [haff, genSeriesKP_smul, genSeriesKP_add]

/-- Coefficientwise form of `genSeriesKP_affKPOfBKP` matching `\eqref{affKPBKP}` term-by-term. -/
theorem coeff_genSeriesKP_affKPOfBKP (K : Type*) [Field K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) (g : Lex (Fin n →₀ ℤ)) :
    (genSeriesKP K (affKPOfBKP K aBKP) i j u v).coeff g =
      if ∀ k, 0 ≤ ofLex g k then
        2 * (∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
            if toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) + Finsupp.single j (1 : ℤ)) = g then
              (-1 : K) ^ (m + 1) * aBKP (m + 1) 0 * ((u⁻¹ : Kˣ) : K) ^ (m + 1) *
                ((v⁻¹ : Kˣ) : K)
            else 0) +
        2 * (∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
            ∑ p ∈ Finset.Ico 1 ((ofLex g j).toNat + 1),
              if toLex (Finsupp.single i ((m + 1 : ℕ) : ℤ) +
                  Finsupp.single j ((p + 1 : ℕ) : ℤ)) = g then
                (-1 : K) ^ (m + 1) * (aBKP (m + 1) p + aBKP (m + 1) 0 * aBKP 0 p) *
                  ((u⁻¹ : Kˣ) : K) ^ (m + 1) * ((v⁻¹ : Kˣ) : K) ^ (p + 1)
              else 0)
      else 0 := by
  rw [coeff_genSeriesKP]
  by_cases hg : ∀ k, 0 ≤ ofLex g k
  · rw [ite_eq_left hg, ite_eq_left hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_range_succ', add_comm (∑ p ∈ Finset.range (ofLex g j).toNat, _),
      Finset.mul_sum]
    have hsign : (((m : ℤ) + 1).negOnePow : K) = (-1 : K) ^ (m + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.cast_negOnePow_natCast]
    congr 1
    · rw [affKPOfBKP_zero, hsign]
      simp only [zero_add, Nat.cast_one, pow_one]
      split_ifs <;> ring
    · rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [add_comm 1 p, affKPOfBKP_succ, hsign]
      split_ifs <;> ring
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- `Theorem \ref{CNPFBKP}` (1) (`Zhang_Type_B.tex` lines 171--177 and 504--510): the KP
tau-function `tauKP K (affKPOfBKP K aBKP)` restricts on odd times to `tauBKP K aBKP ^ 2`, and its
generating series satisfies `\eqref{affKPBKP}`. -/
theorem thm_CNPFBKP_part1 (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) (i j : Fin n) (u v : Kˣ) :
    oddRestrict K (tauKP K (affKPOfBKP K aBKP)) = tauBKP K aBKP ^ 2 ∧
      genSeriesKP K (affKPOfBKP K aBKP) i j u v =
        (2 : K) •
          (genSeriesKP K (fun m p ↦ if p = 0 then (-1 : K) ^ (m + 1) * aBKP (m + 1) 0 else 0)
              i j u v +
            genSeriesKP K (fun m p ↦ if p = 0 then 0
                else (-1 : K) ^ (m + 1) * (aBKP (m + 1) p + aBKP (m + 1) 0 * aBKP 0 p))
              i j u v) :=
  ⟨oddRestrict_tauKP_affKPOfBKP K aBKP hskew, genSeriesKP_affKPOfBKP K aBKP i j u v⟩

end AffKPOfBKPSeries

/-! ### Section 4: Connected Bosonic $n$-Point Formula for BKP -/

section BKPFormula

private lemma nPointSeriesOdd_logTauBKP_of_kpFormula (K : Type*) [Field K] [CharZero K]
    (aBKP aKP : ℕ → ℕ → K) (hKP : oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2)
    (n : ℕ) [NeZero n]
    (hNPF : nPointSeries K (logTauKP K aKP) n =
      ((-1 : K) ^ (n - 1)) •
        ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
          ∏ i : Fin n,
            hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1 -
      if h : n = 2 then h ▸ kpTwoPtCorrection K else 0) :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        (∑ τ : {τ : Perm (Fin n) // IsFullCycle τ}, ∑ ε : Fin n → ℤˣ,
          ∏ i : Fin n,
            hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
              (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
              (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))) -
      if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0 := by
  have h2n_ne : (2 ^ n : K) ≠ 0 := pow_ne_zero n two_ne_zero
  have h2n1_ne : (2 ^ (n + 1) : K) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
  have hhalf := nPointSeriesOdd_logTauBKP_eq_half K aBKP aKP hKP n
  have hE_lhs : nPointSeriesOdd K (logTauKP K aKP) n =
      (2 ^ n : K)⁻¹ • avgE K n (nPointSeries K (logTauKP K aKP) n) := by
    rw [avgE_nPointSeries, smul_smul, inv_mul_cancel₀ h2n_ne, one_smul]
  rw [hhalf, hE_lhs, hNPF, map_sub, map_smul, map_sum, smul_smul, smul_sub, smul_smul]
  have hscalar : (2⁻¹ : K) * (2 ^ n : K)⁻¹ * (-1 : K) ^ (n - 1) =
      (-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K) := by
    rw [pow_succ, div_eq_mul_inv, mul_inv]
    ring
  rw [hscalar]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [avgE_eq_sum_signEval]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    change ((signEval K ε).toRingHom) (∏ i : Fin n, _) = _
    rw [map_prod, AlgHom.toRingHom_eq_coe]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change signEval K ε (hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0) 1 1) = _
    rw [signEval_hatAKP, one_mul, one_mul]
  · by_cases hn2 : n = 2
    · subst hn2
      rw [dite_eq_left rfl, dite_eq_left rfl, avgE_kpTwoPtCorrection, smul_smul]
      norm_num
    · rw [dite_eq_right hn2, dite_eq_right hn2, map_zero, smul_zero]

/-- Conditional `Theorem \ref{CNPFBKP}` (3) (`\eqref{NPFBKPKPs}` / `\eqref{NPFBKPKP}`,
`Zhang_Type_B.tex` lines 183--197 and 516--523) for any `aKP` satisfying
`oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2`. -/
theorem nPointSeriesOdd_logTauBKP_of_oddRestrict (K : Type*) [Field K] [CharZero K]
    (aBKP aKP : ℕ → ℕ → K) (hKP : oddRestrict K (tauKP K aKP) = tauBKP K aBKP ^ 2)
    (n : ℕ) [NeZero n] :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        (∑ τ : {τ : Perm (Fin n) // IsFullCycle τ}, ∑ ε : Fin n → ℤˣ,
          ∏ i : Fin n,
            hatAKP K aKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
              (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
              (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))) -
      if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0 :=
  nPointSeriesOdd_logTauBKP_of_kpFormula K aBKP aKP hKP n (thm_nPFKP2_all K aKP n)

/-- Unconditional `Theorem \ref{CNPFBKP}` (3) (`Zhang_Type_B.tex` lines 183--197 and 516--544)
for all $n \ge 1$, expressing the connected bosonic $n$-point functions of `logTauBKP K aBKP` via
`affKPOfBKP K aBKP`. -/
theorem thm_CNPFBKP_part3 (K : Type*) [Field K] [CharZero K]
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) [NeZero n] :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        (∑ τ : {τ : Perm (Fin n) // IsFullCycle τ}, ∑ ε : Fin n → ℤˣ,
          ∏ i : Fin n,
            hatAKP K (affKPOfBKP K aBKP) ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
              (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
              (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))) -
      if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0 :=
  nPointSeriesOdd_logTauBKP_of_oddRestrict K aBKP (affKPOfBKP K aBKP)
    (oddRestrict_tauKP_affKPOfBKP K aBKP hskew) n

/-- Specialization of `Theorem \ref{CNPFBKP}` (3) for $n \ge 2$ (`Zhang_Type_B.tex` lines 186 and
519). -/
theorem thm_CNPFBKP_part3_two_le (K : Type*) [Field K] [CharZero K]
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        (∑ τ : {τ : Perm (Fin n) // IsFullCycle τ}, ∑ ε : Fin n → ℤˣ,
          ∏ i : Fin n,
            hatAKP K (affKPOfBKP K aBKP) ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
              (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
              (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))) -
      if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0 :=
  nPointSeriesOdd_logTauBKP_of_kpFormula K aBKP (affKPOfBKP K aBKP)
    (oddRestrict_tauKP_affKPOfBKP K aBKP hskew) n (thm_nPFKP2 K (affKPOfBKP K aBKP) hn)

end BKPFormula

/-! ### Section 5: Alexandrov Scaling Remark -/

section AlexandrovScaling

private lemma pderiv_rescale {K : Type*} [CommRing K] (a : ℕ+ → K) (i : ℕ+)
    (f : MvPowerSeries ℕ+ K) :
    MvPowerSeries.pderiv i (MvPowerSeries.rescale a f) =
      a i • MvPowerSeries.rescale a (MvPowerSeries.pderiv i f) := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_pderiv]
  have hprod : ((d + Finsupp.single i 1).prod fun s m ↦ a s ^ m) =
      a i * (d.prod fun s m ↦ a s ^ m) := by
    have hsi : (Finsupp.single i 1).prod (fun s m ↦ a s ^ m) = a i := by
      rw [Finsupp.prod_single_index (h := fun s m ↦ a s ^ m) (pow_zero (a i)), pow_one]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    change (d.prod fun s m ↦ a s ^ m) * (Finsupp.single i 1).prod (fun s m ↦ a s ^ m) = _
    rw [hsi, mul_comm]
  rw [hprod]
  ring

private lemma rescale_formalLog {K : Type*} [Field K] [CharZero K] (a : ℕ+ → K)
    {tau : MvPowerSeries ℕ+ K} (htau : MvPowerSeries.constantCoeff tau = 1) :
    MvPowerSeries.rescale a (MvPowerSeries.formalLog tau) =
      MvPowerSeries.formalLog (MvPowerSeries.rescale a tau) := by
  have hnil : IsNilpotent (MvPowerSeries.constantCoeff (tau - 1)) := by
    rw [map_sub, map_one, htau, sub_self]
    exact IsNilpotent.zero
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_formalLog (MvPowerSeries.HasSubst.smul_X a) hnil]

/-- Alexandrov's rescaling identity (`Zhang_Type_B.tex` lines 563--567): under
$\tilde{\tau}(t) = \tau(t / 2)$, the second partial derivatives of $\log \tau$ satisfy
$\mathrm{rescale}_{1/2}(\partial_{t_i}\partial_{t_j}\log\tau) =
4\,\partial_{t_i}\partial_{t_j}\log\tilde{\tau}$. -/
theorem pderiv_two_rescale_half (K : Type*) [Field K] [CharZero K]
    (tau : MvPowerSeries ℕ+ K) (htau : MvPowerSeries.constantCoeff tau = 1) (i j : ℕ+) :
    MvPowerSeries.rescale (fun _ : ℕ+ ↦ (2⁻¹ : K))
        (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (MvPowerSeries.formalLog tau))) =
      (4 : K) • MvPowerSeries.pderiv i (MvPowerSeries.pderiv j
        (MvPowerSeries.formalLog (MvPowerSeries.rescale (fun _ : ℕ+ ↦ (2⁻¹ : K)) tau))) := by
  rw [← rescale_formalLog _ htau, pderiv_rescale, Derivation.map_smul, pderiv_rescale,
    smul_smul, smul_smul]
  have h4 : (4 : K) * (2⁻¹ : K) * (2⁻¹ : K) = 1 := by
    have h20 : (2 : K) ≠ 0 := two_ne_zero
    field_simp
    norm_num
  rw [h4, one_smul]

/-- Evaluation of `pderiv_two_rescale_half` at $t = 0$:
$(\partial_{t_i}\partial_{t_j}\log\tau)|_{t=0} =
4\,(\partial_{t_i}\partial_{t_j}\log\tilde{\tau})|_{t=0}$. -/
theorem constantCoeff_pderiv_two_rescale_half (K : Type*) [Field K] [CharZero K]
    (tau : MvPowerSeries ℕ+ K) (htau : MvPowerSeries.constantCoeff tau = 1) (i j : ℕ+) :
    MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (MvPowerSeries.formalLog tau))) =
      (4 : K) * MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j
        (MvPowerSeries.formalLog (MvPowerSeries.rescale (fun _ : ℕ+ ↦ (2⁻¹ : K)) tau)))) := by
  have hc : ∀ g : MvPowerSeries ℕ+ K,
      MvPowerSeries.constantCoeff (MvPowerSeries.rescale (fun _ : ℕ+ ↦ (2⁻¹ : K)) g) =
        MvPowerSeries.constantCoeff g := fun g ↦ by
    change MvPowerSeries.coeff 0 (MvPowerSeries.rescale _ g) = MvPowerSeries.coeff 0 g
    simp [MvPowerSeries.coeff_rescale]
  have h := congrArg MvPowerSeries.constantCoeff (pderiv_two_rescale_half K tau htau i j)
  rw [hc, MvPowerSeries.constantCoeff_smul, smul_eq_mul] at h
  exact h

end AlexandrovScaling

end Papers.arxiv_2506_00451

end
