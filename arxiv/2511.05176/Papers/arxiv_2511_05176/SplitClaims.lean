module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import PaperLib.Algebra.Polynomial.HenselLift
public import Papers.arxiv_2511_05176.LocalSplit

/-!
# Hensel Lifting Round Bounds, Linear-System Split Claims, and Finite-Horizon Unit Equivalence

Formalizes the Hensel precision and total-degree bounds for the `Split` linear systems, the
resultant-based nontrivial GCD claim, finite-horizon bounded-degree
unit equivalence for quadratic Hensel lifting, and the complete classification of vanishing-solution
cases under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.splitRounds`, `Papers.arxiv_2511_05176.splitDegBound`,
  `Papers.arxiv_2511_05176.IsSplitSysUSol`, `Papers.arxiv_2511_05176.IsSplitSysESol`:
  canonical Hensel precision `t`, degree bound `D̂`, and Step-3 linear-system solution predicates.
* `Papers.arxiv_2511_05176.ne_zero_right_of_mem_bivarXIdeal_of_ne_zero`:
  automatic nonvanishing of the right component `V` (or `F_poly`) from `(U, V) ≠ (0, 0)`.
* `Papers.arxiv_2511_05176.one_le_natDegree_gcd_of_hensel_linear_sol`,
  `Papers.arxiv_2511_05176.clm_nontrivial_gcd_U`,
  `Papers.arxiv_2511_05176.clm_nontrivial_gcd_E`:
  nontrivial GCD guarantees for Step-3 linear-system solutions.
* `Papers.arxiv_2511_05176.exists_henselQuadIter_unit_at_step`:
  finite-horizon unit equivalence for bounded-degree Hensel factorizations up to step `t`.
* `Papers.arxiv_2511_05176.clm_linear_system_no_sol`:
  exact factorization `Associated P (localPartC P α β * localPartD P α β)` and `IsSplitOutput`
  guarantee `(1, 1)` when neither linear system has a solution.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 6.2, `\label{algo:split}` (Step 2–3 precision/degree parameters): `splitRounds`,
    `splitDegBound`, `IsSplitSysUSol`, `IsSplitSysESol`.
  - Section 6.2, `\label{clm:nontrivial-gcd}`: `one_le_natDegree_gcd_of_hensel_linear_sol`,
    `clm_nontrivial_gcd_U`, `clm_nontrivial_gcd_E`.
  - Section 6.2, `\label{clm:linear-system-no-sol}`: `exists_henselQuadIter_unit_at_step`,
    `clm_linear_system_no_sol`.

## Formalization notes

* In Section 6.2 (`\label{clm:nontrivial-gcd}` and `\label{algo:split}`, lines 1007, 1022, 1061,
  1068–1075, 1111), `t = 2⌈log₂(deg_Y P)⌉ + 1` gives `2 ^ t < (2 deg_Y P - 1) deg_X P` when
  `deg_X P ≫ deg_Y P`, and omitting `(U, V) ≠ (0, 0)` / `V ≠ 0` permits `(U, V) = (0, 0)`. We
  define `splitRounds P := max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2))` and enforce `V ≠ 0`
  in `IsSplitSysUSol` / `IsSplitSysESol`; see `Papers/arxiv_2511_05176/README.md`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

/-! ### 1. Canonical Split Parameters and Step-3 Linear-System Predicates -/

section SplitParameters

variable {F : Type*} [Semiring F]

/-- Hensel round count `t := max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2))`, guaranteeing
`(2 * P.natDegree - 1) * degX P < 2 * P.natDegree * degX P + 1 < 2 ^ splitRounds P`. -/
noncomputable def splitRounds (P : F[X][Y]) : ℕ :=
  max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2))

theorem splitRounds_def :
    splitRounds (F := F) = fun P ↦ max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2)) := by
  ext P; rfl

theorem one_le_splitRounds (P : F[X][Y]) : 1 ≤ splitRounds P := le_max_left _ _

theorem two_mul_natDegree_mul_degX_lt_two_pow_splitRounds (P : F[X][Y]) :
    2 * P.natDegree * degX P + 1 < 2 ^ splitRounds P :=
  Nat.lt_of_succ_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _)))

theorem two_mul_sub_one_mul_degX_lt_two_pow_splitRounds (P : F[X][Y]) :
    (2 * P.natDegree - 1) * degX P < 2 ^ splitRounds P :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_lt
    (Nat.lt_of_succ_lt (two_mul_natDegree_mul_degX_lt_two_pow_splitRounds P))

theorem degX_lt_two_pow_splitRounds {P : F[X][Y]} (hP : 1 ≤ P.natDegree) :
    degX P < 2 ^ splitRounds P :=
  (Nat.le_mul_of_pos_left (degX P) (by omega)).trans_lt
    (two_mul_sub_one_mul_degX_lt_two_pow_splitRounds P)

theorem two_pow_splitRounds_le (P : F[X][Y]) :
    2 ^ splitRounds P ≤ 8 * (totDeg P + 1) ^ 2 := by
  set d := totDeg P; have hY := natDegree_le_totDeg P; have hX := degX_le_totDeg P
  have hclog := Nat.clog_mono_right 2
    (show 2 * P.natDegree * degX P + 2 ≤ 2 * (d + 1) ^ 2 by nlinarith)
  have h2pow : 2 ^ Nat.clog 2 (2 * (d + 1) ^ 2) < 4 * (d + 1) ^ 2 := by
    by_cases hc : Nat.clog 2 (2 * (d + 1) ^ 2) = 0
    · rw [hc, pow_zero]; nlinarith
    · have hcpos := Nat.pos_of_ne_zero hc
      have hp := (Nat.lt_clog_iff_pow_lt (x := 2 * (d + 1) ^ 2) (by decide : 1 < 2)).mp
        (Nat.sub_lt hcpos Nat.zero_lt_one)
      have h2p := pow_succ' 2 (Nat.clog 2 (2 * (d + 1) ^ 2) - 1)
      rw [Nat.sub_add_cancel hcpos] at h2p; omega
  rcases max_choice 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2)) with hm | hm <;>
    rw [splitRounds, hm]
  · rw [pow_one]; nlinarith
  · exact (Nat.pow_le_pow_right (by decide) hclog).trans (by omega)
theorem five_pow_splitRounds_le (P : F[X][Y]) :
    5 ^ splitRounds P ≤ 512 * (totDeg P + 1) ^ 6 :=
  (show 5 ^ splitRounds P ≤ (2 ^ splitRounds P) ^ 3 by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide) _).trans
    ((Nat.pow_le_pow_left (two_pow_splitRounds_le P) 3).trans_eq (by ring))
theorem fifty_pow_splitRounds_le (P : F[X][Y]) :
    50 ^ splitRounds P ≤ 262144 * (totDeg P + 1) ^ 12 :=
  (show 50 ^ splitRounds P ≤ (2 ^ splitRounds P) ^ 6 by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide) _).trans
    ((Nat.pow_le_pow_left (two_pow_splitRounds_le P) 6).trans_eq (by ring))
/-- Outer `Y`-degree bound `D̂ := 7 * (totDeg P + 1) * 50 ^ splitRounds P` for `U` and `E` in
Step 3 of `algo:split`. -/
noncomputable def splitDegBound (P : F[X][Y]) : ℕ := 7 * (totDeg P + 1) * 50 ^ splitRounds P
theorem splitDegBound_def :
    splitDegBound (F := F) = fun P ↦ 7 * (totDeg P + 1) * 50 ^ splitRounds P := by ext; rfl
theorem splitDegBound_le (P : F[X][Y]) : splitDegBound P ≤ 1835008 * (totDeg P + 1) ^ 13 :=
  (Nat.mul_le_mul_left _ (fifty_pow_splitRounds_le P)).trans_eq (by ring)
end SplitParameters

section SplitPredicates
variable {F : Type*} [CommRing F]
/-- Step-3 linear-system solution predicate for `(U, V)`: `V ≠ 0`,
`U * h_t - V ∈ bivarXIdeal α (2 ^ splitRounds P)`, `U.natDegree ≤ splitDegBound P`,
`V.natDegree ≤ P.natDegree - 1`, `degX U ≤ 2 ^ splitRounds P - 1`, and `degX V ≤ degX P`. -/
def IsSplitSysUSol (P : F[X][Y]) (α : F) (h_t U V : F[X][Y]) : Prop :=
  V ≠ 0 ∧ U * h_t - V ∈ bivarXIdeal α (2 ^ splitRounds P) ∧
    U.natDegree ≤ splitDegBound P ∧ V.natDegree ≤ P.natDegree - 1 ∧
    degX U ≤ 2 ^ splitRounds P - 1 ∧ degX V ≤ degX P
theorem isSplitSysUSol_def : IsSplitSysUSol (F := F) = fun P α h_t U V ↦ V ≠ 0 ∧
    U * h_t - V ∈ bivarXIdeal α (2 ^ splitRounds P) ∧ U.natDegree ≤ splitDegBound P ∧
    V.natDegree ≤ P.natDegree - 1 ∧ degX U ≤ 2 ^ splitRounds P - 1 ∧ degX V ≤ degX P := by
  ext; rfl
@[simp, grind =] theorem isSplitSysUSol_iff {P : F[X][Y]} {α : F} {h_t U V : F[X][Y]} :
    IsSplitSysUSol P α h_t U V ↔ V ≠ 0 ∧ U * h_t - V ∈ bivarXIdeal α (2 ^ splitRounds P) ∧
      U.natDegree ≤ splitDegBound P ∧ V.natDegree ≤ P.natDegree - 1 ∧
      degX U ≤ 2 ^ splitRounds P - 1 ∧ degX V ≤ degX P := Iff.rfl
/-- Step-3 linear-system solution predicate for `(E, F_poly)`: `F_poly ≠ 0`,
`E * g_t - F_poly ∈ bivarXIdeal α (2 ^ splitRounds P)`, `E.natDegree ≤ splitDegBound P`,
`F_poly.natDegree ≤ P.natDegree - 1`, `degX E ≤ 2 ^ splitRounds P - 1`, and
`degX F_poly ≤ degX P`. -/
def IsSplitSysESol (P : F[X][Y]) (α : F) (g_t E F_poly : F[X][Y]) : Prop :=
  F_poly ≠ 0 ∧ E * g_t - F_poly ∈ bivarXIdeal α (2 ^ splitRounds P) ∧
    E.natDegree ≤ splitDegBound P ∧ F_poly.natDegree ≤ P.natDegree - 1 ∧
    degX E ≤ 2 ^ splitRounds P - 1 ∧ degX F_poly ≤ degX P
theorem isSplitSysESol_def : IsSplitSysESol (F := F) = fun P α g_t E F_poly ↦ F_poly ≠ 0 ∧
    E * g_t - F_poly ∈ bivarXIdeal α (2 ^ splitRounds P) ∧ E.natDegree ≤ splitDegBound P ∧
    F_poly.natDegree ≤ P.natDegree - 1 ∧ degX E ≤ 2 ^ splitRounds P - 1 ∧
    degX F_poly ≤ degX P := by
  ext; rfl
@[simp, grind =] theorem isSplitSysESol_iff {P : F[X][Y]} {α : F} {g_t E F_poly : F[X][Y]} :
    IsSplitSysESol P α g_t E F_poly ↔ F_poly ≠ 0 ∧
      E * g_t - F_poly ∈ bivarXIdeal α (2 ^ splitRounds P) ∧ E.natDegree ≤ splitDegBound P ∧
      F_poly.natDegree ≤ P.natDegree - 1 ∧ degX E ≤ 2 ^ splitRounds P - 1 ∧
      degX F_poly ≤ degX P := Iff.rfl
private lemma C_X_sub_C_dvd_iff_evalBivarXRingHom_eq_zero {K : Type*} [Field K] (α : K)
    (Q : K[X][Y]) : C (X - C α) ∣ Q ↔ evalBivarXRingHom α Q = 0 := by
  rw [Polynomial.C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← coeff_evalBivarXRingHom,
    Polynomial.coeff_zero]
private lemma C_X_sub_C_pow_dvd_of_C_X_sub_C_pow_dvd_mul {K : Type*} [Field K] {α : K}
    {U h : K[X][Y]} (hh : evalBivarXRingHom α h ≠ 0) :
    ∀ M : ℕ, C ((X - C α) ^ M) ∣ U * h → C ((X - C α) ^ M) ∣ U
  | 0, _ => by simp
  | m + 1, hdvd => by
    have hp := Polynomial.prime_C_iff.mpr (Polynomial.irreducible_X_sub_C α).prime
    have hnot := (C_X_sub_C_dvd_iff_evalBivarXRingHom_eq_zero α h).not.mpr hh
    obtain ⟨U', rfl⟩ := C_X_sub_C_pow_dvd_of_C_X_sub_C_pow_dvd_mul hh m
      (dvd_trans (by rw [pow_succ, map_mul]; exact dvd_mul_right _ _) hdvd)
    rw [pow_succ, map_mul] at hdvd ⊢
    have h0 : (C ((X - C α) ^ m) : K[X][Y]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero m (Polynomial.X_sub_C_ne_zero α))
    rcases hp.dvd_or_dvd ((mul_dvd_mul_iff_left h0).mp (by rw [← mul_assoc]; exact hdvd)) with
      hU' | hh'
    · exact mul_dvd_mul_left _ hU'
    · exact absurd hh' hnot
private lemma not_mem_bivarXIdeal_of_degX_lt {K : Type*} [Field K] {α : K} {M : ℕ}
    {U : K[X][Y]} (hU0 : U ≠ 0) (hUM : degX U < M) : U ∉ bivarXIdeal α M := by
  rw [mem_bivarXIdeal_iff]; rintro ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hU0)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Q.coeff j ≠ 0 :=
    not_forall.mp fun h ↦ hQ0 (AddMonoidAlgebra.ext (Finsupp.ext h))
  have hcj := congr_arg (fun p : K[X][Y] ↦ p.coeff j) hQ; rw [Polynomial.coeff_C_mul] at hcj
  have hdeg : M ≤ (U.coeff j).natDegree := by
    rw [hcj, Polynomial.natDegree_mul (pow_ne_zero M (Polynomial.X_sub_C_ne_zero α)) hj,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; omega
  exact absurd (hdeg.trans (coeff_natDegree_le_degX U j)) (by omega)
/-- Over a field `K`, any nonzero pair `(U, V) ≠ (0, 0)` satisfying `U * h_t - V ∈ bivarXIdeal α M`,
`degX U ≤ M - 1` (`1 ≤ M`), and `evalBivarXRingHom α h_t ≠ 0` automatically has `V ≠ 0`. -/
theorem ne_zero_right_of_mem_bivarXIdeal_of_ne_zero {K : Type*} [Field K] {α : K} {M : ℕ}
    (hM : 1 ≤ M) {h_t U V : K[X][Y]} (hh : evalBivarXRingHom α h_t ≠ 0)
    (hsol : U * h_t - V ∈ bivarXIdeal α M) (hU_degX : degX U ≤ M - 1)
    (hne : U ≠ 0 ∨ V ≠ 0) : V ≠ 0 := by
  intro hV0; subst hV0; rw [sub_zero, mem_bivarXIdeal_iff] at hsol
  exact not_mem_bivarXIdeal_of_degX_lt (hne.resolve_right (not_not.mpr rfl)) (by omega)
    (mem_bivarXIdeal_iff.mpr (C_X_sub_C_pow_dvd_of_C_X_sub_C_pow_dvd_mul hh M hsol))
end SplitPredicates

/-! ### 2. Claim 6.4: Nontrivial GCD from Linear Systems -/

section NontrivialGcdClaim

private lemma exists_factor_bivarXIdeal_of_not_mem {K : Type*} [Field K] {α : K}
    {W : K[X][Y]} {M : ℕ} (hW : W ∉ bivarXIdeal α M) :
    ∃ (r : ℕ) (W' : K[X][Y]),
      r < M ∧ W = C ((X - C α) ^ r) * W' ∧ evalBivarXRingHom α W' ≠ 0 := by
  have hW0 : W ≠ 0 := fun h0 ↦ hW (h0 ▸ zero_mem _)
  have hex : ∃ n : ℕ, W ∉ bivarXIdeal α (n + 1) :=
    ⟨degX W, not_mem_bivarXIdeal_of_degX_lt hW0 (Nat.lt_succ_self _)⟩
  classical
  let r := Nat.find hex; have hr_not := Nat.find_spec hex
  have hr_mem : W ∈ bivarXIdeal α r := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · rw [h0, mem_bivarXIdeal_iff, pow_zero, map_one]; exact one_dvd W
    · have hle : ¬ (W ∉ bivarXIdeal α ((r - 1) + 1)) := Nat.find_min hex (by omega)
      rwa [not_not, Nat.sub_add_cancel hpos] at hle
  obtain ⟨W', hW'⟩ := mem_bivarXIdeal_iff.mp hr_mem
  refine ⟨r, W', by by_contra hge; exact hW (bivarXIdeal_antitone α (by omega) hr_mem), hW', ?_⟩
  intro hzero; obtain ⟨Q, hQ⟩ := (C_X_sub_C_dvd_iff_evalBivarXRingHom_eq_zero α W').mpr hzero
  exact hr_not (mem_bivarXIdeal_iff.mpr ⟨Q, by
    conv_lhs => rw [hW', hQ]
    rw [pow_succ, map_mul]; ring⟩)
private lemma bivar_C_mem_bivarXIdeal_of_mul_mem {K : Type*} [Field K] {α : K} {M : ℕ}
    {W h_t : K[X][Y]} {v : K[X]} (hh : 1 ≤ (evalBivarXRingHom α h_t).natDegree)
    (hmem : W * h_t - C v ∈ bivarXIdeal α M) : W ∈ bivarXIdeal α M ∧ C v ∈ bivarXIdeal α M := by
  have hW_mem : W ∈ bivarXIdeal α M := by
    by_contra hW_not
    obtain ⟨r, W', hr_lt, hW_eq, hW'_ne⟩ := exists_factor_bivarXIdeal_of_not_mem hW_not
    have hmem' := bivarXIdeal_antitone α (hr_lt : r + 1 ≤ M) hmem
    rw [mem_bivarXIdeal_iff, pow_succ, map_mul, hW_eq, mul_assoc] at hmem'
    rcases hmem' with ⟨Q, hQ⟩
    have hpow_ne : (C ((X - C α) ^ r) : K[X][Y]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero r (Polynomial.X_sub_C_ne_zero α))
    obtain ⟨v', hv_eq⟩ : (X - C α) ^ r ∣ v := by
      simpa using (Polynomial.C_dvd_iff_dvd_coeff ((X - C α) ^ r) (C v)).mp
        ⟨W' * h_t - C (X - C α) * Q, by linear_combination -hQ⟩ 0
    have hcancel := mul_left_cancel₀ hpow_ne (show C ((X - C α) ^ r) * (W' * h_t - C v') =
        C ((X - C α) ^ r) * (C (X - C α) * Q) by
      have hCv : C v = C ((X - C α) ^ r) * C v' := by rw [hv_eq, map_mul]
      linear_combination hQ + hCv)
    have hev := congrArg (evalBivarXRingHom α) hcancel
    rw [map_mul, evalBivarXRingHom_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, map_zero, zero_mul, map_sub, map_mul, evalBivarXRingHom_C, sub_eq_zero] at hev
    have hdeg : 1 ≤ (evalBivarXRingHom α W' * evalBivarXRingHom α h_t).natDegree := by
      rw [Polynomial.natDegree_mul hW'_ne (fun h0 ↦ by simp [h0] at hh)]; omega
    rw [hev, Polynomial.natDegree_C] at hdeg; omega
  exact ⟨hW_mem, by simpa using sub_mem (Ideal.mul_mem_right h_t _ hW_mem) hmem⟩

/-- General resultant-based nontrivial GCD guarantee: if
`P - g_t * h_t ∈ bivarXIdeal α M`, `1 ≤ deg h_t(α, Y)`, `degX P < M`, `(2 deg_Y P - 1) degX P < M`,
and nonzero `(U, V)` satisfies `U * h_t - V ∈ bivarXIdeal α M`, `V.natDegree ≤ P.natDegree - 1`,
and `degX V ≤ degX P`, then `1 ≤ (gcd V P).natDegree` and `(gcd V P).natDegree < P.natDegree`. -/
theorem one_le_natDegree_gcd_of_hensel_linear_sol {F : Type*} [Field F] [DecidableEq F]
    {P g_t h_t U V : F[X][Y]} {α : F} {M : ℕ} (hP_deg : 1 ≤ P.natDegree)
    (hM_X : degX P < M) (hM_res : (2 * P.natDegree - 1) * degX P < M)
    (hlift : P - g_t * h_t ∈ bivarXIdeal α M) (hh₀ : 1 ≤ (evalBivarXRingHom α h_t).natDegree)
    (hV0 : V ≠ 0) (hsol : U * h_t - V ∈ bivarXIdeal α M)
    (hVY : V.natDegree ≤ P.natDegree - 1) (hVX : degX V ≤ degX P) :
    1 ≤ (gcd V P).natDegree ∧ (gcd V P).natDegree < P.natDegree := by
  have hV_deg : 1 ≤ V.natDegree := by
    by_contra hV0_deg; have hVC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : V.natDegree = 0)
    have hv0 : V.coeff 0 ≠ 0 := fun h0 ↦ hV0 (by rw [hVC, h0, map_zero])
    have hv_deg := (coeff_natDegree_le_degX V 0).trans_lt (hVX.trans_lt hM_X)
    exact not_mem_bivarXIdeal_of_degX_lt (Polynomial.C_ne_zero.mpr hv0) (by rwa [degX_C])
      (bivar_C_mem_bivarXIdeal_of_mul_mem hh₀ (hVC ▸ hsol)).2
  have hsum : (P.natDegree - 1) * degX P + P.natDegree * degX P =
      (2 * P.natDegree - 1) * degX P := by
    rw [← Nat.add_mul, show P.natDegree - 1 + P.natDegree = 2 * P.natDegree - 1 by omega]
  have hΓ_deg : (Polynomial.resultant P V).natDegree < M := by
    have hres := natDegree_resultant_degX_le P V
    have := Nat.mul_le_mul_right (degX P) hVY; have := Nat.mul_le_mul_left P.natDegree hVX; omega
  obtain ⟨p, q, _, _, hbez, _⟩ :=
    exists_mul_add_mul_eq_C_resultant_bivar P V le_rfl le_rfl (Or.inl (by omega))
  have hcomb : (p * g_t + q * U) * h_t - C (Polynomial.resultant P V) ∈ bivarXIdeal α M := by
    rw [show (p * g_t + q * U) * h_t - C (Polynomial.resultant P V) =
        -(p * (P - g_t * h_t) - q * (U * h_t - V)) by rw [← hbez]; ring]
    exact neg_mem (sub_mem (Ideal.mul_mem_left _ p hlift) (Ideal.mul_mem_left _ q hsol))
  have hΓ0 : Polynomial.resultant P V = 0 := by
    by_contra hne
    exact not_mem_bivarXIdeal_of_degX_lt (Polynomial.C_ne_zero.mpr hne) (by rwa [degX_C])
      (bivar_C_mem_bivarXIdeal_of_mul_mem hh₀ hcomb).2
  exact ⟨by rw [gcd_comm]; exact one_le_natDegree_gcd_of_resultant_eq_zero hΓ0,
    (Polynomial.natDegree_le_of_dvd (gcd_dvd_left V P) hV0).trans_lt (by omega)⟩
/-- First-system corollary of `\label{clm:nontrivial-gcd}` for `IsSplitSysUSol P α h_t U V`. -/
theorem clm_nontrivial_gcd_U {F : Type*} [Field F] [DecidableEq F] {P g_t h_t U V : F[X][Y]}
    {α : F} (hP_deg : 1 ≤ P.natDegree)
    (hlift : P - g_t * h_t ∈ bivarXIdeal α (2 ^ splitRounds P))
    (hh₀ : 1 ≤ (evalBivarXRingHom α h_t).natDegree) (hsol : IsSplitSysUSol P α h_t U V) :
    1 ≤ (gcd V P).natDegree ∧ (gcd V P).natDegree < P.natDegree := by
  rcases isSplitSysUSol_iff.mp hsol with ⟨hV0, hcongr, _, hVY, _, hVX⟩
  exact one_le_natDegree_gcd_of_hensel_linear_sol hP_deg (degX_lt_two_pow_splitRounds hP_deg)
    (two_mul_sub_one_mul_degX_lt_two_pow_splitRounds P) hlift hh₀ hV0 hcongr hVY hVX
/-- Second-system corollary of `\label{clm:nontrivial-gcd}` for
`IsSplitSysESol P α g_t E F_poly`. -/
theorem clm_nontrivial_gcd_E {F : Type*} [Field F] [DecidableEq F]
    {P g_t h_t E F_poly : F[X][Y]} {α : F} (hP_deg : 1 ≤ P.natDegree)
    (hlift : P - g_t * h_t ∈ bivarXIdeal α (2 ^ splitRounds P))
    (hg₀ : 1 ≤ (evalBivarXRingHom α g_t).natDegree) (hsol : IsSplitSysESol P α g_t E F_poly) :
    1 ≤ (gcd F_poly P).natDegree ∧ (gcd F_poly P).natDegree < P.natDegree := by
  rcases isSplitSysESol_iff.mp hsol with ⟨hF0, hcongr, _, hFY, _, hFX⟩
  rw [mul_comm g_t h_t] at hlift
  exact one_le_natDegree_gcd_of_hensel_linear_sol hP_deg (degX_lt_two_pow_splitRounds hP_deg)
    (two_mul_sub_one_mul_degX_lt_two_pow_splitRounds P) hlift hg₀ hF0 hcongr hFY hFX
end NontrivialGcdClaim
/-! ### 3. Finite-Horizon Bounded-Degree Hensel Unit Equivalence -/
section FiniteHorizonHenselUnit
private lemma horizon_deg_arith {d D i nW nM nu nWu nMu : ℕ}
    (hu : nu ≤ d * 5 ^ (i + 1) + max (D + 2 * nM + nW) (d * 5 ^ (i + 1)))
    (hWu : nWu ≤ nW + nu) (hMu : nMu ≤ 2 * nM + nW + nu)
    (hdeg : (i = 0 ∧ nW = 0 ∧ nM = 0) ∨
      (1 ≤ i ∧ 2 * nW ≤ 3 * (d + D) * 10 ^ i ∧ 2 * nM ≤ 3 * (d + D) * 10 ^ i)) :
    2 * nWu ≤ 3 * (d + D) * 10 ^ (i + 1) ∧ 2 * nMu ≤ 3 * (d + D) * 10 ^ (i + 1) := by
  rcases hdeg with ⟨rfl, rfl, rfl⟩ | ⟨hi_pos, hW_le, hM_le⟩
  · have := max_le (by omega : D + 2 * 0 + 0 ≤ D + 5 * d) (by omega : d * 5 ^ 1 ≤ D + 5 * d); omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi_pos
    have := Nat.pow_le_pow_left (by decide : 5 ≤ 10) k; have := Nat.one_le_pow k 10 (by decide)
    have h10s : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have h5s : 2 * 5 ^ (k + 1 + 1) = 50 * 5 ^ k := by ring
    have hpow5 : 2 * (d * 5 ^ (k + 1 + 1)) ≤ 5 * ((d + D) * 10 ^ (k + 1)) := by nlinarith
    have h2D : 2 * D ≤ (d + D) * 10 ^ (k + 1) := by nlinarith
    have hW' : 2 * nW ≤ 3 * ((d + D) * 10 ^ (k + 1)) := by linear_combination hW_le
    have hM' : 2 * nM ≤ 3 * ((d + D) * 10 ^ (k + 1)) := by linear_combination hM_le
    have h3p : 3 * (d + D) * 10 ^ (k + 1 + 1) = 30 * ((d + D) * 10 ^ (k + 1)) := by ring
    have hmax2 : 2 * max (D + 2 * nM + nW) (d * 5 ^ (k + 1 + 1)) ≤
        10 * ((d + D) * 10 ^ (k + 1)) := by
      rcases le_total (D + 2 * nM + nW) (d * 5 ^ (k + 1 + 1)) with h | h <;>
        [rw [max_eq_right h]; rw [max_eq_left h]] <;> omega
    omega
/-- Finite-horizon version of `exists_henselQuadIter_unit_factors`: if `(g' i, h' i)` satisfies the
bounded-degree and congruence invariants only for `i ≤ t`, then at step `t` there exist
`W_t, M_t : R[X][Y]` of total degree `≤ 2 * (d + D) * 10 ^ t` such that
`g' t - (henselQuadIter P g₀ h₀ a₀ b₀ t).1 * W_t ∈ bivarXIdeal α (2 ^ t)` and
`h' t - (henselQuadIter P g₀ h₀ a₀ b₀ t).2.1 * M_t ∈ bivarXIdeal α (2 ^ t)`. -/
theorem exists_henselQuadIter_unit_at_step {R : Type*} [CommRing R] {α : R}
    {P g₀ h₀ a₀ b₀ : R[X][Y]} {d D t : ℕ} {g' h' : ℕ → R[X][Y]}
    (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1) (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1)
    (hdP : totDeg P ≤ d) (hdg₀ : totDeg g₀ ≤ d) (hdh₀ : totDeg h₀ ≤ d)
    (hda₀ : totDeg a₀ ≤ d) (hdb₀ : totDeg b₀ ≤ d)
    (hdg' : ∀ i ≤ t, totDeg (g' i) ≤ D) (hdh' : ∀ i ≤ t, totDeg (h' i) ≤ D)
    (hP' : ∀ i ≤ t, P - g' i * h' i ∈ bivarXIdeal α (2 ^ i))
    (hstep_g' : ∀ i < t, g' (i + 1) - g' i ∈ bivarXIdeal α (2 ^ i))
    (hstep_h' : ∀ i < t, h' (i + 1) - h' i ∈ bivarXIdeal α (2 ^ i))
    (hbase_g' : g' 0 - g₀ ∈ bivarXIdeal α 1) (hbase_h' : h' 0 - h₀ ∈ bivarXIdeal α 1) :
    ∃ W_t M_t : R[X][Y],
      totDeg W_t ≤ 2 * (d + D) * 10 ^ t ∧ totDeg M_t ≤ 2 * (d + D) * 10 ^ t ∧
      g' t - (henselQuadIter P g₀ h₀ a₀ b₀ t).1 * W_t ∈ bivarXIdeal α (2 ^ t) ∧
      h' t - (henselQuadIter P g₀ h₀ a₀ b₀ t).2.1 * M_t ∈ bivarXIdeal α (2 ^ t) := by
  have h20 : totDeg (2 : R[X][Y]) = 0 := by
    rw [← map_ofNat C 2, totDeg_C, ← map_ofNat C 2, Polynomial.natDegree_C]
  have hmain : ∀ k ≤ t, ∃ W M : R[X][Y],
      ((k = 0 ∧ totDeg W = 0 ∧ totDeg M = 0) ∨ (1 ≤ k ∧
        2 * totDeg W ≤ 3 * (d + D) * 10 ^ k ∧ 2 * totDeg M ≤ 3 * (d + D) * 10 ^ k)) ∧
      W * M - 1 ∈ bivarXIdeal α (2 ^ k) ∧
      g' k - (henselQuadIter P g₀ h₀ a₀ b₀ k).1 * W ∈ bivarXIdeal α (2 ^ k) ∧
      h' k - (henselQuadIter P g₀ h₀ a₀ b₀ k).2.1 * M ∈ bivarXIdeal α (2 ^ k) ∧
      h' k * W - (henselQuadIter P g₀ h₀ a₀ b₀ k).2.1 ∈ bivarXIdeal α (2 ^ k) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨1, 1, Or.inl ⟨rfl, totDeg_one, totDeg_one⟩, by simp [zero_mem],
        by simpa using hbase_g', by simpa using hbase_h', by simpa using hbase_h'⟩
    | succ i ih =>
      obtain ⟨W, M, hdeg, hWM, hg_i, _, hhW_i⟩ := ih (Nat.le_of_succ_le hk)
      set I := bivarXIdeal α 1; set m := 2 ^ i; set Mt := M * (2 - W * M)
      set t' := henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)
      let u := t'.2.2.1 * (g' (i + 1) * Mt - t'.1) - t'.2.2.2 * (h' (i + 1) * W - t'.2.1)
      have hIm : bivarXIdeal α m = I ^ m := (bivarXIdeal_one_pow α m).symm
      have hI2m : bivarXIdeal α (2 ^ (i + 1)) = I ^ (2 * m) := by
        rw [pow_succ', ← bivarXIdeal_one_pow]
      obtain ⟨hP_i, hbez_i⟩ := henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ i
      have hP'_next := hP' (i + 1) hk; have hsg := hstep_g' i hk; have hsh := hstep_h' i hk
      rw [hIm] at hWM hg_i hhW_i hsg hsh hP_i hbez_i; rw [hI2m] at hP'_next
      have hWM2 : (W * M - 1) * (W * M - 1) ∈ I ^ (2 * m) := by
        rw [Nat.two_mul, pow_add]; exact Ideal.mul_mem_mul hWM hWM
      have hWMt : W * Mt - 1 ∈ I ^ (2 * m) := by convert neg_mem hWM2 using 1; simp only [Mt]; ring
      have hMd : Mt - M ∈ I ^ m := by
        convert neg_mem (Ideal.mul_mem_left _ M hWM) using 1; simp only [Mt]; ring
      have hPt : P - (g' (i + 1) * Mt) * (h' (i + 1) * W) ∈ I ^ (2 * m) := by
        convert sub_mem hP'_next (Ideal.mul_mem_left _ (g' (i + 1) * h' (i + 1)) hWMt) using 1; ring
      have hgt : g' (i + 1) * Mt - (henselQuadIter P g₀ h₀ a₀ b₀ i).1 ∈ I ^ m := by
        convert add_mem (add_mem (add_mem (Ideal.mul_mem_left _ (g' (i + 1)) hMd)
          (Ideal.mul_mem_right M _ hsg)) (Ideal.mul_mem_right M _ hg_i))
          (Ideal.mul_mem_left _ (henselQuadIter P g₀ h₀ a₀ b₀ i).1 hWM) using 1; ring
      have hht : h' (i + 1) * W - (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∈ I ^ m := by
        convert add_mem (Ideal.mul_mem_right W _ hsh) hhW_i using 1; ring
      obtain ⟨hu_mem, hg_u, hh_u⟩ := henselQuadStep_unique hP_i hbez_i hPt hgt hht
      rw [← henselQuadIter_succ P g₀ h₀ a₀ b₀ i] at hu_mem hg_u hh_u
      have hu2 : u * u ∈ I ^ (2 * m) := by
        rw [Nat.two_mul, pow_add]; exact Ideal.mul_mem_mul hu_mem hu_mem
      have hMt : totDeg Mt ≤ 2 * totDeg M + totDeg W := by
        have h2wm := (totDeg_sub_le 2 (W * M)).trans (max_le (by rw [h20]; omega)
          (totDeg_mul_le W M))
        exact (totDeg_mul_le M (2 - W * M)).trans (by omega)
      obtain ⟨hdg_n, hdh_n, hda_n, hdb_n⟩ :=
        totDeg_henselQuadIter_le hdP hdg₀ hdh₀ hda₀ hdb₀ (i + 1)
      have := hdg' (i + 1) hk; have := hdh' (i + 1) hk
      set B := max (D + 2 * totDeg M + totDeg W) (d * 5 ^ (i + 1))
      have hs1 : totDeg (g' (i + 1) * Mt - t'.1) ≤ B := (totDeg_sub_le _ _).trans
        (max_le ((totDeg_mul_le _ _).trans (by
          have := le_max_left (D + 2 * totDeg M + totDeg W) (d * 5 ^ (i + 1)); omega))
          (hdg_n.trans (le_max_right _ _)))
      have hs2 : totDeg (h' (i + 1) * W - t'.2.1) ≤ B := (totDeg_sub_le _ _).trans
        (max_le ((totDeg_mul_le _ _).trans (by
          have := le_max_left (D + 2 * totDeg M + totDeg W) (d * 5 ^ (i + 1)); omega))
          (hdh_n.trans (le_max_right _ _)))
      have hu_le : totDeg u ≤ d * 5 ^ (i + 1) + B := (totDeg_sub_le _ _).trans
        (max_le ((totDeg_mul_le _ _).trans (Nat.add_le_add hda_n hs1))
          ((totDeg_mul_le _ _).trans (Nat.add_le_add hdb_n hs2)))
      have h1pu := (totDeg_add_le 1 u).trans (max_le (by rw [totDeg_one]; omega) le_rfl)
      have h1mu := (totDeg_sub_le 1 u).trans (max_le (by rw [totDeg_one]; omega) le_rfl)
      obtain ⟨hWd, hMd⟩ := horizon_deg_arith hu_le
        ((totDeg_mul_le W (1 + u)).trans (Nat.add_le_add_left h1pu _))
        ((totDeg_mul_le Mt (1 - u)).trans (Nat.add_le_add hMt h1mu)) hdeg
      refine ⟨W * (1 + u), Mt * (1 - u), Or.inr ⟨Nat.succ_pos i, hWd, hMd⟩, ?_⟩
      rw [hI2m]; refine ⟨?_, ?_, ?_, ?_⟩
      · convert sub_mem (Ideal.mul_mem_right (1 - u * u) _ hWMt) hu2 using 1; ring
      · convert sub_mem (Ideal.mul_mem_left _ W hg_u)
          (Ideal.mul_mem_left _ (g' (i + 1)) hWMt) using 1; ring
      · convert sub_mem (Ideal.mul_mem_left _ Mt hh_u)
          (Ideal.mul_mem_left _ (h' (i + 1)) hWMt) using 1; ring
      · convert sub_mem (Ideal.mul_mem_left _ (1 + u) hh_u)
          (Ideal.mul_mem_left _ t'.2.1 hu2) using 1; ring
  obtain ⟨W_t, M_t, hdeg_t, _, hg_t, hh_t, _⟩ := hmain t le_rfl
  have h34 : 3 * (d + D) * 10 ^ t ≤ 2 * (2 * (d + D) * 10 ^ t) := by
    have := Nat.mul_le_mul_right ((d + D) * 10 ^ t) (by omega : 3 ≤ 4); linarith
  refine ⟨W_t, M_t, ?_, ?_, hg_t, hh_t⟩
  · rcases hdeg_t with ⟨_, h0, _⟩ | ⟨_, hle, _⟩ <;> [rw [h0]; skip] <;> omega
  · rcases hdeg_t with ⟨_, _, h0⟩ | ⟨_, _, hle⟩ <;> [rw [h0]; skip] <;> omega
end FiniteHorizonHenselUnit
/-! ### 4. Claim 6.5: Classification on Empty Linear Systems -/
section NoSolutionClaim

private lemma mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero {R : Type*} [CommRing R] {α : R}
    {Q : R[X][Y]} (hQ : evalBivarXRingHom α Q = 0) : Q ∈ bivarXIdeal α 1 := by
  rw [mem_bivarXIdeal_iff, pow_one, Polynomial.C_dvd_iff_dvd_coeff]; intro j
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← coeff_evalBivarXRingHom, hQ,
    Polynomial.coeff_zero]
private lemma totDeg_mul_eq_add {F : Type*} [Field F] {P Q : F[X][Y]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : totDeg (P * Q) = totDeg P + totDeg Q := by
  classical
  refine le_antisymm (totDeg_mul_le P Q) ?_
  have hmax : ∀ {R : F[X][Y]}, R ≠ 0 → ∃ a i : ℕ, (R.coeff a).coeff i ≠ 0 ∧ i + a = totDeg R ∧
      (∀ j k : ℕ, (R.coeff j).coeff k ≠ 0 →
        k + j ≤ i + a ∧ (k + j = i + a → j ≤ a)) := by
    intro R hR
    obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup R.support
      (Polynomial.support_nonempty.mpr hR) (fun j ↦ (R.coeff j).natDegree + j)
    let S := R.support.filter fun j ↦ (R.coeff j).natDegree + j = totDeg R
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, by rw [totDeg_apply, hsup]⟩⟩
    let a := S.max' hS; have ha := Finset.mem_filter.mp (S.max'_mem hS)
    refine ⟨a, (R.coeff a).natDegree, Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.mem_support_iff.mp ha.1), ha.2, fun j k hjk ↦ ?_⟩
    have hjs : j ∈ R.support := Polynomial.mem_support_iff.mpr fun h0 ↦ hjk (by rw [h0]; rfl)
    have hkj := Polynomial.le_natDegree_of_ne_zero hjk
    have hjtot : (R.coeff j).natDegree + j ≤ totDeg R :=
      (totDeg_apply R).symm ▸ Finset.le_sup (f := fun m ↦ (R.coeff m).natDegree + m) hjs
    have haeq : (R.coeff a).natDegree + a = totDeg R := ha.2
    exact ⟨by omega, fun heq ↦ Finset.le_max' S j (Finset.mem_filter.mpr ⟨hjs, by omega⟩)⟩
  obtain ⟨a₁, i₁, hne₁, htot₁, hle_P⟩ := hmax hP; obtain ⟨a₂, i₂, hne₂, htot₂, hle_Q⟩ := hmax hQ
  have hcoeff_prod : ((P * Q).coeff (a₁ + a₂)).coeff (i₁ + i₂) =
      (P.coeff a₁).coeff i₁ * (Q.coeff a₂).coeff i₂ := by
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single_of_mem (a₁, a₂) (Finset.mem_antidiagonal.mpr rfl)]
    · rw [Polynomial.coeff_mul,
        Finset.sum_eq_single_of_mem (i₁, i₂) (Finset.mem_antidiagonal.mpr rfl)]
      intro ⟨u, v⟩ huv hne; rw [Finset.mem_antidiagonal] at huv; by_contra! hz
      have := (hle_P a₁ u (left_ne_zero_of_mul hz)).1
      have := (hle_Q a₂ v (right_ne_zero_of_mul hz)).1; exact hne (Prod.ext (by omega) (by omega))
    · intro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab; rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv; by_contra! hz
      have hPa := hle_P a u (left_ne_zero_of_mul hz)
      have hQb := hle_Q b v (right_ne_zero_of_mul hz)
      have := hPa.2 (by have := hPa.1; have := hQb.1; omega)
      have := hQb.2 (by have := hPa.1; have := hQb.1; omega)
      exact hne (Prod.ext (by omega) (by omega))
  have hne : ((P * Q).coeff (a₁ + a₂)).coeff (i₁ + i₂) ≠ 0 := hcoeff_prod ▸ mul_ne_zero hne₁ hne₂
  have := Polynomial.le_natDegree_of_ne_zero hne
  have : ((P * Q).coeff (a₁ + a₂)).natDegree + (a₁ + a₂) ≤ totDeg (P * Q) :=
    (totDeg_apply (P * Q)).symm ▸ Finset.le_sup (f := fun k ↦ ((P * Q).coeff k).natDegree + k)
      (Polynomial.mem_support_iff.mpr fun h0 ↦ hne (by rw [h0]; rfl))
  omega
private lemma totDeg_le_of_dvd {F : Type*} [Field F] {P Q : F[X][Y]} (hdvd : Q ∣ P)
    (hP : P ≠ 0) : totDeg Q ≤ totDeg P := by
  rcases hdvd with ⟨R, rfl⟩
  rw [totDeg_mul_eq_add (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)]; omega
private lemma exists_bezout_natDegree_le_of_isCoprime {F : Type*} [Field F]
    {g h : F[X]} (hg : g ≠ 0) (hh : h ≠ 0) (hcop : IsCoprime g h) :
    ∃ a b : F[X], a * g + b * h = 1 ∧ a.natDegree ≤ h.natDegree ∧ b.natDegree ≤ g.natDegree := by
  classical
  by_cases hg0 : g.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hg0] at hg ⊢
    exact ⟨C (g.coeff 0)⁻¹, 0, by rw [zero_mul, add_zero, ← map_mul,
      inv_mul_cancel₀ (fun h0 ↦ hg (by simp [h0])), map_one], by simp, by simp⟩
  · by_cases hh0 : h.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hh0] at hh ⊢
      exact ⟨0, C (h.coeff 0)⁻¹, by rw [zero_mul, zero_add, ← map_mul,
        inv_mul_cancel₀ (fun h0 ↦ hh (by simp [h0])), map_one], by simp, by simp⟩
    · obtain ⟨u, v, huv⟩ := hcop; let a := u % h; let b := v + (u / h) * g
      have hab : a * g + b * h = 1 := by
        have := EuclideanDomain.div_add_mod u h
        calc a * g + b * h = (a + h * (u / h)) * g + v * h := by dsimp only [b]; ring
          _ = u * g + v * h := by rw [add_comm a (h * (u / h)), this]
          _ = 1 := huv
      have ha_le : a.natDegree < h.natDegree := by
        by_cases ha0 : a = 0; · simp [ha0]; omega
        have := Polynomial.degree_mod_lt u hh
        rw [Polynomial.degree_eq_natDegree ha0, Polynomial.degree_eq_natDegree hh] at this
        exact Nat.cast_lt.mp this
      have hb_le : b.natDegree ≤ g.natDegree := by
        by_cases hb0 : b = 0; · simp [hb0]
        have hbh : (b * h).natDegree = (1 - a * g).natDegree := by
          rw [show b * h = 1 - a * g by linear_combination hab]
        have := Polynomial.natDegree_sub_le 1 (a * g); rw [Polynomial.natDegree_one] at this
        have := Polynomial.natDegree_mul_le (p := a) (q := g)
        rw [Polynomial.natDegree_mul hb0 hh] at hbh; omega
      exact ⟨a, b, hab, ha_le.le, hb_le⟩
private noncomputable def bivarModXSubCPow {F : Type*} [Field F] (Q : F[X][Y]) (α : F)
    (M : ℕ) : F[X][Y] :=
  ∑ j ∈ Q.support, Polynomial.monomial j (Q.coeff j %ₘ ((X - C α) ^ M))
private lemma bivar_modXSubCPow_mem_and_deg {F : Type*} [Field F] (Q : F[X][Y]) (α : F)
    (M : ℕ) (hM : 1 ≤ M) :
    let R := bivarModXSubCPow Q α M
    Q - R ∈ bivarXIdeal α M ∧ degX R ≤ M - 1 ∧ R.natDegree ≤ Q.natDegree := by
  dsimp only; set m : F[X] := (X - C α) ^ M; set R : F[X][Y] := bivarModXSubCPow Q α M
  have hm_deg : m.natDegree = M := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hcoeffR : ∀ j : ℕ, R.coeff j = Q.coeff j %ₘ m := fun j ↦ by
    classical
    simp only [R, bivarModXSubCPow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']; split_ifs with hj
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.zero_modByMonic]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_bivarXIdeal_iff, Polynomial.C_dvd_iff_dvd_coeff]; intro j
    rw [Polynomial.coeff_sub, hcoeffR j]
    rcases Polynomial.dvd_modByMonic_sub (Q.coeff j) m with ⟨q, hq⟩
    exact ⟨-q, by linear_combination -hq⟩
  · rw [degX_le_iff]; intro j; rw [hcoeffR j]
    have hm_ne1 : m ≠ 1 := fun h1 ↦ by
      have := congr_arg Polynomial.natDegree h1; simp [hm_deg] at this; omega
    have hm_mon : m.Monic := (Polynomial.monic_X_sub_C α).pow M
    have := Polynomial.natDegree_modByMonic_lt (Q.coeff j) hm_mon hm_ne1; omega
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
    rw [hcoeffR j, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.zero_modByMonic]
private lemma solve_U_from_factor_split {F : Type*} [Field F] {P g₀ h₀ a₀ b₀ A_fac Q_sub : F[X][Y]}
    {α : F} {g_sub h_sub : F[X]} (hP0 : P ≠ 0) (hP_fact : P = A_fac * Q_sub)
    (hA_deg : 1 ≤ A_fac.natDegree) (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1)
    (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1) (hdg₀ : totDeg g₀ ≤ totDeg P)
    (hdh₀ : totDeg h₀ ≤ totDeg P) (hda₀ : totDeg a₀ ≤ totDeg P) (hdb₀ : totDeg b₀ ≤ totDeg P)
    (hgs0 : g_sub ≠ 0) (hhs0 : h_sub ≠ 0) (hQ_spec : evalBivarXRingHom α Q_sub = g_sub * h_sub)
    (hcop_sub : IsCoprime g_sub h_sub) (hg_compat : A_fac * embedY g_sub - g₀ ∈ bivarXIdeal α 1)
    (hh_compat : embedY h_sub - h₀ ∈ bivarXIdeal α 1) : ∃ U V : F[X][Y],
      IsSplitSysUSol P α (henselQuadIter P g₀ h₀ a₀ b₀ (splitRounds P)).2.1 U V := by
  set d := totDeg P; set t := splitRounds P
  have hA0 := left_ne_zero_of_mul (hP_fact ▸ hP0); have hQ0 := right_ne_zero_of_mul (hP_fact ▸ hP0)
  have hdA := totDeg_le_of_dvd ⟨Q_sub, hP_fact⟩ hP0
  have hdQ := totDeg_le_of_dvd ⟨A_fac, by rw [hP_fact, mul_comm]⟩ hP0
  have hdg_sub : g_sub.natDegree ≤ d := (by rw [Polynomial.natDegree_mul hgs0 hhs0]; omega :
    g_sub.natDegree ≤ (g_sub * h_sub).natDegree).trans
    ((hQ_spec ▸ totDeg_evalBivarX_le α Q_sub).trans hdQ)
  have hdh_sub : h_sub.natDegree ≤ d := (by rw [Polynomial.natDegree_mul hgs0 hhs0]; omega :
    h_sub.natDegree ≤ (g_sub * h_sub).natDegree).trans
    ((hQ_spec ▸ totDeg_evalBivarX_le α Q_sub).trans hdQ)
  obtain ⟨a_sub, b_sub, hab_sub, ha_sub_le, hb_sub_le⟩ :=
    exists_bezout_natDegree_le_of_isCoprime hgs0 hhs0 hcop_sub
  have hQ_base : Q_sub - embedY g_sub * embedY h_sub ∈ bivarXIdeal α 1 :=
    mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero (by
      rw [map_sub, map_mul, evalBivarXRingHom_embedY, evalBivarXRingHom_embedY, hQ_spec, sub_self])
  have hbez_sub : embedY a_sub * embedY g_sub + embedY b_sub * embedY h_sub - 1 ∈
      bivarXIdeal α 1 := mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero (by
    simp only [map_sub, map_add, map_mul, map_one, evalBivarXRingHom_embedY, hab_sub, sub_self])
  let subIter := henselQuadIter Q_sub (embedY g_sub) (embedY h_sub) (embedY a_sub) (embedY b_sub)
  have hdeg_sub := totDeg_henselQuadIter_le hdQ (by rw [totDeg_embedY]; exact hdg_sub)
    (by rw [totDeg_embedY]; exact hdh_sub) (by rw [totDeg_embedY]; exact ha_sub_le.trans hdh_sub)
    (by rw [totDeg_embedY]; exact hb_sub_le.trans hdg_sub)
  have h5_mono : ∀ i ≤ t, 5 ^ i ≤ 5 ^ t := fun i hi ↦ Nat.pow_le_pow_right (by decide) hi
  obtain ⟨_, M_t, _, hM_deg, _, hh_unit⟩ := exists_henselQuadIter_unit_at_step
    (d := d) (D := d + d * 5 ^ t) (t := t) hP₀ hbez₀ le_rfl hdg₀ hdh₀ hda₀ hdb₀
    (fun i hi ↦ (totDeg_mul_le _ _).trans (Nat.add_le_add hdA
      ((hdeg_sub i).1.trans (Nat.mul_le_mul_left d (h5_mono i hi)))))
    (fun i hi ↦ ((hdeg_sub i).2.1.trans
      (Nat.mul_le_mul_left d (h5_mono i hi))).trans (Nat.le_add_left _ _))
    (fun i _ ↦ by
      rw [show P - A_fac * (subIter i).1 * (subIter i).2.1 =
          A_fac * (Q_sub - (subIter i).1 * (subIter i).2.1) by rw [hP_fact]; ring]
      exact Ideal.mul_mem_left _ A_fac (henselQuadIter_mem_bivarXIdeal hQ_base hbez_sub i).1)
    (fun i _ ↦ by
      have hsg := (henselQuadIter_sub_pred_mem_bivarXIdeal hQ_base hbez_sub (Nat.le_add_left 1 i)).1
      rw [Nat.add_sub_cancel] at hsg
      rw [show A_fac * (subIter (i + 1)).1 - A_fac * (subIter i).1 =
          A_fac * ((subIter (i + 1)).1 - (subIter i).1) by ring]
      exact Ideal.mul_mem_left _ A_fac hsg)
    (fun i _ ↦ by
      have hsh := (henselQuadIter_sub_pred_mem_bivarXIdeal hQ_base hbez_sub (Nat.le_add_left 1 i)).2
      rwa [Nat.add_sub_cancel] at hsh)
    (by rw [henselQuadIter_zero]; exact hg_compat) (by rw [henselQuadIter_zero]; exact hh_compat)
  set U0 := (subIter t).1 * M_t; set U := bivarModXSubCPow U0 α (2 ^ t)
  obtain ⟨hU_mod, hU_degX, hU_natDeg⟩ :=
    bivar_modXSubCPow_mem_and_deg U0 α (2 ^ t) (Nat.one_le_pow t 2 (by decide))
  have hsol_mem : U * (henselQuadIter P g₀ h₀ a₀ b₀ t).2.1 - Q_sub ∈ bivarXIdeal α (2 ^ t) := by
    set h_t := (henselQuadIter P g₀ h₀ a₀ b₀ t).2.1
    rw [show U * h_t - Q_sub = -(U0 - U) * h_t - (subIter t).1 * ((subIter t).2.1 - h_t * M_t) -
        (Q_sub - (subIter t).1 * (subIter t).2.1) by dsimp only [U0]; ring]
    exact sub_mem (sub_mem (Ideal.mul_mem_right _ _ (neg_mem hU_mod))
      (Ideal.mul_mem_left _ _ hh_unit)) (henselQuadIter_mem_bivarXIdeal hQ_base hbez_sub t).1
  have hU_nat_le : U.natDegree ≤ splitDegBound P := by
    have h2_le_5t := (by decide : 2 ≤ 5 ^ 1).trans
      (Nat.pow_le_pow_right (by decide) (one_le_splitRounds P))
    have hdd : d + (d + d * 5 ^ t) ≤ 2 * d * 5 ^ t := by
      have := Nat.mul_le_mul_left d h2_le_5t; linarith
    have hM_50 : totDeg M_t ≤ 4 * d * 50 ^ t :=
      (hM_deg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdd))).trans_eq
        (by rw [show (50 : ℕ) = 5 * 10 by decide, mul_pow]; ring)
    have hU0_tot : totDeg U0 ≤ 5 * d * 50 ^ t := by
      have h5 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by decide : 5 ≤ 50) t)
      have := (totDeg_mul_le _ M_t).trans (Nat.add_le_add (hdeg_sub t).1 hM_50); linarith
    exact (hU_natDeg.trans (natDegree_le_totDeg U0)).trans
      (hU0_tot.trans (Nat.mul_le_mul_right _ (by nlinarith)))
  exact ⟨U, Q_sub, isSplitSysUSol_iff.mpr ⟨hQ0, hsol_mem, hU_nat_le,
    by rw [hP_fact, Polynomial.natDegree_mul hA0 hQ0]; omega, hU_degX,
    degX_of_dvd ⟨A_fac, by rw [hP_fact, mul_comm]⟩ hP0⟩⟩
private lemma solve_E_from_factor_split {F : Type*} [Field F] {P g₀ h₀ a₀ b₀ Q_sub B_fac : F[X][Y]}
    {α : F} {g_sub h_sub : F[X]} (hP0 : P ≠ 0) (hP_fact : P = Q_sub * B_fac)
    (hB_deg : 1 ≤ B_fac.natDegree) (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1)
    (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1) (hdg₀ : totDeg g₀ ≤ totDeg P)
    (hdh₀ : totDeg h₀ ≤ totDeg P) (hda₀ : totDeg a₀ ≤ totDeg P) (hdb₀ : totDeg b₀ ≤ totDeg P)
    (hgs0 : g_sub ≠ 0) (hhs0 : h_sub ≠ 0) (hQ_spec : evalBivarXRingHom α Q_sub = g_sub * h_sub)
    (hcop_sub : IsCoprime g_sub h_sub) (hg_compat : embedY g_sub - g₀ ∈ bivarXIdeal α 1)
    (hh_compat : embedY h_sub * B_fac - h₀ ∈ bivarXIdeal α 1) : ∃ E F_poly : F[X][Y],
      IsSplitSysESol P α (henselQuadIter P g₀ h₀ a₀ b₀ (splitRounds P)).1 E F_poly := by
  have heq_iter : ∀ i : ℕ,
      (henselQuadIter P h₀ g₀ b₀ a₀ i).1 = (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∧
      (henselQuadIter P h₀ g₀ b₀ a₀ i).2.1 = (henselQuadIter P g₀ h₀ a₀ b₀ i).1 ∧
      (henselQuadIter P h₀ g₀ b₀ a₀ i).2.2.1 = (henselQuadIter P g₀ h₀ a₀ b₀ i).2.2.2 ∧
      (henselQuadIter P h₀ g₀ b₀ a₀ i).2.2.2 = (henselQuadIter P g₀ h₀ a₀ b₀ i).2.2.1 := fun i ↦ by
    induction i with
    | zero => simp [henselQuadIter_zero]
    | succ k ih =>
      rcases ih with ⟨h1, h2, h3, h4⟩
      simp only [henselQuadIter_succ, henselQuadStep_fst, henselQuadStep_snd_fst,
        henselQuadStep_snd_snd_fst, henselQuadStep_snd_snd_snd, h1, h2, h3, h4]
      exact ⟨by ring, by ring, by ring, by ring⟩
  obtain ⟨E, F_poly, hsolU⟩ := solve_U_from_factor_split (P := P) (g₀ := h₀) (h₀ := g₀)
    (a₀ := b₀) (b₀ := a₀) (A_fac := B_fac) (Q_sub := Q_sub) (α := α)
    (g_sub := h_sub) (h_sub := g_sub) hP0 (by rw [hP_fact, mul_comm]) hB_deg
    (by simpa only [mul_comm h₀ g₀] using hP₀)
    (by simpa only [add_comm (b₀ * h₀) (a₀ * g₀)] using hbez₀)
    hdh₀ hdg₀ hdb₀ hda₀ hhs0 hgs0 (by rw [hQ_spec, mul_comm]) hcop_sub.symm
    (by simpa [mul_comm] using hh_compat) hg_compat
  rw [(heq_iter (splitRounds P)).2.1] at hsolU
  exact ⟨E, F_poly, isSplitSysESol_iff.mpr (isSplitSysUSol_iff.mp hsolU)⟩

/-- Classification when neither Step-3 linear system admits a solution: if `P` is primitive, `1
≤ localRootMult P α β`,
`1 ≤ (localRootCofactor P α β).natDegree`, `(a₀, b₀)` satisfies the base Bézout congruence with
`totDeg a₀, totDeg b₀ ≤ totDeg P`, and neither `IsSplitSysUSol` nor `IsSplitSysESol` has a
solution at round `splitRounds P`, then `localPartA P α β = 1` and `localPartB P α β = 1`, hence
`Associated P (localPartC P α β * localPartD P α β)` and `IsSplitOutput P α β 1 1`. -/
theorem clm_linear_system_no_sol {F : Type*} [Field F] {P a₀ b₀ : F[X][Y]} {α β : F}
    (hP : P.IsPrimitive) (hm : 1 ≤ localRootMult P α β)
    (hpHat : 1 ≤ (localRootCofactor P α β).natDegree)
    (hbez₀ : a₀ * embedY ((X - C β) ^ localRootMult P α β) +
      b₀ * embedY (localRootCofactor P α β) - 1 ∈ bivarXIdeal α 1)
    (hda₀ : totDeg a₀ ≤ totDeg P) (hdb₀ : totDeg b₀ ≤ totDeg P)
    (hnoU : ¬ ∃ U V : F[X][Y],
      IsSplitSysUSol P α (henselQuadIter P (embedY ((X - C β) ^ localRootMult P α β))
        (embedY (localRootCofactor P α β)) a₀ b₀ (splitRounds P)).2.1 U V)
    (hnoE : ¬ ∃ E F_poly : F[X][Y],
      IsSplitSysESol P α (henselQuadIter P (embedY ((X - C β) ^ localRootMult P α β))
        (embedY (localRootCofactor P α β)) a₀ b₀ (splitRounds P)).1 E F_poly) :
    localPartA P α β = 1 ∧ localPartB P α β = 1 ∧
      Associated P (localPartC P α β * localPartD P α β) ∧ IsSplitOutput P α β 1 1 := by
  set m := localRootMult P α β; set pHat := localRootCofactor P α β
  set g₀ := embedY ((X - C β) ^ m); set h₀ := embedY pHat
  have hP0 := hP.ne_zero; have hP_ev := evalBivarXRingHom_ne_zero_of_isPrimitive hP α
  have hpHat0 : pHat ≠ 0 := fun h0 ↦ by simp [h0] at hpHat
  have hP_base : P - g₀ * h₀ ∈ bivarXIdeal α 1 := mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero (by
    simp only [map_sub, map_mul, g₀, h₀, evalBivarXRingHom_embedY]
    rw [evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β, sub_self])
  have hP_ev_deg : 1 ≤ (evalBivarXRingHom α P).natDegree := by
    rw [natDegree_evalBivarXRingHom_eq_add hP_ev β]; omega
  have hdg₀ : totDeg g₀ ≤ totDeg P := by
    rw [totDeg_embedY, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have : m ≤ (evalBivarXRingHom α P).natDegree := by
      rw [natDegree_evalBivarXRingHom_eq_add hP_ev β]; omega
    exact this.trans (totDeg_evalBivarX_le α P)
  have hdh₀ : totDeg h₀ ≤ totDeg P := by
    rw [totDeg_embedY]
    have : pHat.natDegree ≤ (evalBivarXRingHom α P).natDegree := by
      rw [natDegree_evalBivarXRingHom_eq_add hP_ev β]; change _ ≤ m + pHat.natDegree; omega
    exact this.trans (totDeg_evalBivarX_le α P)
  obtain ⟨u, hPu⟩ := associated_bivar_iff.mp (associated_mul_localParts hP α β).symm
  set P_A := localPartA P α β; set P_B := localPartB P α β
  set P_C := localPartC P α β; set P_D := localPartD P α β
  obtain ⟨_, _, hCe, _⟩ := evalBivarXRingHom_localParts_ne_zero P α β
  have hP_fact0 : P = C (C u.1) * (P_A * P_B * P_C * P_D) := by rw [← hPu]
  have hA1 : P_A = 1 := by
    by_contra hAne; have hAcls := (localPartA_eq_one_or_isClassA P α β).resolve_left hAne
    obtain ⟨cA, hcA0, hcA_eq⟩ := exists_evalBivarXRingHom_localPartA P α β
    set mA := (evalBivarXRingHom α P_A).natDegree
    set A_fac := C (C cA⁻¹) * P_A; set Q_sub := C (C (u.1 * cA)) * (P_B * P_C * P_D)
    have hP_AQ : P = A_fac * Q_sub := by
      dsimp only [A_fac, Q_sub]; rw [hP_fact0]
      have hcc : (C (C cA⁻¹) : F[X][Y]) * C (C (u.1 * cA)) = C (C u.1) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← mul_assoc, mul_comm cA⁻¹ u.1, mul_assoc,
          inv_mul_cancel₀ hcA0, mul_one]
      rw [← hcc]; ring
    have hA_fac_deg : 1 ≤ A_fac.natDegree := by
      rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hcA0))]
      exact (isClassA_iff.mp hAcls).1.trans Polynomial.natDegree_map_le
    have hA_fac_ev : evalBivarXRingHom α A_fac = (X - C β) ^ mA := by
      rw [map_mul, evalBivarXRingHom_C, Polynomial.eval_C, hcA_eq, ← mul_assoc,
        ← Polynomial.C_mul, inv_mul_cancel₀ hcA0, Polynomial.C_1, one_mul]
    have hQ_ev : evalBivarXRingHom α Q_sub = (X - C β) ^ localRootMult P_C α β *
        (C (u.1 * cA) * (evalBivarXRingHom α P_B * localRootCofactor P_C α β *
          evalBivarXRingHom α P_D)) := by
      simp only [Q_sub, map_mul, evalBivarXRingHom_C, Polynomial.eval_C,
        evalBivarXRingHom_eq_pow_mul_localRootCofactor P_C α β]; ring
    have hcof_ne : (C (u.1 * cA) * (evalBivarXRingHom α P_B * localRootCofactor P_C α β *
        evalBivarXRingHom α P_D)).eval β ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (mul_ne_zero u.ne_zero hcA0) (mul_ne_zero
        (mul_ne_zero (by rw [eval_evalBivarXRingHom]; exact evalEval_localPartB_ne_zero P α β)
          (eval_localRootCofactor_ne_zero hCe β))
        (by rw [eval_evalBivarXRingHom]
            exact (evalEval_localPartD_ne_zero_and_natDegree_eq_zero P α β).1))
    obtain ⟨hm_split, hpHat_eq⟩ := eq_localRootMult_and_cofactor (by
      rw [hP_AQ, map_mul, hA_fac_ev, hQ_ev, pow_add]; ring :
      evalBivarXRingHom α P = (X - C β) ^ (mA + localRootMult P_C α β) * (C (u.1 * cA) *
        (evalBivarXRingHom α P_B * localRootCofactor P_C α β * evalBivarXRingHom α P_D))) hcof_ne
    have hcop_sub : IsCoprime ((X - C β) ^ localRootMult P_C α β) pHat :=
      IsCoprime.pow_left ((Polynomial.irreducible_X_sub_C β).coprime_iff_not_dvd.mpr
        (Polynomial.dvd_iff_isRoot.not.mpr (eval_localRootCofactor_ne_zero hP_ev β)))
    exact hnoU (solve_U_from_factor_split hP0 hP_AQ hA_fac_deg hP_base hbez₀ hdg₀ hdh₀ hda₀ hdb₀
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)) hpHat0 (by rw [hQ_ev, hpHat_eq]) hcop_sub
      (mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero (by
        rw [map_sub, map_mul, hA_fac_ev, evalBivarXRingHom_embedY, evalBivarXRingHom_embedY,
          ← pow_add, hm_split, sub_self]))
      (by change h₀ - h₀ ∈ bivarXIdeal α 1; simp [zero_mem]))
  have hB1 : P_B = 1 := by
    by_contra hBne; have hBcls := (localPartB_eq_one_or_isClassB P α β).resolve_left hBne
    have hC1 : P_C ≠ 1 := fun hCeq ↦ by
      have hroot : P.evalEval α β = 0 := by
        rw [← eval_evalBivarXRingHom, evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
      exact (isStableTypeB_iff.mp (isStableTypeB_iff_localParts.mpr ⟨hP_ev_deg, hA1, hCeq⟩)).2 hroot
    have hCcls := (localPartC_eq_one_or_isClassC P α β).resolve_left hC1
    set B_fac := C (C u.1) * (P_B * P_D)
    have hP_CB : P = P_C * B_fac := by dsimp only [B_fac]; rw [hP_fact0, hA1, one_mul]; ring
    have hB_fac_deg : 1 ≤ B_fac.natDegree := by
      have hB_deg := (isClassB_iff.mp hBcls).2.trans Polynomial.natDegree_map_le
      rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr u.ne_zero),
        Polynomial.natDegree_mul (localPartB_ne_zero P α β) (localPartD_ne_zero P α β)]
      exact Nat.le_add_right_of_le hB_deg
    have hB_ev_ne : (evalBivarXRingHom α B_fac).eval β ≠ 0 := by
      simp only [B_fac, map_mul, evalBivarXRingHom_C, Polynomial.eval_C, Polynomial.eval_mul]
      exact mul_ne_zero u.ne_zero (mul_ne_zero
        (by rw [eval_evalBivarXRingHom]; exact evalEval_localPartB_ne_zero P α β)
        (by rw [eval_evalBivarXRingHom]
            exact (evalEval_localPartD_ne_zero_and_natDegree_eq_zero P α β).1))
    obtain ⟨hm_C_eq, hpHat_eq⟩ := eq_localRootMult_and_cofactor (by
      rw [hP_CB, map_mul, evalBivarXRingHom_eq_pow_mul_localRootCofactor P_C α β, mul_assoc] :
      evalBivarXRingHom α P = (X - C β) ^ localRootMult P_C α β *
        (localRootCofactor P_C α β * evalBivarXRingHom α B_fac))
      (by rw [Polynomial.eval_mul]
          exact mul_ne_zero (eval_localRootCofactor_ne_zero hCe β) hB_ev_ne)
    have hcop_C : IsCoprime ((X - C β) ^ m) (localRootCofactor P_C α β) := by
      change IsCoprime ((X - C β) ^ localRootMult P α β) (localRootCofactor P_C α β)
      rw [← hm_C_eq]; exact isCoprime_pow_localRootCofactor hCe β
    have hCcof0 : localRootCofactor P_C α β ≠ 0 := fun h0 ↦ by
      have h1 := (isClassC_iff_localRoot hCe).mp hCcls; rw [h0] at h1; simp at h1
    exact hnoE (solve_E_from_factor_split hP0 hP_CB hB_fac_deg hP_base hbez₀ hdg₀ hdh₀ hda₀ hdb₀
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)) hCcof0
      (by rw [evalBivarXRingHom_eq_pow_mul_localRootCofactor P_C α β, hm_C_eq]) hcop_C
      (by change g₀ - g₀ ∈ bivarXIdeal α 1; simp [zero_mem])
      (mem_bivarXIdeal_of_evalBivarXRingHom_eq_zero (by
        simp only [map_sub, map_mul, h₀, evalBivarXRingHom_embedY]; rw [hpHat_eq, sub_self])))
  exact ⟨hA1, hB1, by simpa [P_A, P_B, P_C, P_D, hA1, hB1] using associated_mul_localParts hP α β,
    isSplitOutput_one_one_of_localParts_eq_one hA1 hB1⟩
end NoSolutionClaim
end Papers.arxiv_2511_05176
