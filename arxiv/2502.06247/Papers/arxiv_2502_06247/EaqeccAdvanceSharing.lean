module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06247.SecretSharing

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# EAQECC-Based Advance Sharing for Stabilizer Quantum Secret Sharing

This module formalizes the entanglement-assisted quantum error-correcting code (EAQECC) advance
sharing protocol for stabilizer-based quantum secret sharing and proves Lemma 1 (`junbi`, Eq. (4))
together with the necessity of being a forbidden set.

## Main declarations

- `Papers.arxiv_2502_06247.eaqeccPrepChannel`: maximally entangled pair preparation channel.
- `Papers.arxiv_2502_06247.partialTraceLeft_comp_eaqeccPrepChannel`: maximally mixed reduced
  state on the advance-distributed subsystem `J`.
- `Papers.arxiv_2502_06247.IsEaqeccAdvanceShareable`: operational EAQECC advance sharing
  predicate.
- `Papers.arxiv_2502_06247.isEaqeccAdvanceShareable_iff`: Lemma 1 (`junbi`, Eq. (4)):
  `J` is EAQECC advance shareable iff `dim f(S)_{(s)}^{(J)} + 2|J| = dim f(S)`.
- `Papers.arxiv_2502_06247.isEaqeccAdvanceShareable_implies_isForbiddenSet`: any EAQECC
  advance shareable set is forbidden.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 1 and 2.2
  (`arXiv.tex:69-76, 156-169`):
  - EAQECC advance sharing protocol (`arXiv.tex:70-76, 156-159`): `eaqeccPrepChannel`,
    `IsEaqeccAdvanceShareable`, `isEaqeccAdvanceShareable_implies_isForbiddenSet`.
  - Lemma `\ref{junbi}`, Eq. (4) (`arXiv.tex:161-169`): `isEaqeccAdvanceShareable_iff`.

## Formalization Notes

None in this module (`dim f(S)_{(s)}^{(J)} = dim f(S) - 2|J|` of Eq. (4) is written in addition
form `dim f(S)_{(s)}^{(J)} + 2|J| = dim f(S)` so natural-number subtraction cannot truncate;
the two forms are equivalent when `2|J| ≤ dim f(S)`, which `dim f(S)_{(s)}^{(J)} + 2|J| = dim f(S)`
automatically implies).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix QuantumInformation
open scoped BigOperators Kronecker CStarAlgebra ComplexOrder

section Definitions

private noncomputable def eaqeccPrepKraus (p : ℕ) {ι : Type*} (J : Finset ι) (k : ℕ) :
    CStarMatrix (((↥J → ZMod p) × (Fin k → ZMod p)) × (↥J → ZMod p)) (Fin k → ZMod p) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun ((a, v), a') v' ↦
    if a = a' ∧ v = v' then ((Real.sqrt ((p ^ J.card : ℕ) : ℝ) : ℂ)⁻¹) else 0)

private lemma eaqeccPrepKraus_conjTranspose_mul_self (p : ℕ) [Fact p.Prime] {ι : Type*}
    [DecidableEq ι] (J : Finset ι) (k : ℕ) :
    (eaqeccPrepKraus p J k).conjTranspose * eaqeccPrepKraus p J k = 1 := by
  let d : ℕ := p ^ J.card
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hterm : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have hstar : star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd_pos.le
    rw [hstar, ← mul_inv, hsq]
  ext v₁ v₂
  simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, eaqeccPrepKraus,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hv : v₁ = v₂
  · subst hv
    have hsum : ∀ a : ↥J → ZMod p,
        ∑ x : Fin k → ZMod p, ∑ a' : ↥J → ZMod p,
          star (if a = a' ∧ x = v₁ then ((Real.sqrt (d : ℝ) : ℂ)⁻¹) else 0) *
            (if a = a' ∧ x = v₁ then ((Real.sqrt (d : ℝ) : ℂ)⁻¹) else 0) =
          (d : ℂ)⁻¹ := fun a ↦ by
      rw [Finset.sum_eq_single v₁]
      · rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte]
          rw [mul_comm]
          exact hterm
        · intro a' _ ha'
          simp [ha'.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro x _ hx
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        simp [hx]
      · intro hv1; exact absurd (Finset.mem_univ v₁) hv1
    rw [Finset.sum_congr rfl fun a _ ↦ by simpa [d] using hsum a]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card p,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
    simp
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun a' _ ↦ ?_
    by_cases hx1 : x = v₁ <;> by_cases hx2 : x = v₂
    · exact (hv (hx1.symm.trans hx2)).elim
    · simp [hx2]
    · simp [hx1]
    · simp [hx1]

private lemma isDensityMatrix_maxMixed (p : ℕ) [Fact p.Prime] {ι : Type*}
    [DecidableEq ι] (J : Finset ι) :
    CStarMatrix.IsDensityMatrix
      (((p ^ J.card : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) := by
  refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
  · have hm : ((p ^ J.card : ℕ) : ℝ)⁻¹ •
        (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ) =
        ((p ^ J.card : ℕ) : ℂ)⁻¹ •
          (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [← hm]
    exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) zero_le_one
  · have hp_ne : ((p ^ J.card : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [CStarMatrix.trace_smul, CStarMatrix.trace_one, Fintype.card_fun,
      Fintype.card_coe, ZMod.card p, smul_eq_mul, inv_mul_cancel₀ hp_ne]

/-- Preparation channel for the EAQECC advance sharing protocol: prepares `|J|` maximally entangled
Bell pairs, distributes one half to `J`, and leaves the dealer's `↥J` half paired with the
`k`-qudit secret `(Fin k → ZMod p)`. -/
noncomputable def eaqeccPrepChannel (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (k : ℕ) :
    QuantumChannel (Fin k → ZMod p) (((↥J → ZMod p) × (Fin k → ZMod p)) × (↥J → ZMod p)) :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ eaqeccPrepKraus p J k) (by
    rw [Fintype.sum_unique]
    exact eaqeccPrepKraus_conjTranspose_mul_self p J k)

theorem partialTraceLeft_comp_eaqeccPrepChannel (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (k : ℕ) :
    (QuantumChannel.partialTraceLeft ((↥J → ZMod p) × (Fin k → ZMod p)) (↥J → ZMod p)).comp
        (eaqeccPrepChannel p J k) =
      QuantumChannel.replace (((p ^ J.card : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix (↥J → ZMod p) _ ℂ))
        (by
          refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
          · have hm : ((p ^ J.card : ℕ) : ℝ)⁻¹ •
                (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ) =
                ((p ^ J.card : ℕ) : ℂ)⁻¹ •
                  (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ) := by
              ext i j
              simp [Complex.real_smul]
            rw [← hm]
            exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) zero_le_one
          · have hp_ne : ((p ^ J.card : ℕ) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
            rw [CStarMatrix.trace_smul, CStarMatrix.trace_one, Fintype.card_fun,
              Fintype.card_coe, ZMod.card p, smul_eq_mul, inv_mul_cancel₀ hp_ne]) := by
  refine QuantumChannel.ext fun X ↦ ?_
  let d : ℕ := p ^ J.card
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hterm : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have hstar : star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd_pos.le
    rw [hstar, ← mul_inv, hsq]
  ext a₁ a₂
  rw [QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply,
    eaqeccPrepChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique,
    CStarMatrix.partialTraceLeftCP_apply, QuantumChannel.replace_apply]
  simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
    CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, eaqeccPrepKraus,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, mul_one]
    have hrow : ∀ a : ↥J → ZMod p,
        ∑ v : Fin k → ZMod p,
          (∑ v₁ : Fin k → ZMod p,
            (∑ v₂ : Fin k → ZMod p,
              (if a = a₁ ∧ v = v₂ then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0) * X v₂ v₁) *
            star (if a = a₁ ∧ v = v₁ then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0)) =
          if a = a₁ then (d : ℂ)⁻¹ * CStarMatrix.trace X else 0 := fun a ↦ by
      by_cases ha0 : a = a₁
      · subst ha0
        simp only [true_and, ↓reduceIte]
        calc ∑ v : Fin k → ZMod p,
              (∑ v₁ : Fin k → ZMod p,
                (∑ v₂ : Fin k → ZMod p,
                  (if v = v₂ then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0) * X v₂ v₁) *
                star (if v = v₁ then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0))
            = ∑ v : Fin k → ZMod p, ((d : ℂ)⁻¹ * X v v) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.sum_eq_single v]
                · rw [Finset.sum_eq_single v]
                  · simp only [↓reduceIte]
                    calc ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * X v v) *
                          star ((Real.sqrt (d : ℝ) : ℂ)⁻¹)
                        = ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (d : ℝ) : ℂ)⁻¹)) *
                            X v v := by ring
                      _ = (d : ℂ)⁻¹ * X v v := by rw [hterm]
                  · intro v₂ _ hv2; simp [hv2.symm]
                  · intro hv; exact absurd (Finset.mem_univ v) hv
                · intro v₁ _ hv1; simp [hv1.symm]
                · intro hv; exact absurd (Finset.mem_univ v) hv
          _ = (d : ℂ)⁻¹ * ∑ v : Fin k → ZMod p, X v v := (Finset.mul_sum _ _ _).symm
          _ = (d : ℂ)⁻¹ * CStarMatrix.trace X := rfl
      · simp only [ha0, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun v₁ _ ↦ ?_
        simp
    rw [Finset.sum_congr rfl fun a _ ↦ by simpa [d] using hrow a]
    simp [mul_comm]
  · simp only [ha, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun v₁ _ ↦ ?_
    by_cases ha1 : a = a₁ <;> by_cases ha2 : a = a₂
    · exact (ha (ha1.symm.trans ha2)).elim
    · simp [ha2]
    · simp [ha1]
    · simp [ha1]

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- An index set `J : Finset ι` is *advance shareable in the EAQECC scheme* (`arXiv.tex:70-75,
156-169`) if the dealer can prepare `|J|` maximally entangled pairs via `eaqeccPrepChannel`, send
the `J` half in advance, and later encode `(dealer_J, secret)` via a channel `Λ_rem` onto `Jᶜ` to
realize the stabilizer encoder on `Jᶜ × J`. -/
def IsEaqeccAdvanceShareable (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) : Prop :=
  IsStabilizer S ∧ IsCompatibleChar S χ ∧
    ∀ (E : Matrix (ι → ZMod p)
        (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
      IsStabilizerEncoder S χ E →
        ∃ Λ_rem : QuantumChannel
            ((↥J → ZMod p) ×
              (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p))
            (↥Jᶜ → ZMod p),
          ∀ hE : IsStabilizerEncoder S χ E,
            (Λ_rem.kronecker (QuantumChannel.id (↥J → ZMod p))).comp
                (eaqeccPrepChannel p J
                  (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) =
              (splitChannel J).comp (stabilizerEncoderChannel E hE)

theorem isEaqeccAdvanceShareable_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ)
    (J : Finset ι) :
    IsEaqeccAdvanceShareable S χ J ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧
        ∀ (E : Matrix (ι → ZMod p)
            (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) → ZMod p) ℂ),
          IsStabilizerEncoder S χ E →
            ∃ Λ_rem : QuantumChannel
                ((↥J → ZMod p) ×
                  (Fin (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) →
                    ZMod p))
                (↥Jᶜ → ZMod p),
              ∀ hE : IsStabilizerEncoder S χ E,
                (Λ_rem.kronecker (QuantumChannel.id (↥J → ZMod p))).comp
                    (eaqeccPrepChannel p J
                      (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) =
                  (splitChannel J).comp (stabilizerEncoderChannel E hE) :=
  Iff.rfl

end Definitions

section LemmaJunbi

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

private lemma qchannel_comp_assoc {n₁ n₂ n₃ n₄ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [Fintype n₄] (Ψ : QuantumChannel n₃ n₄)
    (Φ : QuantumChannel n₂ n₃) (Λ : QuantumChannel n₁ n₂) :
    (Ψ.comp Φ).comp Λ = Ψ.comp (Φ.comp Λ) :=
  QuantumChannel.ext fun _ ↦ rfl

private lemma qchannel_id_comp {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Φ : QuantumChannel n₁ n₂) : (QuantumChannel.id n₂).comp Φ = Φ :=
  QuantumChannel.ext fun _ ↦ rfl

/-- Lemma 1 (`junbi`, Eq. (4), `arXiv.tex:161-169`): an index set `J : Finset ι` is advance
shareable in the EAQECC scheme if and only if `dim f(S)_{(s)}^{(J)} + 2|J| = dim f(S)`. -/
theorem isEaqeccAdvanceShareable_iff
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (J : Finset ι) :
    IsEaqeccAdvanceShareable S χ J ↔
      IsStabilizer S ∧ IsCompatibleChar S χ ∧
        Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J) + 2 * J.card =
          Module.finrank (ZMod p) (stabilizerCode hω S) := by
  constructor
  · rintro ⟨hS, hχ, hadv_all⟩
    refine ⟨hS, hχ, ?_⟩
    rw [finrank_symplecticShorten_add_two_card_eq_iff]
    obtain ⟨E, hE⟩ := exists_stabilizerEncoder hS hχ
    obtain ⟨Λ_rem, hadv⟩ := hadv_all E hE
    have hcomp := congrArg
      (QuantumChannel.partialTraceLeft (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp (hadv hE)
    rw [← qchannel_comp_assoc, QuantumChannel.partialTraceLeft_comp_kronecker,
      qchannel_id_comp, partialTraceLeft_comp_eaqeccPrepChannel,
      ← qchannel_comp_assoc, ← marginalJChannel_def] at hcomp
    have hcomp' : (marginalJChannel J).comp (stabilizerEncoderChannel E hE) =
        QuantumChannel.replace (((p ^ J.card : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix (↥J → ZMod p) _ ℂ))
          (isDensityMatrix_maxMixed p J) :=
      hcomp.symm
    have hforb : IsForbiddenSet S χ J := by
      refine (isForbiddenSet_def S χ J).mpr ⟨hS, hχ, fun E' hE' ↦ ?_⟩
      obtain ⟨U, hU, rfl⟩ := encoder_equiv_unitary hE' hE
      refine ⟨((p ^ J.card : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix (↥J → ZMod p) _ ℂ),
        isDensityMatrix_maxMixed p J, fun hEU ↦ ?_⟩
      refine QuantumChannel.ext fun X ↦ ?_
      have hU_mul : E * U * CStarMatrix.ofMatrix.symm X * (E * U)ᴴ =
          E * (U * CStarMatrix.ofMatrix.symm X * Uᴴ) * Eᴴ := by
        simp [Matrix.mul_assoc]
      have hX' := congrArg (fun Γ : QuantumChannel _ _ ↦
        Γ (CStarMatrix.ofMatrix (U * CStarMatrix.ofMatrix.symm X * Uᴴ))) hcomp'
      simp only [QuantumChannel.comp_apply, stabilizerEncoderChannel_apply,
        CStarMatrix.ofMatrix.symm_apply_apply, QuantumChannel.replace_apply,
        CStarMatrix.trace_ofMatrix] at hX' ⊢
      have htr : (U * CStarMatrix.ofMatrix.symm X * Uᴴ).trace = CStarMatrix.trace X := by
        have hU' : Uᴴ * U = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
        rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
        rfl
      rw [hU_mul]
      simpa [htr] using hX'
    have hqual_compl : IsQualifiedSymplectic (stabilizerCode hω S) Jᶜ := by
      have hq := (isForbiddenSet_iff_isQualifiedSet_compl J).mp hforb
      exact ((isQualifiedSet_iff_isQualifiedSymplectic Jᶜ).mp hq).2.2
    rw [isQualifiedSymplectic_def] at hqual_compl
    rw [← hqual_compl, eq_bot_iff]
    intro w hw
    rw [mem_symplecticShorten_iff_extend] at hw
    let eJ : ↥J ≃ ↥Jᶜᶜ :=
      { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
        invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let wJ : (↥J → ZMod p) × (↥J → ZMod p) := (fun j ↦ w.1 (eJ j), fun j ↦ w.2 (eJ j))
    let W_J : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ := pauliWord p ω wJ.1 wJ.2
    let u := symplecticExtend Jᶜ w
    have hW_lift : pauliWord p ω u.1 u.2 =
        liftBipartiteMatrix J ((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ W_J) := by
      rw [liftBipartiteMatrix_pauliWord_one_kronecker]
      congr 1
      · ext x
        by_cases hx : x ∈ J
        · have hxcc : x ∈ Jᶜᶜ := by simp [hx]
          dsimp only [u, wJ, eJ]
          simp [hx, symplecticExtend_fst_coe Jᶜ w ⟨x, hxcc⟩]
        · have hxc : x ∈ Jᶜ := Finset.mem_compl.mpr hx
          dsimp only [u]
          simp [hx]
      · ext x
        by_cases hx : x ∈ J
        · have hxcc : x ∈ Jᶜᶜ := by simp [hx]
          dsimp only [u, wJ, eJ]
          simp [hx, symplecticExtend_snd_coe Jᶜ w ⟨x, hxcc⟩]
        · have hxc : x ∈ Jᶜ := Finset.mem_compl.mpr hx
          dsimp only [u]
          simp [hx]
    obtain ⟨g, hgS, hfg⟩ := (mem_stabilizerCode_iff _).mp hw
    obtain ⟨i, hg_elem⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
    rw [hfg] at hg_elem
    have hωi_ne : ω ^ i.val ≠ 0 := pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).ne_zero)
    let lam : ℂ := (ω ^ i.val)⁻¹ * (χ ⟨g, hgS⟩ : ℂ)
    have hlam_ne : lam ≠ 0 := mul_ne_zero (inv_ne_zero hωi_ne) (Units.ne_zero _)
    have hWP : pauliWord p ω u.1 u.2 * stabilizerProjector S χ =
        lam • stabilizerProjector S χ := by
      have hmul := pauliMat_mul_stabilizerProjector hS hχ ⟨g, hgS⟩
      have hg_mat : pauliMat g = ω ^ i.val • pauliWord p ω u.1 u.2 := by
        rw [hg_elem, pauliMat_pauliGroupElem]
      rw [hg_mat, smul_mul_assoc] at hmul
      have hs := congrArg ((ω ^ i.val)⁻¹ • ·) hmul
      rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hωi_ne, one_smul] at hs
      rw [hs, smul_smul]
    let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
    let scale : ℂ := ((p ^ k : ℕ) : ℂ) * ((p ^ J.card : ℕ) : ℂ)⁻¹
    have hP_marg : marginalJChannel J (CStarMatrix.ofMatrix (stabilizerProjector S χ)) =
        scale • (1 : CStarMatrix (↥J → ZMod p) _ ℂ) := by
      obtain ⟨_, hE2⟩ := (isStabilizerEncoder_def S χ E).mp hE
      have hE1 : E * CStarMatrix.ofMatrix.symm
          (1 : CStarMatrix (Fin k → ZMod p) (Fin k → ZMod p) ℂ) * Eᴴ =
          stabilizerProjector S χ := by
        change E * (1 : Matrix (Fin k → ZMod p) (Fin k → ZMod p) ℂ) * Eᴴ = stabilizerProjector S χ
        rw [Matrix.mul_one, hE2]
      have hX1 := congrArg (fun Γ : QuantumChannel _ _ ↦ Γ 1) hcomp'
      simp only [QuantumChannel.comp_apply, stabilizerEncoderChannel_apply,
        hE1, QuantumChannel.replace_apply, CStarMatrix.trace_one, Fintype.card_fun, ZMod.card p,
        Fintype.card_fin] at hX1
      simpa [scale, k, smul_smul] using hX1
    have hP_mat : Matrix.partialTraceLeft ((stabilizerProjector S χ).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) =
        scale • 1 := by
      have h := congrArg CStarMatrix.ofMatrix.symm hP_marg
      ext a b
      have hab := congr_fun₂ h a b
      simp only [marginalJChannel_apply, CStarMatrix.ofMatrix.symm_apply_apply] at hab
      rw [hab]
      change (scale • (1 : CStarMatrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) a b =
        (scale • (1 : Matrix (↥J → ZMod p) (↥J → ZMod p) ℂ)) a b
      simp [CStarMatrix.smul_apply, CStarMatrix.one_apply, Matrix.one_apply]
    have hWP_pt := congrArg (fun M : Matrix (ι → ZMod p) (ι → ZMod p) ℂ ↦
      Matrix.partialTraceLeft (M.submatrix
        (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm)) hWP
    have hLHS_pt :
        Matrix.partialTraceLeft ((pauliWord p ω u.1 u.2 * stabilizerProjector S χ).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) =
          scale • W_J := by
      have hsub : (pauliWord p ω u.1 u.2 * stabilizerProjector S χ).submatrix
            (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm =
          ((1 : Matrix (↥Jᶜ → ZMod p) (↥Jᶜ → ZMod p) ℂ) ⊗ₖ W_J) *
            ((stabilizerProjector S χ).submatrix
              (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) := by
        rw [hW_lift]
        nth_rw 1 [← submatrix_symm_liftBipartiteMatrix J (stabilizerProjector S χ)]
        rw [liftBipartiteMatrix_mul, liftBipartiteMatrix_submatrix_symm]
      rw [hsub, Matrix.partialTraceLeft_one_kronecker_mul, hP_mat, Matrix.mul_smul,
        Matrix.mul_one]
    have hRHS_pt :
        Matrix.partialTraceLeft ((lam • stabilizerProjector S χ).submatrix
          (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) =
          (lam * scale) • 1 := by
      have hsub : (lam • stabilizerProjector S χ).submatrix
            (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm =
          lam • ((stabilizerProjector S χ).submatrix
            (subsystemSplit (ZMod p) J).symm (subsystemSplit (ZMod p) J).symm) := rfl
      rw [hsub, Matrix.partialTraceLeft_smul, hP_mat, smul_smul]
    rw [hLHS_pt, hRHS_pt] at hWP_pt
    have hsc_ne : scale ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        (inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))
    have hWJ_scalar : W_J = lam • 1 := by
      have hm := congrArg (scale⁻¹ • ·) hWP_pt
      rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul, smul_smul] at hm
      calc W_J = (scale⁻¹ * (lam * scale)) • 1 := hm
        _ = ((scale⁻¹ * scale) * lam) • 1 := by ring_nf
        _ = lam • 1 := by rw [inv_mul_cancel₀ hsc_ne, one_mul]
    have htr_eq := congrArg Matrix.trace hWJ_scalar
    dsimp only [W_J] at htr_eq
    rw [trace_pauliWord hω, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_coe, ZMod.card p, smul_eq_mul] at htr_eq
    by_cases hw0 : wJ.1 = 0 ∧ wJ.2 = 0
    · ext j
      · exact (congrFun hw0.1 (eJ.symm j)).trans (by simp)
      · exact (congrFun hw0.2 (eJ.symm j)).trans (by simp)
    · simp only [hw0, ↓reduceIte] at htr_eq
      have hpJ_ne : ((p ^ J.card : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      exact absurd htr_eq.symm (mul_ne_zero hlam_ne hpJ_ne)
  · rintro ⟨hS, hχ, hdim⟩
    refine ⟨hS, hχ, fun E hE ↦ ?_⟩
    classical
    rw [finrank_symplecticShorten_add_two_card_eq_iff] at hdim
    have hshort_bot : symplecticShorten (stabilizerCode hω S) Jᶜ = ⊥ :=
      le_antisymm (hdim ▸ symplecticShorten_mono (stabilizerCode_le_symplecticDual hS) Jᶜ) bot_le
    have hqual_compl : IsQualifiedSymplectic (stabilizerCode hω S) Jᶜ :=
      (isQualifiedSymplectic_def _ _).mpr (hshort_bot.trans hdim.symm)
    let ℓ' := Jᶜᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Jᶜ)
    have hℓ'_eq : ℓ' = J.card := by
      dsimp only [ℓ']
      rw [hshort_bot, finrank_bot, Nat.sub_zero]
      simp
    have hcode_compl_bot :
        stabilizerCode hω (shortenedStabilizer S Jᶜ) = ⊥ := by
      rw [stabilizerCode_shortenedStabilizer, hshort_bot]
    have hspaces_top :
        stabilizerCodespace (shortenedStabilizer S Jᶜ) (shortenedChar S χ Jᶜ) = ⊤ := by
      rw [eq_top_iff]
      intro ψ _
      rw [mem_stabilizerCodespace_iff]
      intro g₀
      have hsymp : pauliToSymplectic hω g₀.1 = 0 := by
        have hm : pauliToSymplectic hω g₀.1 ∈ stabilizerCode hω (shortenedStabilizer S Jᶜ) :=
          (mem_stabilizerCode_iff _).mpr ⟨g₀.1, g₀.2, rfl⟩
        rwa [hcode_compl_bot, Submodule.mem_bot] at hm
      obtain ⟨i, hi⟩ := (pauliToSymplectic_eq_zero_iff hω).mp hsymp
      have hg_full : pauliEmbedSet hω Jᶜᶜ g₀.1 = pauliScalar hω i := by
        rw [hi, pauliEmbedSet_pauliScalar]
      have hchar : (shortenedChar S χ Jᶜ g₀ : ℂ) = ω ^ i.val := by
        rw [shortenedChar_apply]
        exact (isCompatibleChar_def S χ).mp hχ
          ⟨pauliEmbedSet hω Jᶜᶜ g₀.1, mem_shortenedStabilizer_iff.mp g₀.2⟩ i hg_full
      rw [hi, pauliMat_pauliScalar, hchar]
      ext x
      simp
    let eJ : ↥J ≃ ↥Jᶜᶜ :=
      { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
        invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eIdx : Fin ℓ' ≃ ↥J := Fintype.equivOfCardEq (by simp [hℓ'_eq])
    let ePi : (Fin ℓ' → ZMod p) ≃ (↥J → ZMod p) := Equiv.piCongrLeft' (fun _ ↦ ZMod p) eIdx
    let eFull : (Fin ℓ' → ZMod p) ≃ (↥Jᶜᶜ → ZMod p) :=
      Equiv.piCongrLeft' (fun _ ↦ ZMod p) (eIdx.trans eJ)
    let stdBasisCompl : (Fin ℓ' → ZMod p) →
        stabilizerCodespace (shortenedStabilizer S Jᶜ) (shortenedChar S χ Jᶜ) :=
      fun u ↦ ⟨EuclideanSpace.single (eFull u) (1 : ℂ), hspaces_top ▸ Submodule.mem_top⟩
    have hstd_orth : Orthonormal ℂ stdBasisCompl := by
      rw [orthonormal_iff_ite]
      intro u₁ u₂
      change @inner ℂ _ _ (EuclideanSpace.single (eFull u₁) (1 : ℂ))
          (EuclideanSpace.single (eFull u₂) (1 : ℂ)) = _
      have horth := (orthonormal_iff_ite.mp
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ↥Jᶜᶜ → ZMod p))) (eFull u₁) (eFull u₂)
      simpa [eFull.injective.eq_iff] using horth
    have hstd_card : Fintype.card (Fin ℓ' → ZMod p) =
        Module.finrank ℂ
          (stabilizerCodespace (shortenedStabilizer S Jᶜ) (shortenedChar S χ Jᶜ)) := by
      rw [finrank_stabilizerCodespace_shortened hS hχ Jᶜ]
      simp [ℓ', ZMod.card p]
    let φ : OrthonormalBasis (Fin ℓ' → ZMod p) ℂ
        (stabilizerCodespace (shortenedStabilizer S Jᶜ) (shortenedChar S χ Jᶜ)) :=
      (basisOfLinearIndependentOfCardEqFinrank hstd_orth.linearIndependent
        hstd_card).toOrthonormalBasis (by
        change Orthonormal ℂ (⇑(basisOfLinearIndependentOfCardEqFinrank
          hstd_orth.linearIndependent hstd_card))
        simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hstd_orth)
    have hφ_apply : ∀ u, (φ u : EuclideanSpace ℂ (↥Jᶜᶜ → ZMod p)) =
        EuclideanSpace.single (eFull u) (1 : ℂ) := fun u ↦ by
      dsimp only [φ]
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    let ϕ := orthonormalBasis_qualified hS hχ hE hqual_compl φ
    let k := Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)
    let U_rem : CStarMatrix (↥Jᶜ → ZMod p) ((↥J → ZMod p) × (Fin k → ZMod p)) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun y av ↦
        (ϕ (ePi.symm av.1, av.2) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp y)
    have hU_rem_iso : U_rem.conjTranspose * U_rem = 1 := by
      apply CStarMatrix.ofMatrix.symm.injective
      ext ⟨a₁, v₁⟩ ⟨a₂, v₂⟩
      have horth := (orthonormal_iff_ite.mp ϕ.orthonormal) (ePi.symm a₁, v₁) (ePi.symm a₂, v₂)
      change (∑ y : ↥Jᶜ → ZMod p,
          star ((ϕ (ePi.symm a₁, v₁) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp y) *
            (ϕ (ePi.symm a₂, v₂) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp y) =
        if (a₁, v₁) = (a₂, v₂) then 1 else 0
      have hLHS :
          (∑ y : ↥Jᶜ → ZMod p,
            star ((ϕ (ePi.symm a₁, v₁) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp y) *
              (ϕ (ePi.symm a₂, v₂) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp y) =
            @inner ℂ (EuclideanSpace ℂ (↥Jᶜ → ZMod p)) _
              (ϕ (ePi.symm a₁, v₁) : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
              (ϕ (ePi.symm a₂, v₂) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
        refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      rw [hLHS]
      change @inner ℂ _ _ (ϕ (ePi.symm a₁, v₁)) (ϕ (ePi.symm a₂, v₂)) = _ at horth
      rw [show @inner ℂ (EuclideanSpace ℂ (↥Jᶜ → ZMod p)) _
          (ϕ (ePi.symm a₁, v₁) : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
          (ϕ (ePi.symm a₂, v₂) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) =
          @inner ℂ _ _ (ϕ (ePi.symm a₁, v₁)) (ϕ (ePi.symm a₂, v₂)) from rfl, horth]
      simp [Prod.ext_iff, ePi.symm.injective.eq_iff]
    let Λ_rem : QuantumChannel ((↥J → ZMod p) × (Fin k → ZMod p)) (↥Jᶜ → ZMod p) :=
      QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ U_rem) (by
        rw [Fintype.sum_unique]; exact hU_rem_iso)
    refine ⟨Λ_rem, fun hE' ↦ ?_⟩
    refine QuantumChannel.ext fun X ↦ ?_
    rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ congrArg₂ (· • ·) rfl ?_
    rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply, stabilizerEncoderChannel_stdBasis,
      splitChannel_apply]
    apply CStarMatrix.ofMatrix.symm.injective
    let r : ℂ := (Real.sqrt ((p ^ J.card : ℕ) : ℝ) : ℂ)
    have hprep : eaqeccPrepKraus p J k * CStarMatrix.stdBasis v₁ v₂ *
        (eaqeccPrepKraus p J k).conjTranspose =
        (r⁻¹ * star r⁻¹) • ∑ a₁ : ↥J → ZMod p, ∑ a₂ : ↥J → ZMod p,
          CStarMatrix.ofMatrix
            ((Matrix.single (a₁, v₁) (a₂, v₂) (1 : ℂ)) ⊗ₖ
              (Matrix.single a₁ a₂ (1 : ℂ))) := by
      ext ⟨⟨a₁', w₁⟩, b₁⟩ ⟨⟨a₂', w₂⟩, b₂⟩
      have hL (u : Fin k → ZMod p) :
          (eaqeccPrepKraus p J k * CStarMatrix.stdBasis v₁ v₂) ((a₁', w₁), b₁) u =
            if a₁' = b₁ ∧ w₁ = v₁ ∧ u = v₂ then r⁻¹ else 0 := by
        change (∑ z : Fin k → ZMod p,
            eaqeccPrepKraus p J k ((a₁', w₁), b₁) z * CStarMatrix.stdBasis v₁ v₂ z u) = _
        rw [Finset.sum_eq_single v₁]
        · simp only [eaqeccPrepKraus, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            CStarMatrix.stdBasis_apply, true_and]
          by_cases h1 : a₁' = b₁ ∧ w₁ = v₁ <;> by_cases h2 : u = v₂
          · simp [h1, h2, r]
          · have h2' : v₂ ≠ u := fun h ↦ h2 h.symm
            simp [h1, h2, h2']
          · simp [h1, h2]
          · simp [h1, h2]
        · intro z _ hz; simp [CStarMatrix.stdBasis_apply, hz.symm]
        · intro hv1; exact absurd (Finset.mem_univ v₁) hv1
      change (∑ u : Fin k → ZMod p,
          (eaqeccPrepKraus p J k * CStarMatrix.stdBasis v₁ v₂) ((a₁', w₁), b₁) u *
            (eaqeccPrepKraus p J k).conjTranspose u ((a₂', w₂), b₂)) = _
      simp_rw [hL]
      rw [Finset.sum_eq_single v₂]
      · simp only [CStarMatrix.conjTranspose_apply, eaqeccPrepKraus,
          CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply,
          CStarMatrix.sum_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [and_self, ↓reduceIte]
            by_cases h1 : a₁' = b₁ ∧ w₁ = v₁ <;> by_cases h2 : a₂' = b₂ ∧ w₂ = v₂
            · rcases h1 with ⟨rfl, rfl⟩
              rcases h2 with ⟨rfl, rfl⟩
              simp [r]
            · rcases h1 with ⟨rfl, rfl⟩
              have h2' : ¬ (b₂ = a₂' ∧ v₂ = w₂) := fun ⟨ha, hw⟩ ↦ h2 ⟨ha.symm, hw.symm⟩
              simp [h2, h2']
            · rcases h2 with ⟨rfl, rfl⟩
              have h1' : ¬ (b₁ = a₁' ∧ v₁ = w₁) := fun ⟨ha, hw⟩ ↦ h1 ⟨ha.symm, hw.symm⟩
              simp [h1, h1']
            · have h1' : ¬ (b₁ = a₁' ∧ v₁ = w₁) := fun ⟨ha, hw⟩ ↦ h1 ⟨ha.symm, hw.symm⟩
              simp [h1, h1']
          · intro a₂ _ ha2; simp [ha2]
          · intro hb2; exact absurd (Finset.mem_univ b₂) hb2
        · intro a₁ _ ha1
          refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
          simp [ha1]
        · intro hb1; exact absurd (Finset.mem_univ b₁) hb1
      · intro u _ hu; simp [hu]
      · intro hv2; exact absurd (Finset.mem_univ v₂) hv2
    have hΛ_rem_basis : ∀ a₁ a₂ : ↥J → ZMod p,
        CStarMatrix.ofMatrix.symm
            (Λ_rem (CStarMatrix.ofMatrix (Matrix.single (a₁, v₁) (a₂, v₂) 1))) =
          ketBra
            (ϕ (ePi.symm a₁, v₁) : EuclideanSpace ℂ (↥Jᶜ → ZMod p))
            (ϕ (ePi.symm a₂, v₂) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)) := fun a₁ a₂ ↦ by
      dsimp only [Λ_rem]
      rw [QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique]
      ext x₁ x₂
      change (CStarMatrix.ofMatrix.symm U_rem *
          Matrix.single (a₁, v₁) (a₂, v₂) (1 : ℂ) *
          (CStarMatrix.ofMatrix.symm U_rem)ᴴ) x₁ x₂ = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_rem,
        CStarMatrix.ofMatrix.symm_apply_apply, Matrix.of_apply, Matrix.single_apply, ketBra_apply]
      rw [Finset.sum_eq_single (a₂, v₂)]
      · rw [Finset.sum_eq_single (a₁, v₁)]
        · simp
        · intro p₁ _ hp1; simp [hp1.symm]
        · intro ha1; exact absurd (Finset.mem_univ (a₁, v₁)) ha1
      · intro p₂ _ hp2
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun p₁ _ ↦ ?_) _
        simp [hp2.symm]
      · intro ha2; exact absurd (Finset.mem_univ (a₂, v₂)) ha2
    have hcw : ∀ (v : Fin k → ZMod p) (x : ↥Jᶜ → ZMod p) (y : ↥J → ZMod p),
        (codeword E v).ofLp ((subsystemSplit (ZMod p) J).symm (x, y)) =
          r⁻¹ * (ϕ (ePi.symm y, v) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp x := by
      intro v x y
      let y' : ↥Jᶜᶜ → ZMod p := fun z ↦ y (eJ.symm z)
      have hsub : (subsystemSplit (ZMod p) J).symm (x, y) =
          (subsystemSplit (ZMod p) Jᶜ).symm (y', x) := by
        ext i
        by_cases hi : i ∈ J
        · have hxcc : i ∈ Jᶜᶜ := by simp [hi]
          simp [hi, y', eJ]
        · have hxcc : i ∈ Jᶜ := Finset.mem_compl.mpr hi
          simp [hi, hxcc]
      have hsp := hilbertSplit_codeword_eq_sum_ketTensor hS hχ hE hqual_compl φ v
      have hc := congrArg (fun z : EuclideanSpace ℂ _ ↦ z.ofLp (y', x)) hsp
      simp only [hilbertSplit_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, ketTensor_apply, hφ_apply] at hc
      have heFull : ∀ u : Fin ℓ' → ZMod p, (eFull u = y') ↔ u = ePi.symm y := fun u ↦ by
        constructor
        · intro h
          apply ePi.eq_symm_apply.mpr
          ext j
          have hz := congrFun h (eJ j)
          simpa [eFull, Equiv.piCongrLeft', y', ePi, eJ] using hz
        · intro h
          subst h
          ext z
          simp [eFull, Equiv.piCongrLeft', y', ePi, eJ]
      rw [hsub, hc]
      have hsingle : ∀ u : Fin ℓ' → ZMod p,
          (EuclideanSpace.single (eFull u) (1 : ℂ)).ofLp y' =
            if y' = eFull u then 1 else 0 := fun u ↦ by
        calc (EuclideanSpace.single (eFull u) (1 : ℂ)).ofLp y'
            = starRingEnd ℂ (1 : ℂ) * (EuclideanSpace.single (eFull u) (1 : ℂ)) y' := by
              simp
          _ = @inner ℂ _ _ (EuclideanSpace.single y' (1 : ℂ))
                (EuclideanSpace.single (eFull u) (1 : ℂ)) :=
              (EuclideanSpace.inner_single_left y' (1 : ℂ)
                (EuclideanSpace.single (eFull u) (1 : ℂ))).symm
          _ = if y' = eFull u then 1 else 0 :=
              (orthonormal_iff_ite.mp
                (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ↥Jᶜᶜ → ZMod p))) y' (eFull u)
      have hsum_single :
          (∑ u : Fin ℓ' → ZMod p,
            (EuclideanSpace.single (eFull u) (1 : ℂ)).ofLp y' *
              (ϕ (u, v) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp x) =
            (ϕ (ePi.symm y, v) : EuclideanSpace ℂ (↥Jᶜ → ZMod p)).ofLp x := by
        rw [Finset.sum_eq_single (ePi.symm y)]
        · have hself : eFull (ePi.symm y) = y' := (heFull (ePi.symm y)).mpr rfl
          simp only [hsingle, hself.symm, ↓reduceIte, one_mul]
        · intro u _ hu
          have hne : y' ≠ eFull u := fun h ↦ hu ((heFull u).mp h.symm)
          simp only [hsingle, hne, ↓reduceIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ (ePi.symm y)) hmem
      rw [hsum_single]
      have hr_eq : (Real.sqrt ((p : ℝ) ^ ℓ') : ℂ) = r := by
        dsimp only [r]
        rw [hℓ'_eq]
        push_cast
        rfl
      rw [hr_eq]
    dsimp only [eaqeccPrepChannel]
    rw [QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique, hprep, map_smul, map_sum]
    simp only [map_sum, QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
      CStarMatrix.ofMatrix.symm_apply_apply]
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    change ((r⁻¹ * star r⁻¹) • ∑ a₁ : ↥J → ZMod p, ∑ a₂ : ↥J → ZMod p,
        CStarMatrix.ofMatrix.symm
          (Λ_rem (CStarMatrix.ofMatrix (Matrix.single (a₁, v₁) (a₂, v₂) 1))) ⊗ₖ
          Matrix.single a₁ a₂ (1 : ℂ)) (x₁, y₁) (x₂, y₂) = _
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.kronecker_apply, hΛ_rem_basis, ketBra_apply, Matrix.single_apply,
      Matrix.submatrix_apply, hcw v₁ x₁ y₁, hcw v₂ x₂ y₂, star_mul]
    rw [Finset.sum_eq_single y₁]
    · rw [Finset.sum_eq_single y₂]
      · simp only [and_self, ↓reduceIte, mul_one]
        ring
      · intro a₂ _ ha2; simp [ha2]
      · intro hy2; exact absurd (Finset.mem_univ y₂) hy2
    · intro a₁ _ ha1
      refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
      simp [ha1]
    · intro hy1; exact absurd (Finset.mem_univ y₁) hy1

/-- Every EAQECC advance shareable set is a forbidden set (`arXiv.tex:76`). -/
theorem isEaqeccAdvanceShareable_implies_isForbiddenSet
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} {J : Finset ι}
    (hadv : IsEaqeccAdvanceShareable S χ J) :
    IsForbiddenSet S χ J := by
  obtain ⟨hS, hχ, hadv_all⟩ := hadv
  refine (isForbiddenSet_def S χ J).mpr ⟨hS, hχ, fun E hE ↦ ?_⟩
  obtain ⟨Λ_rem, hadv⟩ := hadv_all E hE
  refine ⟨((p ^ J.card : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix (↥J → ZMod p) _ ℂ),
    isDensityMatrix_maxMixed p J, fun hE' ↦ ?_⟩
  have heq := congrArg (QuantumChannel.partialTraceLeft (↥Jᶜ → ZMod p) (↥J → ZMod p)).comp
    (hadv hE')
  rw [← qchannel_comp_assoc, QuantumChannel.partialTraceLeft_comp_kronecker,
    qchannel_id_comp, partialTraceLeft_comp_eaqeccPrepChannel,
    ← qchannel_comp_assoc, ← marginalJChannel_def] at heq
  exact heq.symm

end LemmaJunbi

end Papers.arxiv_2502_06247
