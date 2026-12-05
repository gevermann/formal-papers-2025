module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2511_09461.Hamiltonian

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LCU Block-Encoding, Mid-Circuit Measurements, and Circuit Equivalences for $\widetilde{H}^k$

This module formalizes the LCU block-encoding $U_{\widetilde{H}}$ of $\widetilde{H}$, the
ancilla-to-mid-circuit measurement circuit identity, the three-way equivalence of circuits
implementing $\widetilde{H}^k$, and the telescoping product of iterative postselection success
probabilities from Sze et al. (`arXiv:2511.09461`, Eqs. (4)–(7), Fig. 1, and Fig. 7).

## Main definitions

* `IsPrepareUnitary` and `prepareVec`: specification and constructive existence
  (`exists_prepare_unitary`) of the $\mathrm{PREPARE}$ unitary oracle (Eq. (4)).
* `selectUnitary` and `selectRescaledH`: the $\mathrm{SELECT}(\widetilde{H})$ oracle (Eq. (5)).
* `lcuBlockUnitary`: the LCU block-encoding unitary
  $U_{\widetilde{H}} = (\mathrm{PREPARE}(\alpha)^\dagger \otimes I)\,\mathrm{SELECT}(\widetilde{H})
  \,(\mathrm{PREPARE}(\alpha) \otimes I)$.
* `openCtrlToffoliX`: the open-controlled generalized Toffoli followed by $X$ (Eq. (6),
  `main.tex:140-150`).
* `midCircuitBlockPow`, `extraAncillaPowUnitary`, and `deferredRegisterPowUnitary`: the three
  circuits in Fig. 1 (`fig:Hk_k_blocks`) and Fig. 7 (`fig:lcu_Hk_normalized`) for $\widetilde{H}^k$.
* `iterPostState` and `stepSuccessProb`: iterative post-measurement states $|\psi_i\rangle$ and
  step success probabilities $p_i = \langle \psi_{i-1} | \widetilde{H}^\dagger \widetilde{H} |
  \psi_{i-1} \rangle$.

## Main results

* `exists_prepare_unitary`: every unit vector can be prepared from $|\bar{0}\rangle$ by a unitary.
* `lcuBlockUnitary_condState_zero` and `lcuBlockUnitary_measureProb_zero`: $U_{\widetilde{H}}$
  block-encodes $\widetilde{H}$ with postselection success probability
  $\|\widetilde{H}|\psi\rangle\|^2$.
* `openCtrlToffoliX_postselect_eq_midCircuit`: exact state and probability equivalence of the
  single-ancilla Toffoli+$X$ postselection and direct $|\bar{0}\rangle$ mid-circuit measurement.
* `midCircuitBlockPow_apply`, `extraAncillaPowUnitary_condState_zero`, and
  `deferredRegisterPowUnitary_condState_zero`: exact three-way equivalence for $\widetilde{H}^k$
  (Fig. 7).
* `prod_stepSuccessProb_eq`: Eq. (7) (`eq:success_probability_Hk`),
  $p_k \cdots p_1 = \langle \psi_0 | (\widetilde{H}^k)^\dagger \widetilde{H}^k | \psi_0 \rangle$.
-/

public section

open scoped NNReal Matrix Kronecker

namespace Papers.arxiv_2511_09461

section PrepareAndSelect

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Coordinate evaluation of `Matrix.toEuclideanCLM` on any `EuclideanSpace ℂ ι` vector. -/
@[simp]
theorem toEuclideanCLM_ofLp (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ).ofLp = A *ᵥ ψ.ofLp := by
  have h := Matrix.toEuclideanCLM_toLp (n := ι) (𝕜 := ℂ) A ψ.ofLp
  simp

/-- Specification that a unitary $P \in U(\alpha)$ prepares the target state $v$ from the
distinguished basis state $|\mathrm{zero}\rangle$: $P |\mathrm{zero}\rangle = v$ (Eq. (4)). -/
def IsPrepareUnitary (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (v : EuclideanSpace ℂ α) : Prop :=
  Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (P : Matrix α α ℂ) (Cslib.Quantum.ket zero) = v

/-- Action of a $\mathrm{PREPARE}$ unitary on $|\mathrm{zero}\rangle$. -/
theorem IsPrepareUnitary.apply_ket {P : Matrix.unitaryGroup α ℂ} {zero : α}
    {v : EuclideanSpace ℂ α} (hP : IsPrepareUnitary P zero v) :
    Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (P : Matrix α α ℂ) (Cslib.Quantum.ket zero) = v :=
  hP

/-- Column-entry characterization of `IsPrepareUnitary`. -/
theorem IsPrepareUnitary.entry_eq {P : Matrix.unitaryGroup α ℂ} {zero : α}
    {v : EuclideanSpace ℂ α} (hP : IsPrepareUnitary P zero v) (a : α) :
    (P : Matrix α α ℂ) a zero = v.ofLp a := by
  have h := congr_arg (fun x : EuclideanSpace ℂ α ↦ x.ofLp a) hP
  simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Conjugate-transpose row-entry characterization of `IsPrepareUnitary`. -/
theorem IsPrepareUnitary.conjTranspose_entry_eq {P : Matrix.unitaryGroup α ℂ} {zero : α}
    {v : EuclideanSpace ℂ α} (hP : IsPrepareUnitary P zero v) (a : α) :
    (P : Matrix α α ℂ)ᴴ zero a = star (v.ofLp a) := by
  rw [Matrix.conjTranspose_apply, hP.entry_eq a]

/-- Constructive existence of a $\mathrm{PREPARE}$ unitary: for every unit vector
$v \in \mathbb{C}^\alpha$ and distinguished state $|\mathrm{zero}\rangle$, there exists
$P \in U(\alpha)$ with $P |\mathrm{zero}\rangle = v$ (via an explicit Householder reflection). -/
theorem exists_prepare_unitary (zero : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ∃ P : Matrix.unitaryGroup α ℂ, IsPrepareUnitary P zero v := by
  classical
  let e : EuclideanSpace ℂ α := Cslib.Quantum.ket zero
  have he_norm : ‖e‖ = 1 := Cslib.Quantum.norm_ket zero
  let c : ℂ := v.ofLp zero
  let ω : ℂ := if c = 0 then 1 else star c / (‖c‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hc
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
        div_self (norm_ne_zero_iff.mpr hc)]
  have hω_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    simp
  have hω_mul' : ω * star ω = 1 := by rw [mul_comm]; exact hω_mul
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by simpa [Complex.star_def] using hω_mul
  have hω_conj' : ω * starRingEnd ℂ ω = 1 := by simpa [Complex.star_def] using hω_mul'
  have hωc : ω * c = (‖c‖ : ℂ) := by
    dsimp only [ω]
    split_ifs with hc
    · simp [hc]
    · have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hn]
  let w : EuclideanSpace ℂ α := ω • v
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hω_norm, hv]
  by_cases hwe : w = e
  · refine ⟨⟨star ω • (1 : Matrix α α ℂ), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp [smul_smul, hω_conj']
    · unfold IsPrepareUnitary
      rw [map_smul, map_one, FunLike.coe_smul, Pi.smul_apply]
      change star ω • e = v
      rw [← hwe]
      simp [w, smul_smul, hω_conj]
  · let u : EuclideanSpace ℂ α := w - e
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hwe
    have hu_norm_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hu_sum : ∑ a : α, star (u.ofLp a) * u.ofLp a = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ‖u‖ ^ 2 = ∑ a : α, ‖u.ofLp a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hsq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu_zero : u.ofLp zero = (‖c‖ : ℂ) - 1 := by
      simp [u, w, e, c, Cslib.Quantum.ket_apply, hωc]
    have hnorm_u_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) = 2 * (1 - (‖c‖ : ℂ)) := by
      have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 + ‖e‖ ^ 2 - 2 * RCLike.re (inner ℂ e w) := by
        have hsub := norm_sub_sq (𝕜 := ℂ) w e
        have hre : RCLike.re (inner ℂ w e) = RCLike.re (inner ℂ e w) := by
          rw [← inner_conj_symm e w, RCLike.conj_re]
        dsimp only [u]
        linarith
      have hinner : inner ℂ e w = (‖c‖ : ℂ) := by
        rw [PiLp.inner_apply]
        simp [e, w, c, Cslib.Quantum.ket_apply, hωc]
      rw [hsq, hw_norm, he_norm, hinner]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      push_cast
      ring
    let coeff : ℂ := (2 : ℂ) / ((‖u‖ ^ 2 : ℝ) : ℂ)
    have hcoeff_star : starRingEnd ℂ coeff = coeff := by
      dsimp only [coeff]
      simp only [map_div₀, map_ofNat, Complex.conj_ofReal]
    let R : Matrix α α ℂ :=
      1 - coeff • Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)
    have hR_herm : R.IsHermitian := by
      ext i j
      simp only [R, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_sub, map_mul, Complex.star_def,
        hcoeff_star, RingHomCompTriple.comp_apply, RingHom.id_apply]
      by_cases hij : j = i
      · subst hij; simp [mul_comm]
      · simp [hij, Ne.symm hij, mul_comm]
    have hR_sq : R * R = 1 := by
      have hu_neC : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hu_norm_sq_pos)
      let U : Matrix α α ℂ := Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)
      have hU_sq : U * U = ((‖u‖ ^ 2 : ℝ) : ℂ) • U := by
        ext i j
        simp only [U, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        calc
          ∑ k : α, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j))
            = u.ofLp i * (∑ k : α, star (u.ofLp k) * u.ofLp k) * star (u.ofLp j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (u.ofLp i * star (u.ofLp j)) := by
              rw [hu_sum]; ring
      change (1 - coeff • U) * (1 - coeff • U) = 1
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU_sq]
      have hcoeff_sq : coeff * (coeff * ((‖u‖ ^ 2 : ℝ) : ℂ)) = 2 * coeff := by
        dsimp only [coeff]
        field_simp [hu_neC]
      rw [hcoeff_sq, two_mul, add_smul]
      abel
    have hR_unit : R ∈ Matrix.unitaryGroup α ℂ :=
      Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hR_herm hR_sq
    let Pmat : Matrix α α ℂ := star ω • R
    have hP_unit : Pmat ∈ Matrix.unitaryGroup α ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simp only [Pmat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_star,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hω_mul', one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp hR_unit
    refine ⟨⟨Pmat, hP_unit⟩, ?_⟩
    unfold IsPrepareUnitary
    ext i
    simp only [Pmat, R, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul]
    have hcoeff_u0 : coeff * star (u.ofLp zero) = -1 := by
      have hu_neC : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hu_norm_sq_pos)
      rw [hu_zero, Complex.star_def, map_sub, map_one, Complex.conj_ofReal]
      dsimp only [coeff]
      rw [hnorm_u_sq]
      have h1c : (1 : ℂ) - (‖c‖ : ℂ) ≠ 0 := by
        intro h0
        apply hu_neC
        rw [hnorm_u_sq, h0, mul_zero]
      field_simp [h1c]
      ring
    have hR_apply :
        (if i = zero then (1 : ℂ) else 0) - coeff * (u.ofLp i * star (u.ofLp zero)) = w.ofLp i := by
      have hmul : coeff * (u.ofLp i * star (u.ofLp zero)) = -u.ofLp i := by
        calc
          coeff * (u.ofLp i * star (u.ofLp zero))
            = (coeff * star (u.ofLp zero)) * u.ofLp i := by ring
          _ = -u.ofLp i := by rw [hcoeff_u0]; ring
      rw [hmul, sub_neg_eq_add]
      have hu_i : u.ofLp i = w.ofLp i - if i = zero then 1 else 0 := by
        simp [u, e, Cslib.Quantum.ket_apply]
      rw [hu_i]
      ring
    rw [hR_apply]
    change star ω * (ω * v.ofLp i) = v.ofLp i
    rw [← mul_assoc, hω_mul, one_mul]

/-- The LCU $\mathrm{PREPARE}$ target state
$\sum_{\ell=1}^L \sqrt{\frac{w_\ell}{\|w\|_1}} |\mathrm{emb}(\ell)\rangle$ in `EuclideanSpace ℂ α`
(`main.tex:133`, Eq. (4)). -/
noncomputable def prepareVec {L : ℕ} (w : Fin L → ℝ≥0) (emb : Fin L ↪ α) :
    EuclideanSpace ℂ α :=
  ∑ ℓ : Fin L, ((Real.sqrt ((w ℓ : ℝ) / (∑ j : Fin L, (w j : ℝ))) : ℝ) : ℂ) •
    Cslib.Quantum.ket (emb ℓ)

omit [Fintype α] in
/-- Explicit sum formula for `prepareVec w emb`. -/
theorem prepareVec_eq_sum {L : ℕ} (w : Fin L → ℝ≥0) (emb : Fin L ↪ α) :
    prepareVec w emb =
      ∑ ℓ : Fin L, ((Real.sqrt ((w ℓ : ℝ) / (∑ j : Fin L, (w j : ℝ))) : ℝ) : ℂ) •
        Cslib.Quantum.ket (emb ℓ) := by rfl

omit [Fintype α] in
/-- Coordinate formula for `prepareVec` on embedded indices. -/
theorem prepareVec_apply_emb {L : ℕ} (w : Fin L → ℝ≥0) (emb : Fin L ↪ α) (ℓ : Fin L) :
    (prepareVec w emb).ofLp (emb ℓ) =
      ((Real.sqrt ((w ℓ : ℝ) / (∑ j : Fin L, (w j : ℝ))) : ℝ) : ℂ) := by
  unfold prepareVec
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro b _ hb
    simp [emb.injective.ne hb.symm]
  · intro hmem; exact (hmem (Finset.mem_univ ℓ)).elim

omit [Fintype α] in
/-- Coordinate formula for `prepareVec` outside the image of `emb`. -/
theorem prepareVec_apply_of_not_mem {L : ℕ} (w : Fin L → ℝ≥0) (emb : Fin L ↪ α) {a : α}
    (ha : ∀ ℓ : Fin L, emb ℓ ≠ a) :
    (prepareVec w emb).ofLp a = 0 := by
  unfold prepareVec
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [Ne.symm (ha ℓ)]

/-- When $\sum_\ell w_\ell > 0$, `prepareVec w emb` is a unit vector. -/
theorem norm_prepareVec {L : ℕ} (w : Fin L → ℝ≥0) (emb : Fin L ↪ α)
    (hw : 0 < ∑ j : Fin L, (w j : ℝ)) :
    ‖prepareVec w emb‖ = 1 := by
  have hsq : ‖prepareVec w emb‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit :
        ∑ a : α, ‖(prepareVec w emb).ofLp a‖ ^ 2 =
          ∑ ℓ : Fin L, ‖(prepareVec w emb).ofLp (emb ℓ)‖ ^ 2 := by
      have hsub :
          ∑ a ∈ Finset.univ.image emb, ‖(prepareVec w emb).ofLp a‖ ^ 2 =
            ∑ a : α, ‖(prepareVec w emb).ofLp a‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not ↦ ?_
        have hnot : ∀ ℓ : Fin L, emb ℓ ≠ a := fun ℓ heq ↦
          ha_not (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, heq⟩)
        rw [prepareVec_apply_of_not_mem w emb hnot]
        simp
      rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
    rw [hsplit]
    have hterm : ∀ ℓ : Fin L,
        ‖(prepareVec w emb).ofLp (emb ℓ)‖ ^ 2 = (w ℓ : ℝ) / (∑ j : Fin L, (w j : ℝ)) := by
      intro ℓ
      rw [prepareVec_apply_emb, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (w ℓ).coe_nonneg (le_of_lt hw))]
    simp_rw [hterm, ← Finset.sum_div, div_self (ne_of_gt hw)]
  nlinarith [norm_nonneg (prepareVec w emb)]

/-- The block-diagonal $\mathrm{SELECT}$ unitary $\sum_a |a\rangle\langle a| \otimes U_a$
on `α × ι`. -/
def selectUnitary (U : α → Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (α × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then (U p.1 : Matrix ι ι ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases h1 : p.1 = q.1
    · rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte, h1]
        have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp (U q.1).2) p.2) q.2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at hu
        rw [hu]
        by_cases h2 : p.2 = q.2
        · have hpq : p = q := Prod.ext h1 h2
          simp [hpq]
        · have hpq : p ≠ q := fun h ↦ h2 (congr_arg Prod.snd h)
          simp [h2, hpq]
      · intro b _ hb
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm]
      · intro hmem; exact (hmem (Finset.mem_univ p.1)).elim
    · have hpq : p ≠ q := fun h ↦ h1 (congr_arg Prod.fst h)
      simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hpb : p.1 = b
      · subst hpb; simp [Ne.symm h1]
      · simp [hpb]⟩

/-- Entrywise formula for `selectUnitary U`. -/
theorem selectUnitary_apply (U : α → Matrix.unitaryGroup ι ℂ) (p q : α × ι) :
    (selectUnitary U : Matrix (α × ι) (α × ι) ℂ) p q =
      if p.1 = q.1 then (U p.1 : Matrix ι ι ℂ) p.2 q.2 else 0 := by rfl

/-- Action of `selectUnitary U` on a basis-controlled product state
$|a\rangle \otimes |\psi\rangle$. -/
theorem selectUnitary_prodState_ket (U : α → Matrix.unitaryGroup ι ℂ) (a : α)
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (selectUnitary U : Matrix (α × ι) (α × ι) ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket a)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U a : Matrix ι ι ℂ) ψ) := by
  ext ⟨b, i⟩
  simp only [selectUnitary, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases hba : b = a
    · subst hba
      simp
    · simp [hba]
  · intro c _ hc
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]
  · intro hmem; exact (hmem (Finset.mem_univ a)).elim

/-- The family of unitaries indexed by `α` realizing $\mathrm{SELECT}(\widetilde{H})$:
$|\mathrm{emb}(\ell)\rangle |\psi\rangle \mapsto |\mathrm{emb}(\ell)\rangle (-i H_\ell)|\psi\rangle$
(`main.tex:134`, Eq. (5)) and identity on unused padding basis states. -/
noncomputable def selectRescaledTerm {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (a : α) : Matrix.unitaryGroup ι ℂ :=
  if h : ∃ ℓ : Fin L, emb ℓ = a then
    ⟨(-Complex.I) • (H.term h.choose : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, map_neg, Complex.star_def, Complex.conj_I, neg_neg]
      have hi : Complex.I * (-Complex.I) = 1 := by simp
      rw [hi, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp (H.term h.choose).2⟩
  else 1

omit [Fintype α] in
/-- Evaluation of `selectRescaledTerm` on embedded indices. -/
theorem selectRescaledTerm_emb {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α) (ℓ : Fin L) :
    (selectRescaledTerm H emb (emb ℓ) : Matrix ι ι ℂ) =
      (-Complex.I) • (H.term ℓ : Matrix ι ι ℂ) := by
  unfold selectRescaledTerm
  have hex : ∃ j : Fin L, emb j = emb ℓ := ⟨ℓ, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = ℓ := emb.injective hex.choose_spec
  rw [hch]

/-- The $\mathrm{SELECT}(\widetilde{H})$ unitary oracle (`main.tex:134`, Eq. (5)). -/
noncomputable def selectRescaledH {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α) :
    Matrix.unitaryGroup (α × ι) ℂ :=
  selectUnitary (selectRescaledTerm H emb)

/-- Kronecker product of two unitaries is unitary. -/
def unitaryKronecker {β : Type*} [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨(U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    rw [Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mem_unitaryGroup_iff.mp V.2,
      Matrix.one_kronecker_one]⟩

/-- Underlying matrix of `unitaryKronecker U V`. -/
theorem unitaryKronecker_coe {β : Type*} [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ) :
    (unitaryKronecker U V : Matrix (α × β) (α × β) ℂ) =
      (U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ) := by rfl

/-- The single-block LCU unitary
$U_{\widetilde{H}} = (P^\dagger \otimes I)\,\mathrm{SELECT}(\widetilde{H})\,(P \otimes I)$
for $\widetilde{H}$ (`main.tex:132-136`). -/
noncomputable def lcuBlockUnitary {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) : Matrix.unitaryGroup (α × ι) ℂ :=
  unitaryKronecker (star P) 1 * selectRescaledH H emb * unitaryKronecker P 1

/-- Core block-encoding theorem: for any `IsPrepareUnitary P zero (prepareVec H.coeff emb)` and
$\|\alpha\|_1 > 0$, postselecting the $\ell$-register of $U_{\widetilde{H}} (|\bar{0}\rangle_\ell
\otimes |\psi\rangle)$ onto $|\bar{0}\rangle_\ell$ produces exactly $\widetilde{H} |\psi\rangle$. -/
theorem lcuBlockUnitary_condState_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState zero
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (lcuBlockUnitary H emb P : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ := by
  have h1 :
      Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (unitaryKronecker P (1 : Matrix.unitaryGroup ι ℂ) : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) =
        Cslib.Quantum.prodState (prepareVec H.coeff emb) ψ := by
    ext ⟨a, i⟩
    simp only [unitaryKronecker, Submonoid.coe_one, toEuclideanCLM_ofLp,
      Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec,
      Cslib.Quantum.prodState_apply]
    have hPa := hP.entry_eq a
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hPa]
  have h2 :
      Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (selectRescaledH H emb : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (prepareVec H.coeff emb) ψ) =
        ∑ ℓ : Fin L,
          ((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (emb ℓ))
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                ((-Complex.I) • (H.term ℓ : Matrix ι ι ℂ)) ψ) := by
    unfold prepareVec
    rw [← H.l1Norm_eq_sum]
    have hsum :
        Cslib.Quantum.prodState
            (∑ ℓ : Fin L,
              ((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) •
                Cslib.Quantum.ket (emb ℓ)) ψ =
          ∑ ℓ : Fin L,
            ((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (emb ℓ)) ψ := by
      ext ⟨a, i⟩
      simp [Cslib.Quantum.prodState_apply, Finset.sum_mul]
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul]
    congr 1
    rw [selectRescaledH, selectUnitary_prodState_ket, selectRescaledTerm_emb]
  have hfull :
      Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (lcuBlockUnitary H emb P : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) =
        Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (unitaryKronecker (star P) (1 : Matrix.unitaryGroup ι ℂ) : Matrix (α × ι) (α × ι) ℂ)
          (∑ ℓ : Fin L,
            ((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (emb ℓ))
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                  ((-Complex.I) • (H.term ℓ : Matrix ι ι ℂ)) ψ)) := by
    unfold lcuBlockUnitary
    simp only [Submonoid.coe_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, h1, h2]
  rw [hfull, map_sum, map_sum]
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.condState_apply]
  have hterm : ∀ ℓ : Fin L,
      (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (unitaryKronecker (star P) (1 : Matrix.unitaryGroup ι ℂ) : Matrix (α × ι) (α × ι) ℂ)
          (((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (emb ℓ))
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                ((-Complex.I) • (H.term ℓ : Matrix ι ι ℂ)) ψ))).ofLp (zero, i) =
        (((H.coeff ℓ : ℝ) : ℂ) / (H.l1Norm : ℂ)) *
          (((-Complex.I) • (H.term ℓ : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) i := by
    intro ℓ
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [unitaryKronecker, Submonoid.coe_one, toEuclideanCLM_ofLp,
      Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec]
    have hPstar :
        (((star P : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) *ᵥ
            (Cslib.Quantum.ket (emb ℓ)).ofLp) zero =
          ((Real.sqrt ((H.coeff ℓ : ℝ) / H.l1Norm) : ℝ) : ℂ) := by
      have hct : ((star P : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = (P : Matrix α α ℂ)ᴴ := rfl
      rw [hct]
      simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hP.conjTranspose_entry_eq (emb ℓ), prepareVec_apply_emb, ← H.l1Norm_eq_sum]
      simp
    rw [hPstar, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (H.coeff ℓ).coe_nonneg (le_of_lt hα))]
    push_cast
    rfl
  simp_rw [hterm]
  rw [H.rescaledHamiltonian_eq_smul, H.hamiltonian_eq_sum]
  simp only [toEuclideanCLM_ofLp, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Inner-product identity: $\|\widetilde{H}\psi\|^2 = \langle \psi, \widetilde{H}^\dagger
\widetilde{H} \psi \rangle_{\mathbb{C}}$. -/
theorem norm_sq_toEuclideanCLM_eq_inner (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Mᴴ * M) ψ) := by
  have h1 :
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ) =
        ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [← h1]
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  trans ∑ i : ι, ∑ j : ι, ∑ k : ι,
      starRingEnd ℂ (ψ.ofLp j) * (starRingEnd ℂ (M i j) * (M i k * ψ.ofLp k))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Postselection success probability of a single LCU block $U_{\widetilde{H}}$ equals
$\|\widetilde{H} |\psi\rangle\|^2$ (and hence $\langle \psi | \widetilde{H}^\dagger \widetilde{H} |
\psi \rangle$). -/
theorem lcuBlockUnitary_measureProb_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.measureProb
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
          (lcuBlockUnitary H emb P : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ))
        (Finset.univ.filter fun p : α × ι ↦ p.1 = zero) =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 := by
  rw [← Cslib.Quantum.norm_condState_sq, lcuBlockUnitary_condState_zero H emb P zero hP hα ψ]

end PrepareAndSelect

section MidCircuitEquivalence

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The open-controlled generalized Toffoli gate followed by an $X$ gate on the top ancilla qubit
(`main.tex:140-150`): maps $|b\rangle |a\rangle \mapsto |b \oplus (a \ne \bar{0})\rangle |a\rangle$,
so starting from $|0\rangle$ leaves the top qubit in $|0\rangle$ iff $a = \bar{0}$. -/
def openCtrlToffoliX (zero : α) : Matrix.unitaryGroup (Bool × α) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.2 = q.2 ∧ p.1 = (q.1 ^^ decide (q.2 ≠ zero)) then 1 else 0, by
    have hherm :
        (Matrix.of fun p q : Bool × α ↦
          if p.2 = q.2 ∧ p.1 = (q.1 ^^ decide (q.2 ≠ zero)) then (1 : ℂ) else 0).IsHermitian := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        cases b₁ <;> cases b₂ <;> by_cases hz : a₁ = zero <;> simp [hz]
      · simp [ha, Ne.symm ha]
    refine Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hherm ?_
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single (b₁ ^^ decide (a₁ ≠ zero))]
      · rw [Finset.sum_eq_single a₁]
        · cases b₁ <;> cases b₂ <;> by_cases hz : a₁ = zero <;> simp [hz]
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a₁)).elim
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        by_cases ha' : a₁ = a'
        · subst ha'
          cases b₁ <;> cases b' <;> by_cases hz : a₁ = zero <;> simp_all
        · simp [ha']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : (b₁, a₁) ≠ (b₂, a₂) := fun h ↦ ha (congr_arg Prod.snd h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
      by_cases ha' : a₁ = a'
      · subst ha'; simp [ha]
      · simp [ha']⟩

/-- Circuit identity (`main.tex:140-150`): applying `openCtrlToffoliX zero` to $|0\rangle \otimes
|\Phi\rangle$ (with the identity on the system register) and postselecting the top qubit onto
$|0\rangle$ yields the exact same state $|\bar{0}\rangle \otimes \mathrm{condState}\,\bar{0}\,\Phi$
as directly postselecting the $\alpha$-register onto $|\bar{0}\rangle$. -/
theorem openCtrlToffoliX_postselect_eq_midCircuit (zero : α)
    (Φ : EuclideanSpace ℂ (α × ι)) :
    let e : (Bool × α) × ι ≃ Bool × (α × ι) := Equiv.prodAssoc Bool α ι
    let G : Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ :=
      ((openCtrlToffoliX zero : Matrix (Bool × α) (Bool × α) ℂ) ⊗ₖ
          (1 : Matrix ι ι ℂ)).submatrix e.symm e.symm
    Cslib.Quantum.condState false
        (Matrix.toEuclideanCLM (n := Bool × (α × ι)) (𝕜 := ℂ) G
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) Φ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket zero) (Cslib.Quantum.condState zero Φ) := by
  intro e G
  ext ⟨a, i⟩
  simp only [G, e, openCtrlToffoliX, Cslib.Quantum.condState_apply, toEuclideanCLM_ofLp,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single false]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · by_cases haz : a = zero
        · subst haz; simp
        · simp [haz]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro b _ hb
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
  · intro h; exact (h (Finset.mem_univ false)).elim

/-- Exact success-probability identity for the single-ancilla vs. mid-circuit measurement identity
(`main.tex:140-150`). -/
theorem openCtrlToffoliX_postselect_prob_eq_midCircuit (zero : α)
    (Φ : EuclideanSpace ℂ (α × ι)) :
    let e : (Bool × α) × ι ≃ Bool × (α × ι) := Equiv.prodAssoc Bool α ι
    let G : Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ :=
      ((openCtrlToffoliX zero : Matrix (Bool × α) (Bool × α) ℂ) ⊗ₖ
          (1 : Matrix ι ι ℂ)).submatrix e.symm e.symm
    Cslib.Quantum.measureProb
        (Matrix.toEuclideanCLM (n := Bool × (α × ι)) (𝕜 := ℂ) G
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) Φ))
        (Finset.univ.filter fun p : Bool × (α × ι) ↦ p.1 = false) =
      Cslib.Quantum.measureProb Φ (Finset.univ.filter fun p : α × ι ↦ p.1 = zero) := by
  intro e G
  rw [← Cslib.Quantum.norm_condState_sq, ← Cslib.Quantum.norm_condState_sq]
  rw [openCtrlToffoliX_postselect_eq_midCircuit zero Φ, Cslib.Quantum.norm_prodState,
    Cslib.Quantum.norm_ket, one_mul]

/-- The $|\bar{0}\rangle\langle\bar{0}| \otimes I$ postselection projector on `α × ι`. -/
def projZeroOp (zero : α) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = zero ∧ q.1 = zero ∧ p.2 = q.2 then 1 else 0

/-- Action of `projZeroOp zero` on any state `Φ : EuclideanSpace ℂ (α × ι)`. -/
theorem projZeroOp_apply (zero : α) (Φ : EuclideanSpace ℂ (α × ι)) :
    Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (projZeroOp zero) Φ =
      Cslib.Quantum.prodState (Cslib.Quantum.ket zero) (Cslib.Quantum.condState zero Φ) := by
  ext ⟨a, i⟩
  simp only [projZeroOp, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Cslib.Quantum.condState_apply]
  rw [Fintype.sum_prod_type]
  by_cases ha : a = zero
  · subst ha
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · simp only [ha, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Mid-circuit measurement circuit $W_{\widetilde{H}^k}$ (Fig. 1 `fig:Hk_k_blocks`):
$k$ sequential applications of $U_{\widetilde{H}}$ each followed by $|\bar{0}\rangle_\ell$
postselection on a single reused $\ell$-register. -/
def midCircuitBlockPow (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (k : ℕ) :
    Matrix (α × ι) (α × ι) ℂ :=
  (projZeroOp zero * (U : Matrix (α × ι) (α × ι) ℂ)) ^ k

/-- General block-encoding power theorem: if a unitary $U$ block-encodes $M$ on
$|\mathrm{zero}\rangle$, then $k$ iterations of $U$ with mid-circuit $|\mathrm{zero}\rangle$
postselection apply $M^k$. -/
theorem midCircuitBlockPow_apply_of_blockEncoding (U : Matrix.unitaryGroup (α × ι) ℂ)
    (zero : α) (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (midCircuitBlockPow U zero k)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ) := by
  induction k with
  | zero =>
    simp [midCircuitBlockPow]
  | succ k ih =>
    unfold midCircuitBlockPow at ih ⊢
    rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, projZeroOp_apply, hU]
    rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Fig. 1 (`fig:Hk_k_blocks`): $W_{\widetilde{H}^k}$ with $k$ mid-circuit postselections applies
$\widetilde{H}^k$ to $|\psi\rangle$ while resetting the $\ell$-register to
$|\bar{0}\rangle_\ell$. -/
theorem midCircuitBlockPow_apply {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
        (midCircuitBlockPow (lcuBlockUnitary H emb P) zero k)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ) :=
  midCircuitBlockPow_apply_of_blockEncoding (lcuBlockUnitary H emb P) zero H.rescaledHamiltonian
    (lcuBlockUnitary_condState_zero H emb P zero hP hα) k ψ

/-- Embedding of an ancilla-tagged `openCtrlToffoliX` acting on ancilla wire `j : Fin m` and
register `α` (identity on all other ancilla wires and on `ι`). -/
def liftOpenCtrlToffoliX (zero : α) {m : ℕ} (j : Fin m) :
    Matrix.unitaryGroup (((Fin m → Bool) × α) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 ∧
          p.1.1 = Function.update q.1.1 j (q.1.1 j ^^ decide (q.1.2 ≠ zero)) then
        1
      else 0, by
    have hherm :
        (Matrix.of fun p q : ((Fin m → Bool) × α) × ι ↦
          if p.1.2 = q.1.2 ∧ p.2 = q.2 ∧
              p.1.1 = Function.update q.1.1 j (q.1.1 j ^^ decide (q.1.2 ≠ zero)) then
            (1 : ℂ)
          else 0).IsHermitian := by
      ext ⟨⟨f₁, a₁⟩, i₁⟩ ⟨⟨f₂, a₂⟩, i₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : a₁ = a₂ ∧ i₁ = i₂
      · rcases h with ⟨rfl, rfl⟩
        have hiff :
            f₂ = Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero)) ↔
              f₁ = Function.update f₂ j (f₂ j ^^ decide (a₁ ≠ zero)) := by
          constructor <;> intro hf <;> subst hf <;> ext r
          · by_cases hr : r = j
            · subst hr; cases f₁ r <;> by_cases hz : a₁ = zero <;> simp [hz]
            · simp [hr]
          · by_cases hr : r = j
            · subst hr; cases f₂ r <;> by_cases hz : a₁ = zero <;> simp [hz]
            · simp [hr]
        by_cases hc : f₁ = Function.update f₂ j (f₂ j ^^ decide (a₁ ≠ zero))
        · have h1 : a₁ = a₁ ∧ i₁ = i₁ ∧
              f₂ = Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero)) := ⟨rfl, rfl, hiff.mpr hc⟩
          have h2 : a₁ = a₁ ∧ i₁ = i₁ ∧
              f₁ = Function.update f₂ j (f₂ j ^^ decide (a₁ ≠ zero)) := ⟨rfl, rfl, hc⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2), star_one]
        · have h1 : ¬(a₁ = a₁ ∧ i₁ = i₁ ∧
              f₂ = Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero))) :=
            fun h' ↦ hc (hiff.mp h'.2.2)
          have h2 : ¬(a₁ = a₁ ∧ i₁ = i₁ ∧
              f₁ = Function.update f₂ j (f₂ j ^^ decide (a₁ ≠ zero))) :=
            fun h' ↦ hc h'.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), star_zero]
      · by_cases ha : a₁ = a₂
        · subst ha
          have hi : i₁ ≠ i₂ := fun hi ↦ h ⟨rfl, hi⟩
          simp [hi, Ne.symm hi]
        · simp [ha, Ne.symm ha]
    refine Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hherm ?_
    ext ⟨⟨f₁, a₁⟩, i₁⟩ ⟨⟨f₂, a₂⟩, i₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    let mid : ((Fin m → Bool) × α) × ι :=
      ((Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero)), a₁), i₁)
    rw [Finset.sum_eq_single mid]
    · have hleft :
          f₁ = Function.update (Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero))) j
            ((Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero))) j ^^ decide (a₁ ≠ zero)) := by
        ext r
        by_cases hr : r = j
        · subst hr; cases f₁ r <;> by_cases hz : a₁ = zero <;> simp [hz]
        · simp [hr]
      have hright_iff :
          (a₁ = a₂ ∧ i₁ = i₂ ∧
            Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero)) =
              Function.update f₂ j (f₂ j ^^ decide (a₂ ≠ zero))) ↔
            ((f₁, a₁), i₁) = ((f₂, a₂), i₂) := by
        constructor
        · rintro ⟨rfl, rfl, hf⟩
          have hf' : f₁ = f₂ := by
            ext r
            have hr := congr_fun hf r
            by_cases hrj : r = j
            · subst hrj
              cases h1 : f₁ r <;> cases h2 : f₂ r <;> by_cases hz : a₁ = zero <;> simp_all
            · simpa [hrj] using hr
          simp [hf']
        · intro h
          cases h
          exact ⟨rfl, rfl, rfl⟩
      dsimp only [mid]
      have hL : a₁ = a₁ ∧ i₁ = i₁ ∧
          f₁ = Function.update (Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero))) j
            ((Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero))) j ^^ decide (a₁ ≠ zero)) :=
        ⟨rfl, rfl, hleft⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hL), one_mul]
      simp only [hright_iff]
    · intro x _ hx
      rcases x with ⟨⟨fx, ax⟩, ix⟩
      by_cases h1 : a₁ = ax ∧ i₁ = ix ∧
          f₁ = Function.update fx j (fx j ^^ decide (ax ≠ zero))
      · rcases h1 with ⟨rfl, rfl, hf⟩
        exfalso
        apply hx
        have hfx : fx = Function.update f₁ j (f₁ j ^^ decide (a₁ ≠ zero)) := by
          rw [hf]
          ext r
          by_cases hr : r = j
          · subst hr; cases fx r <;> by_cases hz : a₁ = zero <;> simp [hz]
          · simp [hr]
        simp [mid, hfx]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ mid)).elim⟩

/-- Lifting a unitary $U \in U(\alpha \times \iota)$ to act on the $(\alpha, \iota)$ registers of
$((Fin\, m \to Bool) \times \alpha) \times \iota$ (identity on the $m$ extra ancillas). -/
def liftBlockOnExtraAncillas {m : ℕ} (U : Matrix.unitaryGroup (α × ι) ℂ) :
    Matrix.unitaryGroup (((Fin m → Bool) × α) × ι) ℂ :=
  let e : ((Fin m → Bool) × α) × ι ≃ (Fin m → Bool) × (α × ι) :=
    Equiv.prodAssoc (Fin m → Bool) α ι
  let M : Matrix ((Fin m → Bool) × (α × ι)) ((Fin m → Bool) × (α × ι)) ℂ :=
    (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (U : Matrix (α × ι) (α × ι) ℂ)
  ⟨M.submatrix e e, by
    have hM : M * Mᴴ = 1 := by
      dsimp only [M]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
        one_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
        Matrix.one_kronecker_one]
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : ∑ x : ((Fin m → Bool) × α) × ι, M (e p) (e x) * star (M (e q) (e x)) =
        (M * Mᴴ) (e p) (e q) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Equiv.sum_comp e fun y ↦ M (e p) y * star (M (e q) y)
    rw [hsum, hM, Matrix.one_apply]
    simp [e.injective.eq_iff]⟩

/-- Middle circuit of Fig. 7 (`fig:lcu_Hk_normalized`) for $k = m + 1$ blocks:
deferred-measurement unitary using $m$ extra single-qubit ancillas and one $\alpha$-register,
alternating $U$ and `openCtrlToffoliX zero` across ancillas $0, \dots, m - 1$. -/
def extraAncillaPowUnitary (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (m : ℕ) :
    Matrix.unitaryGroup (((Fin m → Bool) × α) × ι) ℂ :=
  let liftU := liftBlockOnExtraAncillas (m := m) U
  (List.finRange m).foldl
    (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc)
    liftU

/-- Prefix-action lemma for the folded extra-ancilla circuit. -/
private lemma extraAncilla_foldl_condState (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α)
    (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    {m : ℕ} (t : ℕ) (ht : t ≤ m) (ψ : EuclideanSpace ℂ ι) :
    let liftU := liftBlockOnExtraAncillas (m := m) U
    let V : Matrix.unitaryGroup (((Fin m → Bool) × α) × ι) ℂ :=
      ((List.finRange m).take t).foldl
        (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc) liftU
    Cslib.Quantum.condState (fun _ : Fin m ↦ false, zero)
        (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ) (V : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (t + 1)) ψ := by
  intro liftU
  have hliftU_entry : ∀ (Φ : EuclideanSpace ℂ (((Fin m → Bool) × α) × ι))
      (g : Fin m → Bool) (a : α) (i : ι),
      (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
          (liftU : Matrix _ _ ℂ) Φ).ofLp ((g, a), i) =
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
          (WithLp.toLp 2 fun p : α × ι ↦ Φ.ofLp ((g, p.1), p.2))).ofLp (a, i) := by
    intro Φ g a i
    simp only [liftU, liftBlockOnExtraAncillas, toEuclideanCLM_ofLp, Matrix.mulVec,
      dotProduct, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hreidx :
        ∑ p : (Fin m → Bool) × α, ∑ x : ι,
            (if g = p.1 then (1 : ℂ) else 0) * (U : Matrix (α × ι) (α × ι) ℂ) (a, i) (p.2, x) *
              Φ.ofLp (p, x) =
          ∑ p : α × ι, (U : Matrix (α × ι) (α × ι) ℂ) (a, i) p * Φ.ofLp ((g, p.1), p.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
      · rw [Fintype.sum_prod_type]
        simp
      · intro g' _ hg'
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hg']
      · intro h; exact (h (Finset.mem_univ g)).elim
    exact hreidx
  have hliftToff_entry : ∀ (Φ : EuclideanSpace ℂ (((Fin m → Bool) × α) × ι))
      (j : Fin m) (g : Fin m → Bool) (a : α) (i : ι),
      (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
          (liftOpenCtrlToffoliX (ι := ι) zero j : Matrix _ _ ℂ) Φ).ofLp ((g, a), i) =
        Φ.ofLp ((Function.update g j (g j ^^ decide (a ≠ zero)), a), i) := by
    intro Φ j g a i
    simp only [liftOpenCtrlToffoliX, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    let tgt : ((Fin m → Bool) × α) × ι :=
      ((Function.update g j (g j ^^ decide (a ≠ zero)), a), i)
    rw [Finset.sum_eq_single tgt]
    · have heq : g = Function.update (Function.update g j (g j ^^ decide (a ≠ zero))) j
          ((Function.update g j (g j ^^ decide (a ≠ zero))) j ^^ decide (a ≠ zero)) := by
        ext r
        by_cases hr : r = j
        · subst hr; cases g r <;> by_cases hz : a = zero <;> simp [hz]
        · simp [hr]
      dsimp only [tgt]
      split_ifs with hc
      · exact one_mul _
      · exact (hc ⟨rfl, rfl, heq⟩).elim
    · intro x _ hx
      rcases x with ⟨⟨fx, ax⟩, ix⟩
      by_cases h : a = ax ∧ i = ix ∧
          g = Function.update fx j (fx j ^^ decide (ax ≠ zero))
      · rcases h with ⟨rfl, rfl, hgf⟩
        exfalso
        apply hx
        have hfx : fx = Function.update g j (g j ^^ decide (a ≠ zero)) := by
          rw [hgf]
          ext r
          by_cases hr : r = j
          · subst hr; cases fx r <;> by_cases hz : a = zero <;> simp [hz]
          · simp [hr]
        simp [tgt, hfx]
      · split_ifs with hc
        · exact (h hc).elim
        · simp
    · intro h; exact (h (Finset.mem_univ tgt)).elim
  suffices hstrong : ∀ t (ht : t ≤ m) (a : α) (i : ι),
      (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
          ((((List.finRange m).take t).foldl
            (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc) liftU :
              Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ)).ofLp
        ((fun _ ↦ false, a), i) =
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ))).ofLp (a, i) by
    ext i
    rw [Cslib.Quantum.condState_apply, hstrong t ht zero i]
    have hU' := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i)
      (hU (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ))
    rw [Cslib.Quantum.condState_apply] at hU'
    rw [hU', pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  intro t ht
  induction t with
  | zero =>
    intro a i
    simp only [List.take_zero, List.foldl_nil, pow_zero, map_one]
    rw [hliftU_entry]
    have hvec :
        (WithLp.toLp 2 fun p : α × ι ↦
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ).ofLp
            ((fun _ ↦ false, p.1), p.2)) =
          Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ := by
      ext ⟨b, j⟩
      simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    change (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
      (WithLp.toLp 2 fun p : α × ι ↦
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ).ofLp
          ((fun _ ↦ false, p.1), p.2))).ofLp (a, i) =
      (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)).ofLp (a, i)
    rw [hvec]
  | succ t ih =>
    intro a i
    have ht_lt : t < m := Nat.lt_of_succ_le ht
    have htake : (List.finRange m).take (t + 1) =
        (List.finRange m).take t ++ [⟨t, ht_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [ht_lt])]
      simp
    simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hVprev_zero_true : ∀ (l : List (Fin m)),
        (∀ j ∈ l, j ≠ ⟨t, ht_lt⟩) →
        ∀ (g : Fin m → Bool), g ⟨t, ht_lt⟩ = true → ∀ (b : α) (k : ι),
          (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
            ((l.foldl (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc) liftU :
                Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ)).ofLp
              ((g, b), k) = 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _ g hg b k
        simp only [List.foldl_nil]
        rw [hliftU_entry]
        have hzero_vec :
            (WithLp.toLp 2 fun p : α × ι ↦
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ).ofLp
                ((g, p.1), p.2)) = 0 := by
          ext ⟨c, r⟩
          simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, WithLp.ofLp_zero,
            Pi.zero_apply]
          have hgne : g ≠ fun _ ↦ false := fun heq ↦ by
            have := congr_fun heq ⟨t, ht_lt⟩
            simp [hg] at this
          simp [hgne]
        rw [hzero_vec, map_zero]
        rfl
      | append_singleton l j ihl =>
        intro hne g hg b k
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Submonoid.coe_mul,
          map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [hliftU_entry]
        have hjne : j ≠ ⟨t, ht_lt⟩ := hne j (by simp)
        have hprev : ∀ x ∈ l, x ≠ ⟨t, ht_lt⟩ := fun x hx ↦ hne x (by simp [hx])
        have hzero_vec :
            (WithLp.toLp 2 fun p : α × ι ↦
              (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
                (liftOpenCtrlToffoliX (ι := ι) zero j : Matrix _ _ ℂ)
                (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
                  ((l.foldl (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc) liftU :
                    Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false,
                    zero)) ψ))).ofLp
                ((g, p.1), p.2)) = 0 := by
          ext ⟨c, r⟩
          rw [hliftToff_entry]
          refine ihl hprev _ ?_ c r
          rw [Function.update_of_ne hjne.symm, hg]
        rw [hzero_vec, map_zero]
        rfl
    have htake_ne : ∀ j ∈ (List.finRange m).take t, j ≠ ⟨t, ht_lt⟩ := by
      intro j hj
      rw [List.mem_iff_getElem] at hj
      rcases hj with ⟨idx, hidx, rfl⟩
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
      simp only [List.getElem_take, List.getElem_finRange]
      intro heq
      have := congr_arg Fin.val heq
      dsimp at this
      omega
    simp only [Submonoid.coe_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [hliftU_entry]
    have hvec :
        (WithLp.toLp 2 fun p : α × ι ↦
          (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
            (liftOpenCtrlToffoliX (ι := ι) zero ⟨t, ht_lt⟩ : Matrix _ _ ℂ)
            (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
              ((((List.finRange m).take t).foldl
                (fun acc j ↦ liftU * liftOpenCtrlToffoliX (ι := ι) zero j * acc) liftU :
                  Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ))).ofLp
            ((fun _ ↦ false, p.1), p.2)) =
          Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (t + 1)) ψ) := by
      ext ⟨b, k⟩
      rw [hliftToff_entry]
      by_cases hbz : b = zero
      · subst hbz
        have hupd : Function.update (fun _ : Fin m ↦ false) ⟨t, ht_lt⟩
            ((fun _ : Fin m ↦ false) ⟨t, ht_lt⟩ ^^ decide (b ≠ b)) = fun _ ↦ false := by
          ext r; by_cases hr : r = ⟨t, ht_lt⟩ <;> simp [hr]
        rw [hupd, ih (Nat.le_of_lt ht_lt) b k]
        have hU' := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp k)
          (hU (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ))
        rw [Cslib.Quantum.condState_apply] at hU'
        simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, ↓reduceIte, one_mul,
          hU', pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      · simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, hbz, ↓reduceIte,
          zero_mul]
        refine hVprev_zero_true ((List.finRange m).take t) htake_ne _ ?_ b k
        simp [hbz]
    rw [hvec]

/-- Fig. 7 middle (`fig:lcu_Hk_normalized`): for $k = m + 1 \ge 1$, the deferred-measurement
circuit with $m = k - 1$ extra single-qubit ancillas and one $\ell$-register produces the exact
same postselected state $\widetilde{H}^{m+1} |\psi\rangle$ as $W_{\widetilde{H}^{m+1}}$. -/
theorem extraAncillaPowUnitary_condState_zero {L : ℕ} (H : LCUHamiltonian ι L) (emb : Fin L ↪ α)
    (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (m : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (fun _ : Fin m ↦ false, zero)
        (Matrix.toEuclideanCLM (n := ((Fin m → Bool) × α) × ι) (𝕜 := ℂ)
          (extraAncillaPowUnitary (lcuBlockUnitary H emb P) zero m : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin m ↦ false, zero)) ψ)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ (m + 1)) ψ := by
  have h := extraAncilla_foldl_condState (lcuBlockUnitary H emb P) zero H.rescaledHamiltonian
    (lcuBlockUnitary_condState_zero H emb P zero hP hα) (m := m) m (le_refl m) ψ
  have htake : (List.finRange m).take m = List.finRange m := by simp
  simpa [extraAncillaPowUnitary, htake] using h

/-- Register-splitting equivalence separating coordinate `j : Fin k` from the remaining
registers. -/
private def regSplitEquiv {k : ℕ} (j : Fin k) :
    (Fin k → α) × ι ≃ ({r : Fin k // r ≠ j} → α) × (α × ι) where
  toFun := fun ⟨f, i⟩ ↦ (fun r ↦ f r.1, (f j, i))
  invFun := fun ⟨g, (a, i)⟩ ↦ (fun r ↦ if h : r = j then a else g ⟨r, h⟩, i)
  left_inv := fun ⟨f, i⟩ ↦ by
    refine Prod.ext (funext fun r ↦ ?_) rfl
    by_cases h : r = j <;> simp [h]
  right_inv := fun ⟨g, (a, i)⟩ ↦ by
    refine Prod.ext (funext fun ⟨r, hr⟩ ↦ ?_) (Prod.ext (by simp) rfl)
    simp [hr]

/-- Embedding of $U \in U(\alpha \times \iota)$ acting on register `j : Fin k` of
`((Fin k → α) × ι)` and the system `ι`, leaving all other registers unchanged. -/
def liftBlockOnReg {k : ℕ} (j : Fin k) (U : Matrix.unitaryGroup (α × ι) ℂ) :
    Matrix.unitaryGroup ((Fin k → α) × ι) ℂ :=
  let e := regSplitEquiv (α := α) (ι := ι) j
  let M : Matrix (({r : Fin k // r ≠ j} → α) × (α × ι))
      (({r : Fin k // r ≠ j} → α) × (α × ι)) ℂ :=
    (1 : Matrix ({r : Fin k // r ≠ j} → α) ({r : Fin k // r ≠ j} → α) ℂ) ⊗ₖ
      (U : Matrix (α × ι) (α × ι) ℂ)
  ⟨M.submatrix e e, by
    have hM : M * Mᴴ = 1 := by
      dsimp only [M]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
        one_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
        Matrix.one_kronecker_one]
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : ∑ x : (Fin k → α) × ι, M (e p) (e x) * star (M (e q) (e x)) =
        (M * Mᴴ) (e p) (e q) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Equiv.sum_comp e fun y ↦ M (e p) y * star (M (e q) y)
    rw [hsum, hM, Matrix.one_apply]
    simp [e.injective.eq_iff]⟩

/-- Entrywise formula for `liftBlockOnReg j U`: equals `U (f₁ j, i₁) (f₂ j, i₂)` when all
coordinates other than `j` agree, and `0` otherwise. -/
theorem liftBlockOnReg_apply {k : ℕ} (j : Fin k) (U : Matrix.unitaryGroup (α × ι) ℂ)
    (f₁ f₂ : Fin k → α) (i₁ i₂ : ι) :
    (liftBlockOnReg j U : Matrix ((Fin k → α) × ι) ((Fin k → α) × ι) ℂ) (f₁, i₁) (f₂, i₂) =
      if (∀ r : Fin k, r ≠ j → f₁ r = f₂ r) then
        (U : Matrix (α × ι) (α × ι) ℂ) (f₁ j, i₁) (f₂ j, i₂)
      else 0 := by
  simp only [liftBlockOnReg, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    regSplitEquiv, Equiv.coe_fn_mk]
  have hiff :
      ((fun r : {r : Fin k // r ≠ j} ↦ f₁ r.1) = fun r ↦ f₂ r.1) ↔
        (∀ r : Fin k, r ≠ j → f₁ r = f₂ r) := by
    constructor
    · intro h r hr; exact congr_fun h ⟨r, hr⟩
    · intro h; ext ⟨r, hr⟩; exact h r hr
  by_cases h : ∀ r : Fin k, r ≠ j → f₁ r = f₂ r
  · have h1 := hiff.mpr h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h), one_mul]
  · have h1 : (fun r : {r : Fin k // r ≠ j} ↦ f₁ r.1) ≠ fun r ↦ f₂ r.1 := fun h' ↦ h (hiff.mp h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h),
      zero_mul]

/-- Right circuit of Fig. 7 (`fig:lcu_Hk_normalized`) / boxed subcircuit of Fig. 5:
Berry et al. deferred-measurement unitary using $k$ separate $\alpha$-registers. -/
def deferredRegisterPowUnitary (U : Matrix.unitaryGroup (α × ι) ℂ) (k : ℕ) :
    Matrix.unitaryGroup ((Fin k → α) × ι) ℂ :=
  (List.finRange k).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1

/-- Fold characterization of `deferredRegisterPowUnitary`. -/
theorem deferredRegisterPowUnitary_eq_foldl (U : Matrix.unitaryGroup (α × ι) ℂ) (k : ℕ) :
    deferredRegisterPowUnitary U k =
      (List.finRange k).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 := by rfl

/-- Fig. 7 right (`fig:lcu_Hk_normalized`): the Berry et al. deferred-measurement circuit using $k$
separate $\ell$-registers produces the exact same postselected state $\widetilde{H}^k |\psi\rangle$
as $W_{\widetilde{H}^k}$. -/
theorem deferredRegisterPowUnitary_condState_zero {L : ℕ} (H : LCUHamiltonian ι L)
    (emb : Fin L ↪ α) (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb))
    (hα : 0 < H.l1Norm) (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (fun _ : Fin k ↦ zero)
        (Matrix.toEuclideanCLM (n := (Fin k → α) × ι) (𝕜 := ℂ)
          (deferredRegisterPowUnitary (lcuBlockUnitary H emb P) k : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin k ↦ zero)) ψ)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ := by
  let U := lcuBlockUnitary H emb P
  let M := H.rescaledHamiltonian
  have hU := lcuBlockUnitary_condState_zero H emb P zero hP hα
  have hlift_entry : ∀ (j : Fin k) (Φ : EuclideanSpace ℂ ((Fin k → α) × ι))
      (f : Fin k → α) (i : ι),
      (Matrix.toEuclideanCLM (n := (Fin k → α) × ι) (𝕜 := ℂ)
          (liftBlockOnReg j U : Matrix _ _ ℂ) Φ).ofLp (f, i) =
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
          (WithLp.toLp 2 fun p : α × ι ↦ Φ.ofLp (Function.update f j p.1, p.2))).ofLp (f j, i) := by
    intro j Φ f i
    let e := regSplitEquiv (α := α) (ι := ι) j
    simp only [liftBlockOnReg, toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    change ∑ x : (Fin k → α) × ι,
        (if (e (f, i)).1 = (e x).1 then (1 : ℂ) else 0) *
          (U : Matrix (α × ι) (α × ι) ℂ) (e (f, i)).2 (e x).2 * Φ.ofLp x = _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (e (f, i)).1]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have heval : e.symm ((e (f, i)).1, p) = (Function.update f j p.1, p.2) := by
        refine Prod.ext (funext fun r ↦ ?_) rfl
        by_cases hr : r = j <;> simp [e, regSplitEquiv, hr]
      have he2 : (e (f, i)).2 = (f j, i) := rfl
      rw [heval, he2]
    · intro h' _ hh'
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [Equiv.apply_symm_apply, Ne.symm hh']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hprefix : ∀ (t : ℕ) (ht : t ≤ k) (f : Fin k → α),
      (∀ r : Fin k, r.val < t → f r = zero) →
      ∀ (i : ι),
        (Matrix.toEuclideanCLM (n := (Fin k → α) × ι) (𝕜 := ℂ)
          ((((List.finRange k).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
            Matrix.unitaryGroup ((Fin k → α) × ι) ℂ) : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin k ↦ zero)) ψ)).ofLp (f, i) =
        if f = fun _ ↦ zero then
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ).ofLp i
        else 0 := by
    intro t ht
    induction t with
    | zero =>
      intro f _ i
      simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    | succ t ih =>
      intro f hf i
      have ht_lt : t < k := Nat.lt_of_succ_le ht
      have htake : (List.finRange k).take (t + 1) =
          (List.finRange k).take t ++ [⟨t, ht_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [ht_lt])]
        simp
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Submonoid.coe_mul,
        map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hlift_entry]
      have hft : f ⟨t, ht_lt⟩ = zero := hf ⟨t, ht_lt⟩ (Nat.lt_succ_self t)
      by_cases hf0 : f = fun _ ↦ zero
      · subst hf0
        simp only [↓reduceIte]
        have hvec :
            (WithLp.toLp 2 fun p : α × ι ↦
              (Matrix.toEuclideanCLM (n := (Fin k → α) × ι) (𝕜 := ℂ)
                ((((List.finRange k).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
                  Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
                (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin k ↦ zero)) ψ)).ofLp
                (Function.update (fun _ : Fin k ↦ zero) ⟨t, ht_lt⟩ p.1, p.2)) =
            Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ) := by
          ext ⟨a, x⟩
          have hupd_lt : ∀ r : Fin k, r.val < t →
              Function.update (fun _ : Fin k ↦ zero) ⟨t, ht_lt⟩ a r = zero := by
            intro r hr
            have hne : r ≠ ⟨t, ht_lt⟩ := fun h ↦ by
              have := congr_arg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
          rw [ih (Nat.le_of_lt ht_lt) (Function.update (fun _ : Fin k ↦ zero) ⟨t, ht_lt⟩ a)
            hupd_lt x]
          rw [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
          by_cases ha : a = zero
          · subst ha
            simp
          · have hfu : Function.update (fun _ : Fin k ↦ zero) ⟨t, ht_lt⟩ a ≠ fun _ ↦ zero := by
              intro heq
              have := congr_fun heq ⟨t, ht_lt⟩
              simp [ha] at this
            simp [ha, hfu]
        rw [hvec]
        have hU' := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i)
          (hU (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ t) ψ))
        rw [Cslib.Quantum.condState_apply] at hU'
        rw [hU', pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      · simp only [hf0, ↓reduceIte]
        have hvec :
            (WithLp.toLp 2 fun p : α × ι ↦
              (Matrix.toEuclideanCLM (n := (Fin k → α) × ι) (𝕜 := ℂ)
                ((((List.finRange k).take t).foldl (fun acc j ↦ liftBlockOnReg j U * acc) 1 :
                  Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)
                (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin k ↦ zero)) ψ)).ofLp
                (Function.update f ⟨t, ht_lt⟩ p.1, p.2)) = 0 := by
          ext ⟨a, x⟩
          have hupd_lt : ∀ r : Fin k, r.val < t → Function.update f ⟨t, ht_lt⟩ a r = zero := by
            intro r hr
            have hne : r ≠ ⟨t, ht_lt⟩ := fun h ↦ by
              have := congr_arg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
            exact hf r (Nat.lt_succ_of_lt hr)
          rw [ih (Nat.le_of_lt ht_lt) (Function.update f ⟨t, ht_lt⟩ a) hupd_lt x]
          have hfu : Function.update f ⟨t, ht_lt⟩ a ≠ fun _ ↦ zero := by
            intro heq
            apply hf0
            ext r
            by_cases hr : r = ⟨t, ht_lt⟩
            · subst hr; exact hft
            · have := congr_fun heq r
              simpa [hr] using this
          simp [hfu]
        rw [hvec, map_zero]
        rfl
  ext i
  have h := hprefix k (le_refl k) (fun _ ↦ zero) (fun _ _ ↦ rfl) i
  have htake : (List.finRange k).take k = List.finRange k := by simp
  simp only [htake, ↓reduceIte] at h
  simpa [deferredRegisterPowUnitary, Cslib.Quantum.condState_apply, U, M] using h

end MidCircuitEquivalence

section IterativePostselection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Iterative post-measurement normalized state $|\psi_i\rangle$ after $i$ successful
postselections of an operator $M$ (e.g. $M = \widetilde{H}$) starting from $|\psi_0\rangle$
(`main.tex:151-155`). Matches `Cslib.Quantum.postMeasure` at each step. -/
noncomputable def iterPostState (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    ℕ → EuclideanSpace ℂ ι
  | 0 => ψ₀
  | i + 1 =>
    let v := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ i)
    ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Connection between `iterPostState` and `Cslib.Quantum.postMeasure` for any block-encoding
unitary $U$ of $M$. -/
theorem iterPostState_succ_eq_postMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (M : Matrix ι ι ℂ)
    (hU : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.condState zero
          (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) φ)) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M φ)
    (ψ₀ : EuclideanSpace ℂ ι) (i : ℕ) :
    iterPostState M ψ₀ (i + 1) =
      Cslib.Quantum.postMeasure zero
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (U : Matrix (α × ι) (α × ι) ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) (iterPostState M ψ₀ i))) := by
  rw [Cslib.Quantum.postMeasure_def, hU]
  rfl

/-- Single-step postselection success probability
$p_{i+1} = \|\widetilde{H} |\psi_i\rangle\|^2 = \langle \psi_i | \widetilde{H}^\dagger \widetilde{H}
|
\psi_i \rangle$ (0-indexed: `stepSuccessProb M ψ₀ i` is $p_{i+1}$ in `main.tex:151-155`). -/
noncomputable def stepSuccessProb (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (i : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ i)‖ ^ 2

/-- Formula for `stepSuccessProb`. -/
theorem stepSuccessProb_eq (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (i : ℕ) :
    stepSuccessProb M ψ₀ i =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ i)‖ ^ 2 := by rfl

/-- Every step success probability is nonnegative. -/
theorem stepSuccessProb_nonneg (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (i : ℕ) :
    0 ≤ stepSuccessProb M ψ₀ i :=
  sq_nonneg _

/-- Exact scaling invariant: for every $k \in \mathbb{N}$ with $M^k \psi_0 \ne 0$,
`iterPostState M ψ₀ k` is the normalized vector $M^k \psi_0 / \|M^k \psi_0\|$. -/
theorem iterPostState_eq_normalized (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ k : ℕ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀ ≠ 0 →
      iterPostState M ψ₀ k =
        ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖⁻¹ : ℝ) : ℂ) •
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [iterPostState, hψ₀]
  | succ k ih =>
    intro hne
    have hne_prev : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀ ≠ 0 := by
      intro hzero
      apply hne
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hzero,
        map_zero]
    have hprev := ih hne_prev
    set a := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hne_prev
    have hv_eq :
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k) =
          ((a⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (k + 1)) ψ₀ := by
      rw [hprev, map_smul, pow_succ', map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    have hnorm_v :
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k)‖ =
          a⁻¹ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ (k + 1)) ψ₀‖ := by
      rw [hv_eq, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ha_pos))]
    change ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k)‖⁻¹ : ℝ) : ℂ) •
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k) = _
    rw [hnorm_v, hv_eq, smul_smul, ← Complex.ofReal_mul, mul_inv, inv_inv]
    congr 1
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    field_simp [ha_ne]

/-- Every nonvanishing iterative post-measurement state is normalized. -/
theorem norm_iterPostState (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1)
    {k : ℕ} (hk : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀ ≠ 0) :
    ‖iterPostState M ψ₀ k‖ = 1 := by
  rw [iterPostState_eq_normalized M ψ₀ hψ₀ k hk, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

/-- Norm bound `‖iterPostState M ψ₀ k‖ ≤ 1` unconditionally for all `k` when `‖ψ₀‖ = 1`. -/
theorem norm_iterPostState_le_one (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) : ‖iterPostState M ψ₀ k‖ ≤ 1 := by
  cases k with
  | zero => simp [iterPostState, hψ₀]
  | succ k =>
    change ‖((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k)‖⁻¹ : ℝ) : ℂ) •
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k)‖ ≤ 1
    set v := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (iterPostState M ψ₀ k)
    by_cases hv : v = 0
    · simp [hv]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Eq. (7) (`eq:success_probability_Hk`, `main.tex:153`): for every unit vector $|\psi_0\rangle$
and every $k \in \mathbb{N}$, the product of the $k$ mid-circuit postselection probabilities equals
$\|M^k |\psi_0\rangle\|^2$. -/
theorem prod_stepSuccessProb_eq (M : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1)
    (k : ℕ) :
    ∏ i ∈ Finset.range k, stepSuccessProb M ψ₀ i =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 := by
  induction k with
  | zero =>
    simp [hψ₀]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hk : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀ = 0
    · rw [pow_succ' M k, map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hk, map_zero]
      simp
    · unfold stepSuccessProb
      rw [iterPostState_eq_normalized M ψ₀ hψ₀ k hk, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_succ']
      have hne : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
      field_simp [hne]

/-- Eq. (7) (`eq:success_probability_Hk`, `main.tex:153`) in Dirac inner-product form for
$\widetilde{H}$: $\prod_{i=1}^k p_i = \langle \psi_0 | (\widetilde{H}^k)^\dagger \widetilde{H}^k |
\psi_0 \rangle$. -/
theorem prod_stepSuccessProb_rescaled_eq_inner {L : ℕ} (H : LCUHamiltonian ι L)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (k : ℕ) :
    ((∏ i ∈ Finset.range k, stepSuccessProb H.rescaledHamiltonian ψ₀ i : ℝ) : ℂ) =
      inner ℂ ψ₀
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          ((H.rescaledHamiltonian ^ k)ᴴ * H.rescaledHamiltonian ^ k) ψ₀) := by
  rw [prod_stepSuccessProb_eq H.rescaledHamiltonian ψ₀ hψ₀ k, norm_sq_toEuclideanCLM_eq_inner]

/-- Every step success probability of $\widetilde{H}$ satisfies $p_i \le 1$. -/
theorem stepSuccessProb_rescaled_le_one {L : ℕ} (H : LCUHamiltonian ι L)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (i : ℕ) :
    stepSuccessProb H.rescaledHamiltonian ψ₀ i ≤ 1 := by
  unfold stepSuccessProb
  have h1 := H.norm_rescaledHamiltonian_mulVec_le (iterPostState H.rescaledHamiltonian ψ₀ i)
  have h2 := norm_iterPostState_le_one H.rescaledHamiltonian ψ₀ hψ₀ i
  have hle : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian
      (iterPostState H.rescaledHamiltonian ψ₀ i)‖ ≤ 1 := le_trans h1 h2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian
    (iterPostState H.rescaledHamiltonian ψ₀ i))]

end IterativePostselection

end Papers.arxiv_2511_09461
