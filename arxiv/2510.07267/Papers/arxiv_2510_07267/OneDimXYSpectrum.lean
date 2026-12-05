module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.OneDimXYSpectrumModes

import Mathlib.Data.Finset.NoncommProd

/-!
# Exact Spectrum of the 1D XY+Z Spin Chain via Bogoliubov Diagonalization

This module completes the Jordan--Wigner and Bogoliubov diagonalization of the 1D periodic XY+Z
Hamiltonian (`eq:1D XY+Z periodic boundary condition`) from `arXiv:2510.07267v1` for odd chain
length `n ≠ 1` at transverse field `h = 1`, building on `OneDimXYSpectrumBase` and
`OneDimXYSpectrumModes`.

## Main declarations

- `Papers.arxiv_2510_07267.oneDimXYZ_specMultiset_of_odd`: exact eigenvalue multiset of
  `oneDimXYZHamiltonian n J 1` for odd `n ≠ 1`, together with all re-exported Hamiltonian,
  frequency, mode, and cyclotomic sine-independence declarations from `OneDimXYSpectrumBase`.

## Source correspondence

- `absence_of_long_arithmetic_progression.tex`:
  - `\label{eq:1D XY+Z periodic boundary condition}`: `oneDimXYZHamiltonian`
  - `\label{thm:1D XY+Z}` (exact spectrum and sine independence):
    `oneDimXYZ_specMultiset_of_odd`, `sin_two_pi_div_prime_zLinearIndependent`

## Formalization Notes

None (the paper restricts `thm:1D XY+Z` to odd primes $n \ge 3$; for $n = 1$ with $J \ne 0$, the
literal $X_0 Y_0 = i Z_0$ term is anti-Hermitian, documented by
`not_oneDimXYZHamiltonian_isHermitian_one`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2510_07267

section BogoliubovSpectrum

open QuantumInformation

private def projQ {n : ℕ} (k : Fin n) (J : ℝ) (b : Bool) : Mat n :=
  (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • qOp k J)

private lemma projQ_isHermitian {n : ℕ} (k : Fin n) (J : ℝ) (b : Bool) :
    (projQ k J b).IsHermitian := by
  rw [Matrix.IsHermitian, projQ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, (qOp_isHermitian k J).eq]
  simp [Complex.conj_ofReal]

private lemma projQ_mul_self {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) (b : Bool) :
    projQ k J b * projQ k J b = projQ k J b := by
  have hb : (bitSpin b : ℂ) * (bitSpin b : ℂ) = 1 := by cases b <;> simp
  have hsq : (1 + (bitSpin b : ℂ) • qOp k J) * (1 + (bitSpin b : ℂ) • qOp k J) =
      (2 : ℂ) • (1 + (bitSpin b : ℂ) • qOp k J) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, qOp_mul_self hn0 k J, hb, one_smul]
    rw [← smul_smul, two_smul, two_smul]; abel
  rw [projQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_smul]
  norm_num

private lemma projQ_mul_ne {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) :
    projQ k J b₁ * projQ k J b₂ = 0 := by
  have hbb : (bitSpin b₂ : ℂ) * (bitSpin b₁ : ℂ) = -1 := by
    cases b₁ <;> cases b₂ <;> simp_all
  have hadd : (bitSpin b₁ : ℂ) + (bitSpin b₂ : ℂ) = 0 := by
    cases b₁ <;> cases b₂ <;> simp_all
  have hzero : (1 + (bitSpin b₁ : ℂ) • qOp k J) * (1 + (bitSpin b₂ : ℂ) • qOp k J) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, qOp_mul_self hn0 k J, hbb,
      neg_one_smul]
    have h0 : 1 + (bitSpin b₁ : ℂ) • qOp k J + ((bitSpin b₂ : ℂ) • qOp k J + (-1 : Mat n)) =
        ((bitSpin b₁ : ℂ) + (bitSpin b₂ : ℂ)) • qOp k J := by
      rw [add_smul]; abel
    rw [h0, hadd, zero_smul]
  rw [projQ, projQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzero, smul_zero]

private lemma projQ_false_add_true {n : ℕ} (k : Fin n) (J : ℝ) :
    projQ k J false + projQ k J true = 1 := by
  simp only [projQ, bitSpin_false, bitSpin_true, Complex.ofReal_one, one_smul,
    Complex.ofReal_neg, neg_one_smul, ← smul_add]
  rw [show (1 + qOp k J + (1 + -qOp k J)) = (2 : ℂ) • (1 : Mat n) by rw [two_smul]; abel]
  rw [smul_smul]; norm_num

private lemma qOp_mul_projQ {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) (b : Bool) :
    qOp k J * projQ k J b = (bitSpin b : ℂ) • projQ k J b := by
  have hb : (bitSpin b : ℂ) * (bitSpin b : ℂ) = 1 := by cases b <;> simp
  have h1 : (bitSpin b : ℂ) • (1 + (bitSpin b : ℂ) • qOp k J) =
      qOp k J + (bitSpin b : ℂ) • 1 := by
    rw [smul_add, smul_smul, hb, one_smul, add_comm]
  rw [projQ, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    qOp_mul_self hn0, ← h1, smul_smul, mul_comm (1 / 2 : ℂ), ← smul_smul]

private lemma projQ_commute {n : ℕ} (hn0 : 0 < n) (k l : Fin n) (J : ℝ) (b₁ b₂ : Bool) :
    Commute (projQ k J b₁) (projQ l J b₂) := by
  have h1 : (1 + (bitSpin b₁ : ℂ) • qOp k J) * (1 + (bitSpin b₂ : ℂ) • qOp l J) =
      (1 + (bitSpin b₂ : ℂ) • qOp l J) * (1 + (bitSpin b₁ : ℂ) • qOp k J) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, (qOp_commute hn0 k l J).eq,
      show (bitSpin b₁ : ℂ) * (bitSpin b₂ : ℂ) = (bitSpin b₂ : ℂ) * (bitSpin b₁ : ℂ) from
        mul_comm _ _]
    abel
  rw [commute_iff_eq, projQ, projQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, h1]

private lemma wOp_conj_projQ_same {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) (b : Bool) :
    wOp k J * projQ k J b * wOp k J = projQ k J (!b) := by
  have hb : -(bitSpin b : ℂ) = bitSpin (!b) := by cases b <;> simp
  rw [projQ, projQ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, wOp_mul_self hn0 k J, wOp_conj_qOp_same hn0 k J, smul_neg, ← neg_smul, hb]

private lemma wOp_conj_projQ_ne {n : ℕ} (hn0 : 0 < n) {k l : Fin n} (hkl : k ≠ l) (J : ℝ)
    (b : Bool) :
    wOp k J * projQ l J b * wOp k J = projQ l J b := by
  rw [projQ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, wOp_mul_self hn0 k J, wOp_conj_qOp_ne hn0 hkl J]

private lemma noncommProd_isHermitian {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → Mat n) (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hH : ∀ i ∈ s, (f i).IsHermitian) :
    (s.noncommProd f comm).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; exact Matrix.isHermitian_one
  | insert a s ha ih =>
    have hcomm_a : Commute (f a) (s.noncommProd f (comm.mono fun _ ↦ Finset.mem_insert_of_mem)) :=
      Finset.noncommProd_commute s f _ (f a) fun b hb ↦
        comm (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Matrix.IsHermitian,
      Matrix.conjTranspose_mul, (hH a (Finset.mem_insert_self a s)).eq,
      (ih (comm.mono fun _ ↦ Finset.mem_insert_of_mem)
        fun b hb ↦ hH b (Finset.mem_insert_of_mem hb)).eq,
      hcomm_a.eq]

private lemma noncommProd_conj {ι : Type*} (s : Finset ι) {n : ℕ}
    (W : Mat n) (hW : W * W = 1) (f g : ι → Mat n)
    (commf : (s : Set ι).Pairwise (Function.onFun Commute f))
    (commg : (s : Set ι).Pairwise (Function.onFun Commute g))
    (hconj : ∀ i ∈ s, W * f i * W = g i) :
    W * s.noncommProd f commf * W = s.noncommProd g commg := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.noncommProd_empty, Matrix.mul_one, hW]
  | insert a s ha ih =>
    let commf' := commf.mono fun _ ↦ Finset.mem_insert_of_mem
    let commg' := commg.mono fun _ ↦ Finset.mem_insert_of_mem
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have h1 := ih commf' commg' fun i hi ↦ hconj i (Finset.mem_insert_of_mem hi)
    calc W * (f a * s.noncommProd f commf') * W
        = (W * f a * 1) * (s.noncommProd f commf' * W) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (W * f a * (W * W)) * (s.noncommProd f commf' * W) := by rw [hW]
      _ = (W * f a * W) * (W * s.noncommProd f commf' * W) := by simp only [Matrix.mul_assoc]
      _ = g a * s.noncommProd g commg' := by
          rw [hconj a (Finset.mem_insert_self a s), h1]

private lemma projQ_pairwise {n : ℕ} (hn0 : 0 < n) (s : Finset (Fin n)) (z : Fin n → Bool)
    (J : ℝ) :
    (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ projQ k J (z k)) :=
  fun _ _ _ _ _ ↦ projQ_commute hn0 _ _ J _ _

private def projZ {n : ℕ} (hn0 : 0 < n) (z : Fin n → Bool) (J : ℝ) : Mat n :=
  Finset.univ.noncommProd (fun k ↦ projQ k J (z k)) (projQ_pairwise hn0 Finset.univ z J)

private lemma projZ_isHermitian {n : ℕ} (hn0 : 0 < n) (z : Fin n → Bool) (J : ℝ) :
    (projZ hn0 z J).IsHermitian :=
  noncommProd_isHermitian Finset.univ _ _ fun k _ ↦ projQ_isHermitian k J (z k)

private lemma projZ_mul_self {n : ℕ} (hn0 : 0 < n) (z : Fin n → Bool) (J : ℝ) :
    projZ hn0 z J * projZ hn0 z J = projZ hn0 z J := by
  have hsub : ∀ (s : Finset (Fin n))
      (comm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ projQ k J (z k))),
      s.noncommProd (fun k ↦ projQ k J (z k)) comm *
        s.noncommProd (fun k ↦ projQ k J (z k)) comm =
        s.noncommProd (fun k ↦ projQ k J (z k)) comm := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro comm; rw [Finset.noncommProd_empty, Matrix.one_mul]
    | insert a s ha ih =>
      intro comm
      let comm' := comm.mono fun _ ↦ Finset.mem_insert_of_mem
      have hc : Commute (projQ a J (z a)) (s.noncommProd (fun k ↦ projQ k J (z k)) comm') :=
        Finset.noncommProd_commute s _ _ _ fun k _ ↦ projQ_commute hn0 a k J (z a) (z k)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      calc (projQ a J (z a) * s.noncommProd (fun k ↦ projQ k J (z k)) comm') *
            (projQ a J (z a) * s.noncommProd (fun k ↦ projQ k J (z k)) comm')
          = projQ a J (z a) *
              (s.noncommProd (fun k ↦ projQ k J (z k)) comm' * projQ a J (z a)) *
              s.noncommProd (fun k ↦ projQ k J (z k)) comm' := by
            simp only [Matrix.mul_assoc]
        _ = (projQ a J (z a) * projQ a J (z a)) *
              (s.noncommProd (fun k ↦ projQ k J (z k)) comm' *
                s.noncommProd (fun k ↦ projQ k J (z k)) comm') := by
            rw [← hc.eq]; simp only [Matrix.mul_assoc]
        _ = projQ a J (z a) * s.noncommProd (fun k ↦ projQ k J (z k)) comm' := by
            rw [projQ_mul_self hn0 a J (z a), ih comm']
  exact hsub Finset.univ _

private lemma projZ_mul_ne {n : ℕ} (hn0 : 0 < n) {z₁ z₂ : Fin n → Bool} (hz : z₁ ≠ z₂)
    (J : ℝ) :
    projZ hn0 z₁ J * projZ hn0 z₂ J = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  let c1 := projQ_pairwise hn0 (Finset.univ.erase k) z₁ J
  let c2 := projQ_pairwise hn0 (Finset.univ.erase k) z₂ J
  rw [projZ, projZ, ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k)
      (fun l ↦ projQ l J (z₁ l)) (projQ_pairwise hn0 Finset.univ z₁ J) c1,
    ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k)
      (fun l ↦ projQ l J (z₂ l)) (projQ_pairwise hn0 Finset.univ z₂ J) c2]
  have hc : Commute ((Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₁ l)) c1)
      (projQ k J (z₂ k)) :=
    (Finset.noncommProd_commute (Finset.univ.erase k) _ _ _ fun l _ ↦
      projQ_commute hn0 k l J (z₂ k) (z₁ l)).symm
  calc (projQ k J (z₁ k) * (Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₁ l)) c1) *
        (projQ k J (z₂ k) * (Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₂ l)) c2)
      = projQ k J (z₁ k) *
          ((Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₁ l)) c1 * projQ k J (z₂ k)) *
          (Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₂ l)) c2 := by
        simp only [Matrix.mul_assoc]
    _ = (projQ k J (z₁ k) * projQ k J (z₂ k)) *
          (Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₁ l)) c1 *
          (Finset.univ.erase k).noncommProd (fun l ↦ projQ l J (z₂ l)) c2 := by
        rw [hc.eq]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [projQ_mul_ne hn0 k J hk, Matrix.zero_mul, Matrix.zero_mul]

private lemma qOp_mul_projZ {n : ℕ} (hn0 : 0 < n) (k : Fin n) (z : Fin n → Bool) (J : ℝ) :
    qOp k J * projZ hn0 z J = (bitSpin (z k) : ℂ) • projZ hn0 z J := by
  rw [projZ, ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k)
      (fun l ↦ projQ l J (z l)) (projQ_pairwise hn0 Finset.univ z J)
      (projQ_pairwise hn0 (Finset.univ.erase k) z J),
    ← Matrix.mul_assoc, qOp_mul_projQ hn0 k J (z k), Matrix.smul_mul]

private lemma sum_projZ_eq_one {n : ℕ} (hn0 : 0 < n) (J : ℝ) :
    ∑ z : Fin n → Bool, projZ hn0 z J = 1 := by
  have hgen : ∀ s : Finset (Fin n),
      (∑ z ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun z ↦ ∀ k ∉ s, z k = false),
        s.noncommProd (fun k ↦ projQ k J (z k)) (projQ_pairwise hn0 s z J)) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter
          (fun z ↦ ∀ k ∉ (∅ : Finset (Fin n)), z k = false) = {fun _ ↦ false} := by
        ext z; simp [funext_iff]
      rw [hfilt, Finset.sum_singleton, Finset.noncommProd_empty]
    | insert a s ha ih =>
      let F := (Finset.univ : Finset (Fin n → Bool)).filter
        (fun z ↦ ∀ k ∉ insert a s, z k = false)
      let Fs := (Finset.univ : Finset (Fin n → Bool)).filter (fun z ↦ ∀ k ∉ s, z k = false)
      rw [← Finset.sum_filter_add_sum_filter_not F (fun z ↦ z a = false)]
      have hF0 : F.filter (fun z ↦ z a = false) = Fs := by
        ext z
        simp only [F, Fs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or]
        constructor
        · rintro ⟨hz, hza⟩ k hks
          by_cases hka : k = a
          · subst hka; exact hza
          · exact hz k ⟨hka, hks⟩
        · intro hz
          exact ⟨fun k ⟨_, hks⟩ ↦ hz k hks, hz a ha⟩
      have hsum0 : (∑ z ∈ F.filter (fun z ↦ z a = false),
            (insert a s).noncommProd (fun k ↦ projQ k J (z k))
              (projQ_pairwise hn0 (insert a s) z J)) =
          projQ a J false * 1 := by
        rw [hF0, ← ih, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hza : z a = false := (Finset.mem_filter.mp hz).2 a ha
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, hza]
      have hsum1 : (∑ z ∈ F.filter (fun z ↦ ¬ (z a = false)),
            (insert a s).noncommProd (fun k ↦ projQ k J (z k))
              (projQ_pairwise hn0 (insert a s) z J)) =
          projQ a J true * 1 := by
        rw [← ih, Matrix.mul_sum]
        refine Finset.sum_bij (fun z _ ↦ Function.update z a false) ?_ ?_ ?_ ?_
        · intro z hz
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro k hks
          by_cases hka : k = a
          · simp [hka]
          · rw [Function.update_of_ne hka]
            exact hz.1 k fun hmem ↦ (Finset.mem_insert.mp hmem).elim hka hks
        · intro z₁ hz₁ z₂ hz₂ hup
          have h1 : z₁ a = true := by
            have := (Finset.mem_filter.mp hz₁).2; cases hz : z₁ a <;> simp_all
          have h2 : z₂ a = true := by
            have := (Finset.mem_filter.mp hz₂).2; cases hz : z₂ a <;> simp_all
          funext k
          by_cases hka : k = a
          · rw [hka, h1, h2]
          · simpa [Function.update_of_ne hka] using congrFun hup k
        · intro z hz
          refine ⟨Function.update z a true, ?_, ?_⟩
          · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            refine ⟨fun k hk ↦ ?_, by simp⟩
            have hka : k ≠ a := fun h ↦ hk (h ▸ Finset.mem_insert_self a s)
            rw [Function.update_of_ne hka]
            exact hz k fun hks ↦ hk (Finset.mem_insert_of_mem hks)
          · ext k
            by_cases hka : k = a
            · rw [hka, Function.update_self]; exact ((Finset.mem_filter.mp hz).2 a ha).symm
            · simp [Function.update_of_ne hka]
        · intro z hz
          have hza : z a = true := by
            have := (Finset.mem_filter.mp hz).2; cases hz' : z a <;> simp_all
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, hza]
          congr 1
          refine Finset.noncommProd_congr rfl (fun k hk ↦ ?_) _
          have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
          rw [Function.update_of_ne hka]
      rw [hsum0, hsum1, Matrix.mul_one, Matrix.mul_one, projQ_false_add_true]
  have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter
      (fun z ↦ ∀ k ∉ (Finset.univ : Finset (Fin n)), z k = false) = Finset.univ := by
    ext z; simp
  simpa [projZ, hfilt] using hgen Finset.univ

private lemma trace_projZ_eq_one {n : ℕ} (hn0 : 0 < n) (z : Fin n → Bool) (J : ℝ) :
    (projZ hn0 z J).trace = 1 := by
  have hflip : ∀ (z' : Fin n → Bool) (k : Fin n),
      (projZ hn0 (Function.update z' k (!z' k)) J).trace = (projZ hn0 z' J).trace := by
    intro z' k
    have hconj : wOp k J * projZ hn0 z' J * wOp k J =
        projZ hn0 (Function.update z' k (!z' k)) J := by
      refine noncommProd_conj Finset.univ (wOp k J) (wOp_mul_self hn0 k J) _ _ _ _ fun l _ ↦ ?_
      by_cases hlk : l = k
      · subst hlk; simpa using wOp_conj_projQ_same hn0 l J (z' l)
      · simpa [Function.update_of_ne hlk] using wOp_conj_projQ_ne hn0 (Ne.symm hlk) J (z' l)
    rw [← hconj, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      wOp_mul_self hn0 k J, Matrix.mul_one]
  have hall : ∀ (s : Finset (Fin n)) (z' : Fin n → Bool),
      (∀ k ∉ s, z' k = false) → (projZ hn0 z' J).trace = (projZ hn0 (fun _ ↦ false) J).trace := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z' hz'
      have : z' = fun _ ↦ false := funext fun k ↦ hz' k (Finset.notMem_empty k)
      subst this; rfl
    | insert a s ha ih =>
      intro z' hz'
      by_cases hza : z' a = false
      · exact ih z' fun k hk ↦ if hka : k = a then hka ▸ hza
          else hz' k fun hmem ↦ (Finset.mem_insert.mp hmem).elim hka hk
      · have htrue : z' a = true := by cases h : z' a <;> simp_all
        have h1 := hflip z' a
        rw [← h1]
        refine ih (Function.update z' a (!z' a)) fun k hk ↦ ?_
        by_cases hka : k = a
        · simp [hka, htrue]
        · rw [Function.update_of_ne hka]
          exact hz' k fun hmem ↦ (Finset.mem_insert.mp hmem).elim hka hk
  have hconst : ∀ z' : Fin n → Bool,
      (projZ hn0 z' J).trace = (projZ hn0 (fun _ ↦ false) J).trace :=
    fun z' ↦ hall Finset.univ z' fun k hk ↦ absurd (Finset.mem_univ k) hk
  have hsum : ∑ z' : Fin n → Bool, (projZ hn0 z' J).trace = (2 ^ n : ℂ) := by
    rw [← Matrix.trace_sum, sum_projZ_eq_one hn0 J, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have hcard : (∑ z' : Fin n → Bool, (projZ hn0 z' J).trace) =
      (2 ^ n : ℂ) * (projZ hn0 z J).trace := by
    rw [Finset.sum_congr rfl fun z' _ ↦ (hconst z').trans (hconst z).symm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  rw [hcard] at hsum
  have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (two_ne_zero' ℂ)
  exact mul_left_cancel₀ hpow (hsum.trans (mul_one _).symm)

private lemma exists_eigvec_projZ {n : ℕ} (hn0 : 0 < n) (z : Fin n → Bool) (J : ℝ) :
    ∃ v : (Fin n → Bool) → ℂ,
      projZ hn0 z J *ᵥ v = v ∧ star v ⬝ᵥ v = 1 := by
  have htr : (projZ hn0 z J).trace ≠ 0 := by
    rw [trace_projZ_eq_one hn0 z J]; exact one_ne_zero
  have hex : ∃ a₀ : Fin n → Bool, projZ hn0 z J a₀ a₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact htr (Finset.sum_eq_zero fun a _ ↦ hnone a)
  obtain ⟨a₀, ha₀⟩ := hex
  have hdiag : projZ hn0 z J a₀ a₀ =
      ∑ i : Fin n → Bool, (Complex.normSq (projZ hn0 z J i a₀) : ℂ) := by
    have hmul : (projZ hn0 z J * projZ hn0 z J) a₀ a₀ = projZ hn0 z J a₀ a₀ := by
      rw [projZ_mul_self hn0 z J]
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hH := congrFun (congrFun (projZ_isHermitian hn0 z J).eq a₀) i
    change ((projZ hn0 z J)ᴴ a₀ i) = projZ hn0 z J a₀ i at hH
    rw [Matrix.conjTranspose_apply] at hH
    rw [← hH, Complex.normSq_eq_conj_mul_self]
    rfl
  have hre : (projZ hn0 z J a₀ a₀).re =
      ∑ i : Fin n → Bool, Complex.normSq (projZ hn0 z J i a₀) := by
    rw [hdiag, Complex.re_sum]
    simp
  have hpos : 0 < (projZ hn0 z J a₀ a₀).re := by
    rw [hre]
    refine lt_of_lt_of_le (Complex.normSq_pos.mpr ha₀) ?_
    exact Finset.single_le_sum (f := fun i ↦ Complex.normSq (projZ hn0 z J i a₀))
      (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ a₀)
  have him : (projZ hn0 z J a₀ a₀).im = 0 := by
    rw [hdiag, Complex.im_sum]
    simp
  let c : ℝ := Real.sqrt (projZ hn0 z J a₀ a₀).re
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hc_sq : (c : ℂ) * (c : ℂ) = projZ hn0 z J a₀ a₀ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact Real.mul_self_sqrt hpos.le
    · simp [him]
  let v : (Fin n → Bool) → ℂ := (c⁻¹ : ℂ) • (fun i ↦ projZ hn0 z J i a₀)
  refine ⟨v, ?_, ?_⟩
  · ext i
    change ((projZ hn0 z J) *ᵥ ((c⁻¹ : ℂ) • (fun j ↦ projZ hn0 z J j a₀))) i = _
    rw [Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hmul := congrFun (congrFun (projZ_mul_self hn0 z J) i) a₀
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using hmul
  · change star ((c⁻¹ : ℂ) • (fun i ↦ projZ hn0 z J i a₀)) ⬝ᵥ
        ((c⁻¹ : ℂ) • (fun i ↦ projZ hn0 z J i a₀)) = 1
    rw [Pi.star_def]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    change (((c⁻¹ : ℂ) • (fun i ↦ star (projZ hn0 z J i a₀))) ⬝ᵥ
        ((c⁻¹ : ℂ) • (fun i ↦ projZ hn0 z J i a₀))) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hdot : (fun i ↦ star (projZ hn0 z J i a₀)) ⬝ᵥ (fun i ↦ projZ hn0 z J i a₀) =
        projZ hn0 z J a₀ a₀ := by
      simp only [dotProduct]
      calc ∑ i, star (projZ hn0 z J i a₀) * projZ hn0 z J i a₀
          = ∑ i, (Complex.normSq (projZ hn0 z J i a₀) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.normSq_eq_conj_mul_self]; rfl
        _ = projZ hn0 z J a₀ a₀ := hdiag.symm
    rw [hdot, ← hc_sq]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    field_simp [hcC]

private lemma qOp_pairwise {n : ℕ} (hn0 : 0 < n) (s : Finset (Fin n)) (J : ℝ) :
    (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ qOp k J) :=
  fun _ _ _ _ _ ↦ qOp_commute hn0 _ _ J

private def rOp {n : ℕ} (hn0 : 0 < n) (J : ℝ) : Mat n :=
  Finset.univ.noncommProd (fun k ↦ qOp k J) (qOp_pairwise hn0 Finset.univ J)

private lemma rOp_mul_self {n : ℕ} (hn0 : 0 < n) (J : ℝ) :
    rOp hn0 J * rOp hn0 J = 1 := by
  have hsub : ∀ (s : Finset (Fin n))
      (comm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ qOp k J)),
      s.noncommProd (fun k ↦ qOp k J) comm * s.noncommProd (fun k ↦ qOp k J) comm = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro comm; rw [Finset.noncommProd_empty, Matrix.one_mul]
    | insert a s ha ih =>
      intro comm
      let comm' := comm.mono fun _ ↦ Finset.mem_insert_of_mem
      have hc : Commute (qOp a J) (s.noncommProd (fun k ↦ qOp k J) comm') :=
        Finset.noncommProd_commute s _ _ _ fun k _ ↦ qOp_commute hn0 a k J
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      calc (qOp a J * s.noncommProd (fun k ↦ qOp k J) comm') *
            (qOp a J * s.noncommProd (fun k ↦ qOp k J) comm')
          = qOp a J * (s.noncommProd (fun k ↦ qOp k J) comm' * qOp a J) *
              s.noncommProd (fun k ↦ qOp k J) comm' := by
            simp only [Matrix.mul_assoc]
        _ = (qOp a J * qOp a J) *
              (s.noncommProd (fun k ↦ qOp k J) comm' * s.noncommProd (fun k ↦ qOp k J) comm') := by
            rw [← hc.eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [qOp_mul_self hn0 a J, ih comm', Matrix.one_mul]
  exact hsub Finset.univ _

private lemma rOp_anticomm_fMode {n : ℕ} (hn0 : 0 < n) (k : Fin n) (J : ℝ) :
    rOp hn0 J * fMode k J + fMode k J * rOp hn0 J = 0 ∧
      rOp hn0 J * (fMode k J)ᴴ + (fMode k J)ᴴ * rOp hn0 J = 0 := by
  let cErase := qOp_pairwise hn0 (Finset.univ.erase k) J
  have hsplit : rOp hn0 J = qOp k J *
      (Finset.univ.erase k).noncommProd (fun l ↦ qOp l J) cErase :=
    (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k) (fun l ↦ qOp l J)
      (qOp_pairwise hn0 Finset.univ J) cErase).symm
  have hc1 : Commute (fMode k J) ((Finset.univ.erase k).noncommProd (fun l ↦ qOp l J) cErase) :=
    Finset.noncommProd_commute (Finset.univ.erase k) _ _ _ fun l hl ↦
      (fMode_commute_qOp_ne hn0 (Finset.mem_erase.mp hl).1 J).1
  have hc2 : Commute ((fMode k J)ᴴ)
      ((Finset.univ.erase k).noncommProd (fun l ↦ qOp l J) cErase) :=
    Finset.noncommProd_commute (Finset.univ.erase k) _ _ _ fun l hl ↦
      (fMode_commute_qOp_ne hn0 (Finset.mem_erase.mp hl).1 J).2
  obtain ⟨ha1, ha2⟩ := qOp_anticomm_fMode hn0 k J
  constructor
  · rw [hsplit, Matrix.mul_assoc, ← hc1.eq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (fMode k J) (qOp k J), ← Matrix.add_mul, ha1, Matrix.zero_mul]
  · rw [hsplit, Matrix.mul_assoc, ← hc2.eq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc ((fMode k J)ᴴ) (qOp k J), ← Matrix.add_mul, ha2, Matrix.zero_mul]

private lemma rOp_anticomm_maj {n : ℕ} (hn0 : 0 < n) (J : ℝ) (j : Fin n) :
    rOp hn0 J * majA j + majA j * rOp hn0 J = 0 ∧
      rOp hn0 J * majB j + majB j * rOp hn0 J = 0 := by
  have hgA : ∀ k : Fin n, rOp hn0 J * gA k + gA k * rOp hn0 J = 0 := fun k ↦ by
    obtain ⟨h1, _⟩ := rOp_anticomm_fMode hn0 k J
    obtain ⟨_, h2⟩ := rOp_anticomm_fMode hn0 (negMod k) J
    rw [gA_eq_fMode hn0 k J, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    rw [show ∀ A B C D : Mat n, (A + B) + (C + D) = (A + C) + (B + D) by intros; abel]
    rw [← smul_add, ← smul_add, h1, h2, smul_zero, smul_zero, add_zero, smul_zero]
  have hgB : ∀ k : Fin n, rOp hn0 J * gB k + gB k * rOp hn0 J = 0 := fun k ↦ by
    obtain ⟨h1, _⟩ := rOp_anticomm_fMode hn0 k J
    obtain ⟨_, h2⟩ := rOp_anticomm_fMode hn0 (negMod k) J
    rw [gB_eq_fMode hn0 k J, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    rw [show ∀ A B C D : Mat n, (A + B) + (C + D) = (A + C) + (B + D) by intros; abel]
    rw [← smul_add, ← smul_add, h1, h2, smul_zero, smul_zero, add_zero, smul_zero]
  constructor
  · rw [majA_eq_sum_gA hn0 j, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sum,
      Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine (congrArg (((Real.sqrt n : ℂ))⁻¹ • ·) (Finset.sum_eq_zero fun k _ ↦ ?_)).trans
      (smul_zero _)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hgA k, smul_zero]
  · rw [majB_eq_sum_gB hn0 j, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sum,
      Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine (congrArg (((Real.sqrt n : ℂ))⁻¹ • ·) (Finset.sum_eq_zero fun k _ ↦ ?_)).trans
      (smul_zero _)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hgB k, smul_zero]

private lemma eq_scalar_mul_one_of_commute_XZ {n : ℕ} (M : Mat n)
    (hZ : ∀ j : Fin n, Commute M (pauliSiteZ j : Mat n))
    (hX : ∀ j : Fin n, Commute M (pauliSiteX j : Mat n)) :
    M = M (fun _ ↦ false) (fun _ ↦ false) • 1 := by
  have hdiag : ∀ a b : Fin n → Bool, a ≠ b → M a b = 0 := by
    intro a b hab
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    have hmul := congrFun (congrFun (hZ j).eq a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at hmul
    have hl : (∑ x : Fin n → Bool, M a x * (pauliSiteZ j : Mat n) x b) =
        M a b * (bitSpin (b j) : ℂ) :=
      (Finset.sum_eq_single b (fun x _ hx ↦ by simp [pauliSiteZ_apply, hx])
        (fun hm ↦ absurd (Finset.mem_univ b) hm)).trans (by simp [pauliSiteZ_apply])
    have hr : (∑ x : Fin n → Bool, (pauliSiteZ j : Mat n) a x * M x b) =
        (bitSpin (a j) : ℂ) * M a b :=
      (Finset.sum_eq_single a (fun x _ hx ↦ by simp [pauliSiteZ_apply, hx.symm])
        (fun hm ↦ absurd (Finset.mem_univ a) hm)).trans (by simp [pauliSiteZ_apply])
    rw [hl, hr] at hmul
    have h2 : ((bitSpin (b j) : ℂ) - (bitSpin (a j) : ℂ)) * M a b = 0 := by
      linear_combination hmul
    have hdiff : (bitSpin (b j) : ℂ) - (bitSpin (a j) : ℂ) ≠ 0 := by
      cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at hj ⊢; norm_num
    exact (mul_eq_zero.mp h2).resolve_left hdiff
  have hflip : ∀ (a : Fin n → Bool) (j : Fin n), M (bitFlip j a) (bitFlip j a) = M a a := by
    intro a j
    have hmul := congrFun (congrFun (hX j).eq a) (bitFlip j a)
    rw [Matrix.mul_apply, Matrix.mul_apply] at hmul
    have hl : (∑ x : Fin n → Bool, M a x * (pauliSiteX j : Mat n) x (bitFlip j a)) = M a a := by
      refine (Finset.sum_eq_single a (fun x _ hx ↦ ?_)
          (fun hm ↦ absurd (Finset.mem_univ a) hm)).trans (by simp [pauliSiteX_apply])
      have hne : bitFlip j x ≠ bitFlip j a := fun hfx ↦ hx ((bitFlip_involutive j).injective hfx)
      simp [pauliSiteX_apply, hne]
    have hr : (∑ x : Fin n → Bool, (pauliSiteX j : Mat n) a x * M x (bitFlip j a)) =
        M (bitFlip j a) (bitFlip j a) := by
      refine (Finset.sum_eq_single (bitFlip j a) (fun x _ hx ↦ ?_)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [pauliSiteX_apply])
      simp [pauliSiteX_apply, hx.symm]
    rw [hl, hr] at hmul
    exact hmul.symm
  have hconst : ∀ (s : Finset (Fin n)) (a : Fin n → Bool),
      (∀ j ∉ s, a j = false) → M a a = M (fun _ ↦ false) (fun _ ↦ false) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      have : a = fun _ ↦ false := funext fun j ↦ ha j (Finset.notMem_empty j)
      subst this; rfl
    | insert k s hk ih =>
      intro a ha
      by_cases hka : a k = false
      · exact ih a fun j hj ↦ if hjk : j = k then hjk ▸ hka
          else ha j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjk hj
      · have htrue : a k = true := by cases h : a k <;> simp_all
        rw [← hflip a k]
        refine ih (bitFlip k a) fun j hj ↦ ?_
        by_cases hjk : j = k
        · simp [hjk, htrue]
        · rw [bitFlip_ne a hjk]
          exact ha j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjk hj
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [hconst Finset.univ a (fun j hj ↦ absurd (Finset.mem_univ j) hj)]
  · simp [hdiag a b hab, hab]

private lemma continuous_noncommProd {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ℝ → ι → Mat n) (comm : ∀ t, (s : Set ι).Pairwise (Function.onFun Commute (f t)))
    (hf : ∀ k ∈ s, ∀ a b, Continuous (fun t ↦ f t k a b)) :
    ∀ a b, Continuous (fun t ↦ (s.noncommProd (f t) (comm t)) a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a b; simp only [Finset.noncommProd_empty]; exact continuous_const
  | insert x s hx ih =>
    intro a b
    have hf_sub : ∀ k ∈ s, ∀ a' b', Continuous (fun t ↦ f t k a' b') :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have ih' := ih (fun t ↦ (comm t).mono fun _ ↦ Finset.mem_insert_of_mem) hf_sub
    have hmul := continuous_matrix_mul (hf x (Finset.mem_insert_self x s)) ih' a b
    simpa only [Finset.noncommProd_insert_of_notMem _ _ _ _ hx] using hmul

private lemma rOp_mul_parityZ_eq_neg_one {n : ℕ} (hn : Odd n) (hn1 : n ≠ 1) (J : ℝ) :
    rOp hn.pos J * parityZ n = -1 := by
  have hn0 : 0 < n := hn.pos
  let α : ℝ → ℂ := fun t ↦ (rOp hn0 t * parityZ n) (fun _ ↦ false) (fun _ ↦ false)
  have hscalar : ∀ t : ℝ, rOp hn0 t * parityZ n = α t • 1 := by
    intro t
    have hcomm_maj : ∀ j : Fin n,
        Commute (rOp hn0 t * parityZ n) (majA j) ∧ Commute (rOp hn0 t * parityZ n) (majB j) := by
      intro j
      obtain ⟨hra, hrb⟩ := rOp_anticomm_maj hn0 t j
      have hpa := parityZ_anticomm_majA j
      have hpb := parityZ_anticomm_majB j
      constructor
      · rw [commute_iff_eq, Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hpa, Matrix.mul_neg,
          ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hra, Matrix.neg_mul, neg_neg,
          Matrix.mul_assoc]
      · rw [commute_iff_eq, Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hpb, Matrix.mul_neg,
          ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hrb, Matrix.neg_mul, neg_neg,
          Matrix.mul_assoc]
    refine eq_scalar_mul_one_of_commute_XZ (rOp hn0 t * parityZ n) ?_ ?_
    · intro j
      rw [pauliSiteZ_eq_majA_mul_majB j]
      exact ((hcomm_maj j).1.mul_right (hcomm_maj j).2).smul_right _
    · intro j
      rw [pauliSiteX_eq_jwPrefix_mul_majA j]
      refine (commute_jwPrefix_of_commute_pauliSiteZ _ j fun l ↦ ?_).mul_right
        (hcomm_maj j).1
      rw [pauliSiteZ_eq_majA_mul_majB l]
      exact ((hcomm_maj l).1.mul_right (hcomm_maj l).2).smul_right _
  have hsq : ∀ t : ℝ, α t ^ 2 = 1 := by
    intro t
    have hrp : rOp hn0 t = α t • parityZ n := by
      calc rOp hn0 t = rOp hn0 t * (parityZ n * parityZ n) := by
            rw [parityZ_mul_self, Matrix.mul_one]
        _ = (rOp hn0 t * parityZ n) * parityZ n := (Matrix.mul_assoc _ _ _).symm
        _ = α t • parityZ n := by rw [hscalar t, Matrix.smul_mul, Matrix.one_mul]
    have h1 : (1 : Mat n) = (α t ^ 2) • (1 : Mat n) := by
      calc (1 : Mat n) = rOp hn0 t * rOp hn0 t := (rOp_mul_self hn0 t).symm
        _ = (α t • parityZ n) * (α t • parityZ n) := by rw [hrp]
        _ = (α t ^ 2) • (1 : Mat n) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, parityZ_mul_self, sq]
    have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
    simpa using h00.symm
  have hcont : Continuous fun t ↦ (α t).re := by
    have hr : ∀ a b, Continuous (fun t ↦ rOp hn0 t a b) :=
      continuous_noncommProd Finset.univ (fun t k ↦ qOp k t) (fun t ↦ qOp_pairwise hn0 _ t)
        fun k _ ↦ continuous_qOp k
    have hprod : Continuous (fun t ↦ (rOp hn0 t * parityZ n) (fun _ ↦ false) (fun _ ↦ false)) :=
      continuous_matrix_mul (B := fun _ ↦ parityZ n) hr (fun _ _ ↦ continuous_const) _ _
    exact Complex.continuous_re.comp hprod
  have h0 : α 0 = -1 := by
    let allTrue : Fin n → Bool := fun _ ↦ true
    let ketAllTrue : (Fin n → Bool) → ℂ := fun b ↦ if b = allTrue then 1 else 0
    have hH0 : oneDimXYZ_H_odd n 0 = ∑ i : Fin n, (pauliSiteZ i : Mat n) := by
      rw [oneDimXYZ_H_odd_def, Complex.ofReal_zero, mul_zero, zero_smul, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (pauliSiteZ_eq_majA_mul_majB i).symm
    have hsumQ0 : (∑ k : Fin n, qOp k 0) = -∑ i : Fin n, (pauliSiteZ i : Mat n) := by
      have h := oneDimXYZ_H_odd_eq_sum_qOp hn0 hn1 0
      rw [hH0] at h
      have hE0 : ∀ k : Fin n, (bogoliubovE n 0 k : ℂ) = -1 := fun k ↦ by
        rw [bogoliubovE_def]; simp
      simp_rw [hE0, neg_one_smul, Finset.sum_neg_distrib] at h
      rw [← neg_inj, neg_neg, h]
    have hdiag_sum : ∑ k : Fin n, (qOp k 0 allTrue allTrue).re = (n : ℝ) := by
      have h00 := congrArg Complex.re (congrFun (congrFun hsumQ0 allTrue) allTrue)
      rw [Matrix.sum_apply, Complex.re_sum, Matrix.neg_apply, Matrix.sum_apply, Complex.neg_re,
        Complex.re_sum] at h00
      have hz : ∀ i : Fin n, ((pauliSiteZ i : Mat n) allTrue allTrue).re = -1 := fun i ↦ by
        simp [pauliSiteZ_apply, allTrue]
      simp_rw [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one, neg_neg] at h00
      simpa using h00
    have hq_diag_le : ∀ k : Fin n, (qOp k 0 allTrue allTrue).re ≤ 1 := by
      intro k
      have hsqk := congrFun (congrFun (qOp_mul_self hn0 k 0) allTrue) allTrue
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hsqk
      have hsum_norm : ∑ b : Fin n → Bool, Complex.normSq (qOp k 0 b allTrue) = 1 := by
        have hre := congrArg Complex.re hsqk
        have hnorm : (∑ b : Fin n → Bool, qOp k 0 allTrue b * qOp k 0 b allTrue) =
            ∑ b : Fin n → Bool, (Complex.normSq (qOp k 0 b allTrue) : ℂ) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hH := congrFun (congrFun (qOp_isHermitian k 0).eq allTrue) b
          change (qOp k 0)ᴴ allTrue b = qOp k 0 allTrue b at hH
          rw [Matrix.conjTranspose_apply] at hH
          rw [← hH, Complex.normSq_eq_conj_mul_self]; rfl
        rw [hnorm, Complex.re_sum] at hre
        simpa using hre
      have hle1 : Complex.normSq (qOp k 0 allTrue allTrue) ≤ 1 := by
        rw [← hsum_norm]
        exact Finset.single_le_sum (f := fun b ↦ Complex.normSq (qOp k 0 b allTrue))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ allTrue)
      have him0 : (qOp k 0 allTrue allTrue).im = 0 := by
        have hH := congrFun (congrFun (qOp_isHermitian k 0).eq allTrue) allTrue
        change (qOp k 0)ᴴ allTrue allTrue = qOp k 0 allTrue allTrue at hH
        rw [Matrix.conjTranspose_apply] at hH
        have him := congrArg Complex.im hH
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hnsq : (qOp k 0 allTrue allTrue).re ^ 2 ≤ 1 := by
        have hdef := Complex.normSq_apply (qOp k 0 allTrue allTrue)
        rw [him0, mul_zero, add_zero, ← sq] at hdef
        linarith
      nlinarith
    have hq_diag_eq : ∀ k : Fin n, qOp k 0 allTrue allTrue = 1 := by
      intro k
      have hre1 : (qOp k 0 allTrue allTrue).re = 1 := by
        by_contra hlt
        have hlt' : (qOp k 0 allTrue allTrue).re < 1 := lt_of_le_of_ne (hq_diag_le k) hlt
        have hsum_lt : ∑ l : Fin n, (qOp l 0 allTrue allTrue).re < n := by
          have := Finset.sum_lt_sum (f := fun l : Fin n ↦ (qOp l 0 allTrue allTrue).re)
            (g := fun _ : Fin n ↦ (1 : ℝ)) (fun l _ ↦ hq_diag_le l)
            ⟨k, Finset.mem_univ k, hlt'⟩
          simpa using this
        linarith
      have him0 : (qOp k 0 allTrue allTrue).im = 0 := by
        have hH := congrFun (congrFun (qOp_isHermitian k 0).eq allTrue) allTrue
        change (qOp k 0)ᴴ allTrue allTrue = qOp k 0 allTrue allTrue at hH
        rw [Matrix.conjTranspose_apply] at hH
        have him := congrArg Complex.im hH
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      exact Complex.ext hre1 him0
    have hq_vec : ∀ k : Fin n, qOp k 0 *ᵥ ketAllTrue = ketAllTrue := by
      intro k
      have hsqk := congrFun (congrFun (qOp_mul_self hn0 k 0) allTrue) allTrue
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hsqk
      have hnorm : (∑ b : Fin n → Bool, Complex.normSq (qOp k 0 b allTrue)) = 1 := by
        have hre := congrArg Complex.re hsqk
        have heq : (∑ b : Fin n → Bool, qOp k 0 allTrue b * qOp k 0 b allTrue) =
            ∑ b : Fin n → Bool, (Complex.normSq (qOp k 0 b allTrue) : ℂ) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hH := congrFun (congrFun (qOp_isHermitian k 0).eq allTrue) b
          change (qOp k 0)ᴴ allTrue b = qOp k 0 allTrue b at hH
          rw [Matrix.conjTranspose_apply] at hH
          rw [← hH, Complex.normSq_eq_conj_mul_self]; rfl
        rw [heq, Complex.re_sum] at hre
        simpa using hre
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ allTrue), hq_diag_eq k,
        Complex.normSq_one, add_eq_left] at hnorm
      have hzero : ∀ b ≠ allTrue, qOp k 0 b allTrue = 0 := fun b hb ↦ by
        have hmem : b ∈ Finset.univ.erase allTrue := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
        have hle := Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ ↦ Complex.normSq_nonneg (qOp k 0 x allTrue)) |>.mp hnorm b hmem
        exact Complex.normSq_eq_zero.mp hle
      ext b
      have hmv : (qOp k 0 *ᵥ ketAllTrue) b = qOp k 0 b allTrue := by
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.sum_eq_single allTrue (fun x _ hx ↦ by simp [ketAllTrue, hx])
          (fun hm ↦ absurd (Finset.mem_univ allTrue) hm)).trans (by simp [ketAllTrue])
      rw [hmv]
      by_cases hb : b = allTrue
      · subst hb; simp [hq_diag_eq k, ketAllTrue]
      · simp [hzero b hb, ketAllTrue, hb]
    have hr_vec : rOp hn0 0 *ᵥ ketAllTrue = ketAllTrue := by
      have hsub : ∀ (s : Finset (Fin n))
          (comm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ qOp k 0)),
          s.noncommProd (fun k ↦ qOp k 0) comm *ᵥ ketAllTrue = ketAllTrue := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro comm; simp [Finset.noncommProd_empty]
        | insert k s hk ih =>
          intro comm
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, ← Matrix.mulVec_mulVec,
            ih (comm.mono fun _ ↦ Finset.mem_insert_of_mem), hq_vec k]
      exact hsub Finset.univ _
    have hp_vec : parityZ n *ᵥ ketAllTrue = -ketAllTrue := by
      have hz_vec : ∀ j : Fin n, (pauliSiteZ j : Mat n) *ᵥ ketAllTrue = -ketAllTrue := fun j ↦ by
        ext b
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.sum_eq_single allTrue (fun x _ hx ↦ by simp [ketAllTrue, hx])
          (fun hm ↦ absurd (Finset.mem_univ allTrue) hm)).trans ?_
        by_cases hb : b = allTrue
        · subst hb; simp [pauliSiteZ_apply, ketAllTrue, allTrue]
        · simp [pauliSiteZ_apply, ketAllTrue, hb]
      have hsub : ∀ (s : Finset (Fin n))
          (comm : (s : Set (Fin n)).Pairwise
            (Function.onFun Commute fun j ↦ (pauliSiteZ j : Mat n))),
          s.noncommProd (fun j ↦ (pauliSiteZ j : Mat n)) comm *ᵥ ketAllTrue =
            ((-1 : ℂ) ^ s.card) • ketAllTrue := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro comm; simp [Finset.noncommProd_empty]
        | insert j s hj ih =>
          intro comm
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ← Matrix.mulVec_mulVec,
            ih (comm.mono fun _ ↦ Finset.mem_insert_of_mem), Matrix.mulVec_smul, hz_vec j,
            Finset.card_insert_of_notMem hj, pow_succ, smul_neg, ← neg_smul]
          congr 1; ring
      have hcommZ : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
          (Function.onFun Commute fun j ↦ (pauliSiteZ j : Mat n)) :=
        fun _ _ _ _ _ ↦ pauliSiteZ_commute _ _
      have h := hsub Finset.univ hcommZ
      rw [← parityZ_eq_noncommProd n hcommZ, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow,
        neg_one_smul] at h
      exact h
    have hα : (α 0 • (1 : Mat n)) *ᵥ ketAllTrue = -ketAllTrue := by
      rw [← hscalar 0, ← Matrix.mulVec_mulVec, hp_vec, Matrix.mulVec_neg, hr_vec]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hα
    have h0' := congrFun hα allTrue
    simpa [ketAllTrue] using h0'
  have hαJ : α J = -1 := by
    by_contra hne
    have h1 : α J = 1 := (sq_eq_one_iff.mp (hsq J)).resolve_right hne
    rcases le_total 0 J with hle | hle
    · have hsub := intermediate_value_Icc hle hcont.continuousOn
      have hmem : (0 : ℝ) ∈ (fun t ↦ (α t).re) '' Set.Icc 0 J :=
        hsub (by rw [h0, h1]; simp)
      obtain ⟨t, _, ht⟩ := hmem
      dsimp only at ht
      rcases sq_eq_one_iff.mp (hsq t) with h | h <;> rw [h] at ht <;> norm_num at ht
    · have hsub := intermediate_value_Icc' hle hcont.continuousOn
      have hmem : (0 : ℝ) ∈ (fun t ↦ (α t).re) '' Set.Icc J 0 :=
        hsub (by rw [h1, h0]; simp)
      obtain ⟨t, _, ht⟩ := hmem
      dsimp only at ht
      rcases sq_eq_one_iff.mp (hsq t) with h | h <;> rw [h] at ht <;> norm_num at ht
  rw [hscalar J, hαJ, neg_one_smul]

private lemma specMultiset_eq_of_isEigenbasisOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    specMultiset H = Finset.univ.val.map E := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hUU' : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (E i : ℂ))
  have hconj : H = (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ := by
    calc H = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * H *
            ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ := by
          rw [(isEigenbasisOf_iff H U E).mp hU]
  have hchar : H.charpoly = D.charpoly := by
    calc H.charpoly = ((U : Matrix ι ι ℂ) * (D * (U : Matrix ι ι ℂ)ᴴ)).charpoly := by
          rw [← Matrix.mul_assoc, hconj]
      _ = ((D * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ)).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = D.charpoly := by rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hroots_D : D.charpoly.roots = Finset.univ.val.map (Complex.ofReal ∘ E) := by
    rw [Matrix.charpoly_diagonal]
    have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (E i : ℂ))) =
        (Multiset.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)
          (Finset.univ.val.map (Complex.ofReal ∘ E))).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hroots_H := hH.roots_charpoly_eq_eigenvalues
  have hrc : (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal := rfl
  rw [hchar, hroots_D, hrc] at hroots_H
  have hmap : Multiset.map hH.eigenvalues Finset.univ.val =
      Multiset.map E Finset.univ.val :=
    Multiset.map_injective Complex.ofReal_injective
      (by simpa only [Multiset.map_map] using hroots_H.symm)
  rw [specMultiset_eq_map hH, hmap]

/-- Exact eigenvalue multiset of the 1D periodic XY+Z Hamiltonian `oneDimXYZHamiltonian n J 1`
for odd chain length `n ≠ 1` (`thm:1D XY+Z`). -/
theorem oneDimXYZ_specMultiset_of_odd (n : ℕ) (hn : Odd n) (hn1 : n ≠ 1) (J : ℝ) :
    specMultiset (oneDimXYZHamiltonian n J 1) =
      Finset.univ.val.map (fun z : Fin n → Bool ↦
        ∑ k : Fin n, QuantumInformation.bitSpin (z k) * keatingMode n J k) := by
  have hn0 : 0 < n := hn.pos
  have hH : (oneDimXYZHamiltonian n J 1).IsHermitian :=
    oneDimXYZHamiltonian_isHermitian n hn1 J 1
  let prodSpin : (Fin n → Bool) → ℝ := fun z ↦ ∏ k : Fin n, bitSpin (z k)
  have hprodSpin_sq : ∀ z, prodSpin z = 1 ∨ prodSpin z = -1 := fun z ↦ by
    have hsq : prodSpin z ^ 2 = 1 := by
      simp only [prodSpin, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun k _ ↦ by cases z k <;> simp
    exact sq_eq_one_iff.mp hsq
  have hprodSpin_not : ∀ z, prodSpin (fun k ↦ !(z k)) = -prodSpin z := fun z ↦ by
    simp only [prodSpin]
    have hbit : ∀ k : Fin n, bitSpin (!(z k)) = -bitSpin (z k) := fun k ↦ by
      cases z k <;> simp
    simp_rw [hbit, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow,
      neg_one_mul]
  let rawVec : (Fin n → Bool) → ((Fin n → Bool) → ℂ) :=
    fun z ↦ Classical.choose (exists_eigvec_projZ hn0 z J)
  have hraw : ∀ z, projZ hn0 z J *ᵥ rawVec z = rawVec z ∧ star (rawVec z) ⬝ᵥ rawVec z = 1 :=
    fun z ↦ Classical.choose_spec (exists_eigvec_projZ hn0 z J)
  have hraw_ortho : ∀ z₁ z₂, z₁ ≠ z₂ → star (rawVec z₁) ⬝ᵥ rawVec z₂ = 0 := by
    intro z₁ z₂ hz
    calc star (rawVec z₁) ⬝ᵥ rawVec z₂
        = star (projZ hn0 z₁ J *ᵥ rawVec z₁) ⬝ᵥ (projZ hn0 z₂ J *ᵥ rawVec z₂) := by
          rw [(hraw z₁).1, (hraw z₂).1]
      _ = (star (rawVec z₁) ᵥ* (projZ hn0 z₁ J)ᴴ) ⬝ᵥ (projZ hn0 z₂ J *ᵥ rawVec z₂) := by
          rw [Matrix.star_mulVec]
      _ = star (rawVec z₁) ⬝ᵥ ((projZ hn0 z₁ J * projZ hn0 z₂ J) *ᵥ rawVec z₂) := by
          rw [(projZ_isHermitian hn0 z₁ J).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [projZ_mul_ne hn0 hz J, Matrix.zero_mulVec, dotProduct_zero]
  have hraw_eig : ∀ z, prodSpin z = 1 →
      parityZ n *ᵥ rawVec z = -rawVec z ∧
        oneDimXYZHamiltonian n J 1 *ᵥ rawVec z =
          ((∑ k : Fin n, bitSpin (z k) * bogoliubovE n J k : ℝ) : ℂ) • rawVec z := by
    intro z hz
    have hq : ∀ k : Fin n, qOp k J *ᵥ rawVec z = (bitSpin (z k) : ℂ) • rawVec z := fun k ↦ by
      calc qOp k J *ᵥ rawVec z
          = (qOp k J * projZ hn0 z J) *ᵥ rawVec z := by
            rw [← Matrix.mulVec_mulVec, (hraw z).1]
        _ = (bitSpin (z k) : ℂ) • rawVec z := by
            rw [qOp_mul_projZ hn0 k z J, Matrix.smul_mulVec, (hraw z).1]
    have hr : rOp hn0 J *ᵥ rawVec z = rawVec z := by
      have hsub : ∀ (s : Finset (Fin n))
          (comm : (s : Set (Fin n)).Pairwise (Function.onFun Commute fun k ↦ qOp k J)),
          s.noncommProd (fun k ↦ qOp k J) comm *ᵥ rawVec z =
            ((∏ k ∈ s, bitSpin (z k) : ℝ) : ℂ) • rawVec z := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro comm; simp [Finset.noncommProd_empty]
        | insert k s hk ih =>
          intro comm
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk, ← Matrix.mulVec_mulVec,
            ih (comm.mono fun _ ↦ Finset.mem_insert_of_mem), Matrix.mulVec_smul, hq k,
            smul_smul, Finset.prod_insert hk]
          push_cast; rw [mul_comm]
      have h := hsub Finset.univ (qOp_pairwise hn0 Finset.univ J)
      change rOp hn0 J *ᵥ rawVec z = (prodSpin z : ℂ) • rawVec z at h
      rw [h, hz, Complex.ofReal_one, one_smul]
    have hp : parityZ n *ᵥ rawVec z = -rawVec z := by
      calc parityZ n *ᵥ rawVec z
          = parityZ n *ᵥ (rOp hn0 J *ᵥ rawVec z) := by rw [hr]
        _ = (-1 : Mat n) *ᵥ rawVec z := by
            rw [Matrix.mulVec_mulVec]
            have hrp : parityZ n * rOp hn0 J = -1 := by
              have := congrArg (fun M ↦ parityZ n * M * parityZ n)
                (rOp_mul_parityZ_eq_neg_one hn hn1 J)
              simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc,
                parityZ_mul_self] using this
            rw [hrp]
        _ = -rawVec z := by rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    have hodd : oddSectorProj n *ᵥ rawVec z = rawVec z := by
      rw [oddSectorProj_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hp,
        sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    refine ⟨hp, ?_⟩
    calc oneDimXYZHamiltonian n J 1 *ᵥ rawVec z
        = (oneDimXYZHamiltonian n J 1 * oddSectorProj n) *ᵥ rawVec z := by
          rw [← Matrix.mulVec_mulVec, hodd]
      _ = oneDimXYZ_H_odd n J *ᵥ rawVec z := by
          rw [oneDimXYZ_mul_oddSectorProj n hn1 J, ← Matrix.mulVec_mulVec, hodd]
      _ = ∑ k : Fin n, (bogoliubovE n J k : ℂ) • (qOp k J *ᵥ rawVec z) := by
          rw [oneDimXYZ_H_odd_eq_sum_qOp hn0 hn1 J, Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.smul_mulVec]
      _ = ((∑ k : Fin n, bitSpin (z k) * bogoliubovE n J k : ℝ) : ℂ) • rawVec z := by
          simp_rw [hq, smul_smul, ← Finset.sum_smul]
          congr 1; push_cast; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let eigvec : (Fin n → Bool) → ((Fin n → Bool) → ℂ) := fun z ↦
    if prodSpin z = 1 then rawVec z else flipAllX n *ᵥ rawVec (fun k ↦ !(z k))
  have heig_parity : ∀ z, parityZ n *ᵥ eigvec z = -(prodSpin z : ℂ) • eigvec z := by
    intro z
    dsimp only [eigvec]
    split_ifs with hz
    · rw [hz, Complex.ofReal_one, neg_one_smul]; exact (hraw_eig z hz).1
    · have hz' : prodSpin (fun k ↦ !(z k)) = 1 := by
        rw [hprodSpin_not, (hprodSpin_sq z).resolve_left hz]; norm_num
      have hneg1 : prodSpin z = -1 := (hprodSpin_sq z).resolve_left hz
      have hconj : parityZ n * flipAllX n = -(flipAllX n * parityZ n) := by
        have := congrArg (flipAllX n * ·) (flipAllX_conj_parityZ hn)
        rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, flipAllX_mul_self, Matrix.one_mul,
          Matrix.mul_neg] at this
      rw [Matrix.mulVec_mulVec, hconj, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        (hraw_eig _ hz').1, Matrix.mulVec_neg, neg_neg, hneg1]
      simp
  have heig_ortho : ∀ z₁ z₂, star (eigvec z₁) ⬝ᵥ eigvec z₂ = if z₁ = z₂ then 1 else 0 := by
    intro z₁ z₂
    dsimp only [eigvec]
    by_cases h1 : prodSpin z₁ = 1 <;> by_cases h2 : prodSpin z₂ = 1
    · simp only [h1, h2, ↓reduceIte]
      by_cases hz : z₁ = z₂
      · subst hz; simp [(hraw z₁).2]
      · simp [hz, hraw_ortho z₁ z₂ hz]
    · simp only [h1, h2, ↓reduceIte]
      have hne : z₁ ≠ z₂ := fun h ↦ h2 (h ▸ h1)
      simp only [hne, ↓reduceIte]
      have hp1 : parityZ n *ᵥ rawVec z₁ = -rawVec z₁ := (hraw_eig z₁ h1).1
      have hp2 : parityZ n *ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k))) =
          flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)) := by
        have h := heig_parity z₂
        simp only [eigvec, h2, ↓reduceIte] at h
        have hneg : prodSpin z₂ = -1 := (hprodSpin_sq z₂).resolve_left h2
        simpa [hneg] using h
      have hdot : star (rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k))) =
          -(star (rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)))) := by
        calc star (rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)))
            = star (rawVec z₁) ⬝ᵥ (parityZ n *ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)))) := by
              rw [hp2]
          _ = (star (rawVec z₁) ᵥ* (parityZ n)ᴴ) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k))) := by
              rw [(parityZ_isHermitian n).eq, Matrix.dotProduct_mulVec]
          _ = star (parityZ n *ᵥ rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k))) := by
              rw [Matrix.star_mulVec]
          _ = -(star (rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)))) := by
              rw [hp1, star_neg, neg_dotProduct]
      have h2dot : (2 : ℂ) *
          (star (rawVec z₁) ⬝ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k)))) = 0 := by
        calc (2 : ℂ) * _ = _ + _ := two_mul _
          _ = _ + -_ := by conv_lhs => rhs; rw [hdot]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2dot).resolve_left (two_ne_zero' ℂ)
    · simp only [h1, h2, ↓reduceIte]
      have hne : z₁ ≠ z₂ := fun h ↦ h1 (h ▸ h2)
      simp only [hne, ↓reduceIte]
      have hp1 : parityZ n *ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) =
          flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k)) := by
        have h := heig_parity z₁
        simp only [eigvec, h1, ↓reduceIte] at h
        have hneg : prodSpin z₁ = -1 := (hprodSpin_sq z₁).resolve_left h1
        simpa [hneg] using h
      have hp2 : parityZ n *ᵥ rawVec z₂ = -rawVec z₂ := (hraw_eig z₂ h2).1
      have hdot : star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec z₂ =
          -(star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec z₂) := by
        calc star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec z₂
            = star (parityZ n *ᵥ (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k)))) ⬝ᵥ rawVec z₂ := by
              rw [hp1]
          _ = (star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ᵥ* (parityZ n)ᴴ) ⬝ᵥ rawVec z₂ := by
              rw [Matrix.star_mulVec]
          _ = star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ (parityZ n *ᵥ rawVec z₂) := by
              rw [(parityZ_isHermitian n).eq, Matrix.dotProduct_mulVec]
          _ = -(star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec z₂) := by
              rw [hp2, dotProduct_neg]
      have h2dot : (2 : ℂ) * (star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec z₂) = 0 := by
        calc (2 : ℂ) * _ = _ + _ := two_mul _
          _ = _ + -_ := by conv_lhs => rhs; rw [hdot]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2dot).resolve_left (two_ne_zero' ℂ)
    · simp only [h1, h2, ↓reduceIte]
      have hdot : star (flipAllX n *ᵥ rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ
            (flipAllX n *ᵥ rawVec (fun k ↦ !(z₂ k))) =
          star (rawVec (fun k ↦ !(z₁ k))) ⬝ᵥ rawVec (fun k ↦ !(z₂ k)) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (flipAllX_isHermitian n).eq,
          Matrix.mulVec_mulVec, flipAllX_mul_self n, Matrix.one_mulVec]
      rw [hdot]
      by_cases hz : z₁ = z₂
      · subst hz; simp [(hraw _).2]
      · simp only [hz, ↓reduceIte]
        refine hraw_ortho _ _ fun h ↦ hz (funext fun k ↦ ?_)
        have hk := congrFun h k
        cases h1k : z₁ k <;> cases h2k : z₂ k <;> simp_all
  have heig_H : ∀ z, oneDimXYZHamiltonian n J 1 *ᵥ eigvec z =
      ((∑ k : Fin n, bitSpin (z k) * bogoliubovE n J k : ℝ) : ℂ) • eigvec z := by
    intro z
    dsimp only [eigvec]
    split_ifs with hz
    · exact (hraw_eig z hz).2
    · have hz' : prodSpin (fun k ↦ !(z k)) = 1 := by
        rw [hprodSpin_not, (hprodSpin_sq z).resolve_left hz]; norm_num
      have hconj : oneDimXYZHamiltonian n J 1 * flipAllX n =
          -(flipAllX n * oneDimXYZHamiltonian n J 1) := by
        have := congrArg (flipAllX n * ·) (flipAllX_conj_oneDimXYZHamiltonian n J 1)
        rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, flipAllX_mul_self n, Matrix.one_mul,
          Matrix.mul_neg] at this
      have hneg_sum : (∑ k : Fin n, bitSpin (!(z k)) * bogoliubovE n J k) =
          -(∑ k : Fin n, bitSpin (z k) * bogoliubovE n J k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases z k <;> simp
      rw [Matrix.mulVec_mulVec, hconj, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        (hraw_eig _ hz').2, hneg_sum, Complex.ofReal_neg, neg_smul, Matrix.mulVec_neg, neg_neg,
        Matrix.mulVec_smul]
  let Umat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i z ↦ eigvec z i
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext z₁ z₂
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
    change star (eigvec z₁) ⬝ᵥ eigvec z₂ = (1 : Mat n) z₁ z₂
    rw [heig_ortho z₁ z₂, Matrix.one_apply]
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨Umat, hU_mem⟩
  let E_bogo : (Fin n → Bool) → ℝ := fun z ↦ ∑ k : Fin n, bitSpin (z k) * bogoliubovE n J k
  have hbasis : IsEigenbasisOf (oneDimXYZHamiltonian n J 1) U E_bogo := by
    rw [isEigenbasisOf_iff]
    ext z₁ z₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hHU : ∀ i, (oneDimXYZHamiltonian n J 1 * Umat) i z₂ =
        (E_bogo z₂ : ℂ) * eigvec z₂ i := fun i ↦ by
      have h := congrFun (heig_H z₂) i
      simpa [Umat, Matrix.mulVec, dotProduct, Matrix.mul_apply, E_bogo] using h
    simp_rw [Matrix.conjTranspose_apply]
    change (∑ i, star (eigvec z₁ i) * (oneDimXYZHamiltonian n J 1 * Umat) i z₂) =
      Matrix.diagonal (fun z ↦ (E_bogo z : ℂ)) z₁ z₂
    simp_rw [hHU, ← mul_assoc]
    rw [show (∑ i, star (eigvec z₁ i) * (E_bogo z₂ : ℂ) * eigvec z₂ i) =
        (E_bogo z₂ : ℂ) * (star (eigvec z₁) ⬝ᵥ eigvec z₂) by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring]
    rw [heig_ortho z₁ z₂]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · simp [hz]
  rw [specMultiset_eq_of_isEigenbasisOf hH hbasis]
  let e0 : Fin n ≃ Fin n := Equiv.ofBijective negMod (negMod_bijective n)
  let eNeg : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e0
  have hmap_equiv : Finset.univ.val.map E_bogo =
      Finset.univ.val.map (fun z ↦ E_bogo (eNeg z)) := by
    have heq : Finset.univ.val = Finset.univ.val.map eNeg := by simp
    conv_lhs => rw [heq, Multiset.map_map]
    rfl
  rw [hmap_equiv]
  refine congrArg (Multiset.map · Finset.univ.val) (funext fun z ↦ ?_)
  dsimp only [E_bogo, eNeg]
  rw [← Equiv.sum_comp e0.symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he0 : e0.symm k = negMod k := e0.symm_apply_eq.mpr (negMod_negMod k).symm
  have he0_neg : e0.symm (negMod k) = k := e0.symm_apply_apply k
  rw [he0, Equiv.piCongrLeft'_apply, he0_neg, bogoliubovE_negMod]

end BogoliubovSpectrum

end Papers.arxiv_2510_07267
