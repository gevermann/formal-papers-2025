module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07937.Trotter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Reshaping, Heisenberg Channel Error, and Ideal Observables

This module formalizes the Pauli-twirled Hamiltonian reshaping analysis (`main.tex:466-487`) of
S. D. Sinha and Y. Tong, *Improved Hamiltonian learning and sparsity testing through Bell sampling*
(`arXiv:2509.07937`), proved completely from first principles under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2509_07937.commSubgroup`: commuting Pauli subgroup `𝒦_{P_s} = {Q | [P_s, Q] = 0}`.
* `Papers.arxiv_2509_07937.reshapingHeisenbergStep`: adjoint Pauli-twirled single-step channel
  `ℰ_δ†(X) = |𝒦_{P_s}|⁻¹ ∑_{Q ∈ 𝒦_{P_s}} Q exp(i H δ) Q X Q exp(-i H δ) Q`.
* `Papers.arxiv_2509_07937.idealHeisenbergStep`: ideal single-term Heisenberg evolution
  `exp(i μ_s P_s δ) X exp(-i μ_s P_s δ)`.
* `Papers.arxiv_2509_07937.obsPlus`, `obsMinus`, `initState`: concrete Pauli observables
  `Q_s⁺, Q_s⁻` and unit `+1`-eigenstate `|φ₀^s⟩`.

## Main results

* `Papers.arxiv_2509_07937.pauli_reshaping_effective_ham`:
  `|𝒦_{P_s}|⁻¹ ∑_{Q ∈ 𝒦_{P_s}} Q H Q = μ_s P_s` for traceless Hermitian `H` (`main.tex:469`).
* `Papers.arxiv_2509_07937.specNorm_reshaping_iter_sub_ideal_le`: `r₂`-step Heisenberg error
  bound `≤ 4 ‖H‖₂² τ² ‖X‖₂ / r₂` (`main.tex:471`).
* `Papers.arxiv_2509_07937.ideal_expect_obsPlus`, `ideal_expect_obsMinus`: exact ideal
  expectations `cos(2 μ_s τ)` and `-sin(2 μ_s τ)` (`main.tex:486`).
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set Cslib.Quantum Cslib.BitString

/-! ### Commuting Pauli subgroup and exact Hamiltonian reshaping -/

/-- The commuting Pauli subgroup `𝒦_{P_s} = {Q ∈ ℙ_n | [P_s, Q] = 0}` (`main.tex:466`). -/
def commSubgroup {n : ℕ} (s : PauliIdx n) : Finset (PauliIdx n) :=
  Finset.univ.filter fun q ↦ pauliSymp s q = false

/-- Single-qubit Pauli index supported at coordinate `j` with bits `(a₀, b₀)`. -/
def singlePauliIdx {n : ℕ} (j : Fin n) (a₀ b₀ : Bool) : PauliIdx n :=
  (Function.update 0 j a₀, Function.update 0 j b₀)

private theorem dotProduct_update_zero {n : ℕ} (v : Fin n → Bool) (j : Fin n) (b : Bool) :
    v ⬝ᵥ Function.update (0 : Fin n → Bool) j b = (v j && b) := by
  rw [dotProduct]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by
    simp [Function.update_of_ne hk]) (by simp)]
  simp [Function.update_self]
  rfl

private theorem pauliSymp_singlePauliIdx {n : ℕ} (x : PauliIdx n) (j : Fin n) (a₀ b₀ : Bool) :
    pauliSymp x (singlePauliIdx j a₀ b₀) = ((x.1 j && b₀) ^^ (x.2 j && a₀)) := by
  rw [pauliSymp_eq]
  simp only [singlePauliIdx, dotProduct_update_zero]

private theorem pauliSymp_add_right {n : ℕ} (x y z : PauliIdx n) :
    pauliSymp x (y + z) = (pauliSymp x y ^^ pauliSymp x z) := by
  simp only [pauliSymp_eq, Prod.fst_add, Prod.snd_add, dotProduct_add]
  change ((x.1 ⬝ᵥ y.2 ^^ x.1 ⬝ᵥ z.2) ^^ (x.2 ⬝ᵥ y.1 ^^ x.2 ⬝ᵥ z.1)) =
    ((x.1 ⬝ᵥ y.2 ^^ x.2 ⬝ᵥ y.1) ^^ (x.1 ⬝ᵥ z.2 ^^ x.2 ⬝ᵥ z.1))
  cases (x.1 ⬝ᵥ y.2) <;> cases (x.1 ⬝ᵥ z.2) <;> cases (x.2 ⬝ᵥ y.1) <;> cases (x.2 ⬝ᵥ z.1) <;> rfl

private theorem pauliSymp_symm {n : ℕ} (x y : PauliIdx n) :
    pauliSymp x y = pauliSymp y x := by
  simp only [pauliSymp_eq, dotProduct_comm x.1 y.2, dotProduct_comm x.2 y.1]
  exact Bool.xor_comm _ _

/-- For any single-qubit nontrivial bit pair `(a, b) ≠ (false, false)`, construct an
anticommuting single-qubit bit pair `(a', b')`. -/
private def singleAntiPair (_a b : Bool) : Bool × Bool :=
  if b then (true, false) else (false, true)

private theorem singleAntiPair_anticomm {a b : Bool} (h : a = true ∨ b = true) :
    ((a && (singleAntiPair a b).2) ^^ (b && (singleAntiPair a b).1)) = true := by
  cases a <;> cases b <;> simp [singleAntiPair] at h ⊢

/-- For any nonzero Pauli index `s ≠ 0`, there exists a qubit where `s` is nontrivial. -/
theorem exists_nontrivial_coord {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    ∃ j : Fin n, s.1 j = true ∨ s.2 j = true := by
  by_contra hall
  push Not at hall
  apply hs
  apply Prod.ext
  · funext j; exact Bool.eq_false_iff.mpr (hall j).1
  · funext j; exact Bool.eq_false_iff.mpr (hall j).2

/-- Canonical anticommuting single-qubit Pauli index `qAnti s` for any `s ≠ 0`. -/
noncomputable def qAnti {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) : PauliIdx n :=
  let j := (exists_nontrivial_coord hs).choose
  let p := singleAntiPair (s.1 j) (s.2 j)
  singlePauliIdx j p.1 p.2

theorem pauliSymp_qAnti {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    pauliSymp s (qAnti hs) = true := by
  rw [qAnti, pauliSymp_singlePauliIdx]
  exact singleAntiPair_anticomm (exists_nontrivial_coord hs).choose_spec

/-- `0 ∈ commSubgroup s`, so `commSubgroup s` is always nonempty. -/
theorem zero_mem_commSubgroup {n : ℕ} (s : PauliIdx n) : (0 : PauliIdx n) ∈ commSubgroup s := by
  simp [commSubgroup, pauliSymp_eq]

theorem commSubgroup_nonempty {n : ℕ} (s : PauliIdx n) : (commSubgroup s).Nonempty :=
  ⟨0, zero_mem_commSubgroup s⟩

/-- For `s ≠ 0` and any `x ∉ {0, s}`, there exists `q₀ ∈ 𝒦_s` anticommuting with `x`. -/
private theorem exists_comm_anticomm {n : ℕ} {s x : PauliIdx n}
    (hx0 : x ≠ 0) (hxs : x ≠ s) :
    ∃ q₀ ∈ commSubgroup s, pauliSymp x q₀ = true := by
  by_cases h1 : ∃ j : Fin n, (x.1 j = true ∨ x.2 j = true) ∧ (s.1 j = false ∧ s.2 j = false)
  · obtain ⟨j, hxj, hs1, hs2⟩ := h1
    let p := singleAntiPair (x.1 j) (x.2 j)
    refine ⟨singlePauliIdx j p.1 p.2, ?_, ?_⟩
    · simp only [commSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
        pauliSymp_singlePauliIdx, hs1, hs2]
      rfl
    · rw [pauliSymp_singlePauliIdx]
      exact singleAntiPair_anticomm hxj
  · push Not at h1
    by_cases h2 : ∃ j : Fin n,
        (x.1 j = true ∨ x.2 j = true) ∧ (x.1 j ≠ s.1 j ∨ x.2 j ≠ s.2 j)
    · obtain ⟨j, hxj, hdiff⟩ := h2
      have hsj : s.1 j = true ∨ s.2 j = true := by
        by_contra hsnot
        push Not at hsnot
        have := h1 j hxj (Bool.eq_false_iff.mpr hsnot.1)
        exact hsnot.2 (by cases h : s.2 j <;> simp_all)
      refine ⟨singlePauliIdx j (s.1 j) (s.2 j), ?_, ?_⟩
      · simp only [commSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliSymp_singlePauliIdx]
        cases s.1 j <;> cases s.2 j <;> rfl
      · rw [pauliSymp_singlePauliIdx]
        cases ha1 : x.1 j <;> cases hb1 : x.2 j <;> cases ha2 : s.1 j <;> cases hb2 : s.2 j <;>
          simp_all
    · push Not at h2
      obtain ⟨j₁, hxj₁⟩ := exists_nontrivial_coord hx0
      have hxs1 : x.1 j₁ = s.1 j₁ ∧ x.2 j₁ = s.2 j₁ := h2 j₁ hxj₁
      have hsj₁ : s.1 j₁ = true ∨ s.2 j₁ = true := by rwa [← hxs1.1, ← hxs1.2]
      have hex2 : ∃ j₂ : Fin n, (x.1 j₂ = false ∧ x.2 j₂ = false) ∧
          (s.1 j₂ = true ∨ s.2 j₂ = true) := by
        by_contra hall2
        push Not at hall2
        apply hxs
        apply Prod.ext <;> funext j
        · by_cases hxj : x.1 j = true ∨ x.2 j = true
          · exact (h2 j hxj).1
          · push Not at hxj
            have hxf1 : x.1 j = false := Bool.eq_false_iff.mpr hxj.1
            have hxf2 : x.2 j = false := Bool.eq_false_iff.mpr hxj.2
            have hsnot := hall2 j ⟨hxf1, hxf2⟩
            rw [hxf1, Bool.eq_false_iff.mpr hsnot.1]
        · by_cases hxj : x.1 j = true ∨ x.2 j = true
          · exact (h2 j hxj).2
          · push Not at hxj
            have hxf1 : x.1 j = false := Bool.eq_false_iff.mpr hxj.1
            have hxf2 : x.2 j = false := Bool.eq_false_iff.mpr hxj.2
            have hsnot := hall2 j ⟨hxf1, hxf2⟩
            rw [hxf2, Bool.eq_false_iff.mpr hsnot.2]
      obtain ⟨j₂, ⟨hx2a, hx2b⟩, hsj₂⟩ := hex2
      let p₁ := singleAntiPair (s.1 j₁) (s.2 j₁)
      let p₂ := singleAntiPair (s.1 j₂) (s.2 j₂)
      refine ⟨singlePauliIdx j₁ p₁.1 p₁.2 + singlePauliIdx j₂ p₂.1 p₂.2, ?_, ?_⟩
      · simp only [commSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliSymp_add_right, pauliSymp_singlePauliIdx, p₁, p₂,
          singleAntiPair_anticomm hsj₁, singleAntiPair_anticomm hsj₂]
        rfl
      · rw [pauliSymp_add_right, pauliSymp_singlePauliIdx, pauliSymp_singlePauliIdx,
          hxs1.1, hxs1.2]
        dsimp only [p₁, p₂]
        rw [singleAntiPair_anticomm hsj₁, hx2a, hx2b]
        rfl

/-- Conjugation by `pauliOp q` acts on `pauliOp x` by `±1` according to `pauliSymp q x`. -/
theorem pauliOp_conj_pauliOp {n : ℕ} (q x : PauliIdx n) :
    pauliOp q * pauliOp x * pauliOp q = (signVal (pauliSymp q x) : ℂ) • pauliOp x := by
  rw [pauliOp_comm_sign q x, Matrix.smul_mul, Matrix.mul_assoc, pauliOp_mul_self, mul_one]

/-- Exact Pauli-reshaping identity on basis operators (`main.tex:466-469`): averaging `Q σ_x Q`
over `Q ∈ 𝒦_{P_s}` preserves `σ_x` for `x ∈ {0, s}` and annihilates every other `σ_x`. -/
theorem sum_commSubgroup_conj_pauliOp {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) (x : PauliIdx n) :
    ∑ q ∈ commSubgroup s, pauliOp q * pauliOp x * pauliOp q =
      if x = 0 ∨ x = s then ((commSubgroup s).card : ℂ) • pauliOp x else 0 := by
  simp_rw [pauliOp_conj_pauliOp]
  by_cases hx : x = 0 ∨ x = s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have hcomm : ∀ q ∈ commSubgroup s, pauliSymp q x = false := by
      intro q hq
      rcases hx with rfl | rfl
      · simp [pauliSymp_eq]
      · rw [pauliSymp_symm]
        exact (Finset.mem_filter.mp hq).2
    have hsum : ∑ q ∈ commSubgroup s, (signVal (pauliSymp q x) : ℂ) • pauliOp x =
        ∑ _q ∈ commSubgroup s, pauliOp x := by
      refine Finset.sum_congr rfl fun q hq ↦ by rw [hcomm q hq, signVal_false]; simp
    rw [hsum, Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    push Not at hx
    obtain ⟨q₀, hq₀_mem, hq₀_anti⟩ := exists_comm_anticomm hx.1 hx.2
    have hq₀_comm : pauliSymp s q₀ = false := (Finset.mem_filter.mp hq₀_mem).2
    have hneg :
        ∑ q ∈ commSubgroup s, (signVal (pauliSymp q x) : ℂ) • pauliOp x =
          -(∑ q ∈ commSubgroup s, (signVal (pauliSymp q x) : ℂ) • pauliOp x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun q _ ↦ q + q₀) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [commSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [pauliSymp_add_right, hq, hq₀_comm]; rfl
      · intro q₁ _ q₂ _ heq
        have h := congrArg (· + q₀) heq
        rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩; rcases q₀ with ⟨a₀, b₀⟩
        simp only [Prod.mk_add_mk, Prod.mk.injEq, add_assoc, Cslib.BitString.add_self,
          add_zero] at h
        exact Prod.ext h.1 h.2
      · intro q hq
        refine ⟨q + q₀, ?_, ?_⟩
        · simp only [commSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rw [pauliSymp_add_right, hq, hq₀_comm]; rfl
        · rcases q with ⟨a, b⟩; rcases q₀ with ⟨a₀, b₀⟩
          simp [Prod.mk_add_mk, add_assoc, Cslib.BitString.add_self]
      · intro q _
        rw [pauliSymp_symm (q + q₀) x, pauliSymp_add_right, hq₀_anti,
          pauliSymp_symm x q, Bool.xor_true, signVal_not, Complex.ofReal_neg, neg_smul, neg_neg]
    have h2 :
        (2 : ℂ) • (∑ q ∈ commSubgroup s, (signVal (pauliSymp q x) : ℂ) • pauliOp x) = 0 := by
      rw [two_smul]
      conv_rhs => rw [← add_neg_cancel
        (∑ q ∈ commSubgroup s, (signVal (pauliSymp q x) : ℂ) • pauliOp x)]
      conv_lhs => rhs; rw [hneg]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Effective Hamiltonian under Pauli reshaping** (`main.tex:469`): for a traceless Hamiltonian
`H` and any `s ≠ 0`, `|𝒦_{P_s}|⁻¹ ∑_{Q ∈ 𝒦_{P_s}} Q H Q = μ_s P_s`. -/
theorem pauli_reshaping_effective_ham {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) :
    (((commSubgroup s).card : ℂ)⁻¹) •
      (∑ q ∈ commSubgroup s, pauliOp q * H * pauliOp q) =
      pauliCoeff H s • pauliOp s := by
  have hcard_pos : 0 < (commSubgroup s).card := (commSubgroup_nonempty s).card_pos
  have hcard_ne : ((commSubgroup s).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  conv_lhs =>
    arg 2; arg 2; ext q
    rw [pauli_decomposition H, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (x : PauliIdx n) :
      ∑ q ∈ commSubgroup s, pauliOp q * (pauliCoeff H x • pauliOp x) * pauliOp q =
        if x = 0 ∨ x = s then
          ((commSubgroup s).card : ℂ) • (pauliCoeff H x • pauliOp x)
        else 0 := by
    have hpull :
        ∑ q ∈ commSubgroup s, pauliOp q * (pauliCoeff H x • pauliOp x) * pauliOp q =
          pauliCoeff H x • ∑ q ∈ commSubgroup s, pauliOp q * pauliOp x * pauliOp q := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by simp
    rw [hpull, sum_commSubgroup_conj_pauliOp hs x]
    split_ifs
    · rw [smul_comm]
    · simp
  simp_rw [hinner]
  have h0 : pauliCoeff H 0 = 0 := pauliCoeff_zero_idx_of_trace_zero hTr
  have hsimp :
      ∑ x : PauliIdx n, (if x = 0 ∨ x = s then
          ((commSubgroup s).card : ℂ) • (pauliCoeff H x • pauliOp x)
        else 0) =
        ((commSubgroup s).card : ℂ) • (pauliCoeff H s • pauliOp s) := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ hxs
      by_cases hx0 : x = 0
      · subst hx0; simp [h0]
      · simp [hx0, hxs]
    · simp
  rw [hsimp, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

/-! ### Adjoint Heisenberg reshaping channel and `r₂`-step error bound -/

/-- Single-step adjoint (Heisenberg-picture) Hamiltonian reshaping channel (`main.tex:467`):
`ℰ_δ†(X) = |𝒦_{P_s}|⁻¹ ∑_{Q ∈ 𝒦_{P_s}} Q exp(i H δ) Q X Q exp(-i H δ) Q`. -/
noncomputable def reshapingHeisenbergStep {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : PauliIdx n) (δ : ℝ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((commSubgroup s).card : ℂ)⁻¹) •
    ∑ q ∈ commSubgroup s,
      pauliOp q * timeEvol (-H) δ * pauliOp q * X * (pauliOp q * timeEvol H δ * pauliOp q)

theorem reshapingHeisenbergStep_eq {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : PauliIdx n) (δ : ℝ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reshapingHeisenbergStep H s δ X =
      (((commSubgroup s).card : ℂ)⁻¹) •
        ∑ q ∈ commSubgroup s,
          pauliOp q * timeEvol (-H) δ * pauliOp q * X *
            (pauliOp q * timeEvol H δ * pauliOp q) := by
  rw [reshapingHeisenbergStep]

/-- Ideal single-step Heisenberg conjugation by `exp(-i μ_s P_s δ)`. -/
noncomputable def idealHeisenbergStep {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : PauliIdx n) (δ : ℝ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let Heff := pauliCoeff H s • pauliOp s
  timeEvol (-Heff) δ * X * timeEvol Heff δ

theorem reshapingHeisenbergStep_sub {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : PauliIdx n) (δ : ℝ)
    (X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reshapingHeisenbergStep H s δ (X - Y) =
      reshapingHeisenbergStep H s δ X - reshapingHeisenbergStep H s δ Y := by
  simp only [reshapingHeisenbergStep, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib,
    smul_sub]

/-- `reshapingHeisenbergStep` is a contraction in spectral norm (`‖ℰ_δ†(X)‖₂ ≤ ‖X‖₂`). -/
theorem specNorm_reshapingHeisenbergStep_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (s : PauliIdx n) (δ : ℝ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (reshapingHeisenbergStep H s δ X) ≤ specNorm X := by
  have hcard_pos : (0 : ℝ) < ((commSubgroup s).card : ℝ) :=
    Nat.cast_pos.mpr (commSubgroup_nonempty s).card_pos
  rw [reshapingHeisenbergStep, specNorm_smul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      specNorm (∑ q ∈ commSubgroup s,
        pauliOp q * timeEvol (-H) δ * pauliOp q * X * (pauliOp q * timeEvol H δ * pauliOp q)) ≤
      ∑ q ∈ commSubgroup s,
        specNorm (pauliOp q * timeEvol (-H) δ * pauliOp q * X *
          (pauliOp q * timeEvol H δ * pauliOp q)) :=
    specNorm_sum_le _ _
  have hterm (q : PauliIdx n) :
      specNorm (pauliOp q * timeEvol (-H) δ * pauliOp q * X *
        (pauliOp q * timeEvol H δ * pauliOp q)) ≤ specNorm X := by
    have hU1 : pauliOp q * timeEvol (-H) δ * pauliOp q ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      (Matrix.unitaryGroup _ ℂ).mul_mem
        ((Matrix.unitaryGroup _ ℂ).mul_mem (pauliOp_mem_unitaryGroup q)
          (timeEvol_mem_unitaryGroup hH.neg δ))
        (pauliOp_mem_unitaryGroup q)
    have hU2 : pauliOp q * timeEvol H δ * pauliOp q ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      (Matrix.unitaryGroup _ ℂ).mul_mem
        ((Matrix.unitaryGroup _ ℂ).mul_mem (pauliOp_mem_unitaryGroup q)
          (timeEvol_mem_unitaryGroup hH δ))
        (pauliOp_mem_unitaryGroup q)
    calc specNorm (_ * X * _)
        ≤ specNorm (_ * X) * specNorm (pauliOp q * timeEvol H δ * pauliOp q) :=
          specNorm_mul_le _ _
      _ ≤ (specNorm (pauliOp q * timeEvol (-H) δ * pauliOp q) * specNorm X) *
            specNorm (pauliOp q * timeEvol H δ * pauliOp q) :=
          mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
      _ = specNorm X := by
          rw [specNorm_of_unitary hU1, specNorm_of_unitary hU2, one_mul, mul_one]
  calc (((commSubgroup s).card : ℝ)⁻¹) *
        specNorm (∑ q ∈ commSubgroup s, _)
      ≤ (((commSubgroup s).card : ℝ)⁻¹) *
        ∑ _q ∈ commSubgroup s, specNorm X := by
          refine mul_le_mul_of_nonneg_left (hsum_le.trans (Finset.sum_le_sum fun q _ ↦ hterm q))
            (by positivity)
    _ = specNorm X := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Single-step Heisenberg reshaping error bound:
`‖ℰ_δ†(X) - 𝒰_δ†(X)‖₂ ≤ 4 δ² ‖H‖₂² ‖X‖₂`. -/
theorem specNorm_reshapingStep_sub_idealStep_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm (reshapingHeisenbergStep H s δ X - idealHeisenbergStep H s δ X) ≤
      4 * δ ^ 2 * specNorm H ^ 2 * specNorm X := by
  let Heff : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliCoeff H s • pauliOp s
  have hHeff_herm : Heff.IsHermitian := by
    dsimp only [Heff]
    rw [Matrix.IsHermitian, conjTranspose_smul, pauliCoeff_conj_of_isHermitian hH s,
      (pauliOp_isHermitian s).eq]
  have hHeff_spec : specNorm Heff ≤ specNorm H := by
    dsimp only [Heff]
    rw [specNorm_smul, specNorm_pauliOp, mul_one]
    exact (norm_pauliCoeff_le_normFrob H s).trans (normFrob_le_specNorm H)
  let firstOrder : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    X + (Complex.I * (δ : ℂ)) • (Heff * X - X * Heff)
  have h1 : specNorm (reshapingHeisenbergStep H s δ X - firstOrder) ≤
      2 * δ ^ 2 * specNorm H ^ 2 * specNorm X := by
    have hcard_pos : (0 : ℝ) < ((commSubgroup s).card : ℝ) :=
      Nat.cast_pos.mpr (commSubgroup_nonempty s).card_pos
    have hcard_ne : ((commSubgroup s).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (commSubgroup_nonempty s).card_pos.ne'
    have hHq_conj (q : PauliIdx n) :
        pauliOp q * timeEvol (-H) δ * pauliOp q * X * (pauliOp q * timeEvol H δ * pauliOp q) =
          timeEvol (-(pauliOp q * H * pauliOp q)) δ * X *
            timeEvol (pauliOp q * H * pauliOp q) δ := by
      have hU := pauliOp_mem_unitaryGroup q
      have hqh : (pauliOp q)ᴴ = pauliOp q := (pauliOp_isHermitian q).eq
      have hpos := timeEvol_conj_unitary H δ hU
      have hneg := timeEvol_conj_unitary (-H) δ hU
      rw [hqh] at hpos hneg
      rw [← hpos, ← hneg]
      simp
    have hHeff_eq : Heff =
        (((commSubgroup s).card : ℂ)⁻¹) • ∑ q ∈ commSubgroup s, pauliOp q * H * pauliOp q :=
      (pauli_reshaping_effective_ham hTr hs).symm
    have hdiff_eq :
        reshapingHeisenbergStep H s δ X - firstOrder =
          (((commSubgroup s).card : ℂ)⁻¹) •
            ∑ q ∈ commSubgroup s,
              (timeEvol (-(pauliOp q * H * pauliOp q)) δ * X *
                timeEvol (pauliOp q * H * pauliOp q) δ - X -
                (Complex.I * (δ : ℂ)) •
                  ((pauliOp q * H * pauliOp q) * X - X * (pauliOp q * H * pauliOp q))) := by
      rw [reshapingHeisenbergStep, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp_rw [hHq_conj]
      have hsumX : (((commSubgroup s).card : ℂ)⁻¹) • ∑ _q ∈ commSubgroup s, X = X := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne,
          one_smul]
      have hsumComm :
          (((commSubgroup s).card : ℂ)⁻¹) •
            ∑ q ∈ commSubgroup s,
              (Complex.I * (δ : ℂ)) •
                ((pauliOp q * H * pauliOp q) * X - X * (pauliOp q * H * pauliOp q)) =
            (Complex.I * (δ : ℂ)) • (Heff * X - X * Heff) := by
        rw [← Finset.smul_sum, smul_comm, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hHeff_eq]
      rw [smul_sub, smul_sub, hsumX, hsumComm]
      simp only [firstOrder]; abel
    rw [hdiff_eq, specNorm_smul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        specNorm (∑ q ∈ commSubgroup s,
          (timeEvol (-(pauliOp q * H * pauliOp q)) δ * X *
            timeEvol (pauliOp q * H * pauliOp q) δ - X -
            (Complex.I * (δ : ℂ)) •
              ((pauliOp q * H * pauliOp q) * X - X * (pauliOp q * H * pauliOp q)))) ≤
        ∑ q ∈ commSubgroup s,
          specNorm (timeEvol (-(pauliOp q * H * pauliOp q)) δ * X *
            timeEvol (pauliOp q * H * pauliOp q) δ - X -
            (Complex.I * (δ : ℂ)) •
              ((pauliOp q * H * pauliOp q) * X - X * (pauliOp q * H * pauliOp q))) :=
      specNorm_sum_le _ _
    have hterm (q : PauliIdx n) :
        specNorm (timeEvol (-(pauliOp q * H * pauliOp q)) δ * X *
          timeEvol (pauliOp q * H * pauliOp q) δ - X -
          (Complex.I * (δ : ℂ)) •
            ((pauliOp q * H * pauliOp q) * X - X * (pauliOp q * H * pauliOp q))) ≤
          2 * δ ^ 2 * specNorm H ^ 2 * specNorm X := by
      have hHq_herm : (pauliOp q * H * pauliOp q).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, (pauliOp_isHermitian q).eq,
          hH.eq, Matrix.mul_assoc]
      have hHq_spec : specNorm (pauliOp q * H * pauliOp q) ≤ specNorm H := by
        calc specNorm (pauliOp q * H * pauliOp q)
            ≤ specNorm (pauliOp q * H) * specNorm (pauliOp q) := specNorm_mul_le _ _
          _ ≤ (specNorm (pauliOp q) * specNorm H) * specNorm (pauliOp q) :=
              mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
          _ = specNorm H := by simp
      refine (specNorm_conj_timeEvol_sub_firstOrder_le hHq_herm X hδ).trans ?_
      have hsq : specNorm (pauliOp q * H * pauliOp q) ^ 2 ≤ specNorm H ^ 2 :=
        pow_le_pow_left₀ (specNorm_nonneg _) hHq_spec 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
        (specNorm_nonneg X)
    calc (((commSubgroup s).card : ℝ)⁻¹) * specNorm _
        ≤ (((commSubgroup s).card : ℝ)⁻¹) *
            ∑ _q ∈ commSubgroup s, (2 * δ ^ 2 * specNorm H ^ 2 * specNorm X) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (Finset.sum_le_sum fun q _ ↦ hterm q))
            (by positivity)
      _ = 2 * δ ^ 2 * specNorm H ^ 2 * specNorm X := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  have h2 : specNorm (idealHeisenbergStep H s δ X - firstOrder) ≤
      2 * δ ^ 2 * specNorm H ^ 2 * specNorm X := by
    have hsub : idealHeisenbergStep H s δ X - firstOrder =
        timeEvol (-Heff) δ * X * timeEvol Heff δ - X -
          (Complex.I * (δ : ℂ)) • (Heff * X - X * Heff) := by
      simp only [idealHeisenbergStep, firstOrder, Heff]; abel
    rw [hsub]
    refine (specNorm_conj_timeEvol_sub_firstOrder_le hHeff_herm X hδ).trans ?_
    have hsq : specNorm Heff ^ 2 ≤ specNorm H ^ 2 :=
      pow_le_pow_left₀ (specNorm_nonneg _) hHeff_spec 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
      (specNorm_nonneg X)
  have htri : reshapingHeisenbergStep H s δ X - idealHeisenbergStep H s δ X =
      (reshapingHeisenbergStep H s δ X - firstOrder) -
        (idealHeisenbergStep H s δ X - firstOrder) := by abel
  rw [htri]
  exact (specNorm_sub_le _ _).trans (by linarith)

/-- **Iterated `r₂`-step Heisenberg reshaping error bound** (`main.tex:471`):
`‖(ℰ_{τ/r₂}†)^{r₂}(X) - exp(i μ_s τ P_s) X exp(-i μ_s τ P_s)‖₂ ≤ 4 ‖H‖₂² τ² ‖X‖₂ / r₂`. -/
theorem specNorm_reshaping_iter_sub_ideal_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) {r₂ : ℕ} (hr₂ : 0 < r₂) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    specNorm ((reshapingHeisenbergStep H s (τ / r₂))^[r₂] X -
        idealHeisenbergStep H s τ X) ≤
      4 * specNorm H ^ 2 * τ ^ 2 * specNorm X / (r₂ : ℝ) := by
  set δ := τ / (r₂ : ℝ) with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hr₂pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr hr₂
  let Heff : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliCoeff H s • pauliOp s
  have hHeff_herm : Heff.IsHermitian := by
    dsimp only [Heff]
    rw [Matrix.IsHermitian, conjTranspose_smul, pauliCoeff_conj_of_isHermitian hH s,
      (pauliOp_isHermitian s).eq]
  have hideal_iter : ∀ k : ℕ, ∀ Y,
      (idealHeisenbergStep H s δ)^[k] Y = idealHeisenbergStep H s (k * δ) Y := by
    intro k
    induction k with
    | zero => intro Y; simp [idealHeisenbergStep]
    | succ m ih =>
      intro Y
      rw [Function.iterate_succ', Function.comp_apply, ih]
      simp only [idealHeisenbergStep, Nat.cast_succ, add_mul, one_mul]
      rw [timeEvol_add (pauliCoeff H s • pauliOp s) ((m : ℝ) * δ) δ,
        add_comm ((m : ℝ) * δ) δ,
        timeEvol_add (-(pauliCoeff H s • pauliOp s)) δ ((m : ℝ) * δ)]
      simp [Matrix.mul_assoc]
  have hideal_norm (t : ℝ) (Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      specNorm (idealHeisenbergStep H s t Y) ≤ specNorm Y := by
    simp only [idealHeisenbergStep]
    have hu1 : specNorm (timeEvol (-Heff) t) = 1 :=
      specNorm_of_unitary (timeEvol_mem_unitaryGroup hHeff_herm.neg t)
    have hu2 : specNorm (timeEvol Heff t) = 1 :=
      specNorm_of_unitary (timeEvol_mem_unitaryGroup hHeff_herm t)
    calc specNorm (timeEvol (-Heff) t * Y * timeEvol Heff t)
        ≤ specNorm (timeEvol (-Heff) t * Y) * specNorm (timeEvol Heff t) := specNorm_mul_le _ _
      _ ≤ (specNorm (timeEvol (-Heff) t) * specNorm Y) * specNorm (timeEvol Heff t) :=
          mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
      _ = specNorm Y := by rw [hu1, hu2, one_mul, mul_one]
  have htele : ∀ k : ℕ,
      specNorm ((reshapingHeisenbergStep H s δ)^[k] X - (idealHeisenbergStep H s δ)^[k] X) ≤
        (k : ℝ) * (4 * δ ^ 2 * specNorm H ^ 2 * specNorm X) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply, Function.comp_apply]
      have hsplit :
          reshapingHeisenbergStep H s δ ((reshapingHeisenbergStep H s δ)^[m] X) -
            idealHeisenbergStep H s δ ((idealHeisenbergStep H s δ)^[m] X) =
          reshapingHeisenbergStep H s δ
              ((reshapingHeisenbergStep H s δ)^[m] X - (idealHeisenbergStep H s δ)^[m] X) +
            (reshapingHeisenbergStep H s δ ((idealHeisenbergStep H s δ)^[m] X) -
              idealHeisenbergStep H s δ ((idealHeisenbergStep H s δ)^[m] X)) := by
        rw [reshapingHeisenbergStep_sub]; abel
      rw [hsplit]
      have hstep1 := specNorm_reshapingHeisenbergStep_le hH s δ
        ((reshapingHeisenbergStep H s δ)^[m] X - (idealHeisenbergStep H s δ)^[m] X)
      have hstep2 := specNorm_reshapingStep_sub_idealStep_le hH hTr hs hδ0
        ((idealHeisenbergStep H s δ)^[m] X)
      have hnorm_m : specNorm ((idealHeisenbergStep H s δ)^[m] X) ≤ specNorm X := by
        rw [hideal_iter]; exact hideal_norm _ X
      have hstep2' :
          specNorm (reshapingHeisenbergStep H s δ ((idealHeisenbergStep H s δ)^[m] X) -
            idealHeisenbergStep H s δ ((idealHeisenbergStep H s δ)^[m] X)) ≤
            4 * δ ^ 2 * specNorm H ^ 2 * specNorm X :=
        hstep2.trans (mul_le_mul_of_nonneg_left hnorm_m (by positivity))
      calc specNorm _
          ≤ specNorm (reshapingHeisenbergStep H s δ _) +
              specNorm (reshapingHeisenbergStep H s δ _ - idealHeisenbergStep H s δ _) :=
            specNorm_add_le _ _
        _ ≤ (m : ℝ) * (4 * δ ^ 2 * specNorm H ^ 2 * specNorm X) +
              (4 * δ ^ 2 * specNorm H ^ 2 * specNorm X) :=
            add_le_add (hstep1.trans ih) hstep2'
        _ = ((m + 1 : ℕ) : ℝ) * (4 * δ ^ 2 * specNorm H ^ 2 * specNorm X) := by
            push_cast; ring
  have hfin := htele r₂
  rw [hideal_iter r₂, show (r₂ : ℝ) * δ = τ by rw [hδ_def]; exact mul_div_cancel₀ _ hr₂pos.ne']
    at hfin
  refine hfin.trans_eq ?_
  rw [hδ_def]
  field_simp [hr₂pos.ne']

/-! ### Concrete observables `Q_s⁺`, `Q_s⁻` and initial `+1`-eigenstate `|φ₀^s⟩` -/

/-- Observable `Q_s⁺ = σ_{qAnti s}` anticommuting with `P_s` (`main.tex:477-483`). -/
noncomputable def obsPlus {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliOp (qAnti hs)

/-- Observable `Q_s⁻ = i P_s Q_s⁺` anticommuting with both `P_s` and `Q_s⁺` (`main.tex:478-484`). -/
noncomputable def obsMinus {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.I • (pauliOp s * pauliOp (qAnti hs))

theorem obsPlus_isHermitian {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    (obsPlus hs).IsHermitian :=
  pauliOp_isHermitian _

theorem obsPlus_mul_self {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    obsPlus hs * obsPlus hs = 1 :=
  pauliOp_mul_self _

theorem obsPlus_anticomm_pauliOp {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    pauliOp s * obsPlus hs = -(obsPlus hs * pauliOp s) := by
  rw [obsPlus, pauliOp_comm_sign s (qAnti hs), pauliSymp_qAnti hs, signVal_true]
  simp

private theorem qAnti_mul_pauliOp_eq_neg {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    pauliOp (qAnti hs) * pauliOp s = -(pauliOp s * pauliOp (qAnti hs)) := by
  have h := obsPlus_anticomm_pauliOp hs
  rw [obsPlus] at h
  have := congrArg Neg.neg h
  simpa using this.symm

theorem obsMinus_isHermitian {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    (obsMinus hs).IsHermitian := by
  rw [Matrix.IsHermitian, obsMinus, conjTranspose_smul, conjTranspose_mul,
    (pauliOp_isHermitian _).eq, (pauliOp_isHermitian _).eq, Complex.star_def, Complex.conj_I,
    qAnti_mul_pauliOp_eq_neg hs, smul_neg, neg_smul, neg_neg]

theorem obsMinus_mul_self {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    obsMinus hs * obsMinus hs = 1 := by
  rw [obsMinus, smul_mul_smul_comm, Complex.I_mul_I]
  calc (-1 : ℂ) • (pauliOp s * pauliOp (qAnti hs) * (pauliOp s * pauliOp (qAnti hs)))
      = (-1 : ℂ) • (pauliOp s * (pauliOp (qAnti hs) * pauliOp s) * pauliOp (qAnti hs)) := by
        simp [Matrix.mul_assoc]
    _ = (-1 : ℂ) • (pauliOp s * (-(pauliOp s * pauliOp (qAnti hs))) * pauliOp (qAnti hs)) := by
        rw [qAnti_mul_pauliOp_eq_neg hs]
    _ = (pauliOp s * pauliOp s) * (pauliOp (qAnti hs) * pauliOp (qAnti hs)) := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [pauliOp_mul_self, pauliOp_mul_self, mul_one]

theorem obsPlus_specNorm {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    specNorm (obsPlus hs) = 1 :=
  specNorm_of_unitary (by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (obsPlus_isHermitian hs).eq,
      obsPlus_mul_self hs])

theorem obsMinus_specNorm {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    specNorm (obsMinus hs) = 1 :=
  specNorm_of_unitary (by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (obsMinus_isHermitian hs).eq,
      obsMinus_mul_self hs])

theorem obsPlus_anticomm_obsMinus {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    obsPlus hs * obsMinus hs = -(obsMinus hs * obsPlus hs) := by
  rw [obsMinus, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  change pauliOp (qAnti hs) * (pauliOp s * pauliOp (qAnti hs)) =
    -(pauliOp s * pauliOp (qAnti hs) * pauliOp (qAnti hs))
  rw [← Matrix.mul_assoc, qAnti_mul_pauliOp_eq_neg hs, Matrix.neg_mul]

/-- Explicit unit `+1`-eigenstate `|φ₀^s⟩` of `obsPlus hs` (`main.tex:472`). -/
noncomputable def initState {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  let j := (exists_nontrivial_coord hs).choose
  if s.2 j then
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (0 : Fin n → Bool) + ket (Function.update (0 : Fin n → Bool) j true))
  else
    ket (0 : Fin n → Bool)

theorem norm_initState {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    ‖initState hs‖ = 1 := by
  unfold initState
  dsimp only
  set j := (exists_nontrivial_coord hs).choose
  split_ifs
  · have hne : (0 : Fin n → Bool) ≠ Function.update (0 : Fin n → Bool) j true := by
      intro heq
      have h := congrFun heq j
      simp [Function.update_self] at h
    have hnorm_sum :
        ‖ket (0 : Fin n → Bool) + ket (Function.update (0 : Fin n → Bool) j true)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hpt (v : Fin n → Bool) :
          ‖(ket (0 : Fin n → Bool) +
              ket (Function.update (0 : Fin n → Bool) j true)).ofLp v‖ ^ 2 =
            (if v = 0 then (1 : ℝ) else 0) +
              (if v = Function.update (0 : Fin n → Bool) j true then (1 : ℝ) else 0) := by
        simp only [WithLp.ofLp_add, Pi.add_apply, ket_apply]
        by_cases hv0 : v = 0
        · subst hv0; simp [hne]
        · by_cases hv1 : v = Function.update (0 : Fin n → Bool) j true
          · subst hv1; simp [Ne.symm hne]
          · simp [hv0, hv1]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hns : ‖ket (0 : Fin n → Bool) +
        ket (Function.update (0 : Fin n → Bool) j true)‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sum]
    rw [hns, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
  · exact Cslib.Quantum.norm_ket 0

theorem obsPlus_mul_initState {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) (initState hs) = initState hs := by
  unfold obsPlus qAnti initState
  dsimp only
  set j := (exists_nontrivial_coord hs).choose
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM]
  ext y
  split_ifs with hsb
  · have hop : pauliOp (singlePauliIdx j (singleAntiPair (s.1 j) (s.2 j)).1
        (singleAntiPair (s.1 j) (s.2 j)).2) = pauliXPow (Function.update 0 j true) := by
      have hp : singleAntiPair (s.1 j) (s.2 j) = (true, false) := by
        simp [singleAntiPair, hsb]
      rw [hp, singlePauliIdx, pauliOp_eq_smul_pauliString, pauliString]
      have hz : Function.update (0 : Fin n → Bool) j false = 0 := by
        funext k; by_cases hk : k = j
        · subst hk; simp [Function.update_self]; rfl
        · simp [hk]
      rw [hz, pauliZPow_zero, mul_one, pauliPhase_eq, pauliWeight_zero_right]
      simp
    rw [hop]
    simp only [mulVec, dotProduct, pauliXPow_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single (y + Function.update (0 : Fin n → Bool) j true)
      (fun w _ hw ↦ by simp [hw]) (by simp)]
    simp only [↓reduceIte, one_mul]
    congr 1
    have hiff1 : (y + Function.update (0 : Fin n → Bool) j true = 0) ↔
        (y = Function.update (0 : Fin n → Bool) j true) := by
      constructor
      · intro h
        have := congrArg (· + Function.update (0 : Fin n → Bool) j true) h
        simpa [add_assoc, Cslib.BitString.add_self] using this
      · rintro rfl; exact Cslib.BitString.add_self _
    have hiff2 :
        (y + Function.update (0 : Fin n → Bool) j true =
          Function.update (0 : Fin n → Bool) j true) ↔ (y = 0) := by
      constructor
      · intro h
        have := congrArg (· + Function.update (0 : Fin n → Bool) j true) h
        simpa [add_assoc, Cslib.BitString.add_self] using this
      · rintro rfl; simp
    simp only [hiff1, hiff2, add_comm]
  · have hop : pauliOp (singlePauliIdx j (singleAntiPair (s.1 j) (s.2 j)).1
        (singleAntiPair (s.1 j) (s.2 j)).2) = pauliZPow (Function.update 0 j true) := by
      have hp : singleAntiPair (s.1 j) (s.2 j) = (false, true) := by
        simp [singleAntiPair, hsb]
      rw [hp, singlePauliIdx, pauliOp_eq_smul_pauliString, pauliString]
      have hx : Function.update (0 : Fin n → Bool) j false = 0 := by
        funext k; by_cases hk : k = j
        · subst hk; simp [Function.update_self]; rfl
        · simp [hk]
      rw [hx, pauliXPow_zero, one_mul, pauliPhase_eq, pauliWeight_zero_left]
      simp
    rw [hop]
    simp only [mulVec, dotProduct, pauliZPow_apply, ket_apply]
    rw [Finset.sum_eq_single y (fun w _ hw ↦ by simp [Ne.symm hw]) (by simp)]
    simp only [↓reduceIte]
    by_cases hy : y = 0
    · subst hy
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      simp [h0]
    · simp [hy]

private theorem inner_initState_obsMinus {n : ℕ} {s : PauliIdx n} (hs : s ≠ 0) :
    inner ℂ (initState hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs) (initState hs)) = 0 := by
  have h1 : inner ℂ (initState hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs) (initState hs)) =
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) (initState hs))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) (initState hs))) := by
    rw [obsPlus_mul_initState hs]
  have hadj : ∀ v w : EuclideanSpace ℂ (Fin n → Bool),
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) v) w =
        inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) w) := by
    intro v w
    have hlin (u : EuclideanSpace ℂ (Fin n → Bool)) :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) u = (obsPlus hs).toEuclideanLin u :=
      congrArg (fun f : _ →ₗ[ℂ] _ ↦ f u) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)
    rw [hlin v, hlin w]
    have h := LinearMap.adjoint_inner_right (A := (obsPlus hs).toEuclideanLin) v w
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (obsPlus_isHermitian hs).eq] at h
    exact h.symm
  rw [hadj] at h1
  have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsPlus hs) (initState hs))) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs) (initState hs)) := by
    have hmat : obsPlus hs * obsMinus hs * obsPlus hs = -obsMinus hs := by
      rw [obsPlus_anticomm_obsMinus hs, Matrix.neg_mul, Matrix.mul_assoc, obsPlus_mul_self,
        mul_one]
    have := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M (initState hs)) hmat
    simpa [map_mul, map_neg] using this
  rw [hcomp, inner_neg_right] at h1
  have h2 : (2 : ℂ) * inner ℂ (initState hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (obsMinus hs) (initState hs)) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact ideal expectation value of `Q_s⁺` on `|φ₀^s⟩` evolved under `μ_s P_s`
(`main.tex:486`): `⟨Q_s⁺⟩ = cos(2 μ_s τ)`. -/
theorem ideal_expect_obsPlus {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (τ : ℝ) :
    (inner ℂ (initState hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (idealHeisenbergStep H s τ (obsPlus hs))
        (initState hs))).re = Real.cos (2 * (pauliCoeff H s).re * τ) := by
  set μ := (pauliCoeff H s).re with hμ_def
  have hcoeff : pauliCoeff H s = (μ : ℂ) := pauliCoeff_eq_ofReal_re_of_isHermitian hH s
  have hconj : idealHeisenbergStep H s τ (obsPlus hs) =
      (Real.cos (2 * μ * τ) : ℂ) • obsPlus hs + (Real.sin (2 * μ * τ) : ℂ) • obsMinus hs := by
    simp only [idealHeisenbergStep, hcoeff]
    have h1 : timeEvol (-((μ : ℂ) • pauliOp s)) τ =
        timeEvol (((-(μ * τ) : ℝ) : ℂ) • pauliOp s) 1 := by
      rw [timeEvol_eq_exp, timeEvol_eq_exp, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 2; push_cast; ring
    have h2 : timeEvol ((μ : ℂ) • pauliOp s) τ =
        timeEvol (((μ * τ : ℝ) : ℂ) • pauliOp s) 1 := by
      rw [timeEvol_eq_exp, timeEvol_eq_exp, smul_smul, smul_smul]
      congr 2; push_cast; ring
    rw [h1, h2, timeEvol_smul_pauliOp, timeEvol_smul_pauliOp]
    have hP2 := pauliOp_mul_self s
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hQP : pauliOp (qAnti hs) * pauliOp s = -(pauliOp s * pauliOp (qAnti hs)) :=
      qAnti_mul_pauliOp_eq_neg hs
    have hPQP : pauliOp s * pauliOp (qAnti hs) * pauliOp s = -pauliOp (qAnti hs) := by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_neg, ← Matrix.mul_assoc, hP2, one_mul]
    have hcos2 : Real.cos (2 * μ * τ) = Real.cos (μ * τ) ^ 2 - Real.sin (μ * τ) ^ 2 := by
      rw [show 2 * μ * τ = 2 * (μ * τ) by ring, Real.cos_two_mul']
    have hsin2 : Real.sin (2 * μ * τ) = 2 * Real.sin (μ * τ) * Real.cos (μ * τ) := by
      rw [show 2 * μ * τ = 2 * (μ * τ) by ring, Real.sin_two_mul]
    rw [Real.cos_neg, Real.sin_neg, hcos2, hsin2, obsMinus, obsPlus]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      hPQP, hQP, smul_neg, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    linear_combination
      ((Real.sin (μ * τ) : ℂ) ^ 2 * pauliOp (qAnti hs) i j) * hI2
  rw [hconj, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, inner_add_right,
    inner_smul_right, inner_smul_right, obsPlus_mul_initState hs]
  have hself : inner ℂ (initState hs) (initState hs) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_initState hs]; simp
  rw [hself, inner_initState_obsMinus hs]
  simp only [mul_one, mul_zero, add_zero, Complex.ofReal_re]

/-- Exact ideal expectation value of `Q_s⁻` on `|φ₀^s⟩` evolved under `μ_s P_s`
(`main.tex:486`): `⟨Q_s⁻⟩ = -sin(2 μ_s τ)`. -/
theorem ideal_expect_obsMinus {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (τ : ℝ) :
    (inner ℂ (initState hs)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (idealHeisenbergStep H s τ (obsMinus hs))
        (initState hs))).re = -Real.sin (2 * (pauliCoeff H s).re * τ) := by
  set μ := (pauliCoeff H s).re with hμ_def
  have hcoeff : pauliCoeff H s = (μ : ℂ) := pauliCoeff_eq_ofReal_re_of_isHermitian hH s
  have hconj : idealHeisenbergStep H s τ (obsMinus hs) =
      (Real.cos (2 * μ * τ) : ℂ) • obsMinus hs - (Real.sin (2 * μ * τ) : ℂ) • obsPlus hs := by
    simp only [idealHeisenbergStep, hcoeff]
    have h1 : timeEvol (-((μ : ℂ) • pauliOp s)) τ =
        timeEvol (((-(μ * τ) : ℝ) : ℂ) • pauliOp s) 1 := by
      rw [timeEvol_eq_exp, timeEvol_eq_exp, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 2; push_cast; ring
    have h2 : timeEvol ((μ : ℂ) • pauliOp s) τ =
        timeEvol (((μ * τ : ℝ) : ℂ) • pauliOp s) 1 := by
      rw [timeEvol_eq_exp, timeEvol_eq_exp, smul_smul, smul_smul]
      congr 2; push_cast; ring
    rw [h1, h2, timeEvol_smul_pauliOp, timeEvol_smul_pauliOp]
    have hP2 := pauliOp_mul_self s
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hPm : pauliOp s * obsMinus hs = Complex.I • obsPlus hs := by
      rw [obsMinus, obsPlus, Matrix.mul_smul, ← Matrix.mul_assoc, hP2, one_mul]
    have hmP : obsMinus hs * pauliOp s = (-Complex.I) • obsPlus hs := by
      rw [obsMinus, obsPlus, Matrix.smul_mul, Matrix.mul_assoc, qAnti_mul_pauliOp_eq_neg hs,
        Matrix.mul_neg, ← Matrix.mul_assoc, hP2, one_mul, smul_neg, neg_smul]
    have hQP_m : obsPlus hs * pauliOp s = Complex.I • obsMinus hs := by
      rw [obsPlus, obsMinus, smul_smul, hI2, neg_one_smul, qAnti_mul_pauliOp_eq_neg hs]
    have hcos2 : Real.cos (2 * μ * τ) = Real.cos (μ * τ) ^ 2 - Real.sin (μ * τ) ^ 2 := by
      rw [show 2 * μ * τ = 2 * (μ * τ) by ring, Real.cos_two_mul']
    have hsin2 : Real.sin (2 * μ * τ) = 2 * Real.sin (μ * τ) * Real.cos (μ * τ) := by
      rw [show 2 * μ * τ = 2 * (μ * τ) by ring, Real.sin_two_mul]
    rw [Real.cos_neg, Real.sin_neg, hcos2, hsin2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      hPm, hmP, hQP_m, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    linear_combination
      (((1 - Complex.I ^ 2) * (Real.sin (μ * τ) : ℂ) ^ 2 * obsMinus hs i j +
        2 * (Real.sin (μ * τ) : ℂ) * (Real.cos (μ * τ) : ℂ) * obsPlus hs i j)) * hI2
  rw [hconj, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, inner_sub_right,
    inner_smul_right, inner_smul_right, obsPlus_mul_initState hs]
  have hself : inner ℂ (initState hs) (initState hs) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_initState hs]; simp
  rw [hself, inner_initState_obsMinus hs]
  simp only [mul_one, mul_zero, zero_sub, Complex.neg_re, Complex.ofReal_re]

end Papers.arxiv_2509_07937
