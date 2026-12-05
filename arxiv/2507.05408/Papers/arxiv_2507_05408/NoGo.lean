module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barizien, Hugo Jacinto, Nicolas
   Sangouard, "Accessible Quantum Gates on Classical Stabilizer Codes", arXiv:2507.05408,
   https://arxiv.org/abs/2507.05408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05408.Encoding

/-!
# No-Go Theorems for Classical and Biased-Noise Stabilizer Codes

This module proves **Theorem 1** (`\label{lem:gateproperties}`, `main.tex` lines 196–207) and all
associated extensions from Barizien, Jacinto, and Sangouard (*Accessible Quantum Gates on Classical
Stabilizer Codes*, `arXiv:2507.05408`):

* Core support-bound theorem (`main.tex` lines 118–133): if `U Z^(j) Uᴴ` has support `< d` in
  every codeblock, then `U_L Z_L^(j) U_Lᴴ` is a real linear combination of `Z_{L, α}`.
* **Theorem 1** (`noGo_classicalStabilizerCode` and canonical specialization
  `noGo_classicalStabilizerCode_canonical`): if `∃ j`, `U_L Z_L^(j) U_Lᴴ` is not a real linear
  combination of `Z_{L, α}`, then `U_L` cannot be implemented by `h` layers of $r$-transversal
  gates with `c^(h-1) * r^h < d`, nor by `h` consecutive gates of per-block support `≤ r` with
  `h * r < d`.
* Heterogeneous codeblocks and code-switching (`noGo_hetero_codeSwitching`, `main.tex` lines
  131–132).
* Direct support-of-`U` consecutive-gate no-go theorem (`noGo_consecutiveCircuit_direct`,
  `main.tex` line 210).
* Phase-flip (`Z`-error) classical stabilizer code dual (`noGo_phaseFlipStabilizerCode`,
  `main.tex` line 214).
* Biased-noise quantum CSS stabilizer code extension (`noGo_biasedCSSCode`, `main.tex` lines
  218–219): bounds `d_Z * c^(h-1) * r^h < d_X` and `(d_Z - 1) + h * r < d_X`.
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding TauCeti
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2507_05408

/-! ### 1. Logical Pauli `Z` / `X` operators and general anticommutation vanishing -/

section GeneralLogical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Logical operator `Z_{L, α} = Sᴴ Z_α S` induced by a physical `Z`-string `α : ι → ZMod 2`
(`main.tex` line 94, with the consistent isometry orientation `S : E → C`). -/
def logicalPauliZ {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (α : ι → ZMod 2) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  S.matᴴ * (PauliOp.pauliZ α).toMatrix * S.mat

/-- Logical operator `Z_L^(j) = Sᴴ Z^(j) S` induced by a single physical Pauli `Z` on qubit `j`
(`main.tex` lines 99, 118, 202). -/
def logicalSingleZ {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (j : ι) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  S.matᴴ * (singlePauliZ j).toMatrix * S.mat

/-- Logical operator `X_{L, α} = Sᴴ X_α S` induced by a physical `X`-string `α : ι → ZMod 2`
(used for the phase-flip dual, `main.tex` line 214). -/
def logicalPauliX {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (α : ι → ZMod 2) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  S.matᴴ * (PauliOp.pauliX α).toMatrix * S.mat

/-- Logical operator `X_L^(j) = Sᴴ X^(j) S` induced by a single physical Pauli `X` on qubit `j`. -/
def logicalSingleX {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (j : ι) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  S.matᴴ * (singlePauliX j).toMatrix * S.mat

theorem logicalSingleZ_eq_logicalPauliZ {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (j : ι) : logicalSingleZ S j = logicalPauliZ S (Pi.single j 1) := by
  have h : singlePauliZ j = PauliOp.pauliZ (Pi.single j 1) := by ext <;> simp
  rw [logicalSingleZ, logicalPauliZ, h]

theorem logicalSingleX_eq_logicalPauliX {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (j : ι) : logicalSingleX S j = logicalPauliX S (Pi.single j 1) := by
  have h : singlePauliX j = PauliOp.pauliX (Pi.single j 1) := by ext <;> simp
  rw [logicalSingleX, logicalPauliX, h]

theorem logicalPauliZ_eq_logicalOp {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (α : ι → ZMod 2) : logicalPauliZ S α = logicalOp S (PauliOp.pauliZ α).toMatrix := by
  rw [logicalPauliZ, logicalOp_eq]

theorem logicalSingleZ_eq_logicalOp {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (j : ι) : logicalSingleZ S j = logicalOp S (singlePauliZ j).toMatrix := by
  rw [logicalSingleZ, logicalOp_eq]

omit [Fintype κ] [DecidableEq κ] in
/-- For any stabilizer code `C`, if `Q : PauliOp ι` anticommutes with some stabilizer element
`P ∈ C.stabilizer`, then `codeProj C * Q.toMatrix * codeProj C = 0`. -/
theorem codeProj_mul_pauli_mul_codeProj_eq_zero_of_anticomm {C : StabilizerCode ι}
    {P Q : PauliOp ι} (hP : P ∈ C.stabilizer)
    (hanti : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1) :
    codeProj C * Q.toMatrix * codeProj C = 0 := by
  have hPQ : P * Q = PauliOp.negOne * (Q * P) := by
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.xVec_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
        add_zero]
      have hsymp : (∑ i : ι, P.zVec i * Q.xVec i) = (∑ i : ι, Q.zVec i * P.xVec i) + 1 := by
        have h1 : (∑ i : ι, P.zVec i * Q.xVec i) + (∑ i : ι, Q.zVec i * P.xVec i) = 1 := by
          rw [← Finset.sum_add_distrib]
          simpa only [PauliOp.symplecticInner_def, PauliOp.symplecticVec_apply, add_comm,
            mul_comm] using hanti
        have h2 := congrArg (· + ∑ i : ι, Q.zVec i * P.xVec i) h1
        have hself : ∀ a : ZMod 2, a + a = 0 := by decide
        have hcancel : (∑ i : ι, P.zVec i * Q.xVec i) + (∑ i : ι, Q.zVec i * P.xVec i) +
            (∑ i : ι, Q.zVec i * P.xVec i) = ∑ i : ι, P.zVec i * Q.xVec i := by
          rw [add_assoc, hself, add_zero]
        rw [hcancel, add_comm] at h2
        exact h2
      rw [hsymp]
      have hadd2 : ∀ a : ZMod 2, 2 * ((a + 1).val : ZMod 4) = 2 + 2 * (a.val : ZMod 4) := by
        decide
      rw [hadd2]
      ring
    · simp only [PauliOp.xVec_mul, PauliOp.xVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add,
        add_comm]
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add,
        add_comm]
  have hmat : P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
    calc P.toMatrix * Q.toMatrix
        = (P * Q).toMatrix := (PauliOp.toMatrix_mul P Q).symm
      _ = (PauliOp.negOne * (Q * P)).toMatrix := by rw [hPQ]
      _ = -(Q.toMatrix * P.toMatrix) := by
            rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, PauliOp.toMatrix_mul,
              Matrix.neg_mul, Matrix.one_mul]
  set M := codeProj C * Q.toMatrix * codeProj C
  have hneg : M = -M := by
    calc M = (codeProj C * P.toMatrix) * Q.toMatrix * codeProj C := by rw [codeProj_mul_pauli hP]
      _ = codeProj C * (P.toMatrix * Q.toMatrix) * codeProj C := by simp only [Matrix.mul_assoc]
      _ = -(codeProj C * Q.toMatrix * (P.toMatrix * codeProj C)) := by
            rw [hmat, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -M := by rw [pauli_mul_codeProj hP]
  ext u v
  have huv := congrFun₂ hneg u v
  simp only [Matrix.neg_apply] at huv
  simp only [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * huv

/-- If `Q : PauliOp ι` anticommutes with some stabilizer `P ∈ C.stabilizer`, then
`Sᴴ Q S = 0` for every encoding isometry `S` of `C`. -/
theorem pauli_sandwich_eq_zero_of_anticomm {C : StabilizerCode ι}
    (S : EncodingIsometry (κ := κ) C) {P Q : PauliOp ι} (hP : P ∈ C.stabilizer)
    (hanti : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1) :
    S.matᴴ * Q.toMatrix * S.mat = 0 := by
  have hS_left : S.matᴴ * codeProj C = S.matᴴ := by
    rw [← S.proj, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]
  have hS_right : codeProj C * S.mat = S.mat := by
    rw [← S.proj, Matrix.mul_assoc, S.isometry, Matrix.mul_one]
  calc S.matᴴ * Q.toMatrix * S.mat
      = (S.matᴴ * codeProj C) * Q.toMatrix * (codeProj C * S.mat) := by rw [hS_left, hS_right]
    _ = S.matᴴ * (codeProj C * Q.toMatrix * codeProj C) * S.mat := by simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [codeProj_mul_pauli_mul_codeProj_eq_zero_of_anticomm hP hanti,
            Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma hermPauli_eq_pauliZ_of_fst_eq_zero (f : ι → ZMod 2 × ZMod 2)
    (hx : ∀ q, (f q).1 = 0) :
    hermPauli f = PauliOp.pauliZ (fun q ↦ (f q).2) := by
  ext q
  · rw [phase_hermPauli, PauliOp.phase_pauliZ]
    simp [hx]
  · rw [xVec_hermPauli, PauliOp.xVec_pauliZ, hx q]; rfl
  · rw [zVec_hermPauli, PauliOp.zVec_pauliZ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma hermPauli_eq_pauliX_of_snd_eq_zero (f : ι → ZMod 2 × ZMod 2)
    (hz : ∀ q, (f q).2 = 0) :
    hermPauli f = PauliOp.pauliX (fun q ↦ (f q).1) := by
  ext q
  · rw [phase_hermPauli, PauliOp.phase_pauliX]
    simp [hz]
  · rw [xVec_hermPauli, PauliOp.xVec_pauliX]
  · rw [zVec_hermPauli, PauliOp.zVec_pauliX, hz q]; rfl

omit [Fintype κ] [DecidableEq κ] in
private lemma isHermitian_conj_of_isHermitian {U A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) : (U * A * Uᴴ).IsHermitian := by
  change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

end GeneralLogical

/-! ### 2. Support-bound theorem and Theorem 1 for classical bit-flip stabilizer codes -/

section ClassicalNoGo

/-- Core support-bound theorem for heterogeneous classical codeblocks (`main.tex` lines 118–132):
if `K` is Hermitian and its support in every codeblock `m` is `< d_m`, then `Sᴴ K S` is a real
linear combination of `logicalPauliZ S α`. -/
theorem sandwich_hermitian_eq_realSpan_logicalPauliZ_hetero {β κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {ι : β → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    {L : ∀ m : β, LinearCode (ZMod 2) (ι m)}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (heteroClassicalCode L)))
    {K : Matrix ((Σ m : β, ι m) → ZMod 2) ((Σ m : β, ι m) → ZMod 2) ℂ}
    (hKherm : K.IsHermitian)
    (hsupp : ∀ m : β, (opSupport K ∩ blockFinset Sigma.fst m).card <
      Set.hammingMinDist (L m : Set (ι m → ZMod 2))) :
    ∃ b : ((Σ m : β, ι m) → ZMod 2) → ℝ,
      S.matᴴ * K * S.mat = ∑ α, (b α : ℂ) • logicalPauliZ S α := by
  refine ⟨fun α ↦ (pauliCoeff K (fun q ↦ (0, α q))).re, ?_⟩
  conv_lhs => rw [eq_sum_pauliCoeff K]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  let pureZ : ((Σ m : β, ι m) → ZMod 2) → ((Σ m : β, ι m) → ZMod 2 × ZMod 2) :=
    fun α q ↦ (0, α q)
  have hpureZ_inj : Function.Injective pureZ := by
    intro α₁ α₂ h; funext q; exact congrArg Prod.snd (congrFun h q)
  have hzero : ∀ f : (Σ m : β, ι m) → ZMod 2 × ZMod 2,
      f ∉ Finset.univ.image pureZ →
        pauliCoeff K f • (S.matᴴ * hermPauliMat f * S.mat) = 0 := by
    intro f hfnot
    by_cases hcf : pauliCoeff K f = 0
    · rw [hcf, zero_smul]
    · have hx0 : (hermPauli f).xVec ≠ 0 := by
        intro hx
        apply hfnot
        refine Finset.mem_image.mpr ⟨fun q ↦ (f q).2, mem_univ _, ?_⟩
        funext q
        have hxq := congrFun hx q
        rw [xVec_hermPauli, Pi.zero_apply] at hxq
        exact Prod.ext hxq.symm rfl
      have hfsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Sigma.fst m).card <
          Set.hammingMinDist (L m : Set (ι m → ZMod 2)) := fun m ↦ by
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (hsupp m)
        exact Finset.inter_subset_inter_right (hermPauli_support_subset_opSupport hcf)
      rw [hermPauliMat_eq, pauli_sandwich_eq_zero_of_hetero_block_support_lt S hx0 hfsupp,
        smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pureZ))
    (fun f _ hf ↦ hzero f hf)]
  rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hpureZ_inj h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [pauliCoeff_eq_ofReal_re hKherm, Complex.ofReal_re, hermPauliMat_eq,
    hermPauli_eq_pauliZ_of_fst_eq_zero (pureZ α) (fun _ ↦ rfl), logicalPauliZ]

/-- Core support-bound theorem for `c` identical classical codeblocks (`main.tex` lines 118–124):
if `K` is Hermitian and its support in every codeblock `m` is `< d`, then `Sᴴ K S` is a real
linear combination of `logicalPauliZ S α`. -/
theorem sandwich_hermitian_eq_realSpan_logicalPauliZ_block {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (blockClassicalCode β L)))
    {K : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hKherm : K.IsHermitian)
    (hsupp : ∀ m : β, (opSupport K ∩ blockFinset Prod.fst m).card <
      Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    ∃ b : (β × ι → ZMod 2) → ℝ,
      S.matᴴ * K * S.mat = ∑ α, (b α : ℂ) • logicalPauliZ S α := by
  refine ⟨fun α ↦ (pauliCoeff K (fun q ↦ (0, α q))).re, ?_⟩
  conv_lhs => rw [eq_sum_pauliCoeff K]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  let pureZ : (β × ι → ZMod 2) → (β × ι → ZMod 2 × ZMod 2) := fun α q ↦ (0, α q)
  have hpureZ_inj : Function.Injective pureZ := by
    intro α₁ α₂ h; funext q; exact congrArg Prod.snd (congrFun h q)
  have hzero : ∀ f : β × ι → ZMod 2 × ZMod 2,
      f ∉ Finset.univ.image pureZ →
        pauliCoeff K f • (S.matᴴ * hermPauliMat f * S.mat) = 0 := by
    intro f hfnot
    by_cases hcf : pauliCoeff K f = 0
    · rw [hcf, zero_smul]
    · have hx0 : (hermPauli f).xVec ≠ 0 := by
        intro hx
        apply hfnot
        refine Finset.mem_image.mpr ⟨fun q ↦ (f q).2, mem_univ _, ?_⟩
        funext q
        have hxq := congrFun hx q
        rw [xVec_hermPauli, Pi.zero_apply] at hxq
        exact Prod.ext hxq.symm rfl
      have hfsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Prod.fst m).card <
          Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦ by
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (hsupp m)
        exact Finset.inter_subset_inter_right (hermPauli_support_subset_opSupport hcf)
      rw [hermPauliMat_eq, pauli_sandwich_eq_zero_of_block_support_lt S hx0 hfsupp, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pureZ))
    (fun f _ hf ↦ hzero f hf)]
  rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hpureZ_inj h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [pauliCoeff_eq_ofReal_re hKherm, Complex.ofReal_re, hermPauliMat_eq,
    hermPauli_eq_pauliZ_of_fst_eq_zero (pureZ α) (fun _ ↦ rfl), logicalPauliZ]

/-- Complex-coefficient support-bound theorem for arbitrary (not necessarily Hermitian) operators
`U` (`main.tex` line 210): if `opSupport U` has size `< d` in every codeblock, then `Sᴴ U S` is
a complex linear combination of `logicalPauliZ S α`. -/
theorem sandwich_eq_complexSpan_logicalPauliZ_block {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (blockClassicalCode β L)))
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hsupp : ∀ m : β, (opSupport U ∩ blockFinset Prod.fst m).card <
      Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    ∃ c : (β × ι → ZMod 2) → ℂ,
      S.matᴴ * U * S.mat = ∑ α, c α • logicalPauliZ S α := by
  refine ⟨fun α ↦ pauliCoeff U (fun q ↦ (0, α q)), ?_⟩
  conv_lhs => rw [eq_sum_pauliCoeff U]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  let pureZ : (β × ι → ZMod 2) → (β × ι → ZMod 2 × ZMod 2) := fun α q ↦ (0, α q)
  have hpureZ_inj : Function.Injective pureZ := by
    intro α₁ α₂ h; funext q; exact congrArg Prod.snd (congrFun h q)
  have hzero : ∀ f : β × ι → ZMod 2 × ZMod 2,
      f ∉ Finset.univ.image pureZ →
        pauliCoeff U f • (S.matᴴ * hermPauliMat f * S.mat) = 0 := by
    intro f hfnot
    by_cases hcf : pauliCoeff U f = 0
    · rw [hcf, zero_smul]
    · have hx0 : (hermPauli f).xVec ≠ 0 := by
        intro hx
        apply hfnot
        refine Finset.mem_image.mpr ⟨fun q ↦ (f q).2, mem_univ _, ?_⟩
        funext q
        have hxq := congrFun hx q
        rw [xVec_hermPauli, Pi.zero_apply] at hxq
        exact Prod.ext hxq.symm rfl
      have hfsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Prod.fst m).card <
          Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦ by
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (hsupp m)
        exact Finset.inter_subset_inter_right (hermPauli_support_subset_opSupport hcf)
      rw [hermPauliMat_eq, pauli_sandwich_eq_zero_of_block_support_lt S hx0 hfsupp, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pureZ))
    (fun f _ hf ↦ hzero f hf)]
  rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hpureZ_inj h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hermPauliMat_eq, hermPauli_eq_pauliZ_of_fst_eq_zero (pureZ α) (fun _ ↦ rfl), logicalPauliZ]

/-- **Theorem 1** (`\label{lem:gateproperties}`, `main.tex` lines 196–207):
Consider `c = Fintype.card β` codeblocks of a classical bit-flip stabilizer code `L` with distance
`d = Set.hammingMinDist (L : Set (ι → ZMod 2))` and an encoding isometry `S : E → C`. If a logical
operator `U_L` satisfies `∃ j, U_L Z_L^(j) U_Lᴴ ≠ ∑ α, b_α Z_{L, α}` for all real families `b`,
then for every physical implementation `U` of `U_L`:
1. `U` cannot be a circuit of `h` layers of $r$-transversal operations with `c^(h-1) * r^h < d`.
2. `U` cannot be a circuit of `h` consecutive gates (each acting on at most `r` qubits per
   codeblock) with `h * r < d`. -/
theorem noGo_classicalStabilizerCode {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (blockClassicalCode β L)))
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hnot : ∃ j : β × ι, ¬ ∃ b : (β × ι → ZMod 2) → ℝ,
      U_L * logicalSingleZ S j * U_Lᴴ = ∑ α, (b α : ℂ) • logicalPauliZ S α)
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp S U = U_L) :
    (∀ h r : ℕ, (Fintype.card β) ^ (h - 1) * r ^ h < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst h r U) ∧
    (∀ h r : ℕ, h * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst h r U) := by
  obtain ⟨j, hj⟩ := hnot
  have hsingle_mem : ∃ b : (β × ι → ZMod 2) → ℝ,
      logicalSingleZ S j = ∑ α, (b α : ℂ) • logicalPauliZ S α := by
    refine ⟨fun α ↦ if α = Pi.single j 1 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single (Pi.single j 1)]
    · simp [logicalSingleZ_eq_logicalPauliZ]
    · intro α _ hne; simp [hne]
    · intro hmem; exact (hmem (mem_univ _)).elim
  constructor
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (singlePauliZ j).toMatrix * Uᴴ) * S.mat =
        U_L * logicalSingleZ S j * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalSingleZ]
    have hKherm : (U * (singlePauliZ j).toMatrix * Uᴴ).IsHermitian :=
      isHermitian_conj_of_isHermitian (singlePauliZ_toMatrix_isHermitian j)
    have hsupp : ∀ m : β,
        (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
          Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦
      lt_of_le_of_lt (card_opSupport_conj_transversalCircuit_le hcirc j m) hlt
    obtain ⟨b, hb⟩ := sandwich_hermitian_eq_realSpan_logicalPauliZ_block S hKherm hsupp
    exact hj ⟨b, hK_eq.symm.trans hb⟩
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (singlePauliZ j).toMatrix * Uᴴ) * S.mat =
        U_L * logicalSingleZ S j * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalSingleZ]
    have hAblock : opSupport (singlePauliZ j).toMatrix ⊆ blockFinset Prod.fst j.1 := by
      rw [opSupport_pauliOp, singlePauliZ_support]
      intro q hq; rw [mem_singleton.mp hq, mem_blockFinset_iff]
    have hAcard : (opSupport (singlePauliZ j).toMatrix).card ≤ 1 := by
      rw [opSupport_pauliOp, singlePauliZ_support, Finset.card_singleton]
    rcases eq_self_or_card_opSupport_conj_consecutiveCircuit_le hcirc hAblock hAcard le_rfl with
      hcomm | hbound
    · rw [hcomm] at hK_eq
      rw [← logicalSingleZ] at hK_eq
      exact hj (by rwa [← hK_eq])
    · have hKherm : (U * (singlePauliZ j).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian (singlePauliZ_toMatrix_isHermitian j)
      have hsupp : ∀ m : β,
          (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
            Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦
        lt_of_le_of_lt (by simpa only [Nat.sub_self, zero_add] using hbound m) hlt
      obtain ⟨b, hb⟩ := sandwich_hermitian_eq_realSpan_logicalPauliZ_block S hKherm hsupp
      exact hj ⟨b, hK_eq.symm.trans hb⟩

/-- Product information set `univ ×ˢ s` for `c` identical codeblocks `blockClassicalCode β L`. -/
theorem blockInformationSet {β ι : Type*} [Fintype β]
    {L : LinearCode (ZMod 2) ι} {s : Finset ι} (h : IsInformationSet L (s : Set ι)) :
    IsInformationSet (blockClassicalCode β L) (((Finset.univ : Finset β) ×ˢ s : Finset (β × ι)) :
      Set (β × ι)) := by
  rw [TauCeti.isInformationSet_iff_existsUnique]
  intro y
  have hblk : ∀ m : β, ∃! x : L, ∀ i : (s : Set ι), (x : ι → ZMod 2) i.1 =
      y ⟨(m, i.1), by simp [i.2]⟩ := fun m ↦
    (TauCeti.isInformationSet_iff_existsUnique L (s : Set ι)).mp h
      (fun i ↦ y ⟨(m, i.1), by simp [i.2]⟩)
  choose x hx huniq using hblk
  refine ⟨⟨fun p ↦ (x p.1 : ι → ZMod 2) p.2,
    mem_blockClassicalCode_iff.mpr fun m ↦ (x m).2⟩, ?_, ?_⟩
  · rintro ⟨⟨m, i⟩, hmi⟩
    have hi : i ∈ (s : Set ι) := by simpa using hmi
    exact hx m ⟨i, hi⟩
  · intro z hz
    apply Subtype.ext
    funext ⟨m, i⟩
    have hzm_mem : (fun q ↦ (z : β × ι → ZMod 2) (m, q)) ∈ L :=
      mem_blockClassicalCode_iff.mp z.2 m
    have hzm : (⟨fun q ↦ (z : β × ι → ZMod 2) (m, q), hzm_mem⟩ : L) = x m :=
      huniq m ⟨fun q ↦ (z : β × ι → ZMod 2) (m, q), hzm_mem⟩ fun j ↦
        hz ⟨(m, j.1), by simp [j.2]⟩
    exact congrFun (congrArg Subtype.val hzm) i

/-- **Theorem 1** specialized to the canonical isometry (`main.tex` lines 98–99, 196–207, 223):
under `canonicalIsometry h`, if `∃ j` such that `U_L Z^(j) U_Lᴴ` is not a real linear combination
of logical Pauli `Z` strings `(PauliOp.pauliZ α).toMatrix`, then neither `c^(h-1) * r^h < d`
($r$-transversal layers) nor `h * r < d` (consecutive gates) can implement `U_L`. -/
theorem noGo_classicalStabilizerCode_canonical {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset (β × ι)}
    (h : IsInformationSet (blockClassicalCode β L) (s : Set (β × ι)))
    {U_L : Matrix (s → ZMod 2) (s → ZMod 2) ℂ}
    (hnot : ∃ j : s, ¬ ∃ b : (s → ZMod 2) → ℝ,
      U_L * (singlePauliZ j).toMatrix * U_Lᴴ =
        ∑ α : s → ZMod 2, (b α : ℂ) • (PauliOp.pauliZ α).toMatrix)
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp (canonicalIsometry h) U = U_L) :
    (∀ hL r : ℕ, (Fintype.card β) ^ (hL - 1) * r ^ hL <
        Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst hL r U) ∧
    (∀ hL r : ℕ, hL * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst hL r U) := by
  obtain ⟨j, hj⟩ := hnot
  refine noGo_classicalStabilizerCode (canonicalIsometry h) ⟨j.1, ?_⟩ hpres himpl
  rintro ⟨b, hb⟩
  apply hj
  have hsingle : logicalSingleZ (canonicalIsometry h) j.1 = (singlePauliZ j).toMatrix :=
    canonicalIsometry_conj_singlePauliZ h j
  rw [hsingle] at hb
  refine ⟨fun γ ↦ ∑ α ∈ Finset.univ.filter (fun α : β × ι → ZMod 2 ↦
      h.generatorMatrix *ᵥ α = γ), b α, ?_⟩
  rw [hb]
  simp_rw [logicalPauliZ, canonicalIsometry_conj_pauliZ]
  have hfiber := Finset.sum_fiberwise (Finset.univ : Finset (β × ι → ZMod 2))
    (fun α ↦ h.generatorMatrix *ᵥ α) (fun α ↦ (b α : ℂ) • (PauliOp.pauliZ
      (h.generatorMatrix *ᵥ α)).toMatrix)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hinner : ∀ α ∈ Finset.univ.filter (fun α : β × ι → ZMod 2 ↦
      h.generatorMatrix *ᵥ α = γ),
      (b α : ℂ) • (PauliOp.pauliZ (h.generatorMatrix *ᵥ α)).toMatrix =
        (b α : ℂ) • (PauliOp.pauliZ γ).toMatrix := fun α hα ↦ by
    rw [(mem_filter.mp hα).2]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, Complex.ofReal_sum]

/-- Heterogeneous codeblocks and code-switching generalization (`main.tex` lines 131–132):
a unitary `U` mapping `C₁` into `C₂` (with heterogeneous block distances `d₂ m` and
`d = min_m d₂ m`) cannot implement `U_L = S₂ᴴ U S₁` with `c^(h-1) * r^h < d` or `h * r < d`
whenever `∃ j`, `U_L Z_{L,1}^(j) U_Lᴴ` is not a real linear combination of `Z_{L,2, α}`. -/
theorem noGo_hetero_codeSwitching {β κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {ι : β → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    {L₁ L₂ : ∀ m : β, LinearCode (ZMod 2) (ι m)}
    (S₁ : EncodingIsometry (κ := κ) (classicalStabilizerCode (heteroClassicalCode L₁)))
    (S₂ : EncodingIsometry (κ := κ) (classicalStabilizerCode (heteroClassicalCode L₂)))
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hnot : ∃ j : Σ m : β, ι m, ¬ ∃ b : ((Σ m : β, ι m) → ZMod 2) → ℝ,
      U_L * logicalSingleZ S₁ j * U_Lᴴ = ∑ α, (b α : ℂ) • logicalPauliZ S₂ α)
    {U : Matrix ((Σ m : β, ι m) → ZMod 2) ((Σ m : β, ι m) → ZMod 2) ℂ}
    (hmaps : MapsCode (classicalStabilizerCode (heteroClassicalCode L₁))
      (classicalStabilizerCode (heteroClassicalCode L₂)) U)
    (himpl : logicalOpBetween S₁ S₂ U = U_L) :
    (∀ h r : ℕ, (∀ m : β, (Fintype.card β) ^ (h - 1) * r ^ h <
        Set.hammingMinDist (L₂ m : Set (ι m → ZMod 2))) →
      ¬ IsTransversalCircuit Sigma.fst h r U) ∧
    (∀ h r : ℕ, (∀ m : β, h * r < Set.hammingMinDist (L₂ m : Set (ι m → ZMod 2))) →
      ¬ IsConsecutiveCircuit Sigma.fst h r U) := by
  obtain ⟨j, hj⟩ := hnot
  constructor
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S₂.matᴴ * (U * (singlePauliZ j).toMatrix * Uᴴ) * S₂.mat =
        U_L * logicalSingleZ S₁ j * U_Lᴴ := by
      rw [conj_logicalOpBetween S₁ S₂ hU hmaps, himpl, logicalSingleZ]
    have hKherm : (U * (singlePauliZ j).toMatrix * Uᴴ).IsHermitian :=
      isHermitian_conj_of_isHermitian (singlePauliZ_toMatrix_isHermitian j)
    have hsupp : ∀ m : β,
        (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset Sigma.fst m).card <
          Set.hammingMinDist (L₂ m : Set (ι m → ZMod 2)) := fun m ↦
      lt_of_le_of_lt (card_opSupport_conj_transversalCircuit_le hcirc j m) (hlt m)
    obtain ⟨b, hb⟩ := sandwich_hermitian_eq_realSpan_logicalPauliZ_hetero S₂ hKherm hsupp
    exact hj ⟨b, hK_eq.symm.trans hb⟩
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S₂.matᴴ * (U * (singlePauliZ j).toMatrix * Uᴴ) * S₂.mat =
        U_L * logicalSingleZ S₁ j * U_Lᴴ := by
      rw [conj_logicalOpBetween S₁ S₂ hU hmaps, himpl, logicalSingleZ]
    have hAblock : opSupport (singlePauliZ j).toMatrix ⊆ blockFinset Sigma.fst j.1 := by
      rw [opSupport_pauliOp, singlePauliZ_support]
      intro q hq; rw [mem_singleton.mp hq, mem_blockFinset_iff]
    have hAcard : (opSupport (singlePauliZ j).toMatrix).card ≤ 1 := by
      rw [opSupport_pauliOp, singlePauliZ_support, Finset.card_singleton]
    rcases eq_self_or_card_opSupport_conj_consecutiveCircuit_le hcirc hAblock hAcard le_rfl with
      hcomm | hbound
    · rw [hcomm] at hK_eq
      refine hj ⟨fun α ↦ if α = Pi.single j 1 then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single (Pi.single j 1)]
      · rw [← hK_eq]
        simp [← logicalSingleZ_eq_logicalPauliZ, logicalSingleZ]
      · intro α _ hne; simp [hne]
      · intro hmem; exact (hmem (mem_univ _)).elim
    · have hKherm : (U * (singlePauliZ j).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian (singlePauliZ_toMatrix_isHermitian j)
      have hsupp : ∀ m : β,
          (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset Sigma.fst m).card <
            Set.hammingMinDist (L₂ m : Set (ι m → ZMod 2)) := fun m ↦
        lt_of_le_of_lt (by simpa only [Nat.sub_self, zero_add] using hbound m) (hlt m)
      obtain ⟨b, hb⟩ := sandwich_hermitian_eq_realSpan_logicalPauliZ_hetero S₂ hKherm hsupp
      exact hj ⟨b, hK_eq.symm.trans hb⟩

/-- Direct support-of-`U` consecutive-gate no-go theorem (`main.tex` line 210): if `U_L` itself
cannot be written as a complex linear combination of `Z_{L, α}` operators, then no sequence of `h`
consecutive gates (each of per-block support `≤ r`) with `h * r < d` can implement `U_L`. -/
theorem noGo_consecutiveCircuit_direct {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (classicalStabilizerCode (blockClassicalCode β L)))
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hnot : ¬ ∃ c : (β × ι → ZMod 2) → ℂ, U_L = ∑ α, c α • logicalPauliZ S α)
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (himpl : logicalOp S U = U_L) :
    ∀ h r : ℕ, h * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst h r U := by
  intro h r hlt hcirc
  have hsupp : ∀ m : β, (opSupport U ∩ blockFinset Prod.fst m).card <
      Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦
    lt_of_le_of_lt (card_opSupport_consecutiveCircuit_le hcirc m) hlt
  obtain ⟨c, hc⟩ := sandwich_eq_complexSpan_logicalPauliZ_block S hsupp
  rw [← logicalOp_eq] at hc
  exact hnot ⟨c, himpl.symm.trans hc⟩

end ClassicalNoGo

/-! ### 3. Phase-flip (`Z`-error) classical stabilizer code dual (`main.tex` line 214) -/

section PhaseFlipDual

/-- Classical phase-flip (`Z`-error) stabilizer code associated to a binary linear code `L`:
its stabilizer subgroup consists of all pure-`X` Pauli operators `X_x` with
`x ∈ L.euclideanDual`. -/
def phaseFlipStabilizerCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LinearCode (ZMod 2) ι) : StabilizerCode ι where
  stabilizer :=
    { carrier := {P | P.phase = 0 ∧ P.xVec ∈ L.euclideanDual ∧ P.zVec = 0}
      mul_mem' := by
        rintro P Q ⟨hp, hxP, hzP⟩ ⟨hq, hxQ, hzQ⟩
        exact ⟨by simp [hp, hq, hzP], L.euclideanDual.add_mem hxP hxQ, by simp [hzP, hzQ]⟩
      one_mem' := ⟨rfl, L.euclideanDual.zero_mem, rfl⟩
      inv_mem' := by
        rintro P ⟨hp, hxP, hzP⟩
        exact ⟨by simp [hp, hzP], hxP, hzP⟩ }
  comm_stabilizer := by
    rintro P Q ⟨_, _, hzP⟩ ⟨_, _, hzQ⟩
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [hzP, hzQ]
  negOne_notMem := by
    rintro ⟨hph, -, -⟩
    rw [PauliOp.phase_negOne] at hph
    exact absurd hph (by decide)

theorem pauli_sandwich_eq_zero_of_phaseFlip_block_support_lt {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (phaseFlipStabilizerCode (blockClassicalCode β L)))
    {P : PauliOp (β × ι)} (hz0 : P.zVec ≠ 0)
    (hsupp : ∀ m : β, (P.support ∩ blockFinset Prod.fst m).card <
      Set.hammingMinDist (L : Set (ι → ZMod 2))) :
    S.matᴴ * P.toMatrix * S.mat = 0 := by
  have hz_not : P.zVec ∉ blockClassicalCode β L := by
    intro hmem
    obtain ⟨⟨m₀, q₀⟩, hq₀⟩ := Function.ne_iff.mp hz0
    have hblock_ne : (fun q : ι ↦ P.zVec (m₀, q)) ≠ 0 := fun h0 ↦ hq₀ (congrFun h0 q₀)
    have hle := Set.hammingMinDist_le_hammingNorm (C := (L : Set (ι → ZMod 2)))
      L.zero_mem (mem_blockClassicalCode_iff.mp hmem m₀) hblock_ne
    have hwt_le : hammingNorm (fun q : ι ↦ P.zVec (m₀, q)) ≤
        (P.support ∩ blockFinset Prod.fst m₀).card := by
      rw [hammingNorm]
      let f : ι → β × ι := fun q ↦ (m₀, q)
      have hinj : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).2
      calc (Finset.univ.filter fun q : ι ↦ P.zVec (m₀, q) ≠ 0).card
          = ((Finset.univ.filter fun q : ι ↦ P.zVec (m₀, q) ≠ 0).image f).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (P.support ∩ blockFinset Prod.fst m₀).card := by
              refine Finset.card_le_card fun x hx ↦ ?_
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
              rw [mem_filter] at hq
              exact mem_inter.mpr ⟨PauliOp.mem_support_iff.mpr (.inr hq.2),
                mem_blockFinset_iff.mpr rfl⟩
    have hm₀ := hsupp m₀
    omega
  have hz_not_dd : P.zVec ∉ (blockClassicalCode β L).euclideanDual.euclideanDual := by
    rwa [Submodule.euclideanDual_euclideanDual]
  rw [Submodule.mem_euclideanDual] at hz_not_dd
  push Not at hz_not_dd
  obtain ⟨x₀, hx₀, hdot0⟩ := hz_not_dd
  have hdot1 : x₀ ⬝ᵥ P.zVec = 1 :=
    ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x₀ ⬝ᵥ P.zVec)).resolve_left hdot0
  have hXmem : PauliOp.pauliX x₀ ∈ (phaseFlipStabilizerCode (blockClassicalCode β L)).stabilizer :=
    ⟨PauliOp.phase_pauliX _, by simp [hx₀], PauliOp.zVec_pauliX _⟩
  have hanti : PauliOp.symplecticInner (PauliOp.pauliX x₀).symplecticVec P.symplecticVec = 1 := by
    simpa [PauliOp.symplecticInner_def, dotProduct] using hdot1
  exact pauli_sandwich_eq_zero_of_anticomm S hXmem hanti

/-- Dual of **Theorem 1** for classical phase-flip (`Z`-error) stabilizer codes (`main.tex`
line 214), obtained by exchanging `X` and `Z`. -/
theorem noGo_phaseFlipStabilizerCode {β ι κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : LinearCode (ZMod 2) ι}
    (S : EncodingIsometry (κ := κ) (phaseFlipStabilizerCode (blockClassicalCode β L)))
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hnot : ∃ j : β × ι, ¬ ∃ b : (β × ι → ZMod 2) → ℝ,
      U_L * logicalSingleX S j * U_Lᴴ = ∑ α, (b α : ℂ) • logicalPauliX S α)
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (phaseFlipStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp S U = U_L) :
    (∀ h r : ℕ, (Fintype.card β) ^ (h - 1) * r ^ h < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst h r U) ∧
    (∀ h r : ℕ, h * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst h r U) := by
  obtain ⟨j, hj⟩ := hnot
  have hreduce : ∀ K : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ, K.IsHermitian →
      (∀ m : β, (opSupport K ∩ blockFinset Prod.fst m).card <
        Set.hammingMinDist (L : Set (ι → ZMod 2))) →
      ∃ b : (β × ι → ZMod 2) → ℝ, S.matᴴ * K * S.mat = ∑ α, (b α : ℂ) • logicalPauliX S α := by
    intro K hKherm hsupp
    refine ⟨fun α ↦ (pauliCoeff K (fun q ↦ (α q, 0))).re, ?_⟩
    conv_lhs => rw [eq_sum_pauliCoeff K]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    let pureX : (β × ι → ZMod 2) → (β × ι → ZMod 2 × ZMod 2) := fun α q ↦ (α q, 0)
    have hpureX_inj : Function.Injective pureX := by
      intro α₁ α₂ h; funext q; exact congrArg Prod.fst (congrFun h q)
    have hzero : ∀ f : β × ι → ZMod 2 × ZMod 2,
        f ∉ Finset.univ.image pureX →
          pauliCoeff K f • (S.matᴴ * hermPauliMat f * S.mat) = 0 := by
      intro f hfnot
      by_cases hcf : pauliCoeff K f = 0
      · rw [hcf, zero_smul]
      · have hz0 : (hermPauli f).zVec ≠ 0 := by
          intro hz
          apply hfnot
          refine Finset.mem_image.mpr ⟨fun q ↦ (f q).1, mem_univ _, ?_⟩
          funext q
          have hzq := congrFun hz q
          rw [zVec_hermPauli, Pi.zero_apply] at hzq
          exact Prod.ext rfl hzq.symm
        have hfsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Prod.fst m).card <
            Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦ by
          refine lt_of_le_of_lt (Finset.card_le_card ?_) (hsupp m)
          exact Finset.inter_subset_inter_right (hermPauli_support_subset_opSupport hcf)
        rw [hermPauliMat_eq, pauli_sandwich_eq_zero_of_phaseFlip_block_support_lt S hz0 hfsupp,
          smul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pureX))
      (fun f _ hf ↦ hzero f hf)]
    rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hpureX_inj h)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [pauliCoeff_eq_ofReal_re hKherm, Complex.ofReal_re, hermPauliMat_eq,
      hermPauli_eq_pauliX_of_snd_eq_zero (pureX α) (fun _ ↦ rfl), logicalPauliX]
  have hsingle_mem : ∃ b : (β × ι → ZMod 2) → ℝ,
      logicalSingleX S j = ∑ α, (b α : ℂ) • logicalPauliX S α := by
    refine ⟨fun α ↦ if α = Pi.single j 1 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single (Pi.single j 1)]
    · simp [logicalSingleX_eq_logicalPauliX]
    · intro α _ hne; simp [hne]
    · intro hmem; exact (hmem (mem_univ _)).elim
  constructor
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (singlePauliX j).toMatrix * Uᴴ) * S.mat =
        U_L * logicalSingleX S j * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalSingleX]
    by_cases hh : h = 0
    · subst hh
      have hU1 : U = 1 := isTransversalCircuit_zero_eq_one hcirc
      rw [hU1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, ← logicalSingleX] at hK_eq
      exact hj (by rwa [← hK_eq])
    · have hKherm : (U * (singlePauliX j).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian (singlePauliX_toMatrix_isHermitian j)
      have hsupp : ∀ m : β,
          (opSupport (U * (singlePauliX j).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
            Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦ by
        have hb := card_opSupport_conj_transversalCircuit_le_of_card_le
          (Nat.one_le_iff_ne_zero.mpr hh) hcirc (A := (singlePauliX j).toMatrix)
          (by rw [opSupport_pauliOp, singlePauliX_support, Finset.card_singleton]) m
        rw [one_mul] at hb
        exact lt_of_le_of_lt hb hlt
      obtain ⟨b, hb⟩ := hreduce _ hKherm hsupp
      exact hj ⟨b, hK_eq.symm.trans hb⟩
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (singlePauliX j).toMatrix * Uᴴ) * S.mat =
        U_L * logicalSingleX S j * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalSingleX]
    have hAblock : opSupport (singlePauliX j).toMatrix ⊆ blockFinset Prod.fst j.1 := by
      rw [opSupport_pauliOp, singlePauliX_support]
      intro q hq; rw [mem_singleton.mp hq, mem_blockFinset_iff]
    have hAcard : (opSupport (singlePauliX j).toMatrix).card ≤ 1 := by
      rw [opSupport_pauliOp, singlePauliX_support, Finset.card_singleton]
    rcases eq_self_or_card_opSupport_conj_consecutiveCircuit_le hcirc hAblock hAcard le_rfl with
      hcomm | hbound
    · rw [hcomm, ← logicalSingleX] at hK_eq
      exact hj (by rwa [← hK_eq])
    · have hKherm : (U * (singlePauliX j).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian (singlePauliX_toMatrix_isHermitian j)
      have hsupp : ∀ m : β,
          (opSupport (U * (singlePauliX j).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
            Set.hammingMinDist (L : Set (ι → ZMod 2)) := fun m ↦
        lt_of_le_of_lt (by simpa only [Nat.sub_self, zero_add] using hbound m) hlt
      obtain ⟨b, hb⟩ := hreduce _ hKherm hsupp
      exact hj ⟨b, hK_eq.symm.trans hb⟩

end PhaseFlipDual

/-! ### 4. Biased-noise quantum CSS stabilizer code extension (`main.tex` lines 218–219) -/

section BiasedCSS

private lemma zmod4_sum_even_of_zmod2_sum_zero {α : Type*} [Fintype α] (g : α → ZMod 2)
    (h0 : ∑ q : α, g q = 0) :
    (∑ q : α, ((g q).val : ZMod 4)) = 0 ∨ (∑ q : α, ((g q).val : ZMod 4)) = 2 := by
  classical
  have hparity : ∀ s : Finset α,
      ((∑ q ∈ s, ((g q).val : ZMod 4)).val % 2) = (∑ q ∈ s, g q).val := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      have hstep : ∀ (x : ZMod 2) (y : ZMod 4) (b : ZMod 2),
          y.val % 2 = b.val → ((x.val : ZMod 4) + y).val % 2 = (x + b).val := by
        decide
      exact hstep (g a) _ _ ih
  have heven := hparity Finset.univ
  rw [h0, ZMod.val_zero] at heven
  have hcases : ∀ γ : ZMod 4, γ.val % 2 = 0 → γ = 0 ∨ γ = 2 := by decide
  exact hcases _ heven

private lemma block_pauliX_mem_replicate {rowX rowZ β ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (C₀ : CSSCode rowX rowZ ι) (m : β) (r : rowX) :
    PauliOp.pauliX (fun p : β × ι ↦ if p.1 = m then C₀.hX r p.2 else 0) ∈
      (C₀.replicate β).toStabilizerCode.stabilizer := by
  rw [CSSCode.mem_stabilizer_toStabilizerCode_iff]
  refine ⟨PauliOp.phase_pauliX _, ?_, by simp⟩
  rw [PauliOp.xVec_pauliX]
  have hrow : (C₀.replicate β).hX.row (m, r) =
      fun p : β × ι ↦ if p.1 = m then C₀.hX r p.2 else 0 := by
    ext ⟨b, q⟩
    by_cases hbm : m = b
    · subst hbm; simp [CSSCode.hX_replicate]
    · simp [CSSCode.hX_replicate, hbm, Ne.symm hbm]
  rw [← hrow]
  exact (C₀.replicate β).hX.row_mem_generatedBy (m, r)

private lemma block_pauliZ_mem_replicate {rowX rowZ β ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (C₀ : CSSCode rowX rowZ ι) (m : β) (r : rowZ) :
    PauliOp.pauliZ (fun p : β × ι ↦ if p.1 = m then C₀.hZ r p.2 else 0) ∈
      (C₀.replicate β).toStabilizerCode.stabilizer := by
  rw [CSSCode.mem_stabilizer_toStabilizerCode_iff]
  refine ⟨PauliOp.phase_pauliZ _, by simp, ?_⟩
  rw [PauliOp.zVec_pauliZ]
  have hrow : (C₀.replicate β).hZ.row (m, r) =
      fun p : β × ι ↦ if p.1 = m then C₀.hZ r p.2 else 0 := by
    ext ⟨b, q⟩
    by_cases hbm : m = b
    · subst hbm; simp [CSSCode.hZ_replicate]
    · simp [CSSCode.hZ_replicate, hbm, Ne.symm hbm]
  rw [← hrow]
  exact (C₀.replicate β).hZ.row_mem_generatedBy (m, r)

private lemma pauliX_mem_replicate_of_forall_generatedBy {rowX rowZ β ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (C₀ : CSSCode rowX rowZ ι) {x : β × ι → ZMod 2}
    (hx : ∀ m : β, (fun q ↦ x (m, q)) ∈ C₀.hX.generatedBy) :
    PauliOp.pauliX x ∈ (C₀.replicate β).toStabilizerCode.stabilizer := by
  rw [CSSCode.mem_stabilizer_toStabilizerCode_iff]
  refine ⟨PauliOp.phase_pauliX _, ?_, by simp⟩
  rw [PauliOp.xVec_pauliX, Matrix.mem_generatedBy_iff]
  have hchoose : ∀ m : β, ∃ a : rowX → ZMod 2, a ᵥ* C₀.hX = fun q ↦ x (m, q) :=
    fun m ↦ Matrix.mem_generatedBy_iff.mp (hx m)
  choose a ha using hchoose
  refine ⟨fun mr : β × rowX ↦ a mr.1 mr.2, ?_⟩
  ext ⟨m, q⟩
  simp only [Matrix.vecMul, dotProduct, CSSCode.hX_replicate, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · simpa [Matrix.vecMul, dotProduct] using congrFun (ha m) q
  · intro b _ hb; simp [hb]
  · intro hmem; exact (hmem (mem_univ m)).elim

/-- Key CSS reduction lemma: for `c` codeblocks of a CSS code `C₀`, any Hermitian Pauli
`hermPauli f` whose per-block support is strictly less than the `X`-error distance `C₀.distZ`
either vanishes under `Sᴴ · S` or reduces to `± Sᴴ Z_z S` with
`z ∈ (C₀.replicate β).hX.checkedBy`. -/
theorem css_hermPauli_sandwich_or_zero {rowX rowZ β ι κ : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₀ : CSSCode rowX rowZ ι)
    (S : EncodingIsometry (κ := κ) (C₀.replicate β).toStabilizerCode)
    (f : β × ι → ZMod 2 × ZMod 2)
    (hsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Prod.fst m).card < C₀.distZ) :
    S.matᴴ * hermPauliMat f * S.mat = 0 ∨
      ((fun p ↦ (f p).2) ∈ (C₀.replicate β).hX.checkedBy ∧
        ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          S.matᴴ * hermPauliMat f * S.mat = (sgn : ℂ) • logicalPauliZ S (fun p ↦ (f p).2)) := by
  let x : β × ι → ZMod 2 := fun p ↦ (f p).1
  let z : β × ι → ZMod 2 := fun p ↦ (f p).2
  by_cases hx_gen : ∀ m : β, (fun q ↦ x (m, q)) ∈ C₀.hX.generatedBy
  · by_cases hz_ker : ∀ m : β, C₀.hX *ᵥ (fun q ↦ z (m, q)) = 0
    · right
      have hz_chk : z ∈ (C₀.replicate β).hX.checkedBy := by
        rw [Matrix.mem_checkedBy_iff]
        ext ⟨m, r⟩
        simp only [CSSCode.hX_replicate, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.zero_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single m]
        · simpa [Matrix.mulVec, dotProduct] using congrFun (hz_ker m) r
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact (hmem (mem_univ m)).elim
      refine ⟨hz_chk, ?_⟩
      have hdot_zero : (∑ p : β × ι, x p * z p) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hx_gen m)
        change (fun q ↦ x (m, q)) ⬝ᵥ (fun q ↦ z (m, q)) = 0
        rw [← ha, ← Matrix.dotProduct_mulVec, hz_ker m, dotProduct_zero]
      have hph_even : (hermPauli f).phase = 0 ∨ (hermPauli f).phase = 2 := by
        rw [phase_hermPauli]
        exact zmod4_sum_even_of_zmod2_sum_zero (fun p ↦ x p * z p) hdot_zero
      have hXstab : PauliOp.pauliX x ∈ (C₀.replicate β).toStabilizerCode.stabilizer :=
        pauliX_mem_replicate_of_forall_generatedBy C₀ hx_gen
      have hS_absorb : S.matᴴ * (PauliOp.pauliX x).toMatrix = S.matᴴ := by
        calc S.matᴴ * (PauliOp.pauliX x).toMatrix
            = (S.matᴴ * codeProj (C₀.replicate β).toStabilizerCode) *
                (PauliOp.pauliX x).toMatrix := by
                rw [← S.proj, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]
          _ = S.matᴴ * (codeProj (C₀.replicate β).toStabilizerCode *
                (PauliOp.pauliX x).toMatrix) :=
                Matrix.mul_assoc _ _ _
          _ = S.matᴴ := by
                rw [codeProj_mul_pauli hXstab, ← S.proj, ← Matrix.mul_assoc, S.isometry,
                  Matrix.one_mul]
      rcases hph_even with hph0 | hph2
      · refine ⟨1, .inl rfl, ?_⟩
        have hfeq : hermPauli f = PauliOp.pauliX x * PauliOp.pauliZ z := by
          ext q
          · rw [hph0, PauliOp.phase_mul, PauliOp.phase_pauliX, PauliOp.phase_pauliZ,
              PauliOp.zVec_pauliX, PauliOp.xVec_pauliZ]
            simp
          · rw [xVec_hermPauli, PauliOp.xVec_mul, PauliOp.xVec_pauliX, PauliOp.xVec_pauliZ,
              Pi.add_apply, Pi.zero_apply, add_zero]
          · rw [zVec_hermPauli, PauliOp.zVec_mul, PauliOp.zVec_pauliX, PauliOp.zVec_pauliZ,
              Pi.add_apply, Pi.zero_apply, zero_add]
        rw [hermPauliMat_eq, hfeq, PauliOp.toMatrix_mul, ← Matrix.mul_assoc, hS_absorb,
          logicalPauliZ, Complex.ofReal_one, one_smul]
      · refine ⟨-1, .inr rfl, ?_⟩
        have hfeq : hermPauli f = PauliOp.negOne * (PauliOp.pauliX x * PauliOp.pauliZ z) := by
          ext q
          · rw [hph2, PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.phase_mul,
              PauliOp.phase_pauliX, PauliOp.phase_pauliZ, PauliOp.zVec_negOne, PauliOp.zVec_pauliX,
              PauliOp.xVec_pauliZ]
            simp
          · rw [xVec_hermPauli, PauliOp.xVec_mul, PauliOp.xVec_negOne, PauliOp.xVec_mul,
              PauliOp.xVec_pauliX, PauliOp.xVec_pauliZ, Pi.add_apply, Pi.add_apply, Pi.zero_apply,
              zero_add, add_zero]
          · rw [zVec_hermPauli, PauliOp.zVec_mul, PauliOp.zVec_negOne, PauliOp.zVec_mul,
              PauliOp.zVec_pauliX, PauliOp.zVec_pauliZ, Pi.add_apply, Pi.add_apply, Pi.zero_apply,
              zero_add, zero_add]
        rw [hermPauliMat_eq, hfeq, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
          PauliOp.toMatrix_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
          ← Matrix.mul_assoc, hS_absorb, logicalPauliZ]
        simp [z]
    · left
      push Not at hz_ker
      obtain ⟨m₀, hm₀⟩ := hz_ker
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hm₀
      have hdot1 : (C₀.hX r₀) ⬝ᵥ (fun q ↦ z (m₀, q)) = 1 :=
        ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left hr₀
      have hXmem := block_pauliX_mem_replicate C₀ m₀ r₀
      have hanti : PauliOp.symplecticInner
          (PauliOp.pauliX (fun p : β × ι ↦ if p.1 = m₀ then C₀.hX r₀ p.2 else 0)).symplecticVec
          (hermPauli f).symplecticVec = 1 := by
        rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single m₀]
        · have hterm : ∀ q : ι,
              ((PauliOp.pauliX (fun p : β × ι ↦ if p.1 = m₀ then C₀.hX r₀ p.2 else 0)).symplecticVec
                (m₀, q)).1 * ((hermPauli f).symplecticVec (m₀, q)).2 +
              ((PauliOp.pauliX (fun p : β × ι ↦ if p.1 = m₀ then C₀.hX r₀ p.2 else 0)).symplecticVec
                (m₀, q)).2 * ((hermPauli f).symplecticVec (m₀, q)).1 =
              C₀.hX r₀ q * z (m₀, q) := fun q ↦ by
            simp [PauliOp.symplecticVec_apply, z]
          rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
          exact hdot1
        · intro b _ hb
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [PauliOp.symplecticVec_apply, hb]
        · intro hmem; exact (hmem (mem_univ m₀)).elim
      rw [hermPauliMat_eq]
      exact pauli_sandwich_eq_zero_of_anticomm S hXmem hanti
  · left
    push Not at hx_gen
    obtain ⟨m₀, hm₀⟩ := hx_gen
    have hwt_lt : hammingNorm (fun q ↦ x (m₀, q)) < C₀.distZ := by
      refine lt_of_le_of_lt ?_ (hsupp m₀)
      rw [hammingNorm]
      let g : ι → β × ι := fun q ↦ (m₀, q)
      have hinj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).2
      calc (Finset.univ.filter fun q : ι ↦ x (m₀, q) ≠ 0).card
          = ((Finset.univ.filter fun q : ι ↦ x (m₀, q) ≠ 0).image g).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((hermPauli f).support ∩ blockFinset Prod.fst m₀).card := by
              refine Finset.card_le_card fun p hp ↦ ?_
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              rw [mem_filter] at hq
              exact mem_inter.mpr ⟨PauliOp.mem_support_iff.mpr (.inl (by simpa [x] using hq.2)),
                mem_blockFinset_iff.mpr rfl⟩
    have hZne : C₀.hZ *ᵥ (fun q ↦ x (m₀, q)) ≠ 0 := by
      intro hZ0
      have hle : C₀.distZ ≤ hammingNorm (fun q ↦ x (m₀, q)) := by
        rw [CSSCode.distZ_def]
        exact Nat.sInf_le ⟨fun q ↦ x (m₀, q), hZ0, hm₀, rfl⟩
      omega
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hZne
    have hdot1 : (C₀.hZ r₀) ⬝ᵥ (fun q ↦ x (m₀, q)) = 1 :=
      ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left hr₀
    have hZmem := block_pauliZ_mem_replicate C₀ m₀ r₀
    have hanti : PauliOp.symplecticInner
        (PauliOp.pauliZ (fun p : β × ι ↦ if p.1 = m₀ then C₀.hZ r₀ p.2 else 0)).symplecticVec
        (hermPauli f).symplecticVec = 1 := by
      rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m₀]
      · have hterm : ∀ q : ι,
            ((PauliOp.pauliZ (fun p : β × ι ↦ if p.1 = m₀ then C₀.hZ r₀ p.2 else 0)).symplecticVec
              (m₀, q)).1 * ((hermPauli f).symplecticVec (m₀, q)).2 +
            ((PauliOp.pauliZ (fun p : β × ι ↦ if p.1 = m₀ then C₀.hZ r₀ p.2 else 0)).symplecticVec
              (m₀, q)).2 * ((hermPauli f).symplecticVec (m₀, q)).1 =
            C₀.hZ r₀ q * x (m₀, q) := fun q ↦ by
          simp [PauliOp.symplecticVec_apply, x]
        rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
        exact hdot1
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [PauliOp.symplecticVec_apply, hb]
      · intro hmem; exact (hmem (mem_univ m₀)).elim
    rw [hermPauliMat_eq]
    exact pauli_sandwich_eq_zero_of_anticomm S hZmem hanti

/-- When `0 < C₀.toStabilizerCode.numLogicalQubits`, every codeblock `m₀ : β` supports a
nontrivial logical `Z` operator of weight `C₀.distX ≥ 1`. -/
theorem exists_minWeight_logicalZ_replicate {rowX rowZ β ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (C₀ : CSSCode rowX rowZ ι) (hk : 0 < C₀.toStabilizerCode.numLogicalQubits) (m₀ : β) :
    1 ≤ C₀.distX ∧
    ∃ z₀ : β × ι → ZMod 2,
      z₀ ∈ (C₀.replicate β).hX.checkedBy ∧
      (PauliOp.pauliZ z₀).support ⊆ blockFinset Prod.fst m₀ ∧
      (PauliOp.pauliZ z₀).weight = C₀.distX := by
  obtain ⟨z₁, hz₁_ker, hz₁_not⟩ := C₀.exists_mem_ker_HX_notMem_generatedBy_HZ hk
  have hne : {w : ℕ | ∃ z, C₀.hX *ᵥ z = 0 ∧ z ∉ C₀.hZ.generatedBy ∧ hammingNorm z = w}.Nonempty :=
    ⟨hammingNorm z₁, z₁, hz₁_ker, hz₁_not, rfl⟩
  obtain ⟨z, hz_ker, hz_not, hwt⟩ := Nat.sInf_mem hne
  have hpos : 1 ≤ C₀.distX := by
    rw [CSSCode.distX_def, ← hwt]
    have hz0 : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ C₀.hZ.generatedBy.zero_mem)
    exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hz0)
  let z₀ : β × ι → ZMod 2 := fun p ↦ if p.1 = m₀ then z p.2 else 0
  refine ⟨hpos, z₀, ?_, ?_, ?_⟩
  · rw [Matrix.mem_checkedBy_iff]
    ext ⟨m, r⟩
    simp only [CSSCode.hX_replicate, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      Fintype.sum_prod_type]
    by_cases hm : m = m₀
    · subst hm
      rw [Finset.sum_eq_single m]
      · simpa [z₀, Matrix.mulVec, dotProduct] using congrFun hz_ker r
      · intro b _ hb; simp [z₀, hb]
      · intro hmem; exact (hmem (mem_univ m)).elim
    · refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hbm : m = b
      · subst hbm; simp [z₀, hm]
      · simp [hbm]
  · intro p hp
    rw [PauliOp.mem_support_iff, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply] at hp
    rw [mem_blockFinset_iff]
    by_contra hne'
    simp [z₀, hne'] at hp
  · rw [CSSCode.distX_def, ← hwt, PauliOp.weight_def, hammingNorm]
    let g : ι → β × ι := fun q ↦ (m₀, q)
    have hinj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).2
    have himg : (PauliOp.pauliZ z₀).support =
        (Finset.univ.filter fun q : ι ↦ z q ≠ 0).image g := by
      ext ⟨m, q⟩
      simp only [PauliOp.mem_support_iff, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply,
        ne_eq, not_true_eq_false, false_or, Finset.mem_image, mem_filter, mem_univ, true_and, g]
      constructor
      · intro hmq
        have hm : m = m₀ := by by_contra hne'; simp [z₀, hne'] at hmq
        subst hm
        exact ⟨q, by simpa [z₀] using hmq, rfl⟩
      · rintro ⟨q', hq', heq⟩
        cases heq
        simpa [z₀] using hq'
    rw [himg, Finset.card_image_of_injective _ hinj]

/-- **Biased-noise quantum CSS stabilizer code extension** (`main.tex` lines 218–219):
For `c = Fintype.card β` codeblocks of a CSS code `C₀` with `Z`-error distance `d_Z = C₀.distX`
(`1 ≤ d_Z`) and `X`-error distance `d_X = C₀.distZ`, let `Z_L = logicalPauliZ S z₀` be a logical
`Z` operator (`z₀ ∈ (C₀.replicate β).hX.checkedBy`) supported inside a single codeblock `m₀` of
weight `≤ d_Z`. If `U_L Z_L U_Lᴴ` is not a real linear combination of logical `Z` operators
`logicalPauliZ S z` (`z ∈ (C₀.replicate β).hX.checkedBy`), then for every physical implementation
`U` of `U_L`:
1. `U` cannot be `h` layers of $r$-transversal operations with `d_Z * c^(h-1) * r^h < d_X`.
2. `U` cannot be `h` consecutive gates (each of per-block support `≤ r`) with
   `(d_Z - 1) + h * r < d_X`. -/
theorem noGo_biasedCSSCode {rowX rowZ β ι κ : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₀ : CSSCode rowX rowZ ι)
    (S : EncodingIsometry (κ := κ) (C₀.replicate β).toStabilizerCode)
    (hdZ : 1 ≤ C₀.distX) {m₀ : β} {z₀ : β × ι → ZMod 2}
    (hz₀_chk : z₀ ∈ (C₀.replicate β).hX.checkedBy)
    (hz₀_blk : (PauliOp.pauliZ z₀).support ⊆ blockFinset Prod.fst m₀)
    (hz₀_wt : (PauliOp.pauliZ z₀).weight ≤ C₀.distX)
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hnot : ¬ ∃ b : (β × ι → ZMod 2) → ℝ,
      (∀ z, b z ≠ 0 → z ∈ (C₀.replicate β).hX.checkedBy) ∧
      U_L * logicalPauliZ S z₀ * U_Lᴴ = ∑ z, (b z : ℂ) • logicalPauliZ S z)
    {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (C₀.replicate β).toStabilizerCode U)
    (himpl : logicalOp S U = U_L) :
    (∀ h r : ℕ, C₀.distX * (Fintype.card β) ^ (h - 1) * r ^ h < C₀.distZ →
      ¬ IsTransversalCircuit Prod.fst h r U) ∧
    (∀ h r : ℕ, (C₀.distX - 1) + h * r < C₀.distZ →
      ¬ IsConsecutiveCircuit Prod.fst h r U) := by
  classical
  have hsingle_mem : ∃ b : (β × ι → ZMod 2) → ℝ,
      (∀ z, b z ≠ 0 → z ∈ (C₀.replicate β).hX.checkedBy) ∧
      logicalPauliZ S z₀ = ∑ z, (b z : ℂ) • logicalPauliZ S z := by
    refine ⟨fun z ↦ if z = z₀ then 1 else 0, ?_, ?_⟩
    · intro z hz
      by_cases heq : z = z₀
      · exact heq ▸ hz₀_chk
      · simp [heq] at hz
    · rw [Finset.sum_eq_single z₀]
      · simp
      · intro z _ hne; simp [hne]
      · intro hmem; exact (hmem (mem_univ _)).elim
  have hreduce : ∀ K : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ, K.IsHermitian →
      (∀ m : β, (opSupport K ∩ blockFinset Prod.fst m).card < C₀.distZ) →
      ∃ b : (β × ι → ZMod 2) → ℝ,
        (∀ z, b z ≠ 0 → z ∈ (C₀.replicate β).hX.checkedBy) ∧
        S.matᴴ * K * S.mat = ∑ z, (b z : ℂ) • logicalPauliZ S z := by
    intro K hKherm hsupp
    have hterm : ∀ f : β × ι → ZMod 2 × ZMod 2,
        ∃ c : ℝ,
          (c ≠ 0 → (fun p ↦ (f p).2) ∈ (C₀.replicate β).hX.checkedBy) ∧
          pauliCoeff K f • (S.matᴴ * hermPauliMat f * S.mat) =
            (c : ℂ) • logicalPauliZ S (fun p ↦ (f p).2) := by
      intro f
      by_cases hcf : pauliCoeff K f = 0
      · exact ⟨0, fun h ↦ (h rfl).elim, by simp [hcf]⟩
      · have hfsupp : ∀ m : β, ((hermPauli f).support ∩ blockFinset Prod.fst m).card < C₀.distZ :=
          fun m ↦ lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_inter_right
              (hermPauli_support_subset_opSupport hcf))) (hsupp m)
        rcases css_hermPauli_sandwich_or_zero C₀ S f hfsupp with h0 | ⟨hchk, sgn, _, hsgn⟩
        · exact ⟨0, fun h ↦ (h rfl).elim, by simp [h0]⟩
        · refine ⟨(pauliCoeff K f).re * sgn, fun _ ↦ hchk, ?_⟩
          rw [pauliCoeff_eq_ofReal_re hKherm, Complex.ofReal_re, hsgn, smul_smul,
            Complex.ofReal_mul]
    choose c hc_chk hc_eq using hterm
    refine ⟨fun z ↦ ∑ f ∈ Finset.univ.filter (fun f : β × ι → ZMod 2 × ZMod 2 ↦
        (fun p ↦ (f p).2) = z), c f, ?_, ?_⟩
    · intro z hz
      have hex : ∃ f ∈ Finset.univ.filter (fun f : β × ι → ZMod 2 × ZMod 2 ↦
          (fun p ↦ (f p).2) = z), c f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hz (Finset.sum_eq_zero hall)
      obtain ⟨f, hf, hcf⟩ := hex
      rw [← (mem_filter.mp hf).2]
      exact hc_chk f hcf
    · conv_lhs => rw [eq_sum_pauliCoeff K]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_congr rfl fun f _ ↦ hc_eq f]
      have hfiber := Finset.sum_fiberwise (Finset.univ : Finset (β × ι → ZMod 2 × ZMod 2))
        (fun f ↦ (fun p ↦ (f p).2))
        (fun f ↦ (c f : ℂ) • logicalPauliZ S (fun p ↦ (f p).2))
      rw [← hfiber]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hinner : ∀ f ∈ Finset.univ.filter (fun f : β × ι → ZMod 2 × ZMod 2 ↦
          (fun p ↦ (f p).2) = z),
          (c f : ℂ) • logicalPauliZ S (fun p ↦ (f p).2) = (c f : ℂ) • logicalPauliZ S z :=
        fun f hf ↦ by rw [(mem_filter.mp hf).2]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul, Complex.ofReal_sum]
  have hPz₀_herm : (PauliOp.pauliZ z₀).toMatrix.IsHermitian := by
    have hpeq : PauliOp.pauliZ z₀ = hermPauli (fun p ↦ (0, z₀ p)) :=
      (hermPauli_eq_pauliZ_of_fst_eq_zero (fun p ↦ (0, z₀ p)) (fun _ ↦ rfl)).symm
    rw [hpeq, ← hermPauliMat_eq]
    exact hermPauliMat_isHermitian _
  have hAblock : opSupport (PauliOp.pauliZ z₀).toMatrix ⊆ blockFinset Prod.fst m₀ := by
    rwa [opSupport_pauliOp]
  have hAcard : (opSupport (PauliOp.pauliZ z₀).toMatrix).card ≤ C₀.distX := by
    rw [opSupport_pauliOp, ← PauliOp.weight_def]; exact hz₀_wt
  constructor
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ) * S.mat =
        U_L * logicalPauliZ S z₀ * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalPauliZ]
    by_cases hh : h = 0
    · subst hh
      have hU1 : U = 1 := isTransversalCircuit_zero_eq_one hcirc
      rw [hU1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, ← logicalPauliZ] at hK_eq
      exact hnot (by rwa [← hK_eq])
    · have hKherm : (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian hPz₀_herm
      have hsupp : ∀ m : β,
          (opSupport (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
            C₀.distZ := fun m ↦
        lt_of_le_of_lt
          (card_opSupport_conj_transversalCircuit_le_of_card_le
            (Nat.one_le_iff_ne_zero.mpr hh) hcirc hAcard m) hlt
      obtain ⟨b, hb_chk, hb⟩ := hreduce _ hKherm hsupp
      exact hnot ⟨b, hb_chk, hK_eq.symm.trans hb⟩
  · intro h r hlt hcirc
    have hU := hcirc.mem_unitaryGroup
    have hK_eq : S.matᴴ * (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ) * S.mat =
        U_L * logicalPauliZ S z₀ * U_Lᴴ := by
      rw [conj_logicalOp S hU hpres, himpl, logicalPauliZ]
    rcases eq_self_or_card_opSupport_conj_consecutiveCircuit_le hcirc hAblock hAcard hdZ with
      hcomm | hbound
    · rw [hcomm, ← logicalPauliZ] at hK_eq
      exact hnot (by rwa [← hK_eq])
    · have hKherm : (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ).IsHermitian :=
        isHermitian_conj_of_isHermitian hPz₀_herm
      have hsupp : ∀ m : β,
          (opSupport (U * (PauliOp.pauliZ z₀).toMatrix * Uᴴ) ∩ blockFinset Prod.fst m).card <
            C₀.distZ := fun m ↦ lt_of_le_of_lt (hbound m) hlt
      obtain ⟨b, hb_chk, hb⟩ := hreduce _ hKherm hsupp
      exact hnot ⟨b, hb_chk, hK_eq.symm.trans hb⟩

end BiasedCSS

end Papers.arxiv_2507_05408
