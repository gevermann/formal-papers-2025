module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21988.DottedTripleGraph
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trap-Based Verification in `RM` (Protocol 1 & Appendix A)

This module proves the headline `8/9`-stand-alone verifiability theorem for Protocol 1
(`proto:BDQC`, Section 3.1 & Appendix A of `arXiv:2506.21988`, `main.tex:328-356, 659-703`),
together with exact tightness on `K₂` and the counterexample to the intermediate full-Pauli
diagonalization step in Appendix A (`main.tex:690, 698`).

## Main definitions

* `Papers.arxiv_2506_21988.dtKrausCoeff`: exact expansion coefficients `β(b, p)` of any
  server Kraus operator `K` in the `{Z^b |+⟩}_{res} ⊗ Pauli(in)` basis.
* `Papers.arxiv_2506_21988.dtErrorKraus`, `serverKrausOfUnitary`: Kraus decomposition and
  error-projected Kraus operators for an arbitrary joint server unitary `Ω`.
* `Papers.arxiv_2506_21988.trapVerificationPFail`: stand-alone verification failure probability
  bound `p_fail` averaged over colorings and encryption parameters.

## Main results

* `Papers.arxiv_2506_21988.dtKraus_expansion_eq_on_plus`: exact action equality of any Kraus
  operator `K` on `|+⟩^{⊗ res}` with its `{Z^b |+⟩} ⊗ Pauli(in)` expansion.
* `Papers.arxiv_2506_21988.sum_normSq_dtKrausCoeff_eq_one`: Parseval normalization
  `∑_{k, b, p} |β_{k, b, p}|² = 1`.
* `Papers.arxiv_2506_21988.trapVerification_pFail_le_eight_ninths`: headline theorem
  `p_fail ≤ 8/9` for every finite graph `G`, input subset `inBase`, trace-1 input states,
  and arbitrary dishonest server unitary `Ω`.
* `Papers.arxiv_2506_21988.trapVerification_honest_pFail_eq_zero`: `p_fail = 0` for `Ω = 1`.
* `Papers.arxiv_2506_21988.trapVerification_tightness_witness`: sharpness witness on `K₂`
  achieving `p_fail = 8/9`.
* `Papers.arxiv_2506_21988.appendixA_fullPauliDiag_counterexample`: counterexample showing why
  full-Pauli diagonalization fails on unencrypted `|+⟩` resource qubits (`1/2` vs `1`).
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

section Protocol1Proof

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Exact basis expansion of any server Kraus operator acting on `|+⟩^{⊗ res} ⊗ |φ_in⟩`**:
for any Kraus operator `K` on `DTVertex G → Bool`, its coefficient in the `{Z^b} ⊗ Pauli(in)`
basis is `β(b, p) = 2^{-|in|} Tr_{in}(σ_p · ⟨+^{res}| Z^b K |+^{res}⟩)`. -/
noncomputable def dtKrausCoeff (inBase : Finset V)
    (K : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ)
    (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) : ℂ :=
  ((2 ^ (dtInputVerts G inBase).card : ℂ)⁻¹) *
    ((dtErrorBasis G inBase b p)ᴴ * K *
      tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
        else ketPlusProj 0)).trace

private theorem dtKraus_expansion_single_unit (inBase : Finset V) (x₀ y₀ : DTVertex G → Bool) :
    Matrix.single x₀ y₀ (1 : ℂ) *
      tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
        else ketPlusProj 0) =
    (∑ bp ∈ Finset.univ.filter
        (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
          IsValidErrIdx G inBase bp.1 bp.2),
      dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2 •
        dtErrorBasis G inBase bp.1 bp.2) *
    tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
        else ketPlusProj 0) := by
  have h1q_in (M : Matrix Bool Bool ℂ) :
      M = (2⁻¹ : ℂ) • ∑ p : SinglePauli, ((singlePauliMat p)ᴴ * M).trace • singlePauliMat p := by
    rw [sum_singlePauli]
    ext x y
    cases x <;> cases y
    · simp [Matrix.trace, Matrix.mul_apply]; ring
    · simp [Matrix.trace, Matrix.mul_apply]; ring_nf; simp [Complex.I_sq]; ring
    · simp [Matrix.trace, Matrix.mul_apply]; ring_nf; simp [Complex.I_sq]; ring
    · simp [Matrix.trace, Matrix.mul_apply]; ring
  have h1q_res (M : Matrix Bool Bool ℂ) :
      M * ketPlusProj 0 =
        (∑ b : Bool, (pauliZBit b * M * ketPlusProj 0).trace • pauliZBit b) * ketPlusProj 0 := by
    ext x y
    cases x <;> cases y <;>
      simp [Matrix.mul_apply, Matrix.trace, ketPlusProj_apply] <;> ring
  have hsingle : Matrix.single x₀ y₀ (1 : ℂ) =
      tensorOp (fun w => Matrix.single (x₀ w) (y₀ w) (1 : ℂ)) := by
    ext x y
    simp only [Matrix.single, Matrix.of_apply, tensorOp_apply]
    by_cases h : x₀ = x ∧ y₀ = y
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h]
      have hex : ∃ w, ¬ (x₀ w = x w ∧ y₀ w = y w) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun w => (hall w).1, funext fun w => (hall w).2⟩
      obtain ⟨w, hw⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])).symm
  rw [hsingle, tensorOp_mul, Matrix.sum_mul]
  let siteChoice (w : DTVertex G) : Type :=
    if w ∈ dtInputVerts G inBase then SinglePauli else Bool
  have (w : DTVertex G) : Fintype (siteChoice w) := by
    dsimp only [siteChoice]; split_ifs <;> infer_instance
  let eIdx : { bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) //
      IsValidErrIdx G inBase bp.1 bp.2 } ≃ (∀ w : DTVertex G, siteChoice w) :=
    { toFun := fun ⟨⟨b, p⟩, _⟩ w => by
        dsimp only [siteChoice]; split_ifs
        · exact p w
        · exact b w
      invFun := fun f =>
        ⟨(fun w => if h : w ∈ dtInputVerts G inBase then false
            else cast (by simp [siteChoice, h]) (f w),
          fun w => if h : w ∈ dtInputVerts G inBase then
            cast (by simp [siteChoice, h]) (f w) else .I),
          ⟨fun w hw => by simp [hw], fun w hw => by simp [hw]⟩⟩
      left_inv := fun ⟨⟨b, p⟩, hvalid⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · ext w
          by_cases hw : w ∈ dtInputVerts G inBase
          · simp only [hw, ↓reduceDIte]
            exact (hvalid.1 w hw).symm
          · simp [hw]
        · ext w
          by_cases hw : w ∈ dtInputVerts G inBase
          · simp [hw]
          · simp only [hw, ↓reduceDIte]
            exact (hvalid.2 w hw).symm
      right_inv := fun f => by
        funext w
        by_cases hw : w ∈ dtInputVerts G inBase
        · simp [siteChoice, hw]
        · simp [siteChoice, hw] }
  have hcoeff (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) :
      dtKrausCoeff G inBase (tensorOp fun w => Matrix.single (x₀ w) (y₀ w) 1) b p =
        ∏ w : DTVertex G,
          if w ∈ dtInputVerts G inBase then
            (2⁻¹ : ℂ) * ((singlePauliMat (p w))ᴴ * Matrix.single (x₀ w) (y₀ w) 1).trace
          else
            (pauliZBit (b w) * Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace := by
    rw [dtKrausCoeff, dtErrorBasis_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul, tensorOp_mul,
      tensorOp_trace]
    have hpow : ((2 ^ (dtInputVerts G inBase).card : ℂ)⁻¹) =
        ∏ w : DTVertex G, if w ∈ dtInputVerts G inBase then (2⁻¹ : ℂ) else 1 := by
      rw [← Finset.prod_filter_of_ne (p := fun w => w ∈ dtInputVerts G inBase) fun w _ hne => by
        by_contra hmem; exact hne (by simp [hmem])]
      have hf : Finset.univ.filter (fun w => w ∈ dtInputVerts G inBase) =
          dtInputVerts G inBase := by ext w; simp
      rw [hf]
      calc ((2 ^ (dtInputVerts G inBase).card : ℂ)⁻¹)
          = (2⁻¹ : ℂ) ^ (dtInputVerts G inBase).card := by rw [inv_pow]
        _ = ∏ _w ∈ dtInputVerts G inBase, (2⁻¹ : ℂ) := (Finset.prod_const _).symm
        _ = _ := Finset.prod_congr rfl fun w hw => (ite_eq_left hw).symm
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w ∈ dtInputVerts G inBase
    · simp [hw]
    · simp [hw, (pauliZBit_isHermitian _).eq]
  ext x y
  rw [tensorOp_apply, Matrix.sum_apply, ← Finset.sum_attach]
  have hsum_f :
      ∑ bp : { bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) //
          IsValidErrIdx G inBase bp.1 bp.2 },
        ((dtKrausCoeff G inBase (tensorOp fun w => Matrix.single (x₀ w) (y₀ w) 1) bp.1.1 bp.1.2 •
            dtErrorBasis G inBase bp.1.1 bp.1.2) *
          tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
            else ketPlusProj 0)) x y =
      ∏ w : DTVertex G,
        if w ∈ dtInputVerts G inBase then
          ((2⁻¹ : ℂ) • ∑ p : SinglePauli,
            ((singlePauliMat p)ᴴ * Matrix.single (x₀ w) (y₀ w) 1).trace • singlePauliMat p)
            (x w) (y w)
        else
          ((∑ b : Bool,
            (pauliZBit b * Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace • pauliZBit b) *
            ketPlusProj 0) (x w) (y w) := by
    have hterm_bp : ∀ bp : { bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) //
          IsValidErrIdx G inBase bp.1 bp.2 },
        ((dtKrausCoeff G inBase (tensorOp fun w => Matrix.single (x₀ w) (y₀ w) 1) bp.1.1 bp.1.2 •
            dtErrorBasis G inBase bp.1.1 bp.1.2) *
          tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
            else ketPlusProj 0)) x y =
        ∏ w : DTVertex G,
          if hw : w ∈ dtInputVerts G inBase then
            ((2⁻¹ : ℂ) * ((singlePauliMat (bp.1.2 w))ᴴ *
                Matrix.single (x₀ w) (y₀ w) 1).trace) *
              singlePauliMat (bp.1.2 w) (x w) (y w)
          else
            (pauliZBit (bp.1.1 w) * Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace *
              (pauliZBit (bp.1.1 w) * ketPlusProj 0) (x w) (y w) := by
      intro bp
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hcoeff, dtErrorBasis_eq_tensorOp,
        tensorOp_mul, tensorOp_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ dtInputVerts G inBase <;> simp [hw]
    simp_rw [hterm_bp]
    rw [← Equiv.sum_comp eIdx.symm]
    let siteTerm (w : DTVertex G) (c : siteChoice w) : ℂ :=
      if hw : w ∈ dtInputVerts G inBase then
        ((2⁻¹ : ℂ) * ((singlePauliMat (cast (by simp [siteChoice, hw]) c))ᴴ *
            Matrix.single (x₀ w) (y₀ w) 1).trace) *
          singlePauliMat (cast (by simp [siteChoice, hw]) c) (x w) (y w)
      else
        (pauliZBit (cast (by simp [siteChoice, hw]) c) * Matrix.single (x₀ w) (y₀ w) 1 *
            ketPlusProj 0).trace *
          (pauliZBit (cast (by simp [siteChoice, hw]) c) * ketPlusProj 0) (x w) (y w)
    have hrewrite :
        ∀ f : (∀ w : DTVertex G, siteChoice w),
          (∏ w : DTVertex G,
            if hw : w ∈ dtInputVerts G inBase then
              ((2⁻¹ : ℂ) * ((singlePauliMat ((eIdx.symm f).1.2 w))ᴴ *
                  Matrix.single (x₀ w) (y₀ w) 1).trace) *
                singlePauliMat ((eIdx.symm f).1.2 w) (x w) (y w)
            else
              (pauliZBit ((eIdx.symm f).1.1 w) * Matrix.single (x₀ w) (y₀ w) 1 *
                  ketPlusProj 0).trace *
                (pauliZBit ((eIdx.symm f).1.1 w) * ketPlusProj 0) (x w) (y w)) =
          ∏ w : DTVertex G, siteTerm w (f w) := by
      intro f
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp only [hw, ↓reduceDIte, siteTerm, eIdx, Equiv.coe_fn_symm_mk]
      · simp only [hw, ↓reduceDIte, siteTerm, eIdx, Equiv.coe_fn_symm_mk]
    simp_rw [hrewrite, ← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w ∈ dtInputVerts G inBase
    · simp only [hw, ↓reduceDIte, ↓reduceIte, siteTerm]
      have hsum_eq :
          ∑ c : siteChoice w,
            (2⁻¹ : ℂ) * ((singlePauliMat (cast (by simp [siteChoice, hw]) c))ᴴ *
              Matrix.single (x₀ w) (y₀ w) 1).trace *
              singlePauliMat (cast (by simp [siteChoice, hw]) c) (x w) (y w) =
          ∑ p : SinglePauli,
            (2⁻¹ : ℂ) * ((singlePauliMat p)ᴴ * Matrix.single (x₀ w) (y₀ w) 1).trace *
              singlePauliMat p (x w) (y w) := by
        let ec : siteChoice w ≃ SinglePauli := Equiv.cast (by simp [siteChoice, hw])
        exact Equiv.sum_comp ec fun p =>
          (2⁻¹ : ℂ) * ((singlePauliMat p)ᴴ * Matrix.single (x₀ w) (y₀ w) 1).trace *
            singlePauliMat p (x w) (y w)
      rw [hsum_eq]
      simp [Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
    · simp only [hw, ↓reduceDIte, ↓reduceIte, siteTerm]
      have hsum_eq :
          ∑ c : siteChoice w,
            (pauliZBit (cast (by simp [siteChoice, hw]) c) *
              Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace *
              (pauliZBit (cast (by simp [siteChoice, hw]) c) * ketPlusProj 0) (x w) (y w) =
          ∑ b : Bool,
            (pauliZBit b * Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace *
              (pauliZBit b * ketPlusProj 0) (x w) (y w) := by
        let ec : siteChoice w ≃ Bool := Equiv.cast (by simp [siteChoice, hw])
        exact Equiv.sum_comp ec fun b =>
          (pauliZBit b * Matrix.single (x₀ w) (y₀ w) 1 * ketPlusProj 0).trace *
            (pauliZBit b * ketPlusProj 0) (x w) (y w)
      rw [hsum_eq, Matrix.sum_mul]
      simp [Matrix.sum_apply, Matrix.smul_apply]
  have hattach_eq :
      ∑ bp ∈ (Finset.univ.filter fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
          IsValidErrIdx G inBase bp.1 bp.2).attach,
        ((dtKrausCoeff G inBase (tensorOp fun w => Matrix.single (x₀ w) (y₀ w) 1) bp.1.1 bp.1.2 •
            dtErrorBasis G inBase bp.1.1 bp.1.2) *
          tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
            else ketPlusProj 0)) x y =
      ∑ bp : { bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) //
          IsValidErrIdx G inBase bp.1 bp.2 },
        ((dtKrausCoeff G inBase (tensorOp fun w => Matrix.single (x₀ w) (y₀ w) 1) bp.1.1 bp.1.2 •
            dtErrorBasis G inBase bp.1.1 bp.1.2) *
          tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
            else ketPlusProj 0)) x y := by
    refine Finset.sum_bij (fun bp _ => ⟨bp.1, (Finset.mem_filter.mp bp.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg
        (Subtype.val : { bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) //
          IsValidErrIdx G inBase bp.1 bp.2 } → _) h))
      (fun bp _ => ⟨⟨bp.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bp.2⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hattach_eq, hsum_f]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w ∈ dtInputVerts G inBase
  · simp only [hw, ↓reduceIte, Matrix.mul_one]
    exact congr_fun (congr_fun (h1q_in (Matrix.single (x₀ w) (y₀ w) 1)) (x w)) (y w)
  · simp only [hw, ↓reduceIte]
    exact congr_fun (congr_fun (h1q_res (Matrix.single (x₀ w) (y₀ w) 1)) (x w)) (y w)

/-- Action equality: on any matrix `ρ` supported in the `|+⟩^{⊗ res}` subspace on non-input
vertices (i.e. `tensorOp (if in then 1 else |+⟩⟨+|) * ρ = ρ`), any operator `K` agrees with its
`{Z^b} ⊗ Pauli(in)` expansion `∑_{(b, p) valid} β(b, p) E_{b, p}`. -/
theorem dtKraus_expansion_eq_on_plus (inBase : Finset V)
    (K : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ) :
    K * tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
          else ketPlusProj 0) =
      (∑ bp ∈ Finset.univ.filter
          (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
            IsValidErrIdx G inBase bp.1 bp.2),
        dtKrausCoeff G inBase K bp.1 bp.2 • dtErrorBasis G inBase bp.1 bp.2) *
      tensorOp (fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ)
          else ketPlusProj 0) := by
  let Pplus : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
    tensorOp fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ) else ketPlusProj 0
  let validSet := Finset.univ.filter
    (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
      IsValidErrIdx G inBase bp.1 bp.2)
  have hK_decomp : K = ∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
      K x₀ y₀ • Matrix.single x₀ y₀ (1 : ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun x₀ _ hx₀ => Finset.sum_eq_zero fun y₀ _ => by
      simp [hx₀]) (by simp)]
    rw [Finset.sum_eq_single y (fun y₀ _ hy₀ => by simp [hy₀]) (by simp)]
    simp
  have hcoeff_lin (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) :
      dtKrausCoeff G inBase K b p =
        ∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
          K x₀ y₀ * dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) b p := by
    conv_lhs => rw [hK_decomp]
    simp only [dtKrausCoeff, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₀ _ => by ring
  change K * Pplus =
    (∑ bp ∈ validSet, dtKrausCoeff G inBase K bp.1 bp.2 • dtErrorBasis G inBase bp.1 bp.2) * Pplus
  calc K * Pplus
      = (∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
          K x₀ y₀ • Matrix.single x₀ y₀ (1 : ℂ)) * Pplus := by
        conv_lhs => rw [hK_decomp]
    _ = ∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
          K x₀ y₀ • (Matrix.single x₀ y₀ (1 : ℂ) * Pplus) := by
        simp only [Matrix.sum_mul, Matrix.smul_mul]
    _ = ∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
          K x₀ y₀ • ((∑ bp ∈ validSet,
            dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2 •
              dtErrorBasis G inBase bp.1 bp.2) * Pplus) := by
        refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
        rw [dtKraus_expansion_single_unit G inBase x₀ y₀]
    _ = ∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool, ∑ bp ∈ validSet,
          (K x₀ y₀ * dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2) •
            (dtErrorBasis G inBase bp.1 bp.2 * Pplus) := by
        simp only [Matrix.sum_mul, Finset.smul_sum, Matrix.smul_mul, smul_smul]
    _ = ∑ bp ∈ validSet,
          (∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool,
            K x₀ y₀ * dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2) •
            (dtErrorBasis G inBase bp.1 bp.2 * Pplus) := by
        simp_rw [Finset.sum_smul]
        have hswap1 :
            (∑ x₀ : DTVertex G → Bool, ∑ y₀ : DTVertex G → Bool, ∑ bp ∈ validSet,
              (K x₀ y₀ * dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2) •
                (dtErrorBasis G inBase bp.1 bp.2 * Pplus)) =
            ∑ x₀ : DTVertex G → Bool, ∑ bp ∈ validSet, ∑ y₀ : DTVertex G → Bool,
              (K x₀ y₀ * dtKrausCoeff G inBase (Matrix.single x₀ y₀ 1) bp.1 bp.2) •
                (dtErrorBasis G inBase bp.1 bp.2 * Pplus) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
    _ = (∑ bp ∈ validSet,
          dtKrausCoeff G inBase K bp.1 bp.2 • dtErrorBasis G inBase bp.1 bp.2) * Pplus := by
        simp_rw [← hcoeff_lin, ← Matrix.smul_mul, ← Matrix.sum_mul]

/-- **Parseval normalization (`∑_{k, b, p} |β_{k, b, p}|² = 1`)** for any trace-preserving Kraus
family `∑_k K_kᴴ K_k = 1`. -/
theorem sum_normSq_dtKrausCoeff_eq_one {S : Type*} [Fintype S] (inBase : Finset V)
    (K : S → Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ)
    (hK : ∑ k : S, (K k)ᴴ * K k = 1) :
    ∑ k : S, ∑ bp ∈ Finset.univ.filter
        (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
          IsValidErrIdx G inBase bp.1 bp.2),
      ‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 = 1 := by
  let Pplus : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
    tensorOp fun w => if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ) else ketPlusProj 0
  have hPplus_herm : Pplus.IsHermitian := tensorOp_isHermitian fun w => by
    by_cases hw : w ∈ dtInputVerts G inBase
    · simp [hw, isHermitian_one]
    · simp [hw, (isDensityMatrix_ketPlusProj 0).posSemidef.isHermitian]
  have hPplus_sq : Pplus * Pplus = Pplus := by
    rw [tensorOp_mul]
    congr 1
    ext w x y
    by_cases hw : w ∈ dtInputVerts G inBase
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have hsq : ketPlusProj 0 * ketPlusProj 0 = ketPlusProj 0 := by
        ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, ketPlusProj_apply]
      exact congr_fun (congr_fun hsq x) y
  have hPplus_trace : Pplus.trace = (2 ^ (dtInputVerts G inBase).card : ℂ) := by
    rw [tensorOp_trace]
    have hpt (w : DTVertex G) :
        (if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ) else ketPlusProj 0).trace =
          if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1 := by
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp [hw, Matrix.trace]
      · simp [hw, (isDensityMatrix_ketPlusProj 0).trace_eq_one]
    simp_rw [hpt]
    rw [← Finset.prod_filter_of_ne (p := fun w => w ∈ dtInputVerts G inBase) fun w _ hne => by
      by_contra hmem; exact hne (by simp [hmem])]
    have hf : Finset.univ.filter (fun w => w ∈ dtInputVerts G inBase) =
        dtInputVerts G inBase := by ext w; simp
    rw [hf]
    calc ∏ w ∈ dtInputVerts G inBase, (if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1)
        = ∏ _w ∈ dtInputVerts G inBase, (2 : ℂ) :=
          Finset.prod_congr rfl fun w hw => ite_eq_left hw
      _ = (2 : ℂ) ^ (dtInputVerts G inBase).card := Finset.prod_const _
  have horth {b b' : DTVertex G → Bool} {p p' : DTVertex G → SinglePauli}
      (hbp : IsValidErrIdx G inBase b p) (hbp' : IsValidErrIdx G inBase b' p') :
      ((dtErrorBasis G inBase b p * Pplus)ᴴ * (dtErrorBasis G inBase b' p' * Pplus)).trace =
        if b = b' ∧ p = p' then (2 ^ (dtInputVerts G inBase).card : ℂ) else 0 := by
    rw [conjTranspose_mul, hPplus_herm.eq,
      show Pplus * (dtErrorBasis G inBase b p)ᴴ * (dtErrorBasis G inBase b' p' * Pplus) =
        (Pplus * (dtErrorBasis G inBase b p)ᴴ * dtErrorBasis G inBase b' p') * Pplus by
        simp only [Matrix.mul_assoc],
      trace_mul_cycle, ← Matrix.mul_assoc, hPplus_sq]
    have hmul :
        (Pplus * (dtErrorBasis G inBase b p)ᴴ * dtErrorBasis G inBase b' p').trace =
          ∏ w : DTVertex G,
            if w ∈ dtInputVerts G inBase then
              (singlePauliMat (p w) * singlePauliMat (p' w)).trace
            else
              (ketPlusProj 0 * pauliZBit (b w) * pauliZBit (b' w)).trace := by
      rw [dtErrorBasis_eq_tensorOp, dtErrorBasis_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul,
        tensorOp_mul, tensorOp_trace]
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp [hw, (singlePauliMat_isHermitian _).eq]
      · simp [hw, (pauliZBit_isHermitian _).eq]
    rw [hmul]
    have hsite (w : DTVertex G) :
        (if w ∈ dtInputVerts G inBase then
            (singlePauliMat (p w) * singlePauliMat (p' w)).trace
          else
            (ketPlusProj 0 * pauliZBit (b w) * pauliZBit (b' w)).trace) =
        if b w = b' w ∧ p w = p' w then
          (if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1)
        else 0 := by
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp only [hw, ↓reduceIte, hbp.1 w hw, hbp'.1 w hw, true_and, trace_singlePauliMat_mul]
      · simp only [hw, ↓reduceIte, hbp.2 w hw, hbp'.2 w hw, and_true]
        cases hbw : b w <;> cases hbw' : b' w
        · simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
        · simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · rw [pauliZBit_true, Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]
          simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
    simp_rw [hsite]
    by_cases heq : b = b' ∧ p = p'
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [and_self, ↓reduceIte]
      rw [← Finset.prod_filter_of_ne (p := fun w => w ∈ dtInputVerts G inBase) fun w _ hne => by
        by_contra hmem; exact hne (by simp [hmem])]
      have hf : Finset.univ.filter (fun w => w ∈ dtInputVerts G inBase) =
          dtInputVerts G inBase := by ext w; simp
      rw [hf]
      calc ∏ w ∈ dtInputVerts G inBase, (if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1)
          = ∏ _w ∈ dtInputVerts G inBase, (2 : ℂ) :=
            Finset.prod_congr rfl fun w hw => ite_eq_left hw
        _ = (2 : ℂ) ^ (dtInputVerts G inBase).card := Finset.prod_const _
    · rw [ite_eq_right heq]
      have hex : ∃ w, ¬ (b w = b' w ∧ p w = p' w) := by
        by_contra hall
        push Not at hall
        exact heq ⟨funext fun w => (hall w).1, funext fun w => (hall w).2⟩
      obtain ⟨w, hw⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw)
  have hparseval (k : S) :
      ((K k * Pplus)ᴴ * (K k * Pplus)).trace =
        (2 ^ (dtInputVerts G inBase).card : ℂ) *
          ∑ bp ∈ Finset.univ.filter
              (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
                IsValidErrIdx G inBase bp.1 bp.2),
            ((‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) := by
    have hexp := dtKraus_expansion_eq_on_plus G inBase (K k)
    change K k * Pplus = _ * Pplus at hexp
    rw [hexp, Matrix.sum_mul, conjTranspose_sum, Matrix.sum_mul, trace_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bp hbp => ?_
    rw [Matrix.mul_sum, trace_sum]
    have hterm (bp' : (DTVertex G → Bool) × (DTVertex G → SinglePauli))
        (hbp' : bp' ∈ Finset.univ.filter
          (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
            IsValidErrIdx G inBase bp.1 bp.2)) :
        ((dtKrausCoeff G inBase (K k) bp.1 bp.2 • dtErrorBasis G inBase bp.1 bp.2 * Pplus)ᴴ *
          (dtKrausCoeff G inBase (K k) bp'.1 bp'.2 •
            dtErrorBasis G inBase bp'.1 bp'.2 * Pplus)).trace =
        if bp = bp' then
          (2 ^ (dtInputVerts G inBase).card : ℂ) *
            ((‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
      rw [Matrix.smul_mul, Matrix.smul_mul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
        horth (Finset.mem_filter.mp hbp).2 (Finset.mem_filter.mp hbp').2]
      by_cases h : bp = bp'
      · subst h
        simp only [and_self, ↓reduceIte]
        have hns : star (dtKrausCoeff G inBase (K k) bp.1 bp.2) *
            dtKrausCoeff G inBase (K k) bp.1 bp.2 =
            ((‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← mul_assoc, hns, mul_comm]
      · have hne' : ¬ (bp.1 = bp'.1 ∧ bp.2 = bp'.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [h, hne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hbp]
  have htot :
      ((2 ^ (dtInputVerts G inBase).card : ℂ)) *
        ((∑ k : S, ∑ bp ∈ Finset.univ.filter
            (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
              IsValidErrIdx G inBase bp.1 bp.2),
          ‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) =
      (2 ^ (dtInputVerts G inBase).card : ℂ) := by
    have hL :
        ∑ k : S, (2 ^ (dtInputVerts G inBase).card : ℂ) *
            ∑ bp ∈ Finset.univ.filter
                (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
                  IsValidErrIdx G inBase bp.1 bp.2),
              ((‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) =
          ∑ k : S, ((K k * Pplus)ᴴ * (K k * Pplus)).trace :=
      Finset.sum_congr rfl fun k _ => (hparseval k).symm
    simp only [Complex.ofReal_sum]
    rw [Finset.mul_sum, hL, ← trace_sum]
    have hsumK : ∑ k : S, (K k * Pplus)ᴴ * (K k * Pplus) = Pplus := by
      calc ∑ k : S, (K k * Pplus)ᴴ * (K k * Pplus)
          = ∑ k : S, Pplus * ((K k)ᴴ * K k) * Pplus :=
            Finset.sum_congr rfl fun k _ => by
              rw [conjTranspose_mul, hPplus_herm.eq]; simp only [Matrix.mul_assoc]
        _ = Pplus * (∑ k : S, (K k)ᴴ * K k) * Pplus := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]
        _ = Pplus := by rw [hK, Matrix.mul_one, hPplus_sq]
    rw [hsumK, hPplus_trace]
  have h2ne : (2 ^ (dtInputVerts G inBase).card : ℂ) ≠ 0 := by positivity
  have hC : ((∑ k : S, ∑ bp ∈ Finset.univ.filter
      (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
        IsValidErrIdx G inBase bp.1 bp.2),
      ‖dtKrausCoeff G inBase (K k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) = 1 :=
    mul_left_cancel₀ h2ne (by simpa [mul_one] using htot)
  exact_mod_cast hC

/-- Error-projected Kraus operator `K_k^{err}` obtained from `K_k` by removing its trivial
identity component `β_{k, 0, I} · 1` (which maps the state to the honest output annihilated by
`P_⊥`, `main.tex:678`). -/
noncomputable def dtErrorKraus (inBase : Finset V)
    (K : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ) :
    Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  ∑ bp ∈ (Finset.univ.filter fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
      IsValidErrIdx G inBase bp.1 bp.2).erase (trivialErrIdx G),
    dtKrausCoeff G inBase K bp.1 bp.2 • dtErrorBasis G inBase bp.1 bp.2

/-- Server Kraus operators `K_k = (⟨k|_S ⊗ 1) Ω (|s₀⟩_S ⊗ 1)` extracted from a joint server
unitary `Ω ∈ unitaryGroup (S × (DTVertex G → Bool)) ℂ` with auxiliary state `|s₀⟩_S`
(`main.tex:663, 673`). -/
def serverKrausOfUnitary {S : Type*}
    (Ω : Matrix (S × (DTVertex G → Bool)) (S × (DTVertex G → Bool)) ℂ)
    (s₀ k : S) : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  fun x y => Ω (k, x) (s₀, y)

/-- The Kraus operators extracted from any joint server unitary `Ω` are trace-preserving:
`∑_k K_kᴴ K_k = 1`. -/
theorem sum_serverKrausOfUnitary_mul_self {S : Type*} [Fintype S] [DecidableEq S]
    {Ω : Matrix (S × (DTVertex G → Bool)) (S × (DTVertex G → Bool)) ℂ}
    (hΩ : Ω ∈ unitaryGroup (S × (DTVertex G → Bool)) ℂ) (s₀ : S) :
    ∑ k : S, (serverKrausOfUnitary G Ω s₀ k)ᴴ * serverKrausOfUnitary G Ω s₀ k = 1 := by
  have hU : Ωᴴ * Ω = 1 := (Matrix.mem_unitaryGroup_iff').1 hΩ
  ext x y
  have hxy := congr_fun (congr_fun hU (s₀, x)) (s₀, y)
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, serverKrausOfUnitary,
    Matrix.one_apply] at hxy ⊢
  rw [Fintype.sum_prod_type] at hxy
  simpa only [Prod.mk.injEq, true_and] using hxy

/-- Stand-alone verification failure upper bound `p_fail` (`main.tex:671-682`) for a dishonest
server applying joint unitary `Ω` on `S × DT(G)`, averaged uniformly over colorings `π` and
encryption parameters `enc`: the trace of the error-projected state accepted by all traps. -/
noncomputable def trapVerificationPFail {S : Type*} [Fintype S]
    (inBase : Finset V) (inState : DTVertex G → Matrix Bool Bool ℂ)
    (Ω : Matrix (S × (DTVertex G → Bool)) (S × (DTVertex G → Bool)) ℂ) (s₀ : S) : ℝ :=
  (((Fintype.card (DTColoring V) : ℂ)⁻¹) * ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
    ∑ π : DTColoring V, ∑ enc : TrapEncParams G, ∑ k : S,
      (trapAcceptEffect G inBase π enc *
        (czGraphUnitary (dottedTripleGraph G) *
          (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
            dtInitState G inBase π enc inState *
            (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
          czGraphUnitary (dottedTripleGraph G))).trace).re

/-- **Exact closed form of `trapVerificationPFail`** in the `{Z^b |+⟩} ⊗ Pauli(in)` error basis. -/
theorem trapVerificationPFail_eq_sum {S : Type*} [Fintype S]
    (inBase : Finset V) (inState : DTVertex G → Matrix Bool Bool ℂ)
    (hTr : ∀ w, (inState w).trace = 1)
    (Ω : Matrix (S × (DTVertex G → Bool)) (S × (DTVertex G → Bool)) ℂ) (s₀ : S) :
    trapVerificationPFail G inBase inState Ω s₀ =
      ∑ k : S, ∑ bp ∈ (Finset.univ.filter
          fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
            IsValidErrIdx G inBase bp.1 bp.2).erase (trivialErrIdx G),
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 *
          (((Fintype.card (DTColoring V) : ℝ)⁻¹) *
            ∑ π : DTColoring V,
              ∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w) := by
  let errSet := (Finset.univ.filter
    fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
      IsValidErrIdx G inBase bp.1 bp.2).erase (trivialErrIdx G)
  have hC :
      ((Fintype.card (DTColoring V) : ℂ)⁻¹) * ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
        ∑ π : DTColoring V, ∑ enc : TrapEncParams G, ∑ k : S,
          (trapAcceptEffect G inBase π enc *
            (czGraphUnitary (dottedTripleGraph G) *
              (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
                dtInitState G inBase π enc inState *
                (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
              czGraphUnitary (dottedTripleGraph G))).trace =
      ((∑ k : S, ∑ bp ∈ errSet,
          ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 *
            (((Fintype.card (DTColoring V) : ℝ)⁻¹) *
              ∑ π : DTColoring V,
                ∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w) : ℝ) : ℂ) := by
    have hinner (π : DTColoring V) (k : S) :
        ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
          ∑ enc : TrapEncParams G,
            (trapAcceptEffect G inBase π enc *
              (czGraphUnitary (dottedTripleGraph G) *
                (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
                  dtInitState G inBase π enc inState *
                  (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
                czGraphUnitary (dottedTripleGraph G))).trace =
          ∑ bp ∈ errSet,
            ((‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) *
              ((∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w : ℝ) : ℂ) := by
      have hexpand (enc : TrapEncParams G) :
          (trapAcceptEffect G inBase π enc *
              (czGraphUnitary (dottedTripleGraph G) *
                (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
                  dtInitState G inBase π enc inState *
                  (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
                czGraphUnitary (dottedTripleGraph G))).trace =
            ∑ bp ∈ errSet, ∑ bp' ∈ errSet,
              dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2 *
                star (dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp'.1 bp'.2) *
                (trapAcceptEffect G inBase π enc *
                  (czGraphUnitary (dottedTripleGraph G) *
                    (dtErrorBasis G inBase bp.1 bp.2 * dtInitState G inBase π enc inState *
                      (dtErrorBasis G inBase bp'.1 bp'.2)ᴴ) *
                    czGraphUnitary (dottedTripleGraph G))).trace := by
        simp only [dtErrorKraus, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul,
          Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bp _ => Finset.sum_congr rfl fun bp' _ => by ring
      simp_rw [hexpand]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bp hbp => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm (bp' : (DTVertex G → Bool) × (DTVertex G → SinglePauli)) (hbp' : bp' ∈ errSet) :
          ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
            ∑ enc : TrapEncParams G,
              dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2 *
                star (dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp'.1 bp'.2) *
                (trapAcceptEffect G inBase π enc *
                  (czGraphUnitary (dottedTripleGraph G) *
                    (dtErrorBasis G inBase bp.1 bp.2 * dtInitState G inBase π enc inState *
                      (dtErrorBasis G inBase bp'.1 bp'.2)ᴴ) *
                    czGraphUnitary (dottedTripleGraph G))).trace =
          if bp = bp' then
            ((‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) *
              ((∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w : ℝ) : ℂ)
          else 0 := by
        rw [← Finset.mul_sum, mul_left_comm,
          dtErrorBasis_enc_avg_trace G inBase π inState hTr
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbp)).2
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbp')).2]
        by_cases h : bp = bp'
        · subst h
          simp only [and_self, ↓reduceIte]
          have hns : dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2 *
              star (dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2) =
              ((‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 : ℝ) :
                ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hns]
        · have hne' : ¬ (bp.1 = bp'.1 ∧ bp.2 = bp'.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
          simp [h, hne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hbp]
    calc ((Fintype.card (DTColoring V) : ℂ)⁻¹) * ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
            ∑ π : DTColoring V, ∑ enc : TrapEncParams G, ∑ k : S,
              (trapAcceptEffect G inBase π enc *
                (czGraphUnitary (dottedTripleGraph G) *
                  (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
                    dtInitState G inBase π enc inState *
                    (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
                  czGraphUnitary (dottedTripleGraph G))).trace
        = ((Fintype.card (DTColoring V) : ℂ)⁻¹) *
            ∑ π : DTColoring V, ∑ k : S,
              ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
                ∑ enc : TrapEncParams G,
                  (trapAcceptEffect G inBase π enc *
                    (czGraphUnitary (dottedTripleGraph G) *
                      (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k) *
                        dtInitState G inBase π enc inState *
                        (dtErrorKraus G inBase (serverKrausOfUnitary G Ω s₀ k))ᴴ) *
                      czGraphUnitary (dottedTripleGraph G))).trace := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ((Fintype.card (DTColoring V) : ℂ)⁻¹) *
            ∑ π : DTColoring V, ∑ k : S, ∑ bp ∈ errSet,
              ((‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 : ℝ) : ℂ) *
                ((∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w : ℝ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun k _ => hinner π k
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bp _ => ?_
          rw [← Finset.mul_sum]
          ring
  rw [trapVerificationPFail, hC, Complex.ofReal_re]

/-- **Headline Theorem (Section 3.1 Summary & Appendix A, `main.tex:331-333, 702`)**:
Protocol 1 (`proto:BDQC`) is `8/9`-stand-alone verifiable: for any base graph `G`, input subset
`inBase`, trace-1 input states `inState`, auxiliary register `S`, and arbitrary dishonest server
unitary `Ω ∈ unitaryGroup (S × (DTVertex G → Bool)) ℂ`, we have `p_fail ≤ 8/9`. -/
theorem trapVerification_pFail_le_eight_ninths {S : Type*} [Fintype S] [DecidableEq S]
    (inBase : Finset V) (inState : DTVertex G → Matrix Bool Bool ℂ)
    (hTr : ∀ w, (inState w).trace = 1)
    {Ω : Matrix (S × (DTVertex G → Bool)) (S × (DTVertex G → Bool)) ℂ}
    (hΩ : Ω ∈ unitaryGroup (S × (DTVertex G → Bool)) ℂ) (s₀ : S) :
    trapVerificationPFail G inBase inState Ω s₀ ≤ 8 / 9 := by
  let errSet := (Finset.univ.filter
    fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
      IsValidErrIdx G inBase bp.1 bp.2).erase (trivialErrIdx G)
  have hbound :
      ∑ k : S, ∑ bp ∈ errSet,
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 *
          (((Fintype.card (DTColoring V) : ℝ)⁻¹) *
            ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w) ≤
      ∑ k : S, ∑ bp ∈ errSet,
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 * (8 / 9 : ℝ) := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun bp hbp => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact dt_error_coloring_avg_le_eight_ninths G inBase
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbp)).2
      (Finset.ne_of_mem_erase hbp)
  have hsub :
      ∑ k : S, ∑ bp ∈ errSet,
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 ≤ 1 := by
    calc ∑ k : S, ∑ bp ∈ errSet,
          ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2
        ≤ ∑ k : S, ∑ bp ∈ Finset.univ.filter
              (fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
                IsValidErrIdx G inBase bp.1 bp.2),
            ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 1 := sum_normSq_dtKrausCoeff_eq_one G inBase (serverKrausOfUnitary G Ω s₀)
            (sum_serverKrausOfUnitary_mul_self G hΩ s₀)
  calc trapVerificationPFail G inBase inState Ω s₀
      = ∑ k : S, ∑ bp ∈ errSet,
          ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 *
            (((Fintype.card (DTColoring V) : ℝ)⁻¹) *
              ∑ π : DTColoring V,
                ∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp.1 bp.2 w) :=
        trapVerificationPFail_eq_sum G inBase inState hTr Ω s₀
    _ ≤ ∑ k : S, ∑ bp ∈ errSet,
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2 * (8 / 9 : ℝ) :=
      hbound
    _ = (∑ k : S, ∑ bp ∈ errSet,
        ‖dtKrausCoeff G inBase (serverKrausOfUnitary G Ω s₀ k) bp.1 bp.2‖ ^ 2) * (8 / 9 : ℝ) := by
      simp_rw [← Finset.sum_mul]
    _ ≤ 1 * (8 / 9 : ℝ) := mul_le_mul_of_nonneg_right hsub (by norm_num)
    _ = 8 / 9 := one_mul _

/-- For an honest server (`Ω = 1`), the failure probability `trapVerificationPFail` is `0`. -/
theorem trapVerification_honest_pFail_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    (inBase : Finset V) (inState : DTVertex G → Matrix Bool Bool ℂ)
    (hTr : ∀ w, (inState w).trace = 1) (s₀ : S) :
    trapVerificationPFail G inBase inState (1 : Matrix (S × (DTVertex G → Bool)) _ ℂ) s₀ = 0 := by
  rw [trapVerificationPFail_eq_sum G inBase inState hTr 1 s₀]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun bp hbp => ?_
  have hzero : dtKrausCoeff G inBase (serverKrausOfUnitary G 1 s₀ k) bp.1 bp.2 = 0 := by
    rw [dtKrausCoeff]
    by_cases hk : k = s₀
    · subst hk
      have hK1 : serverKrausOfUnitary G 1 k k = 1 := by
        ext x y; simp [serverKrausOfUnitary, Matrix.one_apply]
      rw [hK1, Matrix.mul_one, dtErrorBasis_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul,
        tensorOp_trace]
      have hvalid := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbp)).2
      have hne := Finset.ne_of_mem_erase hbp
      have hex : ∃ w : DTVertex G, (w ∈ dtInputVerts G inBase ∧ bp.2 w ≠ .I) ∨
          (w ∉ dtInputVerts G inBase ∧ bp.1 w = true) := by
        by_contra hall
        push Not at hall
        apply hne
        ext w
        · rw [trivialErrIdx_fst]
          by_cases hw : w ∈ dtInputVerts G inBase
          · exact hvalid.1 w hw
          · exact Bool.eq_false_iff.mpr ((hall w).2 hw)
        · rw [trivialErrIdx_snd]
          by_cases hw : w ∈ dtInputVerts G inBase
          · exact (hall w).1 hw
          · exact hvalid.2 w hw
      obtain ⟨w, hw⟩ := hex
      have hprod0 :
          ∏ v : DTVertex G,
            ((if v ∈ dtInputVerts G inBase then singlePauliMat (bp.2 v) else pauliZBit (bp.1 v))ᴴ *
              if v ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ) else ketPlusProj 0).trace =
          0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
        rcases hw with ⟨hwI, hpne⟩ | ⟨hwI, hbt⟩
        · simp only [hwI, ↓reduceIte, Matrix.mul_one, (singlePauliMat_isHermitian _).eq]
          cases hpw : bp.2 w
          · exact absurd hpw hpne
          · rw [singlePauliMat_X]; exact pauliX_trace
          · rw [singlePauliMat_Y]; exact pauliY_trace
          · rw [singlePauliMat_Z]; exact pauliZ_trace
        · simp only [hwI, ↓reduceIte, hbt, pauliZBit_true, pauliZ_isHermitian.eq]
          rw [trace_mul_comm]
          simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
      rw [hprod0, mul_zero]
    · have hK0 : serverKrausOfUnitary G 1 s₀ k = 0 := by
        ext x y; simp [serverKrausOfUnitary, hk]
      simp [hK0]
  simp [hzero]

end Protocol1Proof

/-! ### Non-vacuity, sharpness (`8/9`), and Appendix A formalization note counterexample -/

/-- General sharpness theorem: for any finite graph `G`, input subset `inBase`, and added vertex
`e0`, a single-qubit `Z` attack on `w0 = Sum.inr e0` is unitary and achieves
`trapVerificationPFail = 8/9` exactly. -/
theorem trapVerification_addedZ_eq_eight_ninths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (inBase : Finset V)
    (e0 : { e : Sym2 (V × Fin 3) // e ∈ (tripleGraph G).edgeFinset }) :
    let w0 : DTVertex G := .inr e0
    let U : Matrix (Unit × (DTVertex G → Bool)) (Unit × (DTVertex G → Bool)) ℂ :=
      (1 : Matrix Unit Unit ℂ) ⊗ₖ pauliZPow (Pi.single w0 true)
    U ∈ unitaryGroup (Unit × (DTVertex G → Bool)) ℂ ∧
      trapVerificationPFail G inBase (fun _ => ketPlusProj 0) U () = 8 / 9 := by
  intro w0 U
  have hU : U ∈ unitaryGroup (Unit × (DTVertex G → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Uᴴ * U = 1
    simp only [U, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, (pauliZPow_isHermitian _).eq, pauliZPow_mul_self, one_kronecker_one]
  refine ⟨hU, ?_⟩
  have hTr : ∀ _w : DTVertex G, (ketPlusProj 0).trace = 1 :=
    fun _ => (isDensityMatrix_ketPlusProj 0).trace_eq_one
  rw [trapVerificationPFail_eq_sum G inBase (fun _ => ketPlusProj 0) hTr U ()]
  rw [Fintype.sum_unique]
  let bp0 : (DTVertex G → Bool) × (DTVertex G → SinglePauli) := (Pi.single w0 true, fun _ => .I)
  have hbp0_valid : IsValidErrIdx G inBase bp0.1 bp0.2 := by
    refine ⟨fun w hw => ?_, fun _ _ => rfl⟩
    have hne : w ≠ w0 := by
      intro h; subst h; exact not_mem_dtInputVerts_inr G inBase e0 hw
    change (Pi.single w0 true : DTVertex G → Bool) w = false
    rw [Pi.single_eq_of_ne hne]
    rfl
  have hbp0_ne : bp0 ≠ trivialErrIdx G := by
    intro h
    have := congr_fun (congrArg Prod.fst h) w0
    simp [bp0] at this
  have hK : serverKrausOfUnitary G U () () = dtErrorBasis G inBase bp0.1 bp0.2 := by
    ext x y
    simp only [serverKrausOfUnitary, U, kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      dtErrorBasis_eq_tensorOp, bp0, ← tensorOp_pauliZBit]
    congr 1
    ext w a b
    by_cases hw : w ∈ dtInputVerts G inBase
    · have hne : w ≠ w0 := by
        intro h; subst h; exact not_mem_dtInputVerts_inr G inBase e0 hw
      simp only [hw, ↓reduceIte, singlePauliMat_I, Pi.single_eq_of_ne hne]
      exact congr_fun (congr_fun pauliZBit_false a) b
    · simp only [hw, ↓reduceIte]
  have hcoeff (bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli))
      (hvalid : IsValidErrIdx G inBase bp.1 bp.2) :
      dtKrausCoeff G inBase (serverKrausOfUnitary G U () ()) bp.1 bp.2 =
        if bp = bp0 then 1 else 0 := by
    rw [hK, dtKrausCoeff, dtErrorBasis_eq_tensorOp, dtErrorBasis_eq_tensorOp,
      tensorOp_conjTranspose, tensorOp_mul, tensorOp_mul, tensorOp_trace]
    have hsite (w : DTVertex G) :
        ((if w ∈ dtInputVerts G inBase then singlePauliMat (bp.2 w) else pauliZBit (bp.1 w))ᴴ *
          (if w ∈ dtInputVerts G inBase then singlePauliMat (bp0.2 w) else pauliZBit (bp0.1 w)) *
          (if w ∈ dtInputVerts G inBase then (1 : Matrix Bool Bool ℂ) else ketPlusProj 0)).trace =
        if bp.1 w = bp0.1 w ∧ bp.2 w = bp0.2 w then
          (if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1)
        else 0 := by
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp only [hw, ↓reduceIte, hvalid.1 w hw, hbp0_valid.1 w hw, true_and,
          (singlePauliMat_isHermitian _).eq, Matrix.mul_one, trace_singlePauliMat_mul]
      · simp only [hw, ↓reduceIte, hvalid.2 w hw, hbp0_valid.2 w hw, and_true,
          (pauliZBit_isHermitian _).eq]
        cases h1 : bp.1 w <;> cases h2 : bp0.1 w
        · simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
        · rw [pauliZBit_false, pauliZBit_true, Matrix.one_mul, trace_mul_comm]
          simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · rw [pauliZBit_false, pauliZBit_true, Matrix.mul_one, trace_mul_comm]
          simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · rw [pauliZBit_true, pauliZ_mul_self, Matrix.one_mul]
          simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
    simp_rw [hsite]
    by_cases h : bp = bp0
    · subst h
      simp only [and_self, ↓reduceIte]
      rw [← Finset.prod_filter_of_ne (p := fun w => w ∈ dtInputVerts G inBase) fun w _ hne => by
        by_contra hmem; exact hne (by simp [hmem])]
      have hf : Finset.univ.filter (fun w => w ∈ dtInputVerts G inBase) =
          dtInputVerts G inBase := by
        ext w; simp
      rw [hf]
      have h2p : (∏ w ∈ dtInputVerts G inBase, if w ∈ dtInputVerts G inBase then (2 : ℂ) else 1) =
          (2 : ℂ) ^ (dtInputVerts G inBase).card := by
        calc _ = ∏ _w ∈ dtInputVerts G inBase, (2 : ℂ) :=
              Finset.prod_congr rfl fun w hw => ite_eq_left hw
          _ = _ := Finset.prod_const _
      rw [h2p, inv_mul_cancel₀ (by positivity)]
    · rw [ite_eq_right h]
      have hex : ∃ w, ¬ (bp.1 w = bp0.1 w ∧ bp.2 w = bp0.2 w) := by
        by_contra hall
        push Not at hall
        exact h (Prod.ext (funext fun w => (hall w).1) (funext fun w => (hall w).2))
      obtain ⟨w, hw⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw), mul_zero]
  rw [Finset.sum_eq_single bp0
    (fun bp hbp hne => by
      rw [hcoeff bp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbp)).2, ite_eq_right hne]
      simp)
    (fun hnot => absurd (Finset.mem_erase.mpr ⟨hbp0_ne,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp0_valid⟩⟩) hnot)]
  rw [hcoeff bp0 hbp0_valid, ite_eq_left rfl, norm_one, one_pow, one_mul]
  have hprod (π : DTColoring V) :
      ∏ w : DTVertex G, singleSiteTrapFactor G inBase π bp0.1 bp0.2 w =
        if dtNodeRole (G := G) π w0 = .T then (0 : ℝ) else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w0)]
    have hrest : ∏ w ∈ Finset.univ.erase w0, singleSiteTrapFactor G inBase π bp0.1 bp0.2 w = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      have hne : w ≠ w0 := Finset.ne_of_mem_erase hw
      by_cases hT : w ∈ trapSet G π
      · by_cases hI : w ∈ dtInputVerts G inBase
        · rw [singleSiteTrapFactor_of_trap_input G hT hI]
        · have h0 : (Pi.single w0 true : DTVertex G → Bool) w = false := by
            rw [Pi.single_eq_of_ne hne]; rfl
          rw [singleSiteTrapFactor_of_trap_resource G hT hI]
          simp [bp0, h0]
      · exact singleSiteTrapFactor_of_not_trap G hT
    rw [hrest, mul_one]
    have hw0I : w0 ∉ dtInputVerts G inBase := not_mem_dtInputVerts_inr G inBase e0
    by_cases hT : w0 ∈ trapSet G π
    · have hr : dtNodeRole (G := G) π w0 = .T := (mem_trapSet_iff G π w0).mp hT
      rw [singleSiteTrapFactor_of_trap_resource G hT hw0I]
      simp [bp0, hr]
    · have hr : dtNodeRole (G := G) π w0 ≠ .T := by rwa [mem_trapSet_iff] at hT
      rw [singleSiteTrapFactor_of_not_trap G hT]
      simp [hr]
  simp_rw [hprod]
  have hcount :
      ∑ π : DTColoring V, (if dtNodeRole (G := G) π w0 = .T then (0 : ℝ) else 1) =
        (Fintype.card (DTColoring V) : ℝ) -
          ((Finset.univ.filter fun π : DTColoring V =>
            dtNodeRole (G := G) π w0 = .T).card : ℝ) := by
    have h1 : ∀ π : DTColoring V,
        (if dtNodeRole (G := G) π w0 = .T then (0 : ℝ) else 1) =
          1 - (if dtNodeRole (G := G) π w0 = .T then (1 : ℝ) else 0) := by
      intro π; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_boole]
  have h9 : ((Finset.univ.filter fun π : DTColoring V =>
      dtNodeRole (G := G) π w0 = .T).card : ℝ) * 9 =
      (Fintype.card (DTColoring V) : ℝ) := by
    exact_mod_cast dt_added_trap_prob G e0
  have hpos : (0 : ℝ) < (Fintype.card (DTColoring V) : ℝ) := by positivity
  rw [hcount]
  have hsub : (Fintype.card (DTColoring V) : ℝ) -
      ((Finset.univ.filter fun π : DTColoring V =>
        dtNodeRole (G := G) π w0 = .T).card : ℝ) =
      (8 / 9 : ℝ) * (Fintype.card (DTColoring V) : ℝ) := by linarith
  rw [hsub]
  field_simp [hpos.ne']

/-- **Non-vacuity and tightness witness**: on the complete graph `K₂` (`Fin 2`, `1` edge, `1`
input vertex `0`), a single-qubit `Z` attack on an added vertex is unitary and achieves
`trapVerificationPFail = 8/9` exactly (demonstrating both joint non-vacuity and tightness). -/
theorem trapVerification_tightness_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let e0 : { e : Sym2 (Fin 2 × Fin 3) // e ∈ (tripleGraph G).edgeFinset } :=
      ⟨s((0, 0), (1, 0)), by rw [SimpleGraph.mem_edgeFinset]; exact show (0 : Fin 2) ≠ 1 by decide⟩
    let w0 : DTVertex G := .inr e0
    let U : Matrix (Unit × (DTVertex G → Bool)) (Unit × (DTVertex G → Bool)) ℂ :=
      (1 : Matrix Unit Unit ℂ) ⊗ₖ pauliZPow (Pi.single w0 true)
    U ∈ unitaryGroup (Unit × (DTVertex G → Bool)) ℂ ∧
      trapVerificationPFail G {0} (fun _ => ketPlusProj 0) U () = 8 / 9 :=
  trapVerification_addedZ_eq_eight_ninths (⊤ : SimpleGraph (Fin 2)) {0}
    ⟨s((0, 0), (1, 0)), by rw [SimpleGraph.mem_edgeFinset]; exact show (0 : Fin 2) ≠ 1 by decide⟩

/-- **Formalization Note Counterexample (Appendix A intermediate steps `main.tex:690, 698`)**:
On two unencrypted resource qubits in `|++⟩`, the controlled-`Z` unitary in the `X`-basis
`Ω = |+⟩⟨+| ⊗ Z + |-⟩⟨-| ⊗ I = (1/2)(I⊗I + I⊗Z - X⊗I + X⊗Z)` is unitary and acts on `|++⟩`
identically to `I ⊗ Z` (total error probability `1`, giving `p_fail = 8/9` when qubit `1` is an
added vertex). However, in the full Pauli expansion `Ω = ∑_{p, q} α_{p, q} (σ_p ⊗ σ_q)`, the
diagonal sum of squared coefficients over `E = {(p, q) | p ∈ {Y, Z} ∨ q ∈ {Y, Z}}` is only
`|α_{I, Z}|² + |α_{X, Z}|² = 1/4 + 1/4 = 1/2 < 1`, because the `I` vs `X` cross-term does not
vanish on unencrypted `|+⟩⟨+|`. Thus the literal RHS of eq. (698) yields `4/9 < 8/9`, while
`trapVerification_pFail_le_eight_ninths` proves the headline `p_fail ≤ 8/9` bound via the
`{Z^b |+⟩}` collapse. -/
theorem appendixA_fullPauliDiag_counterexample :
    let Ω : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      ketPlusProj 0 ⊗ₖ pauliZ + ketPlusProj Real.pi ⊗ₖ (1 : Matrix Bool Bool ℂ)
    let α : SinglePauli → SinglePauli → ℂ :=
      fun p q => (4⁻¹ : ℂ) * ((singlePauliMat p ⊗ₖ singlePauliMat q) * Ω).trace
    Ω ∈ unitaryGroup (Bool × Bool) ℂ ∧
      Ω * (ketPlusProj 0 ⊗ₖ ketPlusProj 0) * Ωᴴ =
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) * (ketPlusProj 0 ⊗ₖ ketPlusProj 0) *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ)ᴴ ∧
      (∑ p : SinglePauli, ∑ q : SinglePauli,
        if (p = .Y ∨ p = .Z ∨ q = .Y ∨ q = .Z) then ‖α p q‖ ^ 2 else 0) = (1 / 2 : ℝ) := by
  intro Ω α
  have hpp : ketPlusProj 0 * ketPlusProj 0 = ketPlusProj 0 := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, ketPlusProj_apply]
  have hmm : ketPlusProj Real.pi * ketPlusProj Real.pi = ketPlusProj Real.pi := by
    ext a b
    have h1 : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have h2 : Complex.exp (-(Complex.I * ↑Real.pi)) = -1 := by
      rw [Complex.exp_neg, h1, inv_neg, inv_one]
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, ketPlusProj_apply, h1, h2] <;> norm_num
  have hpm : ketPlusProj 0 * ketPlusProj Real.pi = 0 := by
    ext a b
    have h1 : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have h2 : Complex.exp (-(Complex.I * ↑Real.pi)) = -1 := by
      rw [Complex.exp_neg, h1, inv_neg, inv_one]
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, ketPlusProj_apply, h1, h2]
  have hmp : ketPlusProj Real.pi * ketPlusProj 0 = 0 := by
    ext a b
    have h1 : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have h2 : Complex.exp (-(Complex.I * ↑Real.pi)) = -1 := by
      rw [Complex.exp_neg, h1, inv_neg, inv_one]
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, ketPlusProj_apply, h1, h2]
  have hsum_id : ketPlusProj 0 + ketPlusProj Real.pi = 1 := by
    simpa using ketPlusProj_add_ketPlusProj_pi 0
  have hΩ_herm : Ω.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Ω, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one,
      (isDensityMatrix_ketPlusProj _).posSemidef.isHermitian.eq, pauliZ_isHermitian.eq]
  have hΩ_sq : Ω * Ω = 1 := by
    simp only [Ω, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hpp, hmm, hpm, hmp,
      pauliZ_mul_self, Matrix.mul_one, Matrix.one_mul, zero_kronecker, add_zero, zero_add]
    have hdist : ketPlusProj 0 ⊗ₖ (1 : Matrix Bool Bool ℂ) +
        ketPlusProj Real.pi ⊗ₖ (1 : Matrix Bool Bool ℂ) =
        (ketPlusProj 0 + ketPlusProj Real.pi) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [add_mul]
    rw [hdist, hsum_id, one_kronecker_one]
  refine ⟨hΩ_herm.mem_unitaryGroup_of_mul_self hΩ_sq, ?_, ?_⟩
  · rw [hΩ_herm.eq]
    simp only [Ω, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hpp, hmp, hpm,
      zero_kronecker, add_zero, Matrix.one_mul, Matrix.mul_one, conjTranspose_kronecker,
      conjTranspose_one, pauliZ_isHermitian.eq]
  · have hα (p q : SinglePauli) :
        α p q = (4⁻¹ : ℂ) *
          ((singlePauliMat p * ketPlusProj 0).trace * (singlePauliMat q * pauliZ).trace +
            (singlePauliMat p * ketPlusProj Real.pi).trace * (singlePauliMat q).trace) := by
      simp only [α, Ω, Matrix.mul_add, trace_add, ← mul_kronecker_mul, Matrix.mul_one]
      have htr_kron (A B : Matrix Bool Bool ℂ) : (A ⊗ₖ B).trace = A.trace * B.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          Finset.sum_mul_sum]
      rw [htr_kron, htr_kron]
    have htr_p0 (p : SinglePauli) :
        (singlePauliMat p * ketPlusProj 0).trace =
          match p with | .I => 1 | .X => 1 | .Y => 0 | .Z => 0 := by
      rw [trace_mul_comm, trace_ketPlusProj_singlePauliMat]
      cases p <;> simp
    have htr_ppi (p : SinglePauli) :
        (singlePauliMat p * ketPlusProj Real.pi).trace =
          match p with | .I => 1 | .X => -1 | .Y => 0 | .Z => 0 := by
      rw [trace_mul_comm, trace_ketPlusProj_singlePauliMat]
      cases p <;> simp
    have htr_qz (q : SinglePauli) :
        (singlePauliMat q * pauliZ).trace = if q = .Z then 2 else 0 := by
      rw [← singlePauliMat_Z]
      exact trace_singlePauliMat_mul q .Z
    have htr_q (q : SinglePauli) : (singlePauliMat q).trace = if q = .I then 2 else 0 := by
      have h := trace_singlePauliMat_mul q .I
      simpa using h
    have hα_val (p q : SinglePauli) :
        α p q =
          match p, q with
          | .I, .I => 2⁻¹
          | .I, .Z => 2⁻¹
          | .X, .I => -2⁻¹
          | .X, .Z => 2⁻¹
          | _, _ => 0 := by
      rw [hα, htr_p0, htr_ppi, htr_qz, htr_q]
      cases p <;> cases q <;> norm_num
    simp_rw [sum_singlePauli, hα_val]
    norm_num

end Papers.arxiv_2506_21988
