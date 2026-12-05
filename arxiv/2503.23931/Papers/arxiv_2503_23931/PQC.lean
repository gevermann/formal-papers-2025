module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Sweke, Seongwook Shin, Elies
   Gil-Fuster, "Kernel-based dequantization of variational QML without Random Fourier Features",
   arXiv:2503.23931, https://arxiv.org/abs/2503.23931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2503_23931.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PQC Fourier Models, Linearity, PQC-Inspired Kernels, and RKHS Characterization

This module formalizes Section 2 of Sweke, Shin, and Gil-Fuster (`arXiv:2503.23931`):

* Unitarity and spectral decomposition of Hamiltonian data-encoding gates `V(t) = exp(-i t H)`
  (Section 2.7, Eq. 15).
* Construction of the Cartesian product frequency grid `Ω̃_D = Ω̃^(1)_D × ... × Ω̃^(d)_D` from
  a `DataEncodingStrategy`, its odd-cardinality symmetric labeling, and the exact Fourier
  representation `f_θ(x) = ∑_{ω ∈ Ω̃_D} c_ω(θ) e^{i ⟨ω, x⟩}` with conjugate symmetry
  `c_{-ω}(θ) = conj (c_ω(θ))` (Sections 2.1 and 2.7, Eqs. 1, 2, 16–20).
* Existence of a mirror-pair splitting `Ω̃_D = Ω_D ∪ (-Ω_D)` for every `SymmetricFreqGrid` and
  linearity of PQC models `f_θ(x) = ⟨c(θ), φ_Ω(x)⟩` (Section 2.2, Eqs. 3–7).
* Positive semidefiniteness of `K_{(φ, A)}`, exact RKHS characterization in Mathlib's
  `RKHS.OfKernel` via `TauCeti.posSemidef_positiveDefiniteKernelOperator` (Sections 2.3–2.4),
  and closed-form, normalization, shift-invariance, canonical-case, and `φ^(1)` / `φ^(2)`
  inner-product identities for reweighted PQC-inspired kernels `K_{(Ω, w)}`
  (Section 2.3, Eqs. 8–13).
-/

public section

namespace Papers.arxiv_2503_23931

open scoped ComplexConjugate Matrix

/-! ### Spectral expansion and unitarity of Hamiltonian encoding gates -/

/-- Spectral decomposition of a Hamiltonian time-evolution gate `exp(-i t H)` for a Hermitian
matrix `H` (Section 2.7, Eq. 15). -/
theorem encodingGate_spectral {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    encodingGate H t =
      (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        Matrix.diagonal (fun a ↦ Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues a : ℂ))) *
        (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)ᴴ := by
  let U : Matrix (Fin q) (Fin q) ℂ := hH.eigenvectorUnitary
  let ev : Fin q → ℝ := hH.eigenvalues
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul, hU_mul'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hspec : H = U * Matrix.diagonal (fun a ↦ (ev a : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hsmul : (-Complex.I * (t : ℂ)) • H =
      U * Matrix.diagonal (fun a ↦ -Complex.I * (t : ℂ) * (ev a : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [encodingGate_eq_exp, hsmul, Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, hU_inv]
  have hexp_pi : NormedSpace.exp (fun a : Fin q ↦ -Complex.I * (t : ℂ) * (ev a : ℂ)) =
      fun a ↦ Complex.exp (-Complex.I * (t : ℂ) * (ev a : ℂ)) := by
    let v : Fin q → ℂ := fun a ↦ -Complex.I * (t : ℂ) * (ev a : ℂ)
    have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]
      intro b
      simpa [v, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_summable (𝔸 := ℂ) (v b)
    have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹) • v ^ n) (NormedSpace.exp v) := by
      rw [NormedSpace.exp_eq_tsum_rat]
      exact hsum.hasSum
    funext a
    have hhas_a : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹) • (v a) ^ n) (NormedSpace.exp v a) := by
      simpa [Function.comp_def, Pi.evalAddMonoidHom_apply, Pi.smul_apply, Pi.pow_apply] using
        hhas.map (Pi.evalAddMonoidHom (fun _ : Fin q ↦ ℂ) a) (continuous_apply a)
    change NormedSpace.exp v a = Complex.exp (v a)
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat (𝔸 := ℂ)]
    exact hhas_a.tsum_eq.symm
  rw [hexp_pi]

/-- Every Hamiltonian data-encoding gate `exp(-i t H)` for Hermitian `H` is unitary. -/
theorem encodingGate_mem_unitaryGroup {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    encodingGate H t ∈ Matrix.unitaryGroup (Fin q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hspec := encodingGate_spectral hH t
  let U : Matrix (Fin q) (Fin q) ℂ := hH.eigenvectorUnitary
  let d : Fin q → ℂ := fun a ↦ Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues a : ℂ))
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hd : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ d i * star d i) = fun _ ↦ (1 : ℂ) := by
      funext a
      simp only [d, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    rw [h1, Matrix.diagonal_one]
  calc
    encodingGate H t * (encodingGate H t)ᴴ
        = (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)ᴴ := by rw [hspec]
    _ = U * Matrix.diagonal d * (Uᴴ * U) * (Matrix.diagonal d)ᴴ * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Uᴴ := by rw [hd, Matrix.mul_one]
    _ = 1 := hU_mul

/-- Every prefix circuit operator `pqcPrefixUnitary C θ x m hm` is unitary. -/
theorem pqcPrefixUnitary_mem_unitaryGroup {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (m : ℕ) (hm : m ≤ C.depth),
      pqcPrefixUnitary C θ x m hm ∈ Matrix.unitaryGroup (Fin q) ℂ
  | 0, _ => by
      rw [pqcPrefixUnitary_zero]
      exact (C.varUnitary θ 0).prop
  | m + 1, hm => by
      rw [pqcPrefixUnitary_succ]
      refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (C.varUnitary θ _).prop ?_) ?_
      · exact encodingGate_mem_unitaryGroup
          (C.strategy.hamiltonian_isHermitian _ _) _
      · exact pqcPrefixUnitary_mem_unitaryGroup C θ x m (Nat.le_of_succ_le hm)

/-- The full PQC circuit operator `U(x, θ)` is unitary. -/
theorem pqcUnitary_mem_unitaryGroup {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcUnitary C θ x ∈ Matrix.unitaryGroup (Fin q) ℂ := by
  rw [pqcUnitary_eq_prefix]
  exact pqcPrefixUnitary_mem_unitaryGroup C θ x C.depth le_rfl

/-- Because the observable `O` is Hermitian, the complex expectation value
`⟨0 | U(x, θ)† O U(x, θ) | 0⟩` is real (Section 2.1, Eq. 1). -/
theorem pqcExpectationComplex_eq_ofReal {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    pqcExpectationComplex C hq θ x = (pqcModel C hq θ x : ℂ) := by
  have hH : ((pqcUnitary C θ x)ᴴ * C.observable * pqcUnitary C θ x)ᴴ =
      (pqcUnitary C θ x)ᴴ * C.observable * pqcUnitary C θ x := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, C.observable_isHermitian.eq, Matrix.mul_assoc]
  have hconj : conj (pqcExpectationComplex C hq θ x) = pqcExpectationComplex C hq θ x := by
    rw [pqcExpectationComplex_eq]
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
      congrFun (congrFun hH ⟨0, hq⟩) ⟨0, hq⟩
  rw [pqcModel_eq_re]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-! ### Cartesian frequency grid of a Hamiltonian data-encoding strategy -/

/-- Sum of one chosen eigenvalue per encoding Hamiltonian in coordinate `j`
(Section 2.7). -/
noncomputable def DataEncodingStrategy.coordEigSum {d q : ℕ} (D : DataEncodingStrategy d q)
    (j : Fin d) (idx : Fin (D.numGates j) → Fin q) : ℝ :=
  ∑ k : Fin (D.numGates j), (D.hamiltonian_isHermitian j k).eigenvalues (idx k)

/-- The 1D coordinate frequency set `Ω̃^(j)_D ⊂ ℝ` consisting of all differences of eigenvalue
sums of the Hamiltonians encoding coordinate `j` (Section 2.7, Eq. 16). -/
noncomputable def DataEncodingStrategy.coordFreqSet {d q : ℕ} (D : DataEncodingStrategy d q)
    (j : Fin d) : Finset ℝ := by
  classical
  exact Finset.univ.image fun p : (Fin (D.numGates j) → Fin q) × (Fin (D.numGates j) → Fin q) ↦
    D.coordEigSum j p.1 - D.coordEigSum j p.2

/-- Membership characterization for `D.coordFreqSet j`. -/
theorem DataEncodingStrategy.mem_coordFreqSet_iff {d q : ℕ} (D : DataEncodingStrategy d q)
    (j : Fin d) (r : ℝ) :
    r ∈ D.coordFreqSet j ↔
      ∃ p qIdx : Fin (D.numGates j) → Fin q,
        (∑ k : Fin (D.numGates j), (D.hamiltonian_isHermitian j k).eigenvalues (p k)) -
          (∑ k : Fin (D.numGates j), (D.hamiltonian_isHermitian j k).eigenvalues (qIdx k)) = r := by
  classical
  simp [coordFreqSet, coordEigSum]

/-- `0 ∈ Ω̃^(j)_D` for every coordinate `j` (when `0 < q`). -/
theorem DataEncodingStrategy.zero_mem_coordFreqSet {d q : ℕ} (D : DataEncodingStrategy d q)
    (hq : 0 < q) (j : Fin d) :
    (0 : ℝ) ∈ D.coordFreqSet j := by
  classical
  rw [coordFreqSet, Finset.mem_image]
  let idx : Fin (D.numGates j) → Fin q := fun _ ↦ ⟨0, hq⟩
  exact ⟨(idx, idx), Finset.mem_univ _, sub_self _⟩

/-- Every coordinate frequency set `Ω̃^(j)_D` is closed under negation. -/
theorem DataEncodingStrategy.neg_mem_coordFreqSet {d q : ℕ} (D : DataEncodingStrategy d q)
    (j : Fin d) {ω : ℝ} (hω : ω ∈ D.coordFreqSet j) :
    -ω ∈ D.coordFreqSet j := by
  classical
  rw [coordFreqSet, Finset.mem_image] at hω ⊢
  obtain ⟨⟨a, b⟩, _, rfl⟩ := hω
  exact ⟨(b, a), Finset.mem_univ _, (neg_sub _ _).symm⟩

/-- Canonical odd-cardinality symmetric labeling of a finite set `P ⊂ (0, ∞)` extended to
`(-P) ∪ {0} ∪ P` (Section 2.7, Eqs. 18–19). -/
private noncomputable def symmetricPosLabel (P : Finset ℝ) :
    Fin (2 * P.card + 1) → ℝ :=
  let e : Fin P.card ≃o P := P.orderIsoOfFin rfl
  fun k ↦
    if _hlt : k.val < P.card then
      -(e ⟨P.card - 1 - k.val, by omega⟩ : ℝ)
    else if _heq : k.val = P.card then
      0
    else
      (e ⟨k.val - P.card - 1, by omega⟩ : ℝ)

private theorem symmetricPosLabel_center (P : Finset ℝ) :
    symmetricPosLabel P (symCenter P.card) = 0 := by
  unfold symmetricPosLabel
  simp [symCenter_val]

private theorem symmetricPosLabel_rev (P : Finset ℝ) (k : Fin (2 * P.card + 1)) :
    symmetricPosLabel P k.rev = -symmetricPosLabel P k := by
  have hval : k.rev.val = 2 * P.card - k.val := by
    simp only [Fin.val_rev]
    omega
  unfold symmetricPosLabel
  by_cases hlt : k.val < P.card
  · have h1 : ¬ (k.rev.val < P.card) := by omega
    have h2 : k.rev.val ≠ P.card := by omega
    have hidx : (⟨k.rev.val - P.card - 1, by omega⟩ : Fin P.card) =
        ⟨P.card - 1 - k.val, by omega⟩ := by
      ext; dsimp; omega
    simp only [hlt, ↓reduceDIte, h1, h2, hidx, neg_neg]
  · by_cases heq : k.val = P.card
    · have hrev : k.rev.val = P.card := by omega
      simp only [heq, hrev, lt_irrefl, ↓reduceDIte, neg_zero]
    · have h1 : k.rev.val < P.card := by omega
      have hidx : (⟨P.card - 1 - k.rev.val, by omega⟩ : Fin P.card) =
          ⟨k.val - P.card - 1, by omega⟩ := by
        ext; dsimp; omega
      simp only [hlt, ↓reduceDIte, heq, h1, hidx]

private theorem symmetricPosLabel_strictMono {P : Finset ℝ} (hP : ∀ a ∈ P, 0 < a) :
    StrictMono (symmetricPosLabel P) := by
  set e : Fin P.card ≃o P := P.orderIsoOfFin rfl
  have hpos : ∀ i : Fin P.card, (0 : ℝ) < (e i : ℝ) := fun i ↦ hP _ (e i).prop
  intro k₁ k₂ hlt
  change k₁.val < k₂.val at hlt
  unfold symmetricPosLabel
  by_cases h1 : k₁.val < P.card
  · by_cases h2 : k₂.val < P.card
    · simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨P.card - 1 - k₂.val, by omega⟩ : Fin P.card) <
          ⟨P.card - 1 - k₁.val, by omega⟩ := by
        change P.card - 1 - k₂.val < P.card - 1 - k₁.val
        omega
      have he : (e ⟨P.card - 1 - k₂.val, by omega⟩ : ℝ) <
          (e ⟨P.card - 1 - k₁.val, by omega⟩ : ℝ) := e.strictMono hidx
      linarith
    · by_cases h2eq : k₂.val = P.card
      · simp only [h1, h2eq, lt_irrefl, ↓reduceDIte]
        have := hpos ⟨P.card - 1 - k₁.val, by omega⟩
        linarith
      · simp only [h1, h2, h2eq, ↓reduceDIte]
        have := hpos ⟨P.card - 1 - k₁.val, by omega⟩
        have := hpos ⟨k₂.val - P.card - 1, by omega⟩
        linarith
  · by_cases h1eq : k₁.val = P.card
    · have h2 : ¬ (k₂.val < P.card) := by omega
      have h2eq : k₂.val ≠ P.card := by omega
      simp only [h1eq, lt_irrefl, h2, h2eq, ↓reduceDIte]
      exact hpos ⟨k₂.val - P.card - 1, by omega⟩
    · have h2 : ¬ (k₂.val < P.card) := by omega
      have h2eq : k₂.val ≠ P.card := by omega
      simp only [h1, h1eq, h2, h2eq, ↓reduceDIte]
      have hidx : (⟨k₁.val - P.card - 1, by omega⟩ : Fin P.card) <
          ⟨k₂.val - P.card - 1, by omega⟩ := by
        change k₁.val - P.card - 1 < k₂.val - P.card - 1
        omega
      exact e.strictMono hidx

private theorem symmetricPosLabel_mem_iff {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (a : ℝ) :
    (∃ k, symmetricPosLabel (S.filter (fun r : ℝ ↦ 0 < r)) k = a) ↔ a ∈ S := by
  set P := S.filter (fun r : ℝ ↦ 0 < r)
  set e : Fin P.card ≃o P := P.orderIsoOfFin rfl
  constructor
  · rintro ⟨k, rfl⟩
    unfold symmetricPosLabel
    by_cases h1 : k.val < P.card
    · simp only [h1, ↓reduceDIte]
      exact hneg _ (Finset.mem_filter.mp (e ⟨P.card - 1 - k.val, by omega⟩).prop).1
    · by_cases h2 : k.val = P.card
      · simp only [h2, lt_irrefl, ↓reduceDIte]
        exact h0
      · simp only [h1, h2, ↓reduceDIte]
        exact (Finset.mem_filter.mp (e ⟨k.val - P.card - 1, by omega⟩).prop).1
  · intro ha
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hmem : -a ∈ P := Finset.mem_filter.mpr ⟨hneg a ha, neg_pos.mpr hlt⟩
      let i : Fin P.card := e.symm ⟨-a, hmem⟩
      refine ⟨⟨P.card - 1 - i.val, by omega⟩, ?_⟩
      have h1 : P.card - 1 - i.val < P.card := by omega
      have hidx : (⟨P.card - 1 - (P.card - 1 - i.val), by omega⟩ : Fin P.card) = i := by
        ext; dsimp; omega
      unfold symmetricPosLabel
      simp only [h1, ↓reduceDIte, hidx]
      have hei : (e i : ℝ) = -a := congrArg Subtype.val (e.apply_symm_apply ⟨-a, hmem⟩)
      rw [hei, neg_neg]
    · exact ⟨symCenter P.card, symmetricPosLabel_center P⟩
    · have hmem : a ∈ P := Finset.mem_filter.mpr ⟨ha, hgt⟩
      let i : Fin P.card := e.symm ⟨a, hmem⟩
      refine ⟨⟨P.card + 1 + i.val, by omega⟩, ?_⟩
      have h1 : ¬ (P.card + 1 + i.val < P.card) := by omega
      have h2 : P.card + 1 + i.val ≠ P.card := by omega
      have hidx : (⟨P.card + 1 + i.val - P.card - 1, by omega⟩ : Fin P.card) = i := by
        ext; dsimp; omega
      unfold symmetricPosLabel
      simp only [h1, h2, ↓reduceDIte, hidx]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨a, hmem⟩)

/-- The canonical `SymmetricFreqGrid d` determined by a Hamiltonian data-encoding strategy `D`
(Section 2.7, Eqs. 16–20). -/
noncomputable def DataEncodingStrategy.toSymmetricFreqGrid {d q : ℕ}
    (D : DataEncodingStrategy d q) (_hq : 0 < q) : SymmetricFreqGrid d where
  halfCount j := ((D.coordFreqSet j).filter (fun a : ℝ ↦ 0 < a)).card
  coordFreq j := symmetricPosLabel ((D.coordFreqSet j).filter (fun a : ℝ ↦ 0 < a))
  coordFreq_center _ := symmetricPosLabel_center _
  coordFreq_rev _ k := symmetricPosLabel_rev _ k
  coordFreq_injective _ :=
    (symmetricPosLabel_strictMono fun _ ha ↦ (Finset.mem_filter.mp ha).2).injective

/-- Cartesian product characterization of `(D.toSymmetricFreqGrid hq).fullSet`:
`ω ∈ Ω̃_D ↔ ∀ j, ω_j ∈ Ω̃^(j)_D` (Section 2.7, Eq. 16). -/
theorem DataEncodingStrategy.mem_fullSet_toSymmetricFreqGrid {d q : ℕ}
    (D : DataEncodingStrategy d q) (hq : 0 < q) (ω : EuclideanSpace ℝ (Fin d)) :
    ω ∈ (D.toSymmetricFreqGrid hq).fullSet ↔ ∀ j : Fin d, ω j ∈ D.coordFreqSet j := by
  constructor
  · intro hω j
    rw [SymmetricFreqGrid.mem_fullSet_iff] at hω
    obtain ⟨k, rfl⟩ := hω
    rw [SymmetricFreqGrid.freqVec_apply]
    exact (symmetricPosLabel_mem_iff (D.zero_mem_coordFreqSet hq j)
      (fun a ha ↦ D.neg_mem_coordFreqSet j ha) _).mp ⟨k j, rfl⟩
  · intro hω
    have hcoord : ∀ j : Fin d, ∃ k : Fin ((D.toSymmetricFreqGrid hq).localDim j),
        (D.toSymmetricFreqGrid hq).coordFreq j k = ω j := fun j ↦
      (symmetricPosLabel_mem_iff (D.zero_mem_coordFreqSet hq j)
        (fun a ha ↦ D.neg_mem_coordFreqSet j ha) (ω j)).mpr (hω j)
    choose k hk using hcoord
    rw [SymmetricFreqGrid.mem_fullSet_iff]
    refine ⟨k, ?_⟩
    ext j
    rw [SymmetricFreqGrid.freqVec_apply]
    exact hk j

/-! ### Fourier representation of Hamiltonian-encoded PQC models (Section 2.1, Eq. 2) -/

/-- Eigenvalue `λ_r(a)` of the `r`-th data-encoding Hamiltonian in circuit `C`. -/
private noncomputable def gateEig {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (r : Fin C.depth) (a : Fin q) : ℝ :=
  (C.strategy.hamiltonian_isHermitian (C.gateOrder r).1 (C.gateOrder r).2).eigenvalues a

/-- Eigenvector unitary `U_r` diagonalizing the `r`-th data-encoding Hamiltonian in `C`. -/
private noncomputable def gateEigU {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (r : Fin C.depth) : Matrix (Fin q) (Fin q) ℂ :=
  (C.strategy.hamiltonian_isHermitian (C.gateOrder r).1 (C.gateOrder r).2).eigenvectorUnitary

/-- Data-independent prefix path amplitude for `pqcPrefixUnitary` along eigenstate path
`s : Fin m → Fin q`. -/
private noncomputable def prefixPathAmp {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) :
    (m : ℕ) → (hm : m ≤ C.depth) → (Fin m → Fin q) → Matrix (Fin q) (Fin q) ℂ
  | 0, _, _ => (C.varUnitary θ 0 : Matrix (Fin q) (Fin q) ℂ)
  | m + 1, hm, s =>
      let r : Fin C.depth := ⟨m, hm⟩
      let a : Fin q := s (Fin.last m)
      let P : Matrix (Fin q) (Fin q) ℂ :=
        Matrix.of fun i j ↦ gateEigU C r i a * star (gateEigU C r j a)
      (C.varUnitary θ ⟨m + 1, Nat.lt_succ_of_le hm⟩ : Matrix (Fin q) (Fin q) ℂ) * P *
        prefixPathAmp C θ m (Nat.le_of_succ_le hm) (fun t ↦ s t.castSucc)

/-- Rank-1 spectral projector sum expansion for a diagonalized encoding gate. -/
private theorem encodingGate_eq_sum_proj {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    encodingGate H t =
      ∑ a : Fin q, Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues a : ℂ)) •
        Matrix.of (fun i j ↦
          (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) i a *
            star ((hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) j a)) := by
  rw [encodingGate_spectral hH t]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Prefix Fourier expansion of the circuit unitary `pqcPrefixUnitary`. -/
private theorem pqcPrefixUnitary_eq_sum_paths {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (m : ℕ) (hm : m ≤ C.depth),
      pqcPrefixUnitary C θ x m hm =
        ∑ s : Fin m → Fin q,
          Complex.exp (-Complex.I *
            ∑ r : Fin m,
              ((x (C.gateOrder ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 : ℂ) *
                (gateEig C ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (s r) : ℂ))) •
            prefixPathAmp C θ m hm s
  | 0, _ => by
      simp [pqcPrefixUnitary_zero, prefixPathAmp]
  | m + 1, hm => by
      rw [pqcPrefixUnitary_succ]
      have hgate := encodingGate_eq_sum_proj
        (C.strategy.hamiltonian_isHermitian (C.gateOrder ⟨m, hm⟩).1 (C.gateOrder ⟨m, hm⟩).2)
        (x (C.gateOrder ⟨m, hm⟩).1)
      rw [hgate, pqcPrefixUnitary_eq_sum_paths C θ x m (Nat.le_of_succ_le hm)]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      let e : (Fin (m + 1) → Fin q) ≃ Fin q × (Fin m → Fin q) :=
        { toFun := fun s ↦ (s (Fin.last m), fun t ↦ s t.castSucc)
          invFun := fun p ↦ Fin.snoc p.2 p.1
          left_inv := fun s ↦ by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc]
            · intro j; simp [Fin.snoc]
          right_inv := fun ⟨a, s⟩ ↦ by
            ext
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      let gProd : Fin q × (Fin m → Fin q) → Matrix (Fin q) (Fin q) ℂ := fun p ↦
        Complex.exp (-Complex.I *
          ∑ r : Fin (m + 1),
            ((x (C.gateOrder ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 : ℂ) *
              (gateEig C ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
                (Fin.snoc (α := fun _ ↦ Fin q) p.2 p.1 r) : ℂ))) •
          prefixPathAmp C θ (m + 1) hm (Fin.snoc (α := fun _ ↦ Fin q) p.2 p.1)
      symm
      rw [Fintype.sum_equiv e _ gProd
        (fun s ↦ by
          have hs : Fin.snoc (α := fun _ ↦ Fin q) (fun t ↦ s t.castSucc) (s (Fin.last m)) = s :=
            e.left_inv s
          simp only [gProd, e, Equiv.coe_fn_mk, hs]), Fintype.sum_prod_type gProd, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [gProd]
      have hsnoc_last : Fin.snoc (α := fun _ ↦ Fin q) s a (Fin.last m) = a := by simp
      have hsnoc_cast : (fun t : Fin m ↦ Fin.snoc (α := fun _ ↦ Fin q) s a t.castSucc) = s := by
        funext t
        simp
      have hexp :
          Complex.exp (-Complex.I * (x (C.gateOrder ⟨m, hm⟩).1 : ℂ) *
              (gateEig C ⟨m, hm⟩ a : ℂ)) *
            Complex.exp (-Complex.I *
              ∑ r : Fin m,
                (x (C.gateOrder ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩).1 : ℂ) *
                  (gateEig C ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩ (s r) : ℂ)) =
          Complex.exp (-Complex.I *
            ∑ r : Fin (m + 1),
              (x (C.gateOrder ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 : ℂ) *
                (gateEig C ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
                  (Fin.snoc (α := fun _ ↦ Fin q) s a r) : ℂ)) := by
        rw [← Complex.exp_add, Fin.sum_univ_castSucc]
        congr 1
        simp only [Fin.val_castSucc, Fin.val_last, hsnoc_last]
        have hsum :
            ∑ r : Fin m,
              (x (C.gateOrder ⟨r.val, lt_of_lt_of_le (Nat.lt_succ_of_lt r.isLt) hm⟩).1 : ℂ) *
                (gateEig C ⟨r.val, lt_of_lt_of_le (Nat.lt_succ_of_lt r.isLt) hm⟩
                  (Fin.snoc (α := fun _ ↦ Fin q) s a r.castSucc) : ℂ) =
            ∑ r : Fin m,
              (x (C.gateOrder ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩).1 : ℂ) *
                (gateEig C ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩ (s r) : ℂ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Fin.snoc_castSucc]
        rw [hsum]
        ring
      simp only [prefixPathAmp, hsnoc_last, hsnoc_cast, ← hexp, smul_smul]
      rw [mul_comm (Complex.exp (-Complex.I * (x (C.gateOrder ⟨m, hm⟩).1 : ℂ) * _))]
      rfl

/-- Frequency vector associated to a pair of eigenstate paths `(s₁, s₂)`. -/
private noncomputable def pairFreqVec {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (s₁ s₂ : Fin C.depth → Fin q) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    C.strategy.coordEigSum j (fun k ↦ s₁ (C.gateOrder.symm ⟨j, k⟩)) -
      C.strategy.coordEigSum j (fun k ↦ s₂ (C.gateOrder.symm ⟨j, k⟩))

private theorem pairFreqVec_swap {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (s₁ s₂ : Fin C.depth → Fin q) :
    pairFreqVec C s₂ s₁ = -pairFreqVec C s₁ s₂ := by
  ext j
  simp [pairFreqVec]

private theorem pairFreqVec_mem_fullSet {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (s₁ s₂ : Fin C.depth → Fin q) :
    pairFreqVec C s₁ s₂ ∈ (C.strategy.toSymmetricFreqGrid hq).fullSet := by
  classical
  rw [C.strategy.mem_fullSet_toSymmetricFreqGrid hq]
  intro j
  rw [DataEncodingStrategy.coordFreqSet, Finset.mem_image]
  exact ⟨(fun k ↦ s₁ (C.gateOrder.symm ⟨j, k⟩), fun k ↦ s₂ (C.gateOrder.symm ⟨j, k⟩)),
    Finset.mem_univ _, rfl⟩

private theorem inner_pairFreqVec {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (s₁ s₂ : Fin C.depth → Fin q) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (pairFreqVec C s₁ s₂) x =
      ∑ r : Fin C.depth,
        (gateEig C r (s₁ r) - gateEig C r (s₂ r)) * x (C.gateOrder r).1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, pairFreqVec, WithLp.ofLp_toLp,
    DataEncodingStrategy.coordEigSum]
  have h1 :
      ∑ j : Fin d,
        x j * (∑ k : Fin (C.strategy.numGates j),
          (C.strategy.hamiltonian_isHermitian j k).eigenvalues (s₁ (C.gateOrder.symm ⟨j, k⟩)) -
        ∑ k : Fin (C.strategy.numGates j),
          (C.strategy.hamiltonian_isHermitian j k).eigenvalues (s₂ (C.gateOrder.symm ⟨j, k⟩))) =
      ∑ p : Σ j : Fin d, Fin (C.strategy.numGates j),
        ((C.strategy.hamiltonian_isHermitian p.1 p.2).eigenvalues (s₁ (C.gateOrder.symm p)) -
         (C.strategy.hamiltonian_isHermitian p.1 p.2).eigenvalues (s₂ (C.gateOrder.symm p))) *
          x p.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, ← Equiv.sum_comp C.gateOrder]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [gateEig]

/-- **Fourier Representation Theorem for Hamiltonian-Encoded PQC Models**
(Section 2.1, Eq. 2 and Section 2.7, Eq. 16):
Every PQC model `f_θ(x) = ⟨0 | U(x, θ)† O U(x, θ) | 0⟩` with Hamiltonian data-encoding strategy
`D` admits a finite Fourier expansion over the Cartesian product frequency grid
`Ω̃_D = Ω̃^(1)_D × ... × Ω̃^(d)_D` with conjugate-symmetric coefficients
`c_{-ω}(θ) = conj (c_ω(θ))`. -/
theorem pqcModel_fourier_rep {d q : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (θ : Θ) :
    ∃ c : EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ ω ∈ (C.strategy.toSymmetricFreqGrid hq).fullSet, c (-ω) = conj (c ω)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        (pqcModel C hq θ x : ℂ) =
          ∑ ω ∈ (C.strategy.toSymmetricFreqGrid hq).fullSet,
            c ω * Complex.exp (Complex.I * (inner ℝ ω x : ℂ)) := by
  classical
  let G := C.strategy.toSymmetricFreqGrid hq
  let A : (Fin C.depth → Fin q) → Fin q → ℂ :=
    fun s a ↦ prefixPathAmp C θ C.depth le_rfl s a ⟨0, hq⟩
  let pairAmp : (Fin C.depth → Fin q) × (Fin C.depth → Fin q) → ℂ :=
    fun p ↦ ∑ a : Fin q, ∑ b : Fin q, conj (A p.1 a) * C.observable a b * A p.2 b
  let c : EuclideanSpace ℝ (Fin d) → ℂ := fun ω ↦
    ∑ p ∈ Finset.univ.filter (fun p : (Fin C.depth → Fin q) × (Fin C.depth → Fin q) ↦
      pairFreqVec C p.1 p.2 = ω), pairAmp p
  refine ⟨c, ?_, ?_⟩
  · intro ω _
    have hconj : ∀ p : (Fin C.depth → Fin q) × (Fin C.depth → Fin q),
        conj (pairAmp p) = pairAmp (p.2, p.1) := by
      intro ⟨s₁, s₂⟩
      simp only [pairAmp, map_sum, map_mul, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hO : conj (C.observable a b) = C.observable b a := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun C.observable_isHermitian.eq b) a
      rw [hO]
      ring
    simp only [c, map_sum]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [pairFreqVec_swap, hp, neg_neg]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [pairFreqVec_swap, hp]
    · intro p _
      exact (hconj (p.2, p.1)).symm
  · intro x
    rw [← pqcExpectationComplex_eq_ofReal C hq θ x]
    let φ : (Fin C.depth → Fin q) → ℂ := fun s ↦
      Complex.exp (-Complex.I *
        ∑ r : Fin C.depth, (x (C.gateOrder r).1 : ℂ) * (gateEig C r (s r) : ℂ))
    have hU : pqcUnitary C θ x =
        ∑ s : Fin C.depth → Fin q, φ s • prefixPathAmp C θ C.depth le_rfl s := by
      simpa [pqcUnitary_eq_prefix, φ] using pqcPrefixUnitary_eq_sum_paths C θ x C.depth le_rfl
    have hEntry : ∀ a : Fin q,
        pqcUnitary C θ x a ⟨0, hq⟩ = ∑ s : Fin C.depth → Fin q, φ s * A s a := by
      intro a
      rw [hU]
      simp [A, Matrix.sum_apply]
    have hphase : ∀ s₁ s₂ : Fin C.depth → Fin q,
        conj (φ s₁) * φ s₂ = Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)) := by
      intro s₁ s₂
      simp only [φ, ← Complex.exp_conj, ← Complex.exp_add, inner_pairFreqVec]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hexp_eval :
        pqcExpectationComplex C hq θ x =
          ∑ p : (Fin C.depth → Fin q) × (Fin C.depth → Fin q),
            pairAmp p * Complex.exp (Complex.I * (inner ℝ (pairFreqVec C p.1 p.2) x : ℂ)) := by
      rw [pqcExpectationComplex_eq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, hEntry]
      have hdouble :
          (∑ b : Fin q, (∑ a : Fin q, conj (∑ s₁, φ s₁ * A s₁ a) * C.observable a b) *
            ∑ s₂, φ s₂ * A s₂ b) =
          ∑ s₁ : Fin C.depth → Fin q, ∑ s₂ : Fin C.depth → Fin q,
            pairAmp (s₁, s₂) * Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)) := by
        simp only [pairAmp, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        have hstep1 :
            ∑ b : Fin q, ∑ s₂ : Fin C.depth → Fin q, ∑ a : Fin q, ∑ s₁ : Fin C.depth → Fin q,
              conj (φ s₁) * conj (A s₁ a) * C.observable a b * (φ s₂ * A s₂ b) =
            ∑ b : Fin q, ∑ s₂ : Fin C.depth → Fin q, ∑ a : Fin q, ∑ s₁ : Fin C.depth → Fin q,
              conj (A s₁ a) * C.observable a b * A s₂ b *
                Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [← hphase s₁ s₂]
          ring
        rw [hstep1]
        have hstep2 :
            ∑ b : Fin q, ∑ s₂ : Fin C.depth → Fin q, ∑ a : Fin q, ∑ s₁ : Fin C.depth → Fin q,
              conj (A s₁ a) * C.observable a b * A s₂ b *
                Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)) =
            ∑ s₁ : Fin C.depth → Fin q, ∑ s₂ : Fin C.depth → Fin q, ∑ a : Fin q, ∑ b : Fin q,
              conj (A s₁ a) * C.observable a b * A s₂ b *
                Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)) := by
          trans (∑ b : Fin q, ∑ s₁ : Fin C.depth → Fin q, ∑ s₂ : Fin C.depth → Fin q, ∑ a : Fin q,
              conj (A s₁ a) * C.observable a b * A s₂ b *
                Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)))
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            trans (∑ s₂ : Fin C.depth → Fin q, ∑ s₁ : Fin C.depth → Fin q, ∑ a : Fin q,
              conj (A s₁ a) * C.observable a b * A s₂ b *
                Complex.exp (Complex.I * (inner ℝ (pairFreqVec C s₁ s₂) x : ℂ)))
            · refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_comm
        exact hstep2
      rw [hdouble]
      exact (Fintype.sum_prod_type
        (fun p : (Fin C.depth → Fin q) × (Fin C.depth → Fin q) ↦
          pairAmp p * Complex.exp (Complex.I * (inner ℝ (pairFreqVec C p.1 p.2) x : ℂ)))).symm
    rw [hexp_eval]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset ((Fin C.depth → Fin q) × (Fin C.depth → Fin q))))
      (t := G.fullSet)
      (g := fun p ↦ pairFreqVec C p.1 p.2)
      (fun p _ ↦ pairFreqVec_mem_fullSet C hq p.1 p.2)
      (fun p ↦ pairAmp p * Complex.exp (Complex.I * (inner ℝ (pairFreqVec C p.1 p.2) x : ℂ)))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]

/-! ### Existence of mirror-pair splittings for any symmetric grid (Section 2.1, Section 2.7) -/

/-- Lexicographic positivity predicate on `G.MultiIdx`: the first non-central coordinate lies
strictly above `G.halfCount j`. -/
private def IsLexPos {d : ℕ} (G : SymmetricFreqGrid d) (k : G.MultiIdx) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i < j → k i = symCenter (G.halfCount i)) ∧
    G.halfCount j < (k j).val

private theorem isLexPos_not_both {d : ℕ} (G : SymmetricFreqGrid d) (k : G.MultiIdx) :
    ¬ (IsLexPos G k ∧ IsLexPos G (flipIdx k)) := by
  rintro ⟨⟨j₁, h₁, hg₁⟩, ⟨j₂, h₂, hg₂⟩⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := h₂ j₁ hlt
    rw [flipIdx_apply] at this
    have hrev : k j₁ = symCenter (G.halfCount j₁) := by
      have := congrArg Fin.rev this
      simpa using this
    rw [hrev, symCenter_val] at hg₁
    omega
  · rw [flipIdx_apply, Fin.val_rev] at hg₂
    have hdim := G.localDim_eq j₁
    omega
  · have := h₁ j₂ hgt
    rw [flipIdx_apply, this, rev_symCenter, symCenter_val] at hg₂
    omega

private theorem isLexPos_trichotomy {d : ℕ} (G : SymmetricFreqGrid d) (k : G.MultiIdx) :
    k = G.zero ∨ IsLexPos G k ∨ IsLexPos G (flipIdx k) := by
  classical
  by_cases h0 : k = G.zero
  · exact Or.inl h0
  · right
    have hex : ∃ j : Fin d, k j ≠ symCenter (G.halfCount j) := by
      by_contra h
      push Not at h
      exact h0 (funext fun j ↦ by rw [G.zero_apply]; exact h j)
    let diffSet : Finset (Fin d) :=
      Finset.univ.filter (fun j : Fin d ↦ k j ≠ symCenter (G.halfCount j))
    have hdiff : diffSet.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin d := diffSet.min' hdiff
    have hj₀_mem : k j₀ ≠ symCenter (G.halfCount j₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem diffSet hdiff)).2
    have hj₀_min : ∀ i : Fin d, i < j₀ → k i = symCenter (G.halfCount i) := by
      intro i hi
      by_contra hne
      have hle : j₀ ≤ i := Finset.min'_le diffSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact not_lt_of_ge hle hi
    have hval_ne : (k j₀).val ≠ G.halfCount j₀ := fun hv ↦
      hj₀_mem (Fin.ext (by simpa [symCenter_val] using hv))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · right
      refine ⟨j₀, fun i hi ↦ ?_, ?_⟩
      · rw [flipIdx_apply, hj₀_min i hi, rev_symCenter]
      · rw [flipIdx_apply, Fin.val_rev]
        have hdim := G.localDim_eq j₀
        omega
    · left
      exact ⟨j₀, hj₀_min, hgt⟩

/-- Every `SymmetricFreqGrid d` admits a mirror-pair splitting `S : FreqSplitting d M` with
`2 * M + 1 = ∏ j, G.localDim j` and `S.SplitsGrid G` (Section 2.1, line 296; Section 2.7). -/
theorem exists_splitting_of_grid {d : ℕ} (G : SymmetricFreqGrid d) :
    ∃ (M : ℕ) (S : FreqSplitting d M), S.SplitsGrid G ∧ 2 * M + 1 = G.fullSet.card := by
  classical
  let posSet : Finset G.MultiIdx := Finset.univ.filter (IsLexPos G)
  let M := posSet.card
  let e : Fin M ≃ {k : G.MultiIdx // k ∈ posSet} :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let f : Fin (M + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases 0 (fun i ↦ G.freqVec (e i).1)
  have hf_zero : f 0 = 0 := rfl
  have hpos_ne_zero : ∀ i : Fin M, (e i).1 ≠ G.zero := by
    intro i h0
    have hlex : IsLexPos G G.zero := h0 ▸ (Finset.mem_filter.mp (e i).2).2
    obtain ⟨j, _, hj⟩ := hlex
    rw [G.zero_apply, symCenter_val] at hj
    omega
  have hdisj : ∀ i j : Fin (M + 1), f i = -f j → i = 0 ∧ j = 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ ⟨rfl, rfl⟩) (fun j' hij ↦ ?_) j
      exfalso
      simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
      have h0 : G.freqVec (e j').1 = G.freqVec G.zero := by
        rw [G.freqVec_zero]
        exact neg_eq_zero.mp hij.symm
      exact hpos_ne_zero j' (G.freqVec_injective h0)
    · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exfalso
        simp only [f, Fin.cases_zero, Fin.cases_succ, neg_zero] at hij
        have h0 : G.freqVec (e i').1 = G.freqVec G.zero := by
          rw [G.freqVec_zero]
          exact hij
        exact hpos_ne_zero i' (G.freqVec_injective h0)
      · exfalso
        simp only [f, Fin.cases_succ, ← G.freqVec_flipIdx] at hij
        have heq : (e i').1 = flipIdx (e j').1 := G.freqVec_injective hij
        have h1 : IsLexPos G (e j').1 := (Finset.mem_filter.mp (e j').2).2
        have h2 : IsLexPos G (flipIdx (e j').1) := heq ▸ (Finset.mem_filter.mp (e i').2).2
        exact isLexPos_not_both G (e j').1 ⟨h1, h2⟩
  have hfinj : Function.Injective f := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      exfalso
      simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
      have h0 : G.freqVec (e j').1 = G.freqVec G.zero := by
        rw [G.freqVec_zero]
        exact hij.symm
      exact hpos_ne_zero j' (G.freqVec_injective h0)
    · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exfalso
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
        have h0 : G.freqVec (e i').1 = G.freqVec G.zero := by
          rw [G.freqVec_zero]
          exact hij
        exact hpos_ne_zero i' (G.freqVec_injective h0)
      · simp only [f, Fin.cases_succ] at hij
        have hsub : e i' = e j' := Subtype.ext (G.freqVec_injective hij)
        exact congrArg Fin.succ (e.injective hsub)
  let S : FreqSplitting d M :=
    { freq := f
      freq_zero := hf_zero
      freq_injective := hfinj
      disjoint_neg := hdisj }
  have hsplits : S.SplitsGrid G := by
    rw [FreqSplitting.splitsGrid_iff]
    ext ω
    rw [S.mem_fullSet_iff, G.mem_fullSet_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.cases ⟨G.zero, G.freqVec_zero⟩ (fun i' ↦ ⟨(e i').1, rfl⟩) i
      · refine Fin.cases ⟨G.zero, by simp [S, f]⟩
          (fun i' ↦ ⟨flipIdx (e i').1, by simp [S, f]⟩) i
    · rintro ⟨k, rfl⟩
      rcases isLexPos_trichotomy G k with rfl | hpos | hneg
      · left
        exact ⟨0, by simp [S, f]⟩
      · left
        have hk : k ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
        refine ⟨(e.symm ⟨k, hk⟩).succ, ?_⟩
        simp only [S, f, Fin.cases_succ, Equiv.apply_symm_apply]
      · right
        have hk : flipIdx k ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
        refine ⟨(e.symm ⟨flipIdx k, hk⟩).succ, ?_⟩
        simp only [S, f, Fin.cases_succ, Equiv.apply_symm_apply, G.freqVec_flipIdx, neg_neg]
  refine ⟨M, S, hsplits, ?_⟩
  rw [← (S.splitsGrid_iff G).mp hsplits, S.card_fullSet]

/-! ### Linearity of PQC models (Section 2.2, Eqs. 3–7) -/

/-- Splitting a sum over `S.fullSet = Ω ∪ (-Ω)` into the zero frequency and conjugate pairs
`{ω_i, -ω_i}` for `i ∈ Fin M`. -/
theorem FreqSplitting.sum_fullSet {α : Type*} [AddCommMonoid α] {d M : ℕ}
    (S : FreqSplitting d M) (g : EuclideanSpace ℝ (Fin d) → α) :
    ∑ ω ∈ S.fullSet, g ω =
      g 0 + ∑ i : Fin M, (g (S.freq i.succ) + g (-S.freq i.succ)) := by
  classical
  let posFin : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image (fun i : Fin M ↦ S.freq i.succ)
  let negFin : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image (fun i : Fin M ↦ -S.freq i.succ)
  have hfull : S.fullSet = insert 0 (posFin ∪ negFin) := by
    ext ω
    rw [S.mem_fullSet_iff]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      posFin, negFin]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.cases (Or.inl S.freq_zero) (fun i' ↦ Or.inr (Or.inl ⟨i', rfl⟩)) i
      · refine Fin.cases (Or.inl (by simp [S.freq_zero]))
          (fun i' ↦ Or.inr (Or.inr ⟨i', rfl⟩)) i
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨0, S.freq_zero⟩
      · exact Or.inl ⟨i.succ, rfl⟩
      · exact Or.inr ⟨i.succ, rfl⟩
  have h0not : (0 : EuclideanSpace ℝ (Fin d)) ∉ posFin ∪ negFin := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, posFin, negFin]
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact S.freq_succ_ne_zero i hi
    · exact S.freq_succ_ne_zero i (neg_eq_zero.mp hi)
  have hdisj : Disjoint posFin negFin := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [posFin, negFin, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, hj⟩ := h2
    exact S.freq_succ_ne_neg i j.succ hj.symm
  have hpos_inj : Function.Injective (fun i : Fin M ↦ S.freq i.succ) :=
    S.freq_injective.comp (Fin.succ_injective M)
  have hneg_inj : Function.Injective (fun i : Fin M ↦ -S.freq i.succ) :=
    neg_injective.comp hpos_inj
  rw [hfull, Finset.sum_insert h0not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ hpos_inj h),
    Finset.sum_image (fun a _ b _ h ↦ hneg_inj h),
    ← Finset.sum_add_distrib]

/-- **Linearity of Conjugate-Symmetric Fourier Sums** (Section 2.2, Eqs. 3–7):
For any mirror-pair splitting `Ω = {ω_0, ..., ω_M}` and conjugate-symmetric coefficients
`c(-ω) = conj (c(ω))`, the real cosine/sine coefficients
`a_ω = c_ω + c_{-ω}` and `b_ω = i(c_ω - c_{-ω})` satisfy
`∑_{ω ∈ Ω̃} c_ω e^{i⟨ω, x⟩} = ⟨c_vec, φ_Ω(x)⟩`. -/
theorem fourier_eq_inner_phiOmega {d M : ℕ} (S : FreqSplitting d M)
    (c : EuclideanSpace ℝ (Fin d) → ℂ)
    (hc : ∀ ω ∈ S.fullSet, c (-ω) = conj (c ω)) :
    let a : Fin M → ℝ := fun i ↦ (c (S.freq i.succ) + c (-S.freq i.succ)).re
    let b : Fin M → ℝ := fun i ↦ (Complex.I * (c (S.freq i.succ) - c (-S.freq i.succ))).re
    ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ ω ∈ S.fullSet, c ω * Complex.exp (Complex.I * (inner ℝ ω x : ℂ)) =
        (inner ℝ (packTrigVec (c 0).re a b) (phiOmega S x) : ℂ) := by
  intro a b x
  rw [S.sum_fullSet, inner_zero_left]
  have hdot :
      inner ℝ (packTrigVec (c 0).re a b) (phiOmega S x) =
        (c 0).re + ∑ i : Fin M,
          (Real.cos (inner ℝ (S.freq i.succ) x) * a i +
           Real.sin (inner ℝ (S.freq i.succ) x) * b i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin_two_mul_add_one]
    simp only [Pi.star_apply, star_trivial, packTrigVec_zero, packTrigVec_odd, packTrigVec_even,
      phiOmega_zero, phiOmega_odd, phiOmega_even, one_mul]
  rw [hdot]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ S.fullSet :=
    (S.mem_fullSet_iff 0).mpr (Or.inl ⟨0, S.freq_zero⟩)
  have hc0 : c 0 = ((c 0).re : ℂ) := by
    have hconj : c 0 = conj (c 0) := by simpa using hc 0 h0mem
    exact (Complex.conj_eq_iff_re.mp hconj.symm).symm
  rw [hc0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have himem : S.freq i.succ ∈ S.fullSet :=
    (S.mem_fullSet_iff _).mpr (Or.inl ⟨i.succ, rfl⟩)
  have hci : c (-S.freq i.succ) = conj (c (S.freq i.succ)) := hc _ himem
  set θ : ℝ := inner ℝ (S.freq i.succ) x
  have ha : (a i : ℂ) = c (S.freq i.succ) + c (-S.freq i.succ) := by
    simp only [a, hci]
    apply Complex.ext <;> simp
  have hb : (b i : ℂ) = Complex.I * (c (S.freq i.succ) - c (-S.freq i.succ)) := by
    simp only [b, hci]
    apply Complex.ext <;> simp
  rw [ha, hb, inner_neg_left, Complex.ofReal_neg]
  have he1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I (θ : ℂ)
  have he2 : Complex.exp (Complex.I * -(θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have := Complex.exp_mul_I (-(θ : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    calc
      Complex.exp (Complex.I * -(θ : ℂ)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
        congr 1; ring
      _ = (Real.cos θ : ℂ) + -(Real.sin θ : ℂ) * Complex.I := this
      _ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by ring
  rw [he1, he2]
  ring

/-- **Linearity of PQC Models** (Section 2.2, Eq. 6):
Every Hamiltonian-encoded PQC model `f_θ` is a linear function of `φ_Ω(x)` for any mirror-pair
splitting `Ω` of the strategy's frequency grid `Ω̃_D`. -/
theorem pqcModel_eq_inner_phiOmega {d q M : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (S : FreqSplitting d M) (hS : S.SplitsGrid (C.strategy.toSymmetricFreqGrid hq))
    (θ : Θ) :
    ∃ cVec : EuclideanSpace ℝ (Fin (2 * M + 1)),
      ∀ x : EuclideanSpace ℝ (Fin d), pqcModel C hq θ x = inner ℝ cVec (phiOmega S x) := by
  obtain ⟨c, hconj, hrep⟩ := pqcModel_fourier_rep C hq θ
  have hSeq : S.fullSet = (C.strategy.toSymmetricFreqGrid hq).fullSet := (S.splitsGrid_iff _).mp hS
  have hconj' : ∀ ω ∈ S.fullSet, c (-ω) = conj (c ω) := fun ω hω ↦ hconj ω (hSeq ▸ hω)
  let a : Fin M → ℝ := fun i ↦ (c (S.freq i.succ) + c (-S.freq i.succ)).re
  let b : Fin M → ℝ := fun i ↦ (Complex.I * (c (S.freq i.succ) - c (-S.freq i.succ))).re
  refine ⟨packTrigVec (c 0).re a b, fun x ↦ ?_⟩
  have hC := hrep x
  rw [← hSeq, fourier_eq_inner_phiOmega S c hconj' x] at hC
  exact Complex.ofReal_injective hC

/-! ### PQC-inspired kernels, positive semidefiniteness, and RKHS (Sections 2.3–2.4) -/

/-- For any feature map `φ : ℝ^d → ℝ^{d'}` and positive semidefinite matrix `A ∈ ℝ^{d' × d'}`,
`K_{(φ, A)}(x, x') = ⟨φ(x), A φ(x')⟩` is a positive semidefinite kernel
(Section 2.3, Eq. 8). -/
theorem featureKernel_posSemidef {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    {A : Matrix (Fin d') (Fin d') ℝ} (hA : A.PosSemidef) :
    Matrix.PosSemidef (featureKernel φ A) := by
  refine ⟨?_, ?_⟩
  · ext x x'
    change featureKernel φ A x' x = featureKernel φ A x x'
    rw [featureKernel_eq_sum, featureKernel_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : A j i = A i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hA.isHermitian.eq i) j
    rw [hsym]
    ring
  · intro f
    let u : Fin d' → ℝ := fun i ↦ f.sum fun x fx ↦ fx * φ x i
    have hrew :
        (f.sum fun x fx ↦ f.sum fun y fy ↦ star fx * featureKernel φ A x y * fy) =
          dotProduct (star u) (A.mulVec u) := by
      simp only [Finsupp.sum, star_trivial, featureKernel_eq_sum, dotProduct, Matrix.mulVec, u,
        Finset.mul_sum, Finset.sum_mul]
      trans (∑ i : Fin d', ∑ j : Fin d', ∑ x ∈ f.support, ∑ y ∈ f.support,
        f x * (φ x i * (A i j * φ y j)) * f y)
      · conv_lhs =>
          arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs =>
          arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        conv_rhs =>
          arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hrew]
    exact hA.dotProduct_mulVec_nonneg u

/-- Every PQC-inspired kernel `K_{(Ω, A)}` with `A.PosSemidef` is positive semidefinite. -/
theorem pqcKernel_posSemidef {d M : ℕ} (S : FreqSplitting d M)
    {A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ} (hA : A.PosSemidef) :
    Matrix.PosSemidef (pqcKernel S A) := by
  have heq : pqcKernel S A = featureKernel (phiOmega S) A := by
    funext x x'
    exact pqcKernel_eq_featureKernel S A x x'
  rw [heq]
  exact featureKernel_posSemidef (phiOmega S) hA

/-- **RKHS Containment Theorem** (Section 1, Section 2.4, line 348):
When `A` is positive definite (`A.PosDef`), every linear function `x ↦ ⟨c, φ(x)⟩` belongs to the
reproducing kernel Hilbert space `RKHS.OfKernel` associated with `K_{(φ, A)}` (via
`TauCeti.positiveDefiniteKernelOperator`). -/
theorem rkhs_contains_linear_of_posDef {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    {A : Matrix (Fin d') (Fin d') ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ (Fin d')) :
    have : Fact (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
        (featureKernel_posSemidef φ hA.posSemidef)⟩
    ∃ f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)),
      ∀ x : EuclideanSpace ℝ (Fin d), f x = inner ℝ c (φ x) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (featureKernel_posSemidef φ hA.posSemidef)⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d')) := Submodule.span ℝ (Set.range φ)
  let ALin : EuclideanSpace ℝ (Fin d') →ₗ[ℝ] EuclideanSpace ℝ (Fin d') :=
    { toFun := fun v ↦ WithLp.toLp 2 (A.mulVec v)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r v ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hALin_inj : Function.Injective ALin := by
    intro u v h
    have hmv : A.mulVec u = A.mulVec v := congrArg WithLp.ofLp h
    exact WithLp.ofLp_injective 2 (hA.mulVec_injective hmv)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d')) := V.map ALin
  have hdisj : W ⊓ Vᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwW, hwPerp⟩
    change w ∈ V.map ALin at hwW
    rw [Submodule.mem_map] at hwW
    obtain ⟨u, huV, rfl⟩ := hwW
    have hdot : dotProduct u (A.mulVec u) = 0 := by
      have := Submodule.inner_right_of_mem_orthogonal huV hwPerp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      simpa [ALin, star_trivial, dotProduct_comm] using this
    have hu0 : (u : Fin d' → ℝ) = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (star (u : Fin d' → ℝ)) (A.mulVec u) :=
        hA.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    have hu_eq : u = 0 := WithLp.ofLp_injective 2 hu0
    simp [hu_eq]
  have hdim_W : Module.finrank ℝ W = Module.finrank ℝ V :=
    (Submodule.equivMapOfInjective ALin hALin_inj V).symm.finrank_eq
  have hdim_sup : Module.finrank ℝ (W ⊔ Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d'))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d')) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W Vᗮ
    rw [hdisj, finrank_bot, add_zero, hdim_W] at hadd
    have horth := Submodule.finrank_add_finrank_orthogonal V
    omega
  have htop : (W ⊔ Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d'))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hdim_sup
  have hc_mem : c ∈ W ⊔ Vᗮ := htop.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hc_mem
  obtain ⟨w, hwW, cPerp, hcPerp, hcw⟩ := hc_mem
  change w ∈ V.map ALin at hwW
  rw [Submodule.mem_map] at hwW
  obtain ⟨u, huV, rfl⟩ := hwW
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at huV
  obtain ⟨α, hα⟩ := huV
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A))
  refine ⟨α.sum fun y a ↦ a • RKHS.kerFun H y (1 : ℝ), fun x ↦ ?_⟩
  have hval :
      (α.sum fun y a ↦ a • RKHS.kerFun H y (1 : ℝ)) x =
        α.sum fun y a ↦ a * featureKernel φ A x y := by
    rw [Finsupp.sum]
    trans (∑ y ∈ α.support, (α y • RKHS.kerFun H y (1 : ℝ)) x)
    · clear hα hcw
      induction α.support using Finset.induction_on with
      | empty => simp [RKHS.coe_zero]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, RKHS.coe_add]
          simp [ih]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply,
        RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  rw [hval, ← hcw, inner_add_left]
  have hperp0 : inner ℝ cPerp (φ x) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self x)) hcPerp
  rw [hperp0, add_zero, ← hα]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ALin, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hof : WithLp.ofLp (α.sum fun i a ↦ a • φ i) =
      ∑ y ∈ α.support, α y • WithLp.ofLp (φ y) := by
    rw [Finsupp.sum]
    ext i
    simp
  rw [hof, Matrix.mulVec_sum, Finsupp.sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, featureKernel_eq_dotProduct]

/-- **Converse RKHS Linearity Theorem** (Section 2.4, line 348):
Every function `f` in the RKHS of `K_{(φ, A)}` (for any `A.PosSemidef`) is a linear function
`x ↦ ⟨v, φ(x)⟩` with respect to `φ`. -/
theorem rkhs_mem_linear {d d' : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    {A : Matrix (Fin d') (Fin d') ℝ} (hA : A.PosSemidef) :
    have : Fact (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (featureKernel_posSemidef φ hA)⟩
    ∀ f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)),
      ∃ v : EuclideanSpace ℝ (Fin d'), ∀ x : EuclideanSpace ℝ (Fin d), f x = inner ℝ v (φ x) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (featureKernel_posSemidef φ hA)⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (featureKernel φ A))
  let S₀ : Set H := {RKHS.kerFun H y v | (y : EuclideanSpace ℝ (Fin d)) (v : ℝ)}
  let E : Submodule ℝ H := Submodule.span ℝ S₀
  have hE_lin : ∀ g ∈ E, ∃ v : EuclideanSpace ℝ (Fin d'), ∀ x, g x = inner ℝ v (φ x) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨y, r, rfl⟩
      refine ⟨WithLp.toLp 2 (r • A.mulVec (φ y)), fun x ↦ ?_⟩
      rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
        TauCeti.positiveDefiniteKernelOperator_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct_smul, smul_eq_mul,
        featureKernel_eq_dotProduct, mul_comm]
    · exact ⟨0, fun x ↦ by simp [RKHS.coe_zero]⟩
    · rintro g₁ g₂ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      exact ⟨v₁ + v₂, fun x ↦ by rw [RKHS.coe_add, Pi.add_apply, hv₁ x, hv₂ x, inner_add_left]⟩
    · rintro r g₁ _ ⟨v₁, hv₁⟩
      exact ⟨r • v₁, fun x ↦ by
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hv₁ x, real_inner_smul_left]⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d')) := Submodule.span ℝ (Set.range φ)
  let pickV : E → EuclideanSpace ℝ (Fin d') := fun g ↦ Classical.choose (hE_lin g.1 g.2)
  have hpickV : ∀ (g : E) (x : EuclideanSpace ℝ (Fin d)), g.1 x = inner ℝ (pickV g) (φ x) :=
    fun g ↦ Classical.choose_spec (hE_lin g.1 g.2)
  let evalV : E → (V →ₗ[ℝ] ℝ) := fun g ↦
    { toFun := fun u ↦ inner ℝ (pickV g) u.1
      map_add' := fun u₁ u₂ ↦ inner_add_right _ _ _
      map_smul' := fun r u ↦ by simp [real_inner_smul_right] }
  have hE_fin : Module.Finite ℝ E := by
    let ψ : E →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
      { toFun := evalV
        map_add' := fun g₁ g₂ ↦ by
          ext ⟨u, hu⟩
          change inner ℝ (pickV (g₁ + g₂)) u = inner ℝ (pickV g₁) u + inner ℝ (pickV g₂) u
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨x, rfl⟩
            rw [← hpickV (g₁ + g₂) x, ← hpickV g₁ x, ← hpickV g₂ x]
            exact congrFun (RKHS.coe_add g₁.1 g₂.1) x
          · simp
          · intro u₁ u₂ _ _ ih₁ ih₂
            simp only [inner_add_right]
            linarith
          · intro r u₁ _ ih
            simp only [real_inner_smul_right]
            rw [ih]
            ring
        map_smul' := fun r g ↦ by
          ext ⟨u, hu⟩
          change inner ℝ (pickV (r • g)) u = r * inner ℝ (pickV g) u
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨x, rfl⟩
            rw [← hpickV (r • g) x, ← hpickV g x]
            exact congrFun (RKHS.coe_smul g.1 r) x
          · simp
          · intro u₁ u₂ _ _ ih₁ ih₂
            simp only [inner_add_right]
            linarith
          · intro s u₁ _ ih
            simp only [real_inner_smul_right]
            rw [ih]
            ring }
    have hψ_inj : Function.Injective ψ := by
      intro g₁ g₂ h
      apply Subtype.ext
      apply RKHS.ext
      intro x
      rw [hpickV g₁ x, hpickV g₂ x]
      exact LinearMap.congr_fun h ⟨φ x, Submodule.subset_span (Set.mem_range_self x)⟩
    exact Module.Finite.of_injective ψ hψ_inj
  have hE_closed : IsClosed (E : Set H) := E.isClosed_of_finiteDimensional
  have hE_top : E = ⊤ := by
    rw [← hE_closed.submodule_topologicalClosure_eq]
    exact RKHS.kerFun_dense H
  exact fun f ↦ hE_lin f (hE_top.symm ▸ Submodule.mem_top)

/-- Every PQC model `pqcModel C hq θ` lies in the RKHS of `K_{(Ω, A)}` whenever `A.PosDef`
(Section 1, Section 2.4). -/
theorem pqcModel_mem_rkhs {d q M : ℕ} {Θ : Type*} (C : PQCArchitecture d q Θ)
    (hq : 0 < q) (S : FreqSplitting d M) (hS : S.SplitsGrid (C.strategy.toSymmetricFreqGrid hq))
    {A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ} (hA : A.PosDef) (θ : Θ) :
    have : Fact (TauCeti.positiveDefiniteKernelOperator (pqcKernel S A)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (pqcKernel_posSemidef S hA.posSemidef)⟩
    ∃ f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (pqcKernel S A)),
      ∀ x : EuclideanSpace ℝ (Fin d), f x = pqcModel C hq θ x := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (pqcKernel S A)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (pqcKernel_posSemidef S hA.posSemidef)⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (featureKernel (phiOmega S) A)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (featureKernel_posSemidef (phiOmega S) hA.posSemidef)⟩
  obtain ⟨cVec, hcVec⟩ := pqcModel_eq_inner_phiOmega C hq S hS θ
  obtain ⟨f, hf⟩ := rkhs_contains_linear_of_posDef (phiOmega S) hA cVec
  have hker :
      RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
        (featureKernel (phiOmega S) A))) =
      RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (pqcKernel S A))) := by
    rw [RKHS.OfKernel.kernel_ofKernel, RKHS.OfKernel.kernel_ofKernel]
    congr 1
    funext x x'
    exact (pqcKernel_eq_featureKernel S A x x').symm
  refine ⟨RKHS.equiv hker f, fun x ↦ ?_⟩
  rw [RKHS.coe_equiv, hf x, hcVec x]

/-! ### Reweighted PQC-inspired kernels and alternative feature maps (Section 2.3, Eqs. 9–13) -/

/-- A strictly non-zero weighting vector `w ∈ ℝ^{M+1}` has strictly positive Euclidean norm. -/
theorem IsWeighting.norm_pos {M : ℕ} {w : EuclideanSpace ℝ (Fin (M + 1))} (hw : IsWeighting w) :
    0 < ‖w‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ (isWeighting_iff w).mp hw 0 ?_
  simpa using congrFun (congrArg WithLp.ofLp h0) 0

/-- Squared Euclidean norm of `w` expressed as a finite sum of squares. -/
theorem norm_sq_eq_sum_sq {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + 1))) :
    ‖w‖ ^ 2 = ∑ i : Fin (M + 1), (w i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `Ã_w = A_w^2` is positive definite for any strictly non-zero weighting `w`
(Section 2.3, line 329). -/
theorem weightMatrix_posDef {M : ℕ} {w : EuclideanSpace ℝ (Fin (M + 1))} (hw : IsWeighting w) :
    (weightMatrix w).PosDef := by
  rw [weightMatrix_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro idx
  have hnorm : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hw.norm_pos)
  refine sq_pos_of_ne_zero (mul_ne_zero hnorm ?_)
  have hw' := (isWeighting_iff w).mp hw
  by_cases h0 : idx.val = 0
  · have hidx : idx = 0 := Fin.ext h0
    rw [hidx, packTrigVec_zero]
    exact hw' 0
  · by_cases hodd : idx.val % 2 = 1
    · let i : Fin M := ⟨(idx.val - 1) / 2, by omega⟩
      have hidx : idx = ⟨2 * i.val + 1, by omega⟩ := by
        ext; dsimp [i]; omega
      rw [hidx, packTrigVec_odd]
      exact hw' i.succ
    · let i : Fin M := ⟨(idx.val - 1) / 2, by omega⟩
      have hidx : idx = ⟨2 * i.val + 2, by omega⟩ := by
        ext; dsimp [i]; omega
      rw [hidx, packTrigVec_even]
      exact hw' i.succ

/-- **Closed-Form Cosine Formula for Reweighted PQC-Inspired Kernels**
(Section 2.3, Eq. 10):
`K_{(Ω, w)}(x, x') = (1 / ‖w‖_2^2) ∑_{i=0}^M w_i^2 cos(⟨ω_i, x - x'⟩)`. -/
theorem reweightedKernel_eq_sum_cos {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1))) (x x' : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S w x x' =
      (‖w‖ ^ 2)⁻¹ * ∑ i : Fin (M + 1), (w i) ^ 2 * Real.cos (inner ℝ (S.freq i) (x - x')) := by
  rw [reweightedKernel_eq_pqcKernel, pqcKernel_eq_featureKernel, featureKernel_eq_dotProduct,
    weightMatrix_eq_diagonal, dotProduct, sum_fin_two_mul_add_one]
  simp only [Matrix.mulVec_diagonal, packTrigVec_zero, packTrigVec_odd, packTrigVec_even,
    phiOmega_zero, phiOmega_odd, phiOmega_even, Fin.sum_univ_succ, S.freq_zero, inner_zero_left,
    Real.cos_zero, mul_one, one_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, Real.cos_sub]
    ring

/-- The reweighted PQC-inspired kernel is normalized: `K_{(Ω, w)}(x, x) = 1`
(Section 2.3, line 333). -/
theorem reweightedKernel_self {d M : ℕ} (S : FreqSplitting d M)
    {w : EuclideanSpace ℝ (Fin (M + 1))} (hw : IsWeighting w)
    (x : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S w x x = 1 := by
  rw [reweightedKernel_eq_sum_cos]
  simp only [sub_self, inner_zero_right, Real.cos_zero, mul_one, ← norm_sq_eq_sum_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hw.norm_pos))

/-- The reweighted PQC-inspired kernel is shift-invariant:
`K_{(Ω, w)}(x + z, x' + z) = K_{(Ω, w)}(x, x')` (Section 2.3, line 333). -/
theorem reweightedKernel_shift_invariant {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1))) (x x' z : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S w (x + z) (x' + z) = reweightedKernel S w x x' := by
  rw [reweightedKernel_eq_sum_cos, reweightedKernel_eq_sum_cos, add_sub_add_right_eq_sub]

/-- For the canonical weighting `w = (1, ..., 1)`, `Ã_w = (M + 1)⁻¹ • I_{2M+1}`
(Section 2.3, line 333). -/
theorem weightMatrix_canonicalWeight (M : ℕ) :
    weightMatrix (canonicalWeight M) =
      ((M + 1 : ℝ)⁻¹) • (1 : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ) := by
  have hnorm : ‖canonicalWeight M‖ ^ 2 = (M + 1 : ℝ) := by
    rw [norm_sq_eq_sum_sq]
    simp [canonicalWeight_apply]
  rw [weightMatrix_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hpack :
        packTrigVec (canonicalWeight M 0) (fun k ↦ canonicalWeight M k.succ)
          (fun k ↦ canonicalWeight M k.succ) i = 1 := by
      by_cases h0 : i.val = 0
      · have hi : i = 0 := Fin.ext h0
        rw [hi, packTrigVec_zero, canonicalWeight_apply]
      · by_cases hodd : i.val % 2 = 1
        · let k : Fin M := ⟨(i.val - 1) / 2, by omega⟩
          have hi : i = ⟨2 * k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
          rw [hi, packTrigVec_odd, canonicalWeight_apply]
        · let k : Fin M := ⟨(i.val - 1) / 2, by omega⟩
          have hi : i = ⟨2 * k.val + 2, by omega⟩ := by ext; dsimp [k]; omega
          rw [hi, packTrigVec_even, canonicalWeight_apply]
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, hpack, inv_pow, hnorm]
  · simp [hij]

/-- **First Alternative Feature Map Identity** (Section 2.3, Eq. 13a):
`K_{(Ω, w)}(x, x') = ⟨φ^(1)_{(Ω, w)}(x), φ^(1)_{(Ω, w)}(x')⟩`. -/
theorem reweightedKernel_eq_inner_phiOne {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1))) (x x' : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S w x x' = inner ℝ (phiOne S w x) (phiOne S w x') := by
  rw [reweightedKernel_eq_pqcKernel, pqcKernel_eq_featureKernel, featureKernel_eq_dotProduct,
    weightMatrix_eq_diagonal, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial, phiOne_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Helper splitting a sum over `Fin (2 * M + 1)` around the center index `M` into
negative-offset pairs `M - 1 - i`, center `M`, and positive-offset pairs `M + 1 + i`. -/
theorem sum_fin_centered {α : Type*} [AddCommMonoid α] {M : ℕ}
    (f : Fin (2 * M + 1) → α) :
    ∑ idx : Fin (2 * M + 1), f idx =
      f (symCenter M) +
        ∑ i : Fin M, (f ⟨M - 1 - i.val, by omega⟩ + f ⟨M + 1 + i.val, by omega⟩) := by
  let e : Option (Fin M ⊕ Fin M) ≃ Fin (2 * M + 1) :=
    { toFun := fun o ↦ match o with
        | none => symCenter M
        | some (Sum.inl i) => ⟨M - 1 - i.val, by omega⟩
        | some (Sum.inr i) => ⟨M + 1 + i.val, by omega⟩
      invFun := fun idx ↦
        if _hlt : idx.val < M then some (Sum.inl ⟨M - 1 - idx.val, by omega⟩)
        else if _heq : idx.val = M then none
        else some (Sum.inr ⟨idx.val - M - 1, by omega⟩)
      left_inv := fun o ↦ by
        rcases o with _ | (i | i)
        · simp [symCenter_val]
        · have h1 : M - 1 - i.val < M := by omega
          simp only [h1, ↓reduceDIte]
          congr 2; ext; dsimp; omega
        · have h1 : ¬ (M + 1 + i.val < M) := by omega
          have h2 : M + 1 + i.val ≠ M := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 2; ext; dsimp; omega
      right_inv := fun idx ↦ by
        by_cases h1 : idx.val < M
        · simp only [h1, ↓reduceDIte]
          ext; dsimp; omega
        · by_cases h2 : idx.val = M
          · simp only [h2, lt_irrefl, ↓reduceDIte]
            ext; simp [symCenter_val, h2]
          · simp only [h1, h2, ↓reduceDIte]
            ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- **Second (Complex Exponential) Alternative Feature Map Identity** (Section 2.3, Eq. 13b):
`K_{(Ω, w)}(x, x') = ⟨φ^(2)_{(Ω, w)}(x), φ^(2)_{(Ω, w)}(x')⟩_ℂ`. -/
theorem reweightedKernel_eq_inner_phiTwo {d M : ℕ} (S : FreqSplitting d M)
    (w : EuclideanSpace ℝ (Fin (M + 1))) (x x' : EuclideanSpace ℝ (Fin d)) :
    (reweightedKernel S w x x' : ℂ) = inner ℂ (phiTwo S w x) (phiTwo S w x') := by
  rw [reweightedKernel_eq_sum_cos, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    sum_fin_centered]
  simp only [Pi.star_apply, RCLike.star_def, phiTwo_center, phiTwo_neg, phiTwo_pos,
    Fin.sum_univ_succ, S.freq_zero, inner_zero_left, Real.cos_zero, mul_one,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_sum]
  rw [mul_add, Finset.mul_sum]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnorm_sq :
      ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) =
        ((2 : ℂ) * (‖w‖ : ℂ) ^ 2)⁻¹ := by
    rw [← sq, inv_pow, mul_pow, hsqrt2]
  have hconj_scale :
      conj (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ)) = ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) := by
    simp only [map_inv₀, map_mul, Complex.conj_ofReal]
  congr 1
  · simp only [map_mul, hconj_scale, Complex.conj_ofReal]
    have h1 :
        ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ) * (w 0 : ℂ)) *
          (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ) * (w 0 : ℂ))) =
        (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ)) *
          ((Real.sqrt 2 : ℂ) ^ 2 * (w 0 : ℂ) ^ 2) := by ring
    rw [h1, hnorm_sq, hsqrt2, mul_inv]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set a : ℝ := inner ℝ (S.freq i.succ) x
    set b : ℝ := inner ℝ (S.freq i.succ) x'
    have hcos :
        (Real.cos (inner ℝ (S.freq i.succ) (x - x')) : ℂ) =
          (Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ))) +
           Complex.exp (-(Complex.I * ((a : ℂ) - (b : ℂ))))) / 2 := by
      rw [inner_sub_right, Complex.ofReal_cos, Complex.cos]
      congr 1
      congr 1
      · congr 1
        simp only [a, b, Complex.ofReal_sub]
        ring
      · congr 1
        simp only [a, b, Complex.ofReal_sub]
        ring
    have hexp1 :
        conj (Complex.exp (-Complex.I * (a : ℂ))) * Complex.exp (-Complex.I * (b : ℂ)) =
          Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hexp2 :
        conj (Complex.exp (Complex.I * (a : ℂ))) * Complex.exp (Complex.I * (b : ℂ)) =
          Complex.exp (-(Complex.I * ((a : ℂ) - (b : ℂ)))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    simp only [map_mul, hconj_scale, Complex.conj_ofReal]
    have hfactor :
        ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((w i.succ : ℂ) * Complex.exp (-Complex.I * (b : ℂ))) *
          (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) *
            ((w i.succ : ℂ) * conj (Complex.exp (-Complex.I * (a : ℂ))))) +
        ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((w i.succ : ℂ) * Complex.exp (Complex.I * (b : ℂ))) *
          (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) *
            ((w i.succ : ℂ) * conj (Complex.exp (Complex.I * (a : ℂ))))) =
        (((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ) * ((Real.sqrt 2 * ‖w‖)⁻¹ : ℂ)) * (w i.succ : ℂ) ^ 2 *
          (conj (Complex.exp (-Complex.I * (a : ℂ))) * Complex.exp (-Complex.I * (b : ℂ)) +
           conj (Complex.exp (Complex.I * (a : ℂ))) * Complex.exp (Complex.I * (b : ℂ))) := by
      ring
    rw [hfactor, hnorm_sq, hexp1, hexp2, hcos, mul_inv]
    ring

end Papers.arxiv_2503_23931

end
