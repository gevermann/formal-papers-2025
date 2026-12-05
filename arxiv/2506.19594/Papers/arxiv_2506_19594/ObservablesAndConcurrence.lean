module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Azimi-Mousolou, Davoud Mirzaei,
   "Numerical solution of quantum Landau-Lifshitz-Gilbert equation", arXiv:2506.19594 (v1),
   https://arxiv.org/abs/2506.19594v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19594.QLLGEquation
public import Papers.arxiv_2506_19594.SpinModel
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Observables, Reduced Two-Spin Partial Trace, and Wootters Concurrence

This module formalizes Section 6 physical observables, the reduced two-spin partial trace
$\rho_{kl} = \mathrm{Tr}_{\{\mathbf{S}_i\}_{i \ne k,l}} \rho$, and Appendix A / Section 6
Wootters concurrence from Vahid Azimi-Mousolou and Davoud Mirzaei, *"Numerical solution of
quantum Landau–Lifshitz–Gilbert equation"* (`arXiv:2506.19594v1`).

## Source correspondence

* Section 6 observables (`main_doc.tex:438-442`): `observableExpectation`,
  `im_observableExpectation_eq_zero`, `magnetizationOp`, `isHermitian_magnetizationOp`,
  `trace_magnetizationOp_eq_zero`.
* Section 6 partial trace (`main_doc.tex:442`): `genReducedTwoSpinMatrix`,
  `reducedTwoSpinMatrix`, `reducedTwoSpinMatrix_eq_partialTrace`,
  `isDensityMatrix_reducedTwoSpinMatrix`, `genReducedTwoSpinMatrix_triangularTorus16_translate_eq`.
* Appendix A concurrence (`main_doc.tex:516-531`): `pauliYTensorTwo`, `spinFlippedMatrix`,
  `concurrenceRMatrix`, `concurrenceHermitian`, `concurrenceRoots`, `woottersConcurrence`.
* Section 6 entanglement results (`main_doc.tex:445,463,482,496`):
  `concurrenceRMatrix_reducedTwoSpinMatrix_afDensityMatrix_two_one`,
  `woottersConcurrence_reducedTwoSpinMatrix_afDensityMatrix_two_one`,
  `woottersConcurrence_reducedTwoSpinMatrix_afMix`,
  `woottersConcurrence_reducedTwoSpinMatrix_wMix_two`, and
  `woottersConcurrence_reducedTwoSpinMatrix_wMix_sixteen`.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix MatrixOrder

private theorem isHermitian_ofReal_smul {M : Type*} (c : ℝ) {A : Matrix M M ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum {M ι : Type*} (s : Finset ι) (f : ι → Matrix M M ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).eq

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem mat4_ext {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ∀ a b : Fin 2 × Fin 2,
      (a = (0, 0) ∨ a = (0, 1) ∨ a = (1, 0) ∨ a = (1, 1)) →
      (b = (0, 0) ∨ b = (0, 1) ∨ b = (1, 0) ∨ b = (1, 1)) → A a b = B a b) : A = B := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  refine h (a1, a2) (b1, b2) ?_ ?_ <;>
    [fin_cases a1 <;> fin_cases a2; fin_cases b1 <;> fin_cases b2] <;> simp

/-! ### Quantum Observables and Average Magnetization (`main_doc.tex:438-442`) -/

/-- Quantum observable expectation value $\langle A \rangle = \mathrm{Tr}[A\rho]$
(`main_doc.tex:440`). -/
def observableExpectation {N : Type*} [Fintype N] (A ρ : Matrix N N ℂ) : ℂ := (A * ρ).trace

/-- Definitional expansion of `observableExpectation`. -/
theorem observableExpectation_def {N : Type*} [Fintype N] (A ρ : Matrix N N ℂ) :
    observableExpectation A ρ = (A * ρ).trace := by rfl

/-- Entrywise evaluation of `observableExpectation`. -/
@[simp, grind =]
theorem observableExpectation_apply {N : Type*} [Fintype N] (A ρ : Matrix N N ℂ) :
    observableExpectation A ρ = (A * ρ).trace := by rfl

/-- If both $A$ and $\rho$ are Hermitian, $\langle A \rangle = \mathrm{Tr}[A\rho]$ is real. -/
theorem im_observableExpectation_eq_zero {N : Type*} [Fintype N] {A ρ : Matrix N N ℂ}
    (hA : A.IsHermitian) (hρ : ρ.IsHermitian) : (observableExpectation A ρ).im = 0 := by
  have hconj : starRingEnd ℂ (observableExpectation A ρ) = observableExpectation A ρ := by
    change star (A * ρ).trace = (A * ρ).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hA.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The expectation value of the identity operator $I$ equals $\mathrm{Tr}(\rho)$. -/
theorem observableExpectation_one {N : Type*} [Fintype N] [DecidableEq N]
    (ρ : Matrix N N ℂ) : observableExpectation (1 : Matrix N N ℂ) ρ = ρ.trace := by
  rw [observableExpectation_def, Matrix.one_mul]

/-- Average magnetization operator $M_v = \frac{1}{n}\sum_{i=1}^n S_i^v$ (`main_doc.tex:442`). -/
noncomputable def magnetizationOp {n : ℕ} (hbar : ℝ) (v : Fin 3) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ i : Fin n, spinOp hbar i v

/-- Definitional expansion of `magnetizationOp`. -/
theorem magnetizationOp_def {n : ℕ} (hbar : ℝ) (v : Fin 3) :
    magnetizationOp (n := n) hbar v =
      ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ i : Fin n, spinOp hbar i v := by rfl

/-- Entrywise evaluation of `magnetizationOp`. -/
@[simp, grind =]
theorem magnetizationOp_apply {n : ℕ} (hbar : ℝ) (v : Fin 3) (x y : SpinConfig n) :
    magnetizationOp hbar v x y =
      ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ i : Fin n, spinOp hbar i v x y := by
  simp [magnetizationOp_def, Matrix.sum_apply]

/-- Every average magnetization operator $M_v$ is Hermitian. -/
theorem isHermitian_magnetizationOp {n : ℕ} (hbar : ℝ) (v : Fin 3) :
    (magnetizationOp (n := n) hbar v).IsHermitian :=
  isHermitian_ofReal_smul (1 / (n : ℝ))
    (isHermitian_sum Finset.univ _ fun i _ ↦ isHermitian_genSpinOp hbar i v)

private theorem trace_genSitePauliMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (v : Fin 3) : (genSitePauliMatrix i v).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, genSitePauliMatrix_apply]
  rw [← Fintype.prod_sum (fun l (a : Fin 2) ↦ (if l = i then pauliMatrix v else 1) a a)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]; exact trace_pauliMatrix v

/-- Every average magnetization operator $M_v$ is traceless: $\mathrm{Tr}(M_v) = 0$. -/
theorem trace_magnetizationOp_eq_zero {n : ℕ} (hbar : ℝ) (v : Fin 3) :
    (magnetizationOp (n := n) hbar v).trace = 0 := by
  rw [magnetizationOp_def, Matrix.trace_smul, Matrix.trace_sum]
  simp only [genSpinOp_def, Matrix.trace_smul, trace_genSitePauliMatrix_eq_zero, smul_zero,
    Finset.sum_const_zero]

/-! ### Canonical Two-Spin Partial Trace (`main_doc.tex:442`) -/

/-- Canonical equivalence between configurations on `↥(Finset.univ : Finset V)` and
`SiteSpinConfig V`. -/
def siteSpinConfigEquivUniv {V : Type*} [Fintype V] :
    (({i : V // i ∈ (Finset.univ : Finset V)} : Type _) → Fin 2) ≃ SiteSpinConfig V :=
  Equiv.piCongrLeft' (fun _ ↦ Fin 2) (Equiv.subtypeUnivEquiv Finset.mem_univ)

/-- Forward evaluation of `siteSpinConfigEquivUniv`. -/
@[simp]
theorem siteSpinConfigEquivUniv_apply {V : Type*} [Fintype V]
    (σ : ({i : V // i ∈ (Finset.univ : Finset V)} : Type _) → Fin 2) (v : V) :
    siteSpinConfigEquivUniv σ v = σ ⟨v, Finset.mem_univ v⟩ := by rfl

/-- Inverse evaluation of `siteSpinConfigEquivUniv`. -/
@[simp]
theorem siteSpinConfigEquivUniv_symm_apply {V : Type*} [Fintype V]
    (x : SiteSpinConfig V) (i : {i : V // i ∈ (Finset.univ : Finset V)}) :
    siteSpinConfigEquivUniv.symm x i = x i.1 := by rfl

/-- Equivalence identifying spin configurations on `{k, l}` (`k ≠ l`) with `Fin 2 × Fin 2`. -/
def twoSiteEquivPair {V : Type*} [DecidableEq V] {k l : V} (hkl : k ≠ l) :
    (({k, l} : Finset V) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun σ := (σ ⟨k, by simp⟩, σ ⟨l, by simp⟩)
  invFun a i := if i.1 = k then a.1 else a.2
  left_inv σ := by
    ext ⟨i, hi⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hkl.symm]
  right_inv a := by ext <;> simp [hkl.symm]

/-- Forward evaluation of `twoSiteEquivPair`. -/
@[simp]
theorem twoSiteEquivPair_apply {V : Type*} [DecidableEq V] {k l : V} (hkl : k ≠ l)
    (σ : ({k, l} : Finset V) → Fin 2) :
    twoSiteEquivPair hkl σ = (σ ⟨k, by simp⟩, σ ⟨l, by simp⟩) := by rfl

/-- Inverse evaluation of `twoSiteEquivPair`. -/
@[simp]
theorem twoSiteEquivPair_symm_apply {V : Type*} [DecidableEq V] {k l : V} (hkl : k ≠ l)
    (a : Fin 2 × Fin 2) (i : ({k, l} : Finset V)) :
    (twoSiteEquivPair hkl).symm a i = if i.1 = k then a.1 else a.2 := by rfl

/-- Two-site configuration embedding updating site $l$ to $a_2$ and site $k$ to $a_1$. -/
def genEmbedTwoSite {V : Type*} [DecidableEq V] (k l : V)
    (env : SiteSpinConfig V) (a : Fin 2 × Fin 2) : SiteSpinConfig V :=
  Function.update (Function.update env l a.2) k a.1

/-- Definitional expansion of `genEmbedTwoSite`. -/
theorem genEmbedTwoSite_def {V : Type*} [DecidableEq V] (k l : V)
    (env : SiteSpinConfig V) (a : Fin 2 × Fin 2) :
    genEmbedTwoSite k l env a = Function.update (Function.update env l a.2) k a.1 := by rfl

/-- Coordinate evaluation of `genEmbedTwoSite`. -/
@[simp, grind =]
theorem genEmbedTwoSite_apply {V : Type*} [DecidableEq V] (k l : V)
    (env : SiteSpinConfig V) (a : Fin 2 × Fin 2) (m : V) :
    genEmbedTwoSite k l env a m = if m = k then a.1 else if m = l then a.2 else env m := by
  simp [genEmbedTwoSite_def, Function.update_apply]

/-- Two-site configuration embedding on `Fin n`. -/
abbrev embedTwoSite {n : ℕ} (k l : Fin n) (env : SpinConfig n) (a : Fin 2 × Fin 2) :
    SpinConfig n :=
  genEmbedTwoSite k l env a

/-- Canonical reduced two-spin density matrix
$\rho_{kl} = \mathrm{Tr}_{\{\mathbf{S}_i\}_{i \ne k, l}} \rho \in M_4(\mathbb{C})$ via
`TauCeti.QuantumSpin.partialTrace` for `k ≠ l` (and `0` if `k = l`). -/
noncomputable def genReducedTwoSpinMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (k l : V) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if hkl : k ≠ l then
    (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({k, l} : Finset V))
      (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv)).submatrix
      (twoSiteEquivPair hkl).symm (twoSiteEquivPair hkl).symm
  else 0

/-- Reduced two-spin density matrix $\rho_{kl}$ on `Fin n` (`main_doc.tex:442`). -/
noncomputable abbrev reducedTwoSpinMatrix {n : ℕ} (k l : Fin n)
    (ρ : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  genReducedTwoSpinMatrix k l ρ

/-- Definitional expansion of `genReducedTwoSpinMatrix`. -/
theorem genReducedTwoSpinMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (k l : V) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    genReducedTwoSpinMatrix k l ρ =
      if hkl : k ≠ l then
        (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({k, l} : Finset V))
          (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv)).submatrix
          (twoSiteEquivPair hkl).symm (twoSiteEquivPair hkl).symm
      else 0 := by rfl

/-- Expansion of `genReducedTwoSpinMatrix` when `k ≠ l`. -/
theorem genReducedTwoSpinMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {k l : V} (hkl : k ≠ l) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    genReducedTwoSpinMatrix k l ρ =
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({k, l} : Finset V))
        (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv)).submatrix
        (twoSiteEquivPair hkl).symm (twoSiteEquivPair hkl).symm := by
  rw [genReducedTwoSpinMatrix_def, dite_eq_left hkl]

/-- Canonical bridge expressing `reducedTwoSpinMatrix` via `TauCeti.QuantumSpin.partialTrace`. -/
theorem reducedTwoSpinMatrix_eq_partialTrace {n : ℕ} {k l : Fin n} (hkl : k ≠ l)
    (ρ : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    reducedTwoSpinMatrix k l ρ =
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({k, l} : Finset (Fin n)))
        (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv)).submatrix
        (twoSiteEquivPair hkl).symm (twoSiteEquivPair hkl).symm :=
  genReducedTwoSpinMatrix_of_ne hkl ρ

/-- For equal site indices `k = l`, `genReducedTwoSpinMatrix k k ρ = 0`. -/
@[simp]
theorem genReducedTwoSpinMatrix_self {V : Type*} [Fintype V] [DecidableEq V]
    (k : V) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    genReducedTwoSpinMatrix k k ρ = 0 := by
  rw [genReducedTwoSpinMatrix_def, dite_eq_right (not_not.mpr rfl)]

private theorem siteSpinConfigEquivUniv_configurationEquiv_symm {V : Type*} [Fintype V]
    [DecidableEq V] {k l : V} (hkl : k ≠ l) (a : Fin 2 × Fin 2)
    (ζ : {i : ({i : V // i ∈ (Finset.univ : Finset V)} : Type _) //
      (i : V) ∉ ({k, l} : Finset V)} → Fin 2) :
    siteSpinConfigEquivUniv
        ((TauCeti.QuantumSpin.configurationEquiv
          (Finset.subset_univ ({k, l} : Finset V))).symm
          ((twoSiteEquivPair hkl).symm a, ζ)) =
      genEmbedTwoSite k l
        (fun m ↦ if hm : m ∈ ({k, l} : Finset V) then 0
          else ζ ⟨⟨m, Finset.mem_univ m⟩, hm⟩) a := by
  ext m; rw [siteSpinConfigEquivUniv_apply, genEmbedTwoSite_apply]
  by_cases hmk : m = k
  · subst hmk; rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ (by simp)]; simp
  · by_cases hml : m = l
    · subst hml
      rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ (by simp)]; simp [hmk]
    · have hm : m ∉ ({k, l} : Finset V) := by simp [hmk, hml]
      rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hm]
      simp [hmk, hml, hm]

/-- Entrywise evaluation of `genReducedTwoSpinMatrix` for `k ≠ l` as a sum over environment
configurations vanishing at sites `k` and `l`. -/
theorem genReducedTwoSpinMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {k l : V} (hkl : k ≠ l) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ)
    (a b : Fin 2 × Fin 2) :
    genReducedTwoSpinMatrix k l ρ a b =
      ∑ env ∈ Finset.univ.filter (fun z : SiteSpinConfig V ↦ z k = 0 ∧ z l = 0),
        ρ (genEmbedTwoSite k l env a) (genEmbedTwoSite k l env b) := by
  rw [genReducedTwoSpinMatrix_of_ne hkl, Matrix.submatrix_apply,
    TauCeti.QuantumSpin.partialTrace_apply]
  simp only [Matrix.submatrix_apply, siteSpinConfigEquivUniv_configurationEquiv_symm hkl]
  let e : ({i : ({i : V // i ∈ (Finset.univ : Finset V)} : Type _) //
      (i : V) ∉ ({k, l} : Finset V)} → Fin 2) ≃
      {z : SiteSpinConfig V // z ∈ Finset.univ.filter (fun z ↦ z k = 0 ∧ z l = 0)} :=
    { toFun := fun ζ ↦ ⟨fun m ↦ if hm : m ∈ ({k, l} : Finset V) then 0
        else ζ ⟨⟨m, Finset.mem_univ m⟩, hm⟩, by simp⟩
      invFun := fun z j ↦ z.1 j.1.1
      left_inv := fun ζ ↦ by ext ⟨⟨m, hm⟩, hnot⟩; simp [hnot]
      right_inv := fun z ↦ by
        have hz := (Finset.mem_filter.mp z.2).2; ext m
        by_cases hmk : m = k
        · subst hmk; simp [hz.1]
        · by_cases hml : m = l
          · subst hml; simp [hz.2]
          · simp [show m ∉ ({k, l} : Finset V) by simp [hmk, hml]] }
  exact (Fintype.sum_equiv e
    (fun ζ ↦ ρ (genEmbedTwoSite k l (fun m ↦ if hm : m ∈ ({k, l} : Finset V) then 0
        else ζ ⟨⟨m, Finset.mem_univ m⟩, hm⟩) a)
      (genEmbedTwoSite k l (fun m ↦ if hm : m ∈ ({k, l} : Finset V) then 0
        else ζ ⟨⟨m, Finset.mem_univ m⟩, hm⟩) b))
    (fun z ↦ ρ (genEmbedTwoSite k l z.1 a) (genEmbedTwoSite k l z.1 b))
    (fun _ ↦ rfl)).trans
    (Finset.sum_coe_sort (Finset.univ.filter fun z : SiteSpinConfig V ↦ z k = 0 ∧ z l = 0)
      fun z ↦ ρ (genEmbedTwoSite k l z a) (genEmbedTwoSite k l z b))

/-- `genReducedTwoSpinMatrix` preserves zero. -/
@[simp]
theorem genReducedTwoSpinMatrix_zero {V : Type*} [Fintype V] [DecidableEq V] (k l : V) :
    genReducedTwoSpinMatrix k l (0 : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) = 0 := by
  by_cases hkl : k = l
  · subst hkl; exact genReducedTwoSpinMatrix_self k 0
  · rw [genReducedTwoSpinMatrix_of_ne hkl]; simp

/-- `genReducedTwoSpinMatrix` is additive. -/
theorem genReducedTwoSpinMatrix_add {V : Type*} [Fintype V] [DecidableEq V] (k l : V)
    (ρ σ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    genReducedTwoSpinMatrix k l (ρ + σ) =
      genReducedTwoSpinMatrix k l ρ + genReducedTwoSpinMatrix k l σ := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [genReducedTwoSpinMatrix_of_ne hkl, genReducedTwoSpinMatrix_of_ne hkl,
      genReducedTwoSpinMatrix_of_ne hkl,
      show (ρ + σ).submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv =
        ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv +
        σ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv from rfl,
      TauCeti.QuantumSpin.partialTrace_add]; rfl

/-- `genReducedTwoSpinMatrix` commutes with scalar multiplication. -/
theorem genReducedTwoSpinMatrix_smul {V : Type*} [Fintype V] [DecidableEq V] (k l : V)
    (c : ℂ) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    genReducedTwoSpinMatrix k l (c • ρ) = c • genReducedTwoSpinMatrix k l ρ := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [genReducedTwoSpinMatrix_of_ne hkl, genReducedTwoSpinMatrix_of_ne hkl,
      show (c • ρ).submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv =
        c • ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv from rfl,
      TauCeti.QuantumSpin.partialTrace_smul]; rfl

/-- If $\rho$ is Hermitian, then $\rho_{kl}$ is Hermitian. -/
theorem isHermitian_genReducedTwoSpinMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (k l : V) {ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ} (hρ : ρ.IsHermitian) :
    (genReducedTwoSpinMatrix k l ρ).IsHermitian := by
  by_cases hkl : k = l
  · subst hkl; simp [Matrix.isHermitian_zero]
  · rw [genReducedTwoSpinMatrix_of_ne hkl, Matrix.IsHermitian, Matrix.conjTranspose_submatrix,
      ← TauCeti.QuantumSpin.partialTrace_conjTranspose, Matrix.conjTranspose_submatrix, hρ.eq]

/-- If $\rho$ is positive semidefinite, then $\rho_{kl}$ is positive semidefinite. -/
theorem posSemidef_genReducedTwoSpinMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (k l : V) {ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ} (hρ : ρ.PosSemidef) :
    (genReducedTwoSpinMatrix k l ρ).PosSemidef := by
  by_cases hkl : k = l
  · subst hkl; simp [Matrix.PosSemidef.zero]
  · rw [genReducedTwoSpinMatrix_of_ne hkl]
    exact ((hρ.submatrix siteSpinConfigEquivUniv).quantumSpinPartialTrace _).submatrix _

/-- For distinct spin sites $k \ne l$, $\mathrm{Tr}(\rho_{kl}) = \mathrm{Tr}(\rho)$. -/
theorem trace_genReducedTwoSpinMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {k l : V} (hkl : k ≠ l) (ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ) :
    (genReducedTwoSpinMatrix k l ρ).trace = ρ.trace := by
  rw [genReducedTwoSpinMatrix_of_ne hkl]
  let P := TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({k, l} : Finset V))
    (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv)
  have h1 :
      (P.submatrix (twoSiteEquivPair hkl).symm (twoSiteEquivPair hkl).symm).trace = P.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (twoSiteEquivPair hkl).symm fun σ ↦ P σ σ
  have h2 :
      (ρ.submatrix siteSpinConfigEquivUniv siteSpinConfigEquivUniv).trace = ρ.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp siteSpinConfigEquivUniv fun x ↦ ρ x x
  rw [h1, TauCeti.QuantumSpin.trace_partialTrace, h2]

/-- For distinct sites $k \ne l$, if $\rho$ is a density matrix, then $\rho_{kl}$ is too. -/
theorem isDensityMatrix_genReducedTwoSpinMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {k l : V} (hkl : k ≠ l) {ρ : Matrix (SiteSpinConfig V) (SiteSpinConfig V) ℂ}
    (hρ : ρ.IsDensityMatrix) : (genReducedTwoSpinMatrix k l ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_genReducedTwoSpinMatrix k l hρ.posSemidef,
      (trace_genReducedTwoSpinMatrix hkl ρ).trans hρ.trace⟩

/-- Specialization of `isDensityMatrix_genReducedTwoSpinMatrix` to `Fin n`. -/
theorem isDensityMatrix_reducedTwoSpinMatrix {n : ℕ} {k l : Fin n} (hkl : k ≠ l)
    {ρ : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hρ : ρ.IsDensityMatrix) :
    (reducedTwoSpinMatrix k l ρ).IsDensityMatrix :=
  isDensityMatrix_genReducedTwoSpinMatrix hkl hρ

/-- Site relabeling covariance of `genReducedTwoSpinMatrix` under any `e : V ≃ W`. -/
theorem genReducedTwoSpinMatrix_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (k l : V)
    (ρ : Matrix (SiteSpinConfig W) (SiteSpinConfig W) ℂ) :
    genReducedTwoSpinMatrix k l
        (ρ.submatrix (fun x ↦ x ∘ e.symm) (fun x ↦ x ∘ e.symm)) =
      genReducedTwoSpinMatrix (e k) (e l) ρ := by
  by_cases hkl : k = l
  · subst hkl; simp
  · have hekl : e k ≠ e l := e.injective.ne hkl
    ext a b; rw [genReducedTwoSpinMatrix_apply_of_ne hkl, genReducedTwoSpinMatrix_apply_of_ne hekl]
    refine Finset.sum_bij' (fun env _ ↦ env ∘ e.symm) (fun env' _ ↦ env' ∘ e)
      (fun env henv ↦ by simpa using henv) (fun env' henv' ↦ by simpa using henv')
      (fun env _ ↦ by ext v; simp) (fun env' _ ↦ by ext w; simp) (fun env _ ↦ by
        simp only [Matrix.submatrix_apply]
        congr 1 <;>
        · ext w; simp only [Function.comp_apply, genEmbedTwoSite_apply]
          by_cases hwk : w = e k
          · subst hwk; simp
          · by_cases hwl : w = e l
            · subst hwl; simp [Ne.symm hkl]
            · simp [hwk, hwl, e.symm_apply_eq.ne.mpr hwk, e.symm_apply_eq.ne.mpr hwl])

/-- Translation invariance of $\rho_{kl}$ on `triangularTorus16` (`main_doc.tex:442`). -/
theorem genReducedTwoSpinMatrix_triangularTorus16_translate_eq
    (t k l : TriangularTorus16Site)
    {ρ : Matrix (SiteSpinConfig TriangularTorus16Site)
      (SiteSpinConfig TriangularTorus16Site) ℂ}
    (hρ : ∀ x y : SiteSpinConfig TriangularTorus16Site,
      ρ (x ∘ (triangularTorus16TranslateIso t).toEquiv)
        (y ∘ (triangularTorus16TranslateIso t).toEquiv) = ρ x y) :
    genReducedTwoSpinMatrix (triangularTorus16TranslateIso t k)
      (triangularTorus16TranslateIso t l) ρ = genReducedTwoSpinMatrix k l ρ := by
  have heq :
      ρ.submatrix (fun x ↦ x ∘ (triangularTorus16TranslateIso t).toEquiv.symm)
          (fun x ↦ x ∘ (triangularTorus16TranslateIso t).toEquiv.symm) = ρ := by
    ext x y
    change ρ (x ∘ (triangularTorus16TranslateIso t).toEquiv.symm)
      (y ∘ (triangularTorus16TranslateIso t).toEquiv.symm) = ρ x y
    have h1 := (hρ (x ∘ (triangularTorus16TranslateIso t).toEquiv.symm)
      (y ∘ (triangularTorus16TranslateIso t).toEquiv.symm)).symm
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h1
  rw [← RelIso.coe_fn_toEquiv (triangularTorus16TranslateIso t),
    ← genReducedTwoSpinMatrix_submatrix_equiv (triangularTorus16TranslateIso t).toEquiv k l ρ,
    heq]

/-! ### Spin-Flip, Concurrence Operator, and Wootters Concurrence (Appendix A) -/

/-- Two-qubit Pauli-$Y$ tensor operator $\sigma_y \otimes \sigma_y$ (`main_doc.tex:528`). -/
noncomputable def pauliYTensorTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b ↦ pauliMatrix 1 a.1 b.1 * pauliMatrix 1 a.2 b.2

/-- Definitional expansion of `pauliYTensorTwo`. -/
theorem pauliYTensorTwo_def :
    pauliYTensorTwo =
      Matrix.of fun a b ↦ pauliMatrix 1 a.1 b.1 * pauliMatrix 1 a.2 b.2 := by rfl

/-- Matrix entry evaluation of `pauliYTensorTwo`. -/
@[simp, grind =]
theorem pauliYTensorTwo_apply (a b : Fin 2 × Fin 2) :
    pauliYTensorTwo a b = pauliMatrix 1 a.1 b.1 * pauliMatrix 1 a.2 b.2 := by rfl

/-- The two-qubit tensor operator $\sigma_y \otimes \sigma_y$ is Hermitian. -/
theorem isHermitian_pauliYTensorTwo : pauliYTensorTwo.IsHermitian := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp

/-- Conjugate-transpose invariance of $\sigma_y \otimes \sigma_y$. -/
@[simp]
theorem conjTranspose_pauliYTensorTwo :
    pauliYTensorTwo.conjTranspose = pauliYTensorTwo := isHermitian_pauliYTensorTwo

/-- Involution property: $(\sigma_y \otimes \sigma_y)^2 = I_4$. -/
@[simp]
theorem pauliYTensorTwo_mul_self : pauliYTensorTwo * pauliYTensorTwo = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Spin-flipped two-qubit matrix
$\tilde{\rho} = (\sigma_y \otimes \sigma_y)\,\rho^*\,(\sigma_y \otimes \sigma_y)$
(`main_doc.tex:528`). -/
noncomputable def spinFlippedMatrix (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliYTensorTwo * ρ.map star * pauliYTensorTwo

/-- Definitional expansion of `spinFlippedMatrix`. -/
theorem spinFlippedMatrix_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    spinFlippedMatrix ρ = pauliYTensorTwo * ρ.map star * pauliYTensorTwo := by rfl

/-- Concurrence operator $R = \rho\,\tilde{\rho}$ (`main_doc.tex:524`). -/
noncomputable def concurrenceRMatrix (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ρ * spinFlippedMatrix ρ

/-- Definitional expansion of `concurrenceRMatrix`. -/
theorem concurrenceRMatrix_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    concurrenceRMatrix ρ = ρ * spinFlippedMatrix ρ := by rfl

private theorem isHermitian_map_star {N : Type*} {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    (A.map star).IsHermitian := by ext i j; simp [← hA.apply j i]

private theorem posSemidef_map_star {N : Type*} {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    (A.map star).PosSemidef := by
  have h : A.map star = A.transpose := by
    ext i j; change A.conjTranspose j i = A j i; rw [hA.isHermitian.eq]
  rw [h]; exact hA.transpose

private theorem spinFlippedMatrix_add (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    spinFlippedMatrix (A + B) = spinFlippedMatrix A + spinFlippedMatrix B := by
  have h : (A + B).map star = A.map star + B.map star := by ext i j; simp
  rw [spinFlippedMatrix_def, h, Matrix.mul_add, Matrix.add_mul]; rfl

private theorem spinFlippedMatrix_ofReal_smul (c : ℝ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    spinFlippedMatrix ((c : ℂ) • A) = (c : ℂ) • spinFlippedMatrix A := by
  have h : ((c : ℂ) • A).map star = (c : ℂ) • A.map star := by ext i j; simp
  rw [spinFlippedMatrix_def, h, Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- If $\rho$ is Hermitian, then $\tilde{\rho}$ is Hermitian. -/
theorem isHermitian_spinFlippedMatrix
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    (spinFlippedMatrix ρ).IsHermitian := by
  rw [Matrix.IsHermitian, spinFlippedMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, conjTranspose_pauliYTensorTwo, (isHermitian_map_star hρ).eq,
    Matrix.mul_assoc]

/-- If $\rho$ is positive semidefinite, then $\tilde{\rho}$ is positive semidefinite. -/
theorem posSemidef_spinFlippedMatrix
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (spinFlippedMatrix ρ).PosSemidef := by
  rw [spinFlippedMatrix_def]
  have h := (posSemidef_map_star hρ).mul_mul_conjTranspose_same pauliYTensorTwo
  rwa [conjTranspose_pauliYTensorTwo] at h

/-- The trace of $\tilde{\rho}$ equals the complex conjugate of $\mathrm{Tr}(\rho)$. -/
@[simp]
theorem trace_spinFlippedMatrix (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (spinFlippedMatrix ρ).trace = star ρ.trace := by
  rw [spinFlippedMatrix_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    pauliYTensorTwo_mul_self, one_mul]
  simp [Matrix.trace]

/-- Hermitianized concurrence matrix $\sqrt{\rho}\,\tilde{\rho}\,\sqrt{\rho}$
(`TauCeti.Analysis.Matrix.Sqrt`). -/
noncomputable def concurrenceHermitian (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CFC.sqrt ρ * spinFlippedMatrix ρ * CFC.sqrt ρ

/-- Definitional expansion of `concurrenceHermitian`. -/
theorem concurrenceHermitian_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    concurrenceHermitian ρ = CFC.sqrt ρ * spinFlippedMatrix ρ * CFC.sqrt ρ := by rfl

/-- If $\rho$ is Hermitian, then `concurrenceHermitian ρ` is Hermitian. -/
theorem isHermitian_concurrenceHermitian
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    (concurrenceHermitian ρ).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt ρ (isHermitian_spinFlippedMatrix hρ)

/-- If $\rho$ is positive semidefinite, then `concurrenceHermitian ρ` is positive semidefinite. -/
theorem posSemidef_concurrenceHermitian
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (concurrenceHermitian ρ).PosSemidef := by
  have hS : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  simpa only [concurrenceHermitian_def, hS.eq] using
    (posSemidef_spinFlippedMatrix hρ).mul_mul_conjTranspose_same (CFC.sqrt ρ)

/-- For positive semidefinite $\rho$, $R = \rho\tilde{\rho}$ and `concurrenceHermitian ρ` share
the same characteristic polynomial. -/
theorem charpoly_concurrenceHermitian_eq_concurrenceRMatrix
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (concurrenceRMatrix ρ).charpoly = (concurrenceHermitian ρ).charpoly := by
  calc (concurrenceRMatrix ρ).charpoly
      = (ρ * spinFlippedMatrix ρ).charpoly := rfl
    _ = (CFC.sqrt ρ * CFC.sqrt ρ * spinFlippedMatrix ρ).charpoly := by
        rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    _ = (CFC.sqrt ρ * (CFC.sqrt ρ * spinFlippedMatrix ρ)).charpoly := by rw [Matrix.mul_assoc]
    _ = (CFC.sqrt ρ * spinFlippedMatrix ρ * CFC.sqrt ρ).charpoly :=
        Matrix.charpoly_mul_comm (CFC.sqrt ρ) (CFC.sqrt ρ * spinFlippedMatrix ρ)
    _ = (concurrenceHermitian ρ).charpoly := rfl

/-- Decreasingly ordered square-root eigenvalues $\lambda_0 \ge \lambda_1 \ge \lambda_2 \ge
\lambda_3$ of $R = \rho\tilde{\rho}$ (`main_doc.tex:522`). -/
noncomputable def concurrenceRoots
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (k : Fin 4) : ℝ :=
  let _ := Classical.propDecidable ρ.PosSemidef
  if hρ : ρ.PosSemidef then
    Real.sqrt ((posSemidef_concurrenceHermitian hρ).isHermitian.eigenvalues₀
      (Fin.cast (by decide) k))
  else 0

/-- Evaluation of `concurrenceRoots` when $\rho$ is positive semidefinite. -/
theorem concurrenceRoots_of_posSemidef
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) (k : Fin 4) :
    concurrenceRoots ρ k =
      Real.sqrt ((posSemidef_concurrenceHermitian hρ).isHermitian.eigenvalues₀
        (Fin.cast (by decide) k)) := by
  rw [concurrenceRoots, dite_eq_left hρ]

/-- Every concurrence root $\lambda_k$ is nonnegative. -/
theorem concurrenceRoots_nonneg (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (k : Fin 4) :
    0 ≤ concurrenceRoots ρ k := by
  by_cases hρ : ρ.PosSemidef
  · rw [concurrenceRoots_of_posSemidef hρ k]; exact Real.sqrt_nonneg _
  · rw [concurrenceRoots, dite_eq_right hρ]

/-- The concurrence roots $\lambda_0 \ge \lambda_1 \ge \lambda_2 \ge \lambda_3$ are
nonincreasing. -/
theorem concurrenceRoots_antitone (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Antitone (concurrenceRoots ρ) := by
  intro i j hij
  by_cases hρ : ρ.PosSemidef
  · rw [concurrenceRoots_of_posSemidef hρ i, concurrenceRoots_of_posSemidef hρ j]
    exact Real.sqrt_le_sqrt
      ((posSemidef_concurrenceHermitian hρ).isHermitian.eigenvalues₀_antitone hij)
  · simp only [concurrenceRoots, dite_eq_right hρ, le_rfl]

/-- Each squared concurrence root $\lambda_i^2$ is a root of `(concurrenceRMatrix ρ).charpoly`. -/
theorem aeval_concurrenceRoots_sq_charpoly_eq_zero
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) (i : Fin 4) :
    Polynomial.aeval ((concurrenceRoots ρ i : ℂ) ^ 2)
      (concurrenceRMatrix ρ).charpoly = 0 := by
  let H := concurrenceHermitian ρ
  have hH : H.PosSemidef := posSemidef_concurrenceHermitian hρ
  have hsq : ((concurrenceRoots ρ i : ℂ) ^ 2) =
      (hH.isHermitian.eigenvalues₀ (Fin.cast (by decide) i) : ℂ) := by
    rw [concurrenceRoots_of_posSemidef hρ i, ← Complex.ofReal_pow,
      Real.sq_sqrt (hH.eigenvalues₀_nonneg _)]
  rw [hsq, charpoly_concurrenceHermitian_eq_concurrenceRMatrix hρ]
  have hmem : (hH.isHermitian.eigenvalues₀ (Fin.cast (by decide) i) : ℂ) ∈
      H.charpoly.roots := by
    rw [hH.isHermitian.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (Fin.cast (by decide) i))
  simpa [Polynomial.aeval_def] using
    (Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero).mp hmem

/-- Wootters concurrence formula $C(\lambda) = \max\{0, \lambda_0 - \lambda_1 - \lambda_2 -
\lambda_3\}$ (`main_doc.tex:520`). -/
def woottersConcurrenceFromRoots (lam : Fin 4 → ℝ) : ℝ :=
  max 0 (lam 0 - lam 1 - lam 2 - lam 3)

/-- Definitional expansion of `woottersConcurrenceFromRoots`. -/
theorem woottersConcurrenceFromRoots_def (lam : Fin 4 → ℝ) :
    woottersConcurrenceFromRoots lam = max 0 (lam 0 - lam 1 - lam 2 - lam 3) := by rfl

/-- Evaluation lemma for `woottersConcurrenceFromRoots`. -/
@[simp, grind =]
theorem woottersConcurrenceFromRoots_apply (lam : Fin 4 → ℝ) :
    woottersConcurrenceFromRoots lam = max 0 (lam 0 - lam 1 - lam 2 - lam 3) := by rfl

/-- `woottersConcurrenceFromRoots` is always nonnegative. -/
theorem woottersConcurrenceFromRoots_nonneg (lam : Fin 4 → ℝ) :
    0 ≤ woottersConcurrenceFromRoots lam := le_max_left 0 _

/-- At zero square-root eigenvalues $\lambda = 0$, the Wootters concurrence is $0$. -/
theorem woottersConcurrenceFromRoots_zero : woottersConcurrenceFromRoots 0 = 0 := by simp

/-- Canonical Wootters concurrence $C(\rho)$ of a two-qubit matrix $\rho$ (`Eq. (A.1)`,
`main_doc.tex:520`). -/
noncomputable def woottersConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  woottersConcurrenceFromRoots (concurrenceRoots ρ)

/-- Definitional expansion of `woottersConcurrence`. -/
theorem woottersConcurrence_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    woottersConcurrence ρ = woottersConcurrenceFromRoots (concurrenceRoots ρ) := by rfl

/-- Wootters concurrence is always nonnegative: $0 \le C(\rho)$. -/
theorem woottersConcurrence_nonneg (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    0 ≤ woottersConcurrence ρ := woottersConcurrenceFromRoots_nonneg (concurrenceRoots ρ)

/-! ### Spectral Computation Helpers for Two-Qubit X-States (`main_doc.tex:445-505`) -/

private def bellBlockMatrix (a b c d : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if p = (0, 0) ∧ q = (0, 0) then a
    else if p = (1, 1) ∧ q = (1, 1) then b
    else if (p = (0, 1) ∧ q = (0, 1)) ∨ (p = (1, 0) ∧ q = (1, 0)) then c
    else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then d else 0

private def bellUnitaryOf (s : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if (p = (0, 0) ∧ q = (0, 0)) ∨ (p = (1, 1) ∧ q = (1, 1)) then 1
    else if p = (0, 1) ∧ (q = (0, 1) ∨ q = (1, 0)) then s
    else if p = (1, 0) ∧ q = (0, 1) then s
    else if p = (1, 0) ∧ q = (1, 0) then -s else 0

private def bellHalfProd (s a b c d : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if p = (0, 0) ∧ q = (0, 0) then a
    else if p = (1, 1) ∧ q = (1, 1) then b
    else if p = (0, 1) ∧ (q = (0, 1) ∨ q = (1, 0)) then s * (c + d)
    else if p = (1, 0) ∧ q = (0, 1) then s * (c - d)
    else if p = (1, 0) ∧ q = (1, 0) then -(s * (c - d)) else 0

private def bellDiagVec (a b c d : ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 0) then a else if p = (0, 1) then c + d else if p = (1, 0) then c - d else b

private theorem bellUnitaryOf_mul_self {s : ℂ} (hs : 2 * s * s = 1) :
    bellUnitaryOf s * bellUnitaryOf s = 1 := by
  refine mat4_ext fun a b ha hb ↦ ?_
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellUnitaryOf,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_true, true_and, and_false, false_and, or_self, or_true, or_false,
      false_or, ↓reduceIte]
  all_goals first | (ring; done) | linear_combination hs

private theorem bellUnitaryOf_mul_bellBlockMatrix (s a b c d : ℂ) :
    bellUnitaryOf s * bellBlockMatrix a b c d = bellHalfProd s a b c d := by
  refine mat4_ext fun p q hp hq ↦ ?_
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellUnitaryOf,
      bellBlockMatrix, bellHalfProd] <;> ring

private theorem bellHalfProd_mul_bellUnitaryOf {s : ℂ} (hs : 2 * s * s = 1) (a b c d : ℂ) :
    bellHalfProd s a b c d * bellUnitaryOf s = Matrix.diagonal (bellDiagVec a b c d) := by
  refine mat4_ext fun p q hp hq ↦ ?_
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellHalfProd,
      bellUnitaryOf, bellDiagVec, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_true, true_and, and_false, false_and,
      or_self, or_true, or_false, false_or, ↓reduceIte]
  all_goals first
    | (ring; done) | linear_combination (c + d) * hs | linear_combination (c - d) * hs

private theorem charpoly_bellBlockMatrix (a b c d : ℂ) :
    (bellBlockMatrix a b c d).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (c + d)) *
        (Polynomial.X - Polynomial.C (c - d)) * (Polynomial.X - Polynomial.C b) := by
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs : 2 * s * s = 1 := by
    have hmul : s * s = (1 / 2 : ℂ) := by
      simp only [s, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [mul_assoc, hmul]; norm_num
  calc (bellBlockMatrix a b c d).charpoly
      = (bellUnitaryOf s * bellUnitaryOf s * bellBlockMatrix a b c d).charpoly := by
        rw [bellUnitaryOf_mul_self hs, Matrix.one_mul]
    _ = (bellUnitaryOf s * (bellUnitaryOf s * bellBlockMatrix a b c d)).charpoly := by
        rw [Matrix.mul_assoc]
    _ = (bellUnitaryOf s * bellBlockMatrix a b c d * bellUnitaryOf s).charpoly :=
        Matrix.charpoly_mul_comm (bellUnitaryOf s) (bellUnitaryOf s * bellBlockMatrix a b c d)
    _ = (Matrix.diagonal (bellDiagVec a b c d)).charpoly := by
        rw [bellUnitaryOf_mul_bellBlockMatrix, bellHalfProd_mul_bellUnitaryOf hs]
    _ = ∏ p : Fin 2 × Fin 2, (Polynomial.X - Polynomial.C (bellDiagVec a b c d p)) :=
        Matrix.charpoly_diagonal (bellDiagVec a b c d)
    _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (c + d)) *
          (Polynomial.X - Polynomial.C (c - d)) * (Polynomial.X - Polynomial.C b) := by
        simp [Fintype.prod_prod_type, Fin.prod_univ_two, bellDiagVec]; ring

private theorem eigenvalues₀_eq_of_charpoly_prod {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.IsHermitian) {μ : Fin 4 → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ))) :
    ∀ k : Fin 4, hM.eigenvalues₀ (Fin.cast (by decide) k) = μ k := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlist :
      List.ofFn (fun k : Fin 4 ↦ hM.eigenvalues₀ (Fin.cast (by decide) k)) = List.ofFn μ := by
    have h1 :
        List.ofFn (fun k : Fin 4 ↦ hM.eigenvalues₀ (Fin.cast (by decide) k)) =
          List.ofFn hM.eigenvalues₀ := List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [h1, ← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
  exact fun k ↦ congrFun (List.ofFn_injective hlist) k

private theorem concurrenceRoots_eq_of_charpoly
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {μ : Fin 4 → ℝ} (hanti : Antitone μ)
    (hchar : (concurrenceRMatrix ρ).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ)))
    (k : Fin 4) : concurrenceRoots ρ k = Real.sqrt (μ k) := by
  rw [concurrenceRoots_of_posSemidef hρ k]
  have hcharH : (concurrenceHermitian ρ).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ)) :=
    (charpoly_concurrenceHermitian_eq_concurrenceRMatrix hρ).symm.trans hchar
  rw [eigenvalues₀_eq_of_charpoly_prod (posSemidef_concurrenceHermitian hρ).isHermitian
    hanti hcharH k]

private theorem woottersConcurrence_eq_zero_of_charpoly_top_eq
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {μ : Fin 4 → ℝ} (hanti : Antitone μ) (h01 : μ 0 = μ 1)
    (hchar : (concurrenceRMatrix ρ).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ))) :
    woottersConcurrence ρ = 0 := by
  have h0 : concurrenceRoots ρ 0 = concurrenceRoots ρ 1 := by
    rw [concurrenceRoots_eq_of_charpoly hρ hanti hchar 0,
      concurrenceRoots_eq_of_charpoly hρ hanti hchar 1, h01]
  have h2 := concurrenceRoots_nonneg ρ 2
  have h3 := concurrenceRoots_nonneg ρ 3
  rw [woottersConcurrence_def, woottersConcurrenceFromRoots_apply, h0]
  exact max_eq_left (by linarith)

private theorem spinFlippedMatrix_bellBlockMatrix (a b c d : ℝ) :
    spinFlippedMatrix (bellBlockMatrix (a : ℂ) b c d) = bellBlockMatrix (b : ℂ) a c d := by
  have hmap : (bellBlockMatrix (a : ℂ) b c d).map star = bellBlockMatrix (a : ℂ) b c d := by
    refine mat4_ext fun p q hp hq ↦ ?_
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp [bellBlockMatrix]
  rw [spinFlippedMatrix_def, hmap]
  refine mat4_ext fun p q hp hq ↦ ?_
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellBlockMatrix]

private theorem bellBlockMatrix_mul_bellBlockMatrix (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    bellBlockMatrix a₁ b₁ c₁ d₁ * bellBlockMatrix a₂ b₂ c₂ d₂ =
      bellBlockMatrix (a₁ * a₂) (b₁ * b₂) (c₁ * c₂ + d₁ * d₂) (c₁ * d₂ + d₁ * c₂) := by
  refine mat4_ext fun p q hp hq ↦ ?_
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellBlockMatrix] <;> ring

private theorem charpoly_concurrenceRMatrix_bellBlockMatrix (a b c d : ℝ) :
    (concurrenceRMatrix (bellBlockMatrix (a : ℂ) b c d)).charpoly =
      (Polynomial.X - Polynomial.C ((a * b : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((a * b : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((c + d) ^ 2 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((c - d) ^ 2 : ℝ) : ℂ)) := by
  rw [concurrenceRMatrix_def, spinFlippedMatrix_bellBlockMatrix,
    bellBlockMatrix_mul_bellBlockMatrix, charpoly_bellBlockMatrix]
  have h1 : ((c : ℂ) * c + (d : ℂ) * d) + ((c : ℂ) * d + (d : ℂ) * c) =
      (((c + d) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((c : ℂ) * c + (d : ℂ) * d) - ((c : ℂ) * d + (d : ℂ) * c) =
      (((c - d) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h3 : (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) := by push_cast; rfl
  have h4 : (b : ℂ) * (a : ℂ) = ((a * b : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, h3, h4]; ring

/-! ### Section 6 Concrete Entanglement Theorems (`main_doc.tex:445-505`) -/

private def basisTwoProj (p : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b ↦ if a = p ∧ b = p then 1 else 0

private theorem basisTwoProj_mul (p q : Fin 2 × Fin 2) :
    basisTwoProj p * basisTwoProj q = if p = q then basisTwoProj p else 0 := by
  ext a b; simp only [Matrix.mul_apply, basisTwoProj, Matrix.of_apply]
  split_ifs with hpq
  · subst hpq; rw [Finset.sum_eq_single p]
    · by_cases ha : a = p <;> by_cases hb : b = p <;> simp [ha, hb]
    · intro c _ hc; simp [hc]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [Matrix.zero_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcp : c = p
    · subst hcp; simp [hpq]
    · simp [hcp]

private theorem spinFlippedMatrix_basisTwoProj (p1 p2 : Fin 2) :
    spinFlippedMatrix (basisTwoProj (p1, p2)) = basisTwoProj (p1 + 1, p2 + 1) := by
  have hmap : (basisTwoProj (p1, p2)).map star = basisTwoProj (p1, p2) := by
    ext a b; simp only [Matrix.map_apply, basisTwoProj, Matrix.of_apply]; split_ifs <;> simp
  have hpauli : ∀ x y z : Fin 2,
      pauliMatrix 1 x y * pauliMatrix 1 y z = if x = y + 1 ∧ z = y + 1 then 1 else 0 := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  rw [spinFlippedMatrix_def, hmap]; ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.mul_apply, basisTwoProj, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (p1, p2), Finset.sum_eq_single (p1, p2)]
  · simp only [pauliYTensorTwo_apply]
    calc (pauliMatrix 1 a1 p1 * pauliMatrix 1 a2 p2) *
          (pauliMatrix 1 p1 b1 * pauliMatrix 1 p2 b2)
      _ = (pauliMatrix 1 a1 p1 * pauliMatrix 1 p1 b1) *
            (pauliMatrix 1 a2 p2 * pauliMatrix 1 p2 b2) := by ring
      _ = (if a1 = p1 + 1 ∧ b1 = p1 + 1 then 1 else 0) *
            (if a2 = p2 + 1 ∧ b2 = p2 + 1 then 1 else 0) := by rw [hpauli, hpauli]
      _ = if (a1, a2) = (p1 + 1, p2 + 1) ∧ (b1, b2) = (p1 + 1, p2 + 1) then 1 else 0 := by
          simp only [Prod.mk.injEq]
          by_cases h1 : a1 = p1 + 1 <;> by_cases h2 : a2 = p2 + 1 <;>
            by_cases h3 : b1 = p1 + 1 <;> by_cases h4 : b2 = p2 + 1 <;>
            simp [h1, h2, h3, h4]
  · intro c _ hc; simp [hc]
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro c _ hc; simp [hc]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem reducedTwoSpinMatrix_afDensityMatrix_eq
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (idx : ℕ) :
    genReducedTwoSpinMatrix k l (afDensityMatrix n idx) =
      basisTwoProj (afConfig n idx k, afConfig n idx l) := by
  ext a b; rw [genReducedTwoSpinMatrix_apply_of_ne hkl]
  let env₀ : SpinConfig n := genEmbedTwoSite k l (afConfig n idx) (0, 0)
  have hiff : ∀ env : SpinConfig n, ∀ c : Fin 2 × Fin 2, env k = 0 → env l = 0 →
      (genEmbedTwoSite k l env c = afConfig n idx ↔
        c = (afConfig n idx k, afConfig n idx l) ∧ env = env₀) := by
    intro env c hEk hEl
    refine ⟨fun h ↦ ?_, fun ⟨hc, he⟩ ↦ ?_⟩
    · refine ⟨Prod.ext (by simpa using congrFun h k)
        (by simpa [hkl.symm] using congrFun h l), ?_⟩
      funext m
      by_cases hmk : m = k
      · subst hmk; simp [env₀, hEk]
      · by_cases hml : m = l
        · subst hml; simp [env₀, hmk, hEl]
        · simpa [env₀, hmk, hml] using congrFun h m
    · subst hc; subst he; funext m
      by_cases hmk : m = k
      · subst hmk; simp
      · by_cases hml : m = l
        · subst hml; simp [hmk]
        · simp [env₀, hmk, hml]
  rw [Finset.sum_eq_single env₀]
  · simp only [afDensityMatrix_apply, afState_apply, basisTwoProj, Matrix.of_apply]
    have hk0 : env₀ k = 0 := by simp [env₀]
    have hl0 : env₀ l = 0 := by simp [env₀, hkl.symm]
    simp only [hiff env₀ a hk0 hl0, hiff env₀ b hk0 hl0]
    by_cases ha : a = (afConfig n idx k, afConfig n idx l) <;>
      by_cases hb : b = (afConfig n idx k, afConfig n idx l) <;> simp [ha, hb]
  · intro env henv hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at henv
    simp only [afDensityMatrix_apply, afState_apply, hiff env a henv.1 henv.2, hne, and_false,
      ↓reduceIte, zero_mul]
  · intro h; exact False.elim (h (by simp [env₀, hkl.symm]))

private theorem concurrenceRMatrix_basisTwoProj (p : Fin 2 × Fin 2) :
    concurrenceRMatrix (basisTwoProj p) = 0 := by
  rw [concurrenceRMatrix_def, spinFlippedMatrix_basisTwoProj, basisTwoProj_mul]
  have hne : p ≠ (p.1 + 1, p.2 + 1) := by
    intro h; have h1 : p.1 = p.1 + 1 := congrArg Prod.fst h
    rcases fin2_eq_zero_or_one p.1 with h0 | h0 <;> simp [h0] at h1
  simp [hne]

/-- For distinct sites `k ≠ l`, the concurrence matrix of
$\ket{\mathrm{AF}_{idx}}\bra{\mathrm{AF}_{idx}}$ vanishes identically. -/
theorem concurrenceRMatrix_reducedTwoSpinMatrix_afDensityMatrix
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (idx : ℕ) :
    concurrenceRMatrix (reducedTwoSpinMatrix k l (afDensityMatrix n idx)) = 0 := by
  dsimp only [reducedTwoSpinMatrix]
  rw [reducedTwoSpinMatrix_afDensityMatrix_eq hkl idx]
  exact concurrenceRMatrix_basisTwoProj _

/-- For distinct sites `k ≠ l`, the Wootters concurrence of
$\ket{\mathrm{AF}_{idx}}\bra{\mathrm{AF}_{idx}}$ is zero. -/
theorem woottersConcurrence_reducedTwoSpinMatrix_afDensityMatrix
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (idx : ℕ) :
    woottersConcurrence (reducedTwoSpinMatrix k l (afDensityMatrix n idx)) = 0 := by
  have hchar0 :
      (concurrenceRMatrix (reducedTwoSpinMatrix k l (afDensityMatrix n idx))).charpoly =
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((0 : Fin 4 → ℝ) i : ℂ)) := by
    rw [concurrenceRMatrix_reducedTwoSpinMatrix_afDensityMatrix hkl idx,
      ← Matrix.diagonal_zero (n := Fin 2 × Fin 2) (α := ℂ), Matrix.charpoly_diagonal]; simp
  exact woottersConcurrence_eq_zero_of_charpoly_top_eq
    (posSemidef_genReducedTwoSpinMatrix k l (posSemidef_afDensityMatrix n idx))
    (fun _ _ _ ↦ le_rfl) rfl hchar0

/-- For the two-spin benchmark state $\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}$,
$R = \rho_{01}\tilde{\rho}_{01} = 0$ (`main_doc.tex:445,463`). -/
theorem concurrenceRMatrix_reducedTwoSpinMatrix_afDensityMatrix_two_one :
    concurrenceRMatrix (reducedTwoSpinMatrix 0 1 (afDensityMatrix 2 1)) = 0 :=
  concurrenceRMatrix_reducedTwoSpinMatrix_afDensityMatrix (by decide) 1

/-- For the two-spin benchmark state $\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}$,
the Wootters concurrence vanishes (`main_doc.tex:445,463`). -/
theorem woottersConcurrence_reducedTwoSpinMatrix_afDensityMatrix_two_one :
    woottersConcurrence (reducedTwoSpinMatrix 0 1 (afDensityMatrix 2 1)) = 0 :=
  woottersConcurrence_reducedTwoSpinMatrix_afDensityMatrix (by decide) 1

private theorem afConfig_two_eq_add_one (n : ℕ) (l : Fin n) :
    afConfig n 2 l = afConfig n 1 l + 1 := by
  ext; rw [Fin.val_add, afConfig_apply, afConfig_apply]
  change (l.val + 1 + 2) % 2 = (((l.val + 1 + 1) % 2) + 1) % 2; omega

/-- For the equal antiferromagnetic mixture
$\rho(0) = \frac{1}{2}\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} +
\frac{1}{2}\ket{\mathrm{AF}_2}\bra{\mathrm{AF}_2}$ (`main_doc.tex:482`), the bipartite Wootters
concurrence between any two distinct spins `k ≠ l` vanishes. -/
theorem woottersConcurrence_reducedTwoSpinMatrix_afMix
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (hbar : ℝ) :
    woottersConcurrence
      (reducedTwoSpinMatrix k l (initialSpinDensity n hbar ![0, 1 / 2, 1 / 2, 0, 0])) = 0 := by
  let ρmix := initialSpinDensity n hbar ![0, 1 / 2, 1 / 2, 0, 0]
  have hρmix_eq :
      ρmix = ((1 / 2 : ℝ) : ℂ) • afDensityMatrix n 1 +
        ((1 / 2 : ℝ) : ℂ) • afDensityMatrix n 2 := by simp [ρmix, initialSpinDensity_def]
  have hred :
      reducedTwoSpinMatrix k l ρmix =
        ((1 / 2 : ℝ) : ℂ) • basisTwoProj (afConfig n 1 k, afConfig n 1 l) +
          ((1 / 2 : ℝ) : ℂ) • basisTwoProj (afConfig n 1 k + 1, afConfig n 1 l + 1) := by
    dsimp only [reducedTwoSpinMatrix]
    rw [hρmix_eq, genReducedTwoSpinMatrix_add, genReducedTwoSpinMatrix_smul,
      genReducedTwoSpinMatrix_smul, reducedTwoSpinMatrix_afDensityMatrix_eq hkl 1,
      reducedTwoSpinMatrix_afDensityMatrix_eq hkl 2, afConfig_two_eq_add_one n k,
      afConfig_two_eq_add_one n l]
  have hpsd : (reducedTwoSpinMatrix k l ρmix).PosSemidef :=
    posSemidef_genReducedTwoSpinMatrix k l
      (posSemidef_initialSpinDensity n hbar fun i ↦ by fin_cases i <;> norm_num)
  have hR_alg : ∀ x y : Fin 2,
      concurrenceRMatrix (((1 / 2 : ℝ) : ℂ) • basisTwoProj (x, y) +
          ((1 / 2 : ℝ) : ℂ) • basisTwoProj (x + 1, y + 1)) =
        (1 / 4 : ℂ) • (basisTwoProj (x, y) + basisTwoProj (x + 1, y + 1)) := by
    intro x y
    have hflip :
        spinFlippedMatrix (((1 / 2 : ℝ) : ℂ) • basisTwoProj (x, y) +
            ((1 / 2 : ℝ) : ℂ) • basisTwoProj (x + 1, y + 1)) =
          ((1 / 2 : ℝ) : ℂ) • basisTwoProj (x + 1, y + 1) +
            ((1 / 2 : ℝ) : ℂ) • basisTwoProj (x, y) := by
      have hx : x + 1 + 1 = x := by fin_cases x <;> decide
      have hy : y + 1 + 1 = y := by fin_cases y <;> decide
      rw [spinFlippedMatrix_add, spinFlippedMatrix_ofReal_smul, spinFlippedMatrix_ofReal_smul,
        spinFlippedMatrix_basisTwoProj, spinFlippedMatrix_basisTwoProj, hx, hy, add_comm]
    have hne1 : (x, y) ≠ (x + 1, y + 1) := fun h ↦ by
      have h1 := congrArg Prod.fst h
      rcases fin2_eq_zero_or_one x with h0 | h0 <;> simp [h0] at h1
    rw [concurrenceRMatrix_def, hflip, add_mul, mul_add, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, basisTwoProj_mul, basisTwoProj_mul, basisTwoProj_mul,
      basisTwoProj_mul, ite_eq_right hne1, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right hne1.symm]
    simp only [smul_zero, zero_add, add_zero, smul_smul, ← smul_add]; norm_num
  have hdiag : (1 / 4 : ℂ) • (basisTwoProj (0, 0) + basisTwoProj (1, 1)) =
      bellBlockMatrix (1 / 4 : ℂ) (1 / 4) 0 0 := by
    refine mat4_ext fun a b ha hb ↦ ?_
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [basisTwoProj, bellBlockMatrix]
  have hanti_mat : (1 / 4 : ℂ) • (basisTwoProj (0, 1) + basisTwoProj (1, 0)) =
      bellBlockMatrix 0 0 (1 / 4 : ℂ) 0 := by
    refine mat4_ext fun a b ha hb ↦ ?_
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [basisTwoProj, bellBlockMatrix]
  have hR :
      (concurrenceRMatrix (reducedTwoSpinMatrix k l ρmix) =
          bellBlockMatrix (1 / 4 : ℂ) (1 / 4) 0 0) ∨
        (concurrenceRMatrix (reducedTwoSpinMatrix k l ρmix) =
          bellBlockMatrix 0 0 (1 / 4 : ℂ) 0) := by
    rw [hred, hR_alg]
    rcases fin2_eq_zero_or_one (afConfig n 1 k) with hk | hk <;>
      rcases fin2_eq_zero_or_one (afConfig n 1 l) with hl | hl <;> simp only [hk, hl]
    · exact Or.inl hdiag
    · exact Or.inr hanti_mat
    · exact Or.inr (by simpa [add_comm] using hanti_mat)
    · exact Or.inl (by simpa [add_comm] using hdiag)
  let μ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 0, 0]
  have hμ_anti : Antitone μ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [μ]
    all_goals first | exact absurd hij (by decide) | exact le_rfl | norm_num
  have hchar : (concurrenceRMatrix (reducedTwoSpinMatrix k l ρmix)).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ)) := by
    rcases hR with hR1 | hR2
    · rw [hR1, charpoly_bellBlockMatrix, Fin.prod_univ_four]; simp [μ]; ring
    · rw [hR2, charpoly_bellBlockMatrix, Fin.prod_univ_four]; simp [μ]; ring
  exact woottersConcurrence_eq_zero_of_charpoly_top_eq hpsd hμ_anti rfl hchar

private theorem reducedTwoSpinMatrix_one_eq {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    genReducedTwoSpinMatrix k l (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) =
      ((2 ^ (n - 2) : ℕ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [genReducedTwoSpinMatrix_of_ne hkl]
  have hsub1 :
      (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ).submatrix
          siteSpinConfigEquivUniv siteSpinConfigEquivUniv =
        (1 : Matrix ({i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} → Fin 2) _ ℂ) := by
    ext σ τ; simp [Matrix.one_apply, siteSpinConfigEquivUniv.injective.eq_iff]
  rw [hsub1, TauCeti.QuantumSpin.partialTrace_one]
  have hcard :
      Fintype.card ({i : ({i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} : Type _) //
          (i : Fin n) ∉ ({k, l} : Finset (Fin n))} → Fin 2) = 2 ^ (n - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]; congr 1
    let e : {i : ({i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} : Type _) //
        (i : Fin n) ∉ ({k, l} : Finset (Fin n))} ≃
        {i : Fin n // i ∈ (Finset.univ \ ({k, l} : Finset (Fin n)))} :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, Finset.mem_univ _⟩, (Finset.mem_sdiff.mp y.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hkl]
  rw [hcard]; ext a b
  simp [Matrix.submatrix_apply, Matrix.one_apply, (twoSiteEquivPair hkl).symm.injective.eq_iff]

private theorem reducedTwoSpinMatrix_wDensityMatrix_eq
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    genReducedTwoSpinMatrix k l (wDensityMatrix n hbar) =
      bellBlockMatrix ((((n - 2 : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) 0
        ((1 / (n : ℝ) : ℝ) : ℂ) ((1 / (n : ℝ) : ℝ) : ℂ) := by
  have hinv_sq : ((1 / Real.sqrt n : ℝ) : ℂ) * star ((1 / Real.sqrt n : ℝ) : ℂ) =
      ((1 / (n : ℝ) : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  let T : Finset (Fin n) := Finset.univ \ ({k, l} : Finset (Fin n))
  let S : Finset (SpinConfig n) := Finset.univ.filter (fun z : SpinConfig n ↦ z k = 0 ∧ z l = 0)
  have hw00 : ∀ env : SpinConfig n, env k = 0 → env l = 0 →
      wState n hbar (embedTwoSite k l env (0, 0)) =
        ((1 / Real.sqrt n : ℝ) : ℂ) *
          ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then 1 else 0 := by
    intro env hk0 hl0; rw [wState_eq_of_ne_zero n hhbar]; congr 1
    have hemb : embedTwoSite k l env (0, 0) = env := by
      ext m
      by_cases hmk : m = k
      · subst hmk; simp [hk0]
      · by_cases hml : m = l
        · subst hml; simp [hmk, hl0]
        · simp [hmk, hml]
    rw [hemb, ← Finset.sum_sdiff (Finset.subset_univ ({k, l} : Finset (Fin n)))]
    have h1 : env ≠ Function.update (allZeroConfig n) k 1 := fun h ↦ by
      have hk := congrFun h k; simp [hk0] at hk
    have h2 : env ≠ Function.update (allZeroConfig n) l 1 := fun h ↦ by
      have hl := congrFun h l; simp [hl0] at hl
    rw [Finset.sum_pair hkl, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
  have hw_mid : ∀ p : Fin 2 × Fin 2, p = (0, 1) ∨ p = (1, 0) →
      ∀ env : SpinConfig n, env k = 0 → env l = 0 →
      wState n hbar (embedTwoSite k l env p) =
        if env = allZeroConfig n then ((1 / Real.sqrt n : ℝ) : ℂ) else 0 := by
    intro p hp env hk0 hl0; let s : Fin n := if p = (0, 1) then l else k
    rw [wState_eq_of_ne_zero n hhbar]
    have hs_only : ∀ i : Fin n, i ≠ s →
        embedTwoSite k l env p ≠ Function.update (allZeroConfig n) i 1 := by
      intro i his h
      rcases hp with rfl | rfl
      · have hs : s = l := rfl
        have hl := congrFun h l; simp [hkl.symm, hs ▸ his.symm] at hl
      · have hs : s = k := by simp [s]
        have hk := congrFun h k; simp [hs ▸ his.symm] at hk
    rw [Finset.sum_eq_single s]
    · have heq : embedTwoSite k l env p = Function.update (allZeroConfig n) s 1 ↔
          env = allZeroConfig n := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · ext m
          by_cases hmk : m = k
          · subst hmk; simp [hk0]
          · by_cases hml : m = l
            · subst hml; simp [hl0]
            · have hms : m ≠ s := by rcases hp with rfl | rfl <;> simp [s, hmk, hml]
              simpa [hmk, hml, hms] using congrFun h m
        · subst h; ext m
          rcases hp with rfl | rfl <;> by_cases hmk : m = k <;> by_cases hml : m = l <;>
            simp [s, hmk, hml, hkl, hkl.symm]
      by_cases henv : env = allZeroConfig n
      · rw [ite_eq_left (heq.mpr henv), ite_eq_left henv, mul_one]
      · rw [ite_eq_right (mt heq.mp henv), ite_eq_right henv, mul_zero]
    · intro i _ hi; simp [hs_only i hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hw11 : ∀ env : SpinConfig n, wState n hbar (embedTwoSite k l env (1, 1)) = 0 := by
    intro env; rw [wState_eq_of_ne_zero n hhbar]
    have hzero : ∀ i : Fin n,
        embedTwoSite k l env (1, 1) ≠ Function.update (allZeroConfig n) i 1 := by
      intro i h
      by_cases hik : i = k
      · subst hik; have hl := congrFun h l; simp [hkl.symm] at hl
      · have hk := congrFun h k; simp [Ne.symm hik] at hk
    simp [hzero]
  have h00_00 :
      (∑ env ∈ S, wState n hbar (embedTwoSite k l env (0, 0)) *
          star (wState n hbar (embedTwoSite k l env (0, 0)))) =
        ((((n - 2 : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    have hterm : ∀ env ∈ S,
        wState n hbar (embedTwoSite k l env (0, 0)) *
            star (wState n hbar (embedTwoSite k l env (0, 0))) =
          ((1 / (n : ℝ) : ℝ) : ℂ) *
            ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then 1 else 0 := by
      intro env henv; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at henv
      rw [hw00 env henv.1 henv.2]
      have hprod :
          (∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then (1 : ℂ) else 0) *
            star (∑ j ∈ T, if env = Function.update (allZeroConfig n) j 1 then (1 : ℂ) else 0) =
          ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then (1 : ℂ) else 0 := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hiT ↦ ?_
        by_cases hi : env = Function.update (allZeroConfig n) i 1
        · rw [ite_eq_left hi, Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hj; simp [show env ≠ Function.update (allZeroConfig n) j 1 by
              rw [hi]; exact (update_allZeroConfig_one_injective n).ne hj.symm]
          · intro hmem; exact absurd hiT hmem
        · simp [hi]
      calc (((1 / Real.sqrt n : ℝ) : ℂ) *
              ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then 1 else 0) *
            star (((1 / Real.sqrt n : ℝ) : ℂ) *
              ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then 1 else 0)
        _ = (((1 / Real.sqrt n : ℝ) : ℂ) * star ((1 / Real.sqrt n : ℝ) : ℂ)) *
              ((∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then (1 : ℂ) else 0) *
                star (∑ j ∈ T,
                  if env = Function.update (allZeroConfig n) j 1 then (1 : ℂ) else 0)) := by
            rw [star_mul]; ring
        _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
              ∑ i ∈ T, if env = Function.update (allZeroConfig n) i 1 then 1 else 0 := by
            rw [hinv_sq, hprod]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i ∈ T,
        (∑ env ∈ S,
          if env = Function.update (allZeroConfig n) i 1 then (1 : ℂ) else 0) = 1 := by
      intro i hi; simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hi
      rw [Finset.sum_eq_single (Function.update (allZeroConfig n) i 1)]
      · simp
      · intro env _ hne; simp [hne]
      · intro hnot; exact absurd (by simp [S, Ne.symm hi.1, Ne.symm hi.2]) hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hkl]
    simp [div_eq_mul_inv, mul_comm]
  have hcross : ∀ p : Fin 2 × Fin 2, p = (0, 1) ∨ p = (1, 0) →
      (∑ env ∈ S, wState n hbar (embedTwoSite k l env (0, 0)) *
          star (wState n hbar (embedTwoSite k l env p))) = 0 := by
    intro p hp; refine Finset.sum_eq_zero fun env henv ↦ ?_
    have hm := (Finset.mem_filter.mp henv).2; rw [hw_mid p hp env hm.1 hm.2]
    by_cases h0 : env = allZeroConfig n
    · subst h0; rw [hw00 (allZeroConfig n) hm.1 hm.2]
      have hne : ∀ i : Fin n, allZeroConfig n ≠ Function.update (allZeroConfig n) i 1 := by
        intro i h; have hi := congrFun h i; simp at hi
      simp [hne]
    · simp [h0]
  have hcross' : ∀ p : Fin 2 × Fin 2, p = (0, 1) ∨ p = (1, 0) →
      (∑ env ∈ S, wState n hbar (embedTwoSite k l env p) *
          star (wState n hbar (embedTwoSite k l env (0, 0)))) = 0 := fun p hp ↦ by
    simpa [mul_comm] using congrArg star (hcross p hp)
  have hmid_block : ∀ p q : Fin 2 × Fin 2,
      (p = (0, 1) ∨ p = (1, 0)) → (q = (0, 1) ∨ q = (1, 0)) →
      (∑ env ∈ S, wState n hbar (embedTwoSite k l env p) *
          star (wState n hbar (embedTwoSite k l env q))) = ((1 / (n : ℝ) : ℝ) : ℂ) := by
    intro p q hp hq; rw [Finset.sum_eq_single (allZeroConfig n)]
    · have hm := (Finset.mem_filter.mp (by simp [S] : allZeroConfig n ∈ S)).2
      rw [hw_mid p hp _ hm.1 hm.2, hw_mid q hq _ hm.1 hm.2]; simpa using hinv_sq
    · intro env henv hne; have hm := (Finset.mem_filter.mp henv).2
      simp [hw_mid p hp env hm.1 hm.2, hne]
    · intro h; exact False.elim (h (by simp [S]))
  refine mat4_ext fun a b ha hb ↦ ?_
  rw [genReducedTwoSpinMatrix_apply_of_ne hkl,
    show Finset.univ.filter (fun z : SpinConfig n ↦ z k = 0 ∧ z l = 0) = S from rfl]
  simp only [wDensityMatrix_apply]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [bellBlockMatrix, Matrix.of_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one,
      one_ne_zero, and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte]
  all_goals
    first
    | exact h00_00
    | exact hcross _ (Or.inl rfl)
    | exact hcross _ (Or.inr rfl)
    | exact hcross' _ (Or.inl rfl)
    | exact hcross' _ (Or.inr rfl)
    | exact hmid_block _ _ (Or.inl rfl) (Or.inl rfl)
    | exact hmid_block _ _ (Or.inl rfl) (Or.inr rfl)
    | exact hmid_block _ _ (Or.inr rfl) (Or.inl rfl)
    | exact hmid_block _ _ (Or.inr rfl) (Or.inr rfl)
    | simp [hw11]

private theorem reducedTwoSpinMatrix_wMix_eq
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (hbar : ℝ) (hhbar : hbar ≠ 0) :
    genReducedTwoSpinMatrix k l (initialSpinDensity n hbar ![1 / 2, 0, 0, 0, 1 / 2]) =
      bellBlockMatrix
        (((1 / 8 + ((n - 2 : ℕ) : ℝ) / (2 * (n : ℝ)) : ℝ)) : ℂ)
        ((1 / 8 : ℝ) : ℂ)
        (((1 / 8 + 1 / (2 * (n : ℝ)) : ℝ)) : ℂ)
        (((1 / (2 * (n : ℝ)) : ℝ)) : ℂ) := by
  have hn2 : 2 ≤ n := by
    have hcard : ({k, l} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    simpa [Finset.card_pair hkl] using hcard
  have hmix :
      initialSpinDensity n hbar ![1 / 2, 0, 0, 0, 1 / 2] =
        ((1 / 2 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
          ((1 / 2 : ℝ) : ℂ) • wDensityMatrix n hbar := by simp [initialSpinDensity_def]
  have h1 : ((1 / 2 / (2 ^ n : ℝ) : ℝ) : ℂ) * ((2 ^ (n - 2) : ℕ) : ℂ) = (1 / 8 : ℂ) := by
    have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ (n - 2) * (2 : ℂ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn2]
    have hne : (2 : ℂ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; rw [hpow]; field_simp [hne]; norm_num
  have hsmul1 :
      ((1 / 2 / (2 ^ n : ℝ) : ℝ) : ℂ) •
          (((2 ^ (n - 2) : ℕ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
        (1 / 8 : ℂ) • bellBlockMatrix 1 1 1 0 := by
    rw [smul_smul, h1]; congr 1
    refine mat4_ext fun a b ha hb ↦ ?_
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [bellBlockMatrix]
  rw [hmix, genReducedTwoSpinMatrix_add, genReducedTwoSpinMatrix_smul,
    genReducedTwoSpinMatrix_smul, reducedTwoSpinMatrix_one_eq hkl,
    reducedTwoSpinMatrix_wDensityMatrix_eq hkl hhbar, hsmul1]
  refine mat4_ext fun a b ha hb ↦ ?_
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [bellBlockMatrix] <;> ring

/-- For the two-spin system ($n = 2$), $\rho(0) = \frac{1}{2}\frac{I}{2^n} +
\frac{1}{2}\ket{W}\bra{W}$ (`main_doc.tex:496`) has exact Wootters concurrence $\frac{1}{4}$. -/
theorem woottersConcurrence_reducedTwoSpinMatrix_wMix_two {hbar : ℝ} (hhbar : hbar ≠ 0) :
    woottersConcurrence
      (reducedTwoSpinMatrix 0 1 (initialSpinDensity 2 hbar ![1 / 2, 0, 0, 0, 1 / 2])) = 1 / 4 := by
  let ρ01 := reducedTwoSpinMatrix 0 1 (initialSpinDensity 2 hbar ![1 / 2, 0, 0, 0, 1 / 2])
  have hred : ρ01 = bellBlockMatrix ((1 / 8 : ℝ) : ℂ) ((1 / 8 : ℝ) : ℂ)
      ((3 / 8 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) := by
    rw [show ρ01 = genReducedTwoSpinMatrix (0 : Fin 2) 1
        (initialSpinDensity 2 hbar ![1 / 2, 0, 0, 0, 1 / 2]) from rfl,
      reducedTwoSpinMatrix_wMix_eq (by decide) hbar hhbar]; norm_num
  have hpsd : ρ01.PosSemidef :=
    posSemidef_genReducedTwoSpinMatrix 0 1
      (posSemidef_initialSpinDensity 2 hbar fun i ↦ by fin_cases i <;> norm_num)
  let μ : Fin 4 → ℝ := ![25 / 64, 1 / 64, 1 / 64, 1 / 64]
  have hanti : Antitone μ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [μ]
    all_goals first | exact absurd hij (by decide) | exact le_rfl | norm_num
  have hchar : (concurrenceRMatrix ρ01).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ)) := by
    have e1 : (((1 / 8 : ℝ) * (1 / 8) : ℝ) : ℂ) = ((1 / 64 : ℝ) : ℂ) := by norm_num
    have e2 : ((((3 / 8 : ℝ) + 1 / 4) ^ 2 : ℝ) : ℂ) = ((25 / 64 : ℝ) : ℂ) := by norm_num
    have e3 : ((((3 / 8 : ℝ) - 1 / 4) ^ 2 : ℝ) : ℂ) = ((1 / 64 : ℝ) : ℂ) := by norm_num
    rw [hred, charpoly_concurrenceRMatrix_bellBlockMatrix, e1, e2, e3, Fin.prod_univ_four]
    change _ = (Polynomial.X - Polynomial.C ((25 / 64 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 64 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 64 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 64 : ℝ) : ℂ))
    ring
  have hr0 : concurrenceRoots ρ01 0 = 5 / 8 := by
    rw [concurrenceRoots_eq_of_charpoly hpsd hanti hchar 0,
      show μ 0 = (5 / 8) ^ 2 by norm_num [μ], Real.sqrt_sq (by norm_num)]
  have hr_tail : ∀ k : Fin 4, k ≠ 0 → concurrenceRoots ρ01 k = 1 / 8 := by
    intro k hk; rw [concurrenceRoots_eq_of_charpoly hpsd hanti hchar k]
    have hμk : μ k = (1 / 8) ^ 2 := by
      fin_cases k
      · exact absurd rfl hk
      all_goals norm_num [μ]
    rw [hμk, Real.sqrt_sq (by norm_num)]
  change woottersConcurrence ρ01 = 1 / 4
  rw [woottersConcurrence_def, woottersConcurrenceFromRoots_apply, hr0,
    hr_tail 1 (by decide), hr_tail 2 (by decide), hr_tail 3 (by decide)]
  norm_num

/-- Strict positivity of the initial two-spin Wootters concurrence for $n = 2$
(`main_doc.tex:496`). -/
theorem woottersConcurrence_reducedTwoSpinMatrix_wMix_two_pos {hbar : ℝ} (hhbar : hbar ≠ 0) :
    0 < woottersConcurrence
      (reducedTwoSpinMatrix 0 1 (initialSpinDensity 2 hbar ![1 / 2, 0, 0, 0, 1 / 2])) := by
  rw [woottersConcurrence_reducedTwoSpinMatrix_wMix_two hhbar]; norm_num

/-- For any $n \ge 8$, $\rho(0) = \frac{1}{2}\frac{I}{2^n} + \frac{1}{2}\ket{W}\bra{W}$
(`main_doc.tex:496`) has zero bipartite Wootters concurrence between distinct sites `k ≠ l`. -/
theorem woottersConcurrence_reducedTwoSpinMatrix_wMix_of_eight_le
    {n : ℕ} (hn : 8 ≤ n) {k l : Fin n} (hkl : k ≠ l) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    woottersConcurrence
      (reducedTwoSpinMatrix k l (initialSpinDensity n hbar ![1 / 2, 0, 0, 0, 1 / 2])) = 0 := by
  let ρkl := reducedTwoSpinMatrix k l (initialSpinDensity n hbar ![1 / 2, 0, 0, 0, 1 / 2])
  let a : ℝ := 1 / 8 + ((n - 2 : ℕ) : ℝ) / (2 * (n : ℝ))
  let b : ℝ := 1 / 8
  let c : ℝ := 1 / 8 + 1 / (2 * (n : ℝ))
  let d : ℝ := 1 / (2 * (n : ℝ))
  have hred : ρkl = bellBlockMatrix (a : ℂ) b c d := reducedTwoSpinMatrix_wMix_eq hkl hbar hhbar
  have hpsd : ρkl.PosSemidef :=
    posSemidef_genReducedTwoSpinMatrix k l
      (posSemidef_initialSpinDensity n hbar fun i ↦ by fin_cases i <;> norm_num)
  let μ : Fin 4 → ℝ := ![a * b, a * b, (c + d) ^ 2, (c - d) ^ 2]
  have hanti : Antitone μ := by
    have hn_real : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcd_le : (c - d) ^ 2 ≤ (c + d) ^ 2 := by
      have h1 : 0 ≤ c - d := by dsimp [c, d]; linarith
      have hd : 0 ≤ d := by dsimp [d]; positivity
      nlinarith
    have hcd_ab : (c + d) ^ 2 ≤ a * b := by
      dsimp [a, b, c, d]; rw [hn2_cast]; field_simp [hn_pos.ne']; nlinarith
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [μ]
    all_goals
      first
      | exact absurd hij (by decide)
      | exact le_rfl
      | exact hcd_ab
      | exact hcd_le
      | exact hcd_le.trans hcd_ab
  have hchar : (concurrenceRMatrix ρkl).charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (μ i : ℂ)) := by
    rw [hred, charpoly_concurrenceRMatrix_bellBlockMatrix, Fin.prod_univ_four]; simp [μ]
  exact woottersConcurrence_eq_zero_of_charpoly_top_eq hpsd hanti rfl hchar

/-- For the 16-spin system ($n = 16$), $\rho(0) = \frac{1}{2}\frac{I}{2^{16}} +
\frac{1}{2}\ket{W}\bra{W}$ (`main_doc.tex:496`) has zero bipartite Wootters concurrence. -/
theorem woottersConcurrence_reducedTwoSpinMatrix_wMix_sixteen
    {k l : Fin 16} (hkl : k ≠ l) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    woottersConcurrence
      (reducedTwoSpinMatrix k l (initialSpinDensity 16 hbar ![1 / 2, 0, 0, 0, 1 / 2])) = 0 :=
  woottersConcurrence_reducedTwoSpinMatrix_wMix_of_eight_le (by decide) hkl hhbar

end Papers.arxiv_2506_19594
