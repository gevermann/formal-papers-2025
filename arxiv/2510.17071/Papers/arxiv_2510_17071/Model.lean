module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.PowerFlow

import Mathlib.Algebra.BigOperators.Fin

/-!
# Admittance-Parameterized Power Flow Models

Formalization of the bus-injection power flow model, two-bus $\pi$-line representation,
controllable branch admittance parameterization, complete-graph and subset-restricted quadratic
power-flow factorizations, and compiled-source discrepancy counterexamples from Section II of
Talkington, Turizo, Dorado-Rojas, Gupta, and Molzahn, *Differentiating Through Power Flow
Solutions for Admittance and Topology Control* (`arXiv:2510.17071v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17071.piLineAdmittanceMatrix`,
  `Papers.arxiv_2510_17071.piLineAdmittanceMatrix_eq_admittanceMatrix`: two-bus $\pi$-line nodal
  admittance matrix and its equivalence with `ElectricalNetwork.admittanceMatrix`.
- `Papers.arxiv_2510_17071.paramBranchAdmittance`,
  `Papers.arxiv_2510_17071.IsSwitchingParameter`,
  `Papers.arxiv_2510_17071.paramBranchAdmittance_open`,
  `Papers.arxiv_2510_17071.paramBranchAdmittance_closed`: parameterized branch admittances and
  unit-interval switching parameters.
- `Papers.arxiv_2510_17071.completeAdmittanceWeight`,
  `Papers.arxiv_2510_17071.completeAugmentedIncidenceFin`,
  `Papers.arxiv_2510_17071.completePowerFlowMatrix`,
  `Papers.arxiv_2510_17071.completePowerFlowMatrix_eq_transpose`,
  `Papers.arxiv_2510_17071.lemma_special_pf_eqns`: complete-graph augmented incidence, coupling
  matrix, and linear factorization of conjugated bus power injections.
- `Papers.arxiv_2510_17071.lineSelectionMatrix`,
  `Papers.arxiv_2510_17071.selectedAugmentedIncidence`,
  `Papers.arxiv_2510_17071.selected_pf_eqns`: restriction to a controllable branch subset `S`
  with general complex transformer tap weights.
- `Papers.arxiv_2510_17071.erratum_lemma1_col_dim`,
  `Papers.arxiv_2510_17071.erratum_lemma1_phase_shift_transpose`: explicit two-bus witnesses
  documenting the column-dimension and transpose discrepancies in Section II-A of
  `arXiv:2510.17071v1`.

## Source correspondence

Section II (`sec:nomen_pf_model`) of `main_r4.tex`
(`arXiv:2510.17071v1`):
- `Figures/diagrams/fig_pi_line_model.tex`: `piLineAdmittanceMatrix`,
  `piLineAdmittanceMatrix_eq_admittanceMatrix`.
- `eq:paramterization-of-admittance`: `paramBranchAdmittance`, `IsSwitchingParameter`,
  `paramBranchAdmittance_open`, `paramBranchAdmittance_closed`.
- `eq:def:all-possible-weights`: `completeAdmittanceWeight`, `completeAugmentedIncidenceFin`.
- `lemma:special-pf-eqns`, `eq:special-pf-eq-representation`: `completePowerFlowMatrix`,
  `completePowerFlowMatrix_eq_transpose`, `lemma_special_pf_eqns`.
- Controllable-subset restriction (lines 320--329): `lineSelectionMatrix`,
  `selectedAugmentedIncidence`, `selected_pf_eqns`.

## Formalization Notes

Two statement discrepancies in Section II-A (`arXiv:2510.17071v1`) are recorded and witnessed:
1. In Lemma 1 (`lemma:special-pf-eqns`) and line 264, the coupling matrix
   $\boldsymbol{F}(\boldsymbol{x})$ and augmented incidence matrix $\mathring{\boldsymbol{A}}_n$
   are stated to have $n(n-1)/2$ columns and rows respectively, omitting the $n$ nodal shunt
   entries; their actual dimensions are $n \times n(n+1)/2$ and $n(n+1)/2 \times n$
   (`erratum_lemma1_col_dim`).
2. In `\eqref{eq:special-pf-eq-representation}`, the transpose $\mathring{\boldsymbol{A}}_n^\top$
   is used in place of the Hermitian conjugate transpose $\mathring{\boldsymbol{A}}_n^{\mathrm{H}}$
   when phase-shifting transformers are present (`erratum_lemma1_phase_shift_transpose`).
-/

public section

namespace Papers.arxiv_2510_17071

open Matrix

/-! ### 1. Two-Bus $\pi$-Line Admittance Model -/

section PiLine

/-- Nodal admittance matrix of a two-bus $\pi$-line element with nodal shunt admittances
`y_i` and `y_j` and series branch admittance `y_ij`. -/
noncomputable def piLineAdmittanceMatrix (y_i y_j y_ij : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then y_i + y_ij else -y_ij)
    else (if b = 0 then -y_ij else y_j + y_ij)

theorem piLineAdmittanceMatrix_def (y_i y_j y_ij : ℂ) :
    piLineAdmittanceMatrix y_i y_j y_ij =
      Matrix.of fun a b ↦
        if a = 0 then (if b = 0 then y_i + y_ij else -y_ij)
        else (if b = 0 then -y_ij else y_j + y_ij) := by rfl

@[simp, grind =]
theorem piLineAdmittanceMatrix_apply (y_i y_j y_ij : ℂ) (a b : Fin 2) :
    piLineAdmittanceMatrix y_i y_j y_ij a b =
      if a = 0 then (if b = 0 then y_i + y_ij else -y_ij)
      else (if b = 0 then -y_ij else y_j + y_ij) := by rfl

/-- The two-bus $\pi$-line admittance matrix equals the nodal admittance matrix of the two-bus
complete augmented network with branch admittance `y_ij` and nodal shunts `![y_i, y_j]`. -/
theorem piLineAdmittanceMatrix_eq_admittanceMatrix (y_i y_j y_ij : ℂ) :
    piLineAdmittanceMatrix y_i y_j y_ij =
      ElectricalNetwork.admittanceMatrix (ElectricalNetwork.completeAugmentedIncidence 2)
        (Sum.elim (fun _ : ElectricalNetwork.OrderedPair 2 ↦ y_ij) ![y_i, y_j]) := by
  obtain ⟨_, h00, h01, h10, h11, _, _⟩ :=
    ElectricalNetwork.twoBus_admittance_witness
      (fun _ : ElectricalNetwork.OrderedPair 2 ↦ y_ij) ![y_i, y_j] 0
  ext a b
  match a, b with
  | 0, 0 => rw [piLineAdmittanceMatrix_apply, h00]; simp
  | 0, 1 => rw [piLineAdmittanceMatrix_apply, h01]; simp
  | 1, 0 => rw [piLineAdmittanceMatrix_apply, h10]; simp
  | 1, 1 => rw [piLineAdmittanceMatrix_apply, h11]; simp

/-- Equivalence between `piLineAdmittanceMatrix` and the nodal admittance matrix of a single
directed branch from bus `0` to bus `1` with nodal shunt weights `![y_i, y_j]`. -/
theorem piLineAdmittanceMatrix_eq_singleBranch_admittanceMatrix (y_i y_j y_ij : ℂ) :
    piLineAdmittanceMatrix y_i y_j y_ij =
      ElectricalNetwork.admittanceMatrix
        (ElectricalNetwork.augmentedIncidenceMatrix
          (fun _ : Unit ↦ (0 : Fin 2)) (fun _ : Unit ↦ (1 : Fin 2)) 1 1)
        (Sum.elim (fun _ : Unit ↦ y_ij) ![y_i, y_j]) := by
  ext a b
  rw [ElectricalNetwork.admittanceMatrix_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  fin_cases a <;> fin_cases b <;>
    simp [ElectricalNetwork.augmentedIncidenceMatrix_apply,
      ElectricalNetwork.generalizedIncidenceMatrix_apply, add_comm]

end PiLine

/-! ### 2. Admittance Parameterization and Complete-Graph Indexing -/

section Parameterization

/-- Parameterized branch admittance `y_e(γ_e)` equal to `γ_e * yNom e` when `e ∈ S` and
nominal admittance `yNom e` otherwise. -/
noncomputable def paramBranchAdmittance {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) (e : E) : ℂ :=
  if e ∈ S then γ e * yNom e else yNom e

theorem paramBranchAdmittance_def {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) :
    paramBranchAdmittance S yNom γ =
      fun e ↦ if e ∈ S then γ e * yNom e else yNom e := by rfl

@[simp, grind =]
theorem paramBranchAdmittance_apply {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) (e : E) :
    paramBranchAdmittance S yNom γ e =
      if e ∈ S then γ e * yNom e else yNom e := by rfl

/-- Evaluation of `paramBranchAdmittance` on a controllable branch `e ∈ S`. -/
theorem paramBranchAdmittance_mem {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) {e : E} (he : e ∈ S) :
    paramBranchAdmittance S yNom γ e = γ e * yNom e := by
  simp [he]

/-- Evaluation of `paramBranchAdmittance` on an uncontrollable branch `e ∉ S`. -/
theorem paramBranchAdmittance_not_mem {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) {e : E} (he : e ∉ S) :
    paramBranchAdmittance S yNom γ e = yNom e := by
  simp [he]

/-- When a controllable branch `e ∈ S` is switched open (`γ e = 0`), its parameterized
admittance vanishes. -/
theorem paramBranchAdmittance_open {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) {e : E} (he : e ∈ S) (h0 : γ e = 0) :
    paramBranchAdmittance S yNom γ e = 0 := by
  simp [he, h0]

/-- When a branch is switched closed (`γ e = 1`), its parameterized admittance equals the nominal
admittance `yNom e`. -/
theorem paramBranchAdmittance_closed {E : Type*} [DecidableEq E] (S : Finset E)
    (yNom γ : E → ℂ) {e : E} (h1 : γ e = 1) :
    paramBranchAdmittance S yNom γ e = yNom e := by
  simp [h1]

/-- Switching-parameter predicate requiring each controllable parameter `γ e` (`e ∈ S`) to be
real-valued with real part in `[0, 1]`. -/
def IsSwitchingParameter {E : Type*} (S : Finset E) (γ : E → ℂ) : Prop :=
  ∀ e ∈ S, (γ e).im = 0 ∧ 0 ≤ (γ e).re ∧ (γ e).re ≤ 1

theorem isSwitchingParameter_def {E : Type*} (S : Finset E) (γ : E → ℂ) :
    IsSwitchingParameter S γ =
      ∀ e ∈ S, (γ e).im = 0 ∧ 0 ≤ (γ e).re ∧ (γ e).re ≤ 1 := by rfl

@[simp, grind =]
theorem isSwitchingParameter_iff {E : Type*} (S : Finset E) (γ : E → ℂ) :
    IsSwitchingParameter S γ ↔
      ∀ e ∈ S, (γ e).im = 0 ∧ 0 ≤ (γ e).re ∧ (γ e).re ≤ 1 := by rfl

/-- Any real-valued parameter vector in `[0, 1]` on `S` defines a valid switching parameter. -/
theorem isSwitchingParameter_ofReal {E : Type*} (S : Finset E) (γ : E → ℝ)
    (h0 : ∀ e ∈ S, 0 ≤ γ e) (h1 : ∀ e ∈ S, γ e ≤ 1) :
    IsSwitchingParameter S (fun e ↦ (γ e : ℂ)) := by
  intro e he
  exact ⟨Complex.ofReal_im (γ e), h0 e he, h1 e he⟩

/-- Switching parameters satisfy `‖γ e‖ ≤ 1` for every controllable branch `e ∈ S`. -/
theorem norm_le_one_of_isSwitchingParameter {E : Type*} {S : Finset E} {γ : E → ℂ}
    (hγ : IsSwitchingParameter S γ) {e : E} (he : e ∈ S) : ‖γ e‖ ≤ 1 := by
  obtain ⟨him, h0, h1⟩ := isSwitchingParameter_iff S γ |>.mp hγ e he
  have hreal : γ e = ((γ e).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

/-- Complete-graph admittance weight vector in `ℂ^{n * (n + 1) / 2}` combining branch weights
`wBr` and nodal shunt weights `wSh` along `(ElectricalNetwork.orderedPairAddFinEquivFin n).symm`.
-/
def completeAdmittanceWeight (n : ℕ) (wBr : ElectricalNetwork.OrderedPair n → ℂ)
    (wSh : Fin n → ℂ) : Fin (n * (n + 1) / 2) → ℂ :=
  Sum.elim wBr wSh ∘ (ElectricalNetwork.orderedPairAddFinEquivFin n).symm

theorem completeAdmittanceWeight_def (n : ℕ) (wBr : ElectricalNetwork.OrderedPair n → ℂ)
    (wSh : Fin n → ℂ) :
    completeAdmittanceWeight n wBr wSh =
      Sum.elim wBr wSh ∘ (ElectricalNetwork.orderedPairAddFinEquivFin n).symm := by rfl

@[simp, grind =]
theorem completeAdmittanceWeight_apply (n : ℕ) (wBr : ElectricalNetwork.OrderedPair n → ℂ)
    (wSh : Fin n → ℂ) (k : Fin (n * (n + 1) / 2)) :
    completeAdmittanceWeight n wBr wSh k =
      Sum.elim wBr wSh ((ElectricalNetwork.orderedPairAddFinEquivFin n).symm k) := by rfl

/-- Complete augmented branch-and-shunt incidence matrix on `n` buses with rows indexed by
`Fin (n * (n + 1) / 2)`. -/
def completeAugmentedIncidenceFin (n : ℕ) : Matrix (Fin (n * (n + 1) / 2)) (Fin n) ℂ :=
  Matrix.of fun k v ↦
    ElectricalNetwork.completeAugmentedIncidence n
      ((ElectricalNetwork.orderedPairAddFinEquivFin n).symm k) v

theorem completeAugmentedIncidenceFin_def (n : ℕ) :
    completeAugmentedIncidenceFin n =
      Matrix.of fun k v ↦
        ElectricalNetwork.completeAugmentedIncidence n
          ((ElectricalNetwork.orderedPairAddFinEquivFin n).symm k) v := by rfl

@[simp, grind =]
theorem completeAugmentedIncidenceFin_apply (n : ℕ) (k : Fin (n * (n + 1) / 2)) (v : Fin n) :
    completeAugmentedIncidenceFin n k v =
      ElectricalNetwork.completeAugmentedIncidence n
        ((ElectricalNetwork.orderedPairAddFinEquivFin n).symm k) v := by rfl

/-- Every entry of `completeAugmentedIncidenceFin n` has zero imaginary part. -/
theorem completeAugmentedIncidenceFin_im_eq_zero (n : ℕ) (k : Fin (n * (n + 1) / 2))
    (v : Fin n) : (completeAugmentedIncidenceFin n k v).im = 0 := by
  rw [completeAugmentedIncidenceFin_apply, ElectricalNetwork.completeAugmentedIncidence_apply]
  rcases (ElectricalNetwork.orderedPairAddFinEquivFin n).symm k with e | u
  · simp only [Sum.elim_inl, ElectricalNetwork.completeGraphIncidence_apply, Complex.sub_im]
    split_ifs <;> simp
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

/-- Equivalence between `admittanceMatrix` formed from `completeAugmentedIncidenceFin n` and
from `ElectricalNetwork.completeAugmentedIncidence n`. -/
theorem admittanceMatrix_completeAugmentedIncidenceFin_eq (n : ℕ)
    (w : Fin (n * (n + 1) / 2) → ℂ) :
    ElectricalNetwork.admittanceMatrix (completeAugmentedIncidenceFin n) w =
      ElectricalNetwork.admittanceMatrix (ElectricalNetwork.completeAugmentedIncidence n)
        (w ∘ ElectricalNetwork.orderedPairAddFinEquivFin n) := by
  ext i j
  rw [ElectricalNetwork.admittanceMatrix_apply, ElectricalNetwork.admittanceMatrix_apply]
  refine (Fintype.sum_equiv (ElectricalNetwork.orderedPairAddFinEquivFin n) _ _ fun r ↦ ?_).symm
  simp

/-- Specialization of `admittanceMatrix_completeAugmentedIncidenceFin_eq` to
`completeAdmittanceWeight n wBr wSh`. -/
theorem admittanceMatrix_completeAdmittanceWeight (n : ℕ)
    (wBr : ElectricalNetwork.OrderedPair n → ℂ) (wSh : Fin n → ℂ) :
    ElectricalNetwork.admittanceMatrix (completeAugmentedIncidenceFin n)
        (completeAdmittanceWeight n wBr wSh) =
      ElectricalNetwork.admittanceMatrix (ElectricalNetwork.completeAugmentedIncidence n)
        (Sum.elim wBr wSh) := by
  rw [admittanceMatrix_completeAugmentedIncidenceFin_eq]
  congr 1
  ext r
  simp

end Parameterization

/-! ### 3. Parameterized Power Flow Representation and Subset Restriction -/

section PowerFlowFactorization

/-- Power-flow admittance coupling matrix `F(x) ∈ ℂ^{n × n(n+1)/2}` mapping complete-graph
admittance weights `w` to conjugated nodal complex power injections `star ∘ s(Y, x)`. -/
def completePowerFlowMatrix (n : ℕ) (x : Fin n → ℂ) :
    Matrix (Fin n) (Fin (n * (n + 1) / 2)) ℂ :=
  ElectricalNetwork.powerFlowMatrix (completeAugmentedIncidenceFin n) x

theorem completePowerFlowMatrix_def (n : ℕ) (x : Fin n → ℂ) :
    completePowerFlowMatrix n x =
      ElectricalNetwork.powerFlowMatrix (completeAugmentedIncidenceFin n) x := by rfl

@[simp, grind =]
theorem completePowerFlowMatrix_apply (n : ℕ) (x : Fin n → ℂ) (i : Fin n)
    (k : Fin (n * (n + 1) / 2)) :
    completePowerFlowMatrix n x i k =
      star (x i) * star (completeAugmentedIncidenceFin n k i) *
        (completeAugmentedIncidenceFin n *ᵥ x) k := by
  rw [completePowerFlowMatrix_def, ElectricalNetwork.powerFlowMatrix_apply]

/-- Real-transpose representation `F(x) = diag(star ∘ x) * Aᵀ * diag(A *ᵥ x)` of the
complete-graph power-flow coupling matrix without phase-shifting transformers. -/
theorem completePowerFlowMatrix_eq_transpose (n : ℕ) (x : Fin n → ℂ) :
    completePowerFlowMatrix n x =
      Matrix.diagonal (star ∘ x) * (completeAugmentedIncidenceFin n)ᵀ *
        Matrix.diagonal (completeAugmentedIncidenceFin n *ᵥ x) := by
  rw [completePowerFlowMatrix_def, ElectricalNetwork.powerFlowMatrix_def]
  have hH : (completeAugmentedIncidenceFin n)ᴴ = (completeAugmentedIncidenceFin n)ᵀ := by
    ext i k
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact Complex.conj_eq_iff_im.mpr (completeAugmentedIncidenceFin_im_eq_zero n k i)
  rw [hH]

/-- Linear parameterization of conjugated nodal complex power injections in terms of all
possible complete-graph branch and shunt admittance weights. -/
theorem lemma_special_pf_eqns (n : ℕ) (x : Fin n → ℂ)
    (w : Fin (n * (n + 1) / 2) → ℂ) :
    star ∘ ElectricalNetwork.busPowerInjection
      (ElectricalNetwork.admittanceMatrix (completeAugmentedIncidenceFin n) w) x =
      completePowerFlowMatrix n x *ᵥ w := by
  rw [completePowerFlowMatrix_def]
  exact ElectricalNetwork.star_busPowerInjection_eq_powerFlowMatrix_mulVec
    (completeAugmentedIncidenceFin n) w x

/-- Binary line-selection matrix `E ∈ {0, 1}^{S × E}` extracting the rows corresponding to a
controllable branch subset `S : Finset E`. -/
def lineSelectionMatrix {E : Type*} [DecidableEq E] (S : Finset E) : Matrix (↥S) E ℂ :=
  Matrix.of fun e e' ↦ if e.1 = e' then 1 else 0

theorem lineSelectionMatrix_def {E : Type*} [DecidableEq E] (S : Finset E) :
    lineSelectionMatrix S = Matrix.of fun (e : ↥S) (e' : E) ↦ if e.1 = e' then 1 else 0 := by rfl

@[simp, grind =]
theorem lineSelectionMatrix_apply {E : Type*} [DecidableEq E] (S : Finset E)
    (e : ↥S) (e' : E) :
    lineSelectionMatrix S e e' = if e.1 = e' then 1 else 0 := by rfl

/-- Augmented branch-and-shunt incidence matrix restricted to a controllable branch subset `S`,
supporting arbitrary sending- and receiving-end complex transformer tap weights `tapFrom` and
`tapTo`. -/
def selectedAugmentedIncidence {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) (S : Finset E) :
    Matrix (↥S ⊕ V) V ℂ :=
  ElectricalNetwork.augmentedIncidenceMatrix
    (fun e : ↥S ↦ fromNode e.1) (fun e : ↥S ↦ toNode e.1)
    (fun e : ↥S ↦ tapFrom e.1) (fun e : ↥S ↦ tapTo e.1)

theorem selectedAugmentedIncidence_def {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) (S : Finset E) :
    selectedAugmentedIncidence fromNode toNode tapFrom tapTo S =
      ElectricalNetwork.augmentedIncidenceMatrix
        (fun e : ↥S ↦ fromNode e.1) (fun e : ↥S ↦ toNode e.1)
        (fun e : ↥S ↦ tapFrom e.1) (fun e : ↥S ↦ tapTo e.1) := by rfl

@[simp, grind =]
theorem selectedAugmentedIncidence_apply {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) (S : Finset E)
    (r : ↥S ⊕ V) (v : V) :
    selectedAugmentedIncidence fromNode toNode tapFrom tapTo S r v =
      Sum.elim
        (fun (e : ↥S) (w : V) ↦
          ElectricalNetwork.generalizedIncidenceMatrix
            (fun e' : ↥S ↦ fromNode e'.1) (fun e' : ↥S ↦ toNode e'.1)
            (fun e' : ↥S ↦ tapFrom e'.1) (fun e' : ↥S ↦ tapTo e'.1) e w)
        (fun (u w : V) ↦ if u = w then (1 : ℂ) else 0) r v := by
  rw [selectedAugmentedIncidence_def, ElectricalNetwork.augmentedIncidenceMatrix_apply]

/-- Multiplying the full generalized incidence matrix on the left by `lineSelectionMatrix S`
yields the branch rows of `selectedAugmentedIncidence`. -/
theorem lineSelectionMatrix_mul_generalizedIncidenceMatrix {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) (S : Finset E) (e : ↥S) (v : V) :
    (lineSelectionMatrix S *
      ElectricalNetwork.generalizedIncidenceMatrix fromNode toNode tapFrom tapTo) e v =
      selectedAugmentedIncidence fromNode toNode tapFrom tapTo S (Sum.inl e) v := by
  rw [Matrix.mul_apply]
  simp [ElectricalNetwork.generalizedIncidenceMatrix_apply]

/-- Controllable-subset generalization of the quadratic power-flow factorization for networks
with arbitrary complex transformer tap weights `tapFrom` and `tapTo`. -/
theorem selected_pf_eqns {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (tapFrom tapTo : E → ℂ) (S : Finset E)
    (w : ↥S ⊕ V → ℂ) (x : V → ℂ) :
    star ∘ ElectricalNetwork.busPowerInjection
      (ElectricalNetwork.admittanceMatrix
        (selectedAugmentedIncidence fromNode toNode tapFrom tapTo S) w) x =
      ElectricalNetwork.powerFlowMatrix
        (selectedAugmentedIncidence fromNode toNode tapFrom tapTo S) x *ᵥ w :=
  ElectricalNetwork.star_busPowerInjection_eq_powerFlowMatrix_mulVec
    (selectedAugmentedIncidence fromNode toNode tapFrom tapTo S) w x

/-- Real-transpose form of `selected_pf_eqns` when no phase-shifting transformers are present
(`tapFrom = 1` and `tapTo = 1`). -/
theorem selected_pf_eqns_no_phaseShift {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (S : Finset E) (w : ↥S ⊕ V → ℂ) (x : V → ℂ) :
    let A := selectedAugmentedIncidence fromNode toNode 1 1 S
    star ∘ ElectricalNetwork.busPowerInjection (ElectricalNetwork.admittanceMatrix A w) x =
      (Matrix.diagonal (star ∘ x) * Aᵀ * Matrix.diagonal (A *ᵥ x)) *ᵥ w := by
  intro A
  have hH : Aᴴ = Aᵀ := by
    ext v r
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    refine Complex.conj_eq_iff_im.mpr ?_
    rcases r with e | u
    · simp [A, ElectricalNetwork.generalizedIncidenceMatrix_apply]; split_ifs <;> simp
    · simp [A]; split_ifs <;> simp
  rw [selected_pf_eqns, ElectricalNetwork.powerFlowMatrix_def, hH]

end PowerFlowFactorization

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

section Errata

/-- Counterexample to the stated column count `n * (n - 1) / 2` of the power-flow coupling
matrix in `arXiv:2510.17071v1`: on a two-bus network with flat voltage `x = fun _ ↦ 1`, zero
branch admittance `wBr = 0`, and unit shunt admittance at bus `0` (`wSh = ![1, 0]`), the
conjugated injection at bus `0` equals `1`, so no `2 × (2 * (2 - 1) / 2)` matrix can match
`star ∘ busPowerInjection Y x` on the zero branch-weight vector, whereas
`completePowerFlowMatrix 2 x` has `2 * (2 + 1) / 2 = 3` columns and satisfies
`lemma_special_pf_eqns`. -/
theorem erratum_lemma1_col_dim :
    let x : Fin 2 → ℂ := fun _ ↦ 1
    let wBr : ElectricalNetwork.OrderedPair 2 → ℂ := 0
    let wSh : Fin 2 → ℂ := ![1, 0]
    let w := completeAdmittanceWeight 2 wBr wSh
    let Y := ElectricalNetwork.admittanceMatrix (completeAugmentedIncidenceFin 2) w
    (star ∘ ElectricalNetwork.busPowerInjection Y x) 0 = 1 ∧
      (∀ M : Matrix (Fin 2) (Fin (2 * (2 - 1) / 2)) ℂ,
        star ∘ ElectricalNetwork.busPowerInjection Y x ≠ M *ᵥ (fun _ ↦ 0)) ∧
      2 * (2 + 1) / 2 = 3 ∧
      star ∘ ElectricalNetwork.busPowerInjection Y x = completePowerFlowMatrix 2 x *ᵥ w := by
  intro x wBr wSh w Y
  have hY : Y = piLineAdmittanceMatrix 1 0 0 := by
    have hw_eq : Sum.elim wBr wSh =
        Sum.elim (fun _ : ElectricalNetwork.OrderedPair 2 ↦ (0 : ℂ)) ![1, 0] := by
      ext r
      rcases r with e | i <;> simp [wBr, wSh]
    dsimp only [Y, w]
    rw [admittanceMatrix_completeAdmittanceWeight, hw_eq,
      ← piLineAdmittanceMatrix_eq_admittanceMatrix]
  have hs0 : (star ∘ ElectricalNetwork.busPowerInjection Y x) 0 = 1 := by
    rw [Function.comp_apply, ElectricalNetwork.star_busPowerInjection_apply, hY]
    simp [x, Matrix.mulVec, dotProduct]
  refine ⟨hs0, ?_, by decide, ?_⟩
  · intro M hM
    have h0 := congr_fun hM 0
    rw [hs0, show (fun _ : Fin (2 * (2 - 1) / 2) ↦ (0 : ℂ)) = 0 from rfl,
      Matrix.mulVec_zero, Pi.zero_apply] at h0
    norm_num at h0
  · dsimp only [Y]
    exact lemma_special_pf_eqns 2 x w

private noncomputable def phaseShiftIncidence (α : ℝ) : Matrix (Fin 1 ⊕ Fin 2) (Fin 2) ℂ :=
  ElectricalNetwork.augmentedIncidenceMatrix
    (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
    (fun _ ↦ Complex.exp (Complex.I * α)) (fun _ ↦ 1)

private noncomputable def phaseShiftWeight : Fin 1 ⊕ Fin 2 → ℂ :=
  Sum.elim (fun _ ↦ Complex.I) 0

private lemma twoBus_phaseShift_witness (α : ℝ) :
    let A := phaseShiftIncidence α
    let D := Matrix.diagonal phaseShiftWeight
    let YT := Aᵀ * D * A
    let YH := Aᴴ * D * A
    let x : Fin 2 → ℂ := ![1, 0]
    YT 0 1 = YT 1 0 ∧
      YT 0 1 = -Complex.I * Complex.exp (Complex.I * α) ∧
      (ElectricalNetwork.busPowerInjection YT x 0).re = -Real.sin (2 * α) ∧
      YH 1 0 = -star (YH 0 1) ∧
      (ElectricalNetwork.busPowerInjection YH x 0).re = 0 := by
  intro A D YT YH x
  have hYT : ∀ i j : Fin 2, YT i j = A (Sum.inl 0) i * Complex.I * A (Sum.inl 0) j := by
    intro i j
    dsimp only [YT, D]
    rw [Matrix.mul_apply]
    have hrow : ∀ r : Fin 1 ⊕ Fin 2,
        (Aᵀ * Matrix.diagonal phaseShiftWeight) i r = A r i * phaseShiftWeight r := by
      intro r
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp_rw [hrow, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [phaseShiftWeight]
  have hYH : ∀ i j : Fin 2, YH i j = star (A (Sum.inl 0) i) * Complex.I * A (Sum.inl 0) j := by
    intro i j
    dsimp only [YH, D]
    rw [Matrix.mul_apply]
    have hrow : ∀ r : Fin 1 ⊕ Fin 2,
        (Aᴴ * Matrix.diagonal phaseShiftWeight) i r = star (A r i) * phaseShiftWeight r := by
      intro r
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp_rw [hrow, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [phaseShiftWeight]
  refine ⟨by rw [hYT 0 1, hYT 1 0]; ring, ?_, ?_, ?_, ?_⟩
  · rw [hYT 0 1]
    simp only [A, phaseShiftIncidence, ElectricalNetwork.augmentedIncidenceMatrix_apply,
      Sum.elim_inl, ElectricalNetwork.generalizedIncidenceMatrix_apply, ↓reduceIte, zero_ne_one,
      sub_zero, one_ne_zero, zero_sub]
    ring
  · rw [ElectricalNetwork.busPowerInjection_apply]
    have hmul : (YT *ᵥ x) 0 = Complex.I * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hYT 0 0]
      simp only [A, phaseShiftIncidence, ElectricalNetwork.augmentedIncidenceMatrix_apply,
        Sum.elim_inl, ElectricalNetwork.generalizedIncidenceMatrix_apply, ↓reduceIte, zero_ne_one,
        sub_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      rw [show Complex.exp (Complex.I * α) * Complex.I * Complex.exp (Complex.I * α) =
          Complex.I * (Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α)) by ring,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmul]
    simp only [x, Matrix.cons_val_zero, one_mul, Complex.star_def, Complex.conj_re, Complex.mul_re]
    have hexp_im : (Complex.exp (Complex.I * (2 * (α : ℂ)))).im = Real.sin (2 * α) := by
      have harg : Complex.I * (2 * (α : ℂ)) = ((2 * α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    simp [hexp_im]
  · rw [hYH 1 0, hYH 0 1]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_I]
    ring
  · rw [ElectricalNetwork.busPowerInjection_apply]
    have hmul : (YH *ᵥ x) 0 = Complex.I := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hYH 0 0]
      simp only [A, phaseShiftIncidence, ElectricalNetwork.augmentedIncidenceMatrix_apply,
        Sum.elim_inl, ElectricalNetwork.generalizedIncidenceMatrix_apply, ↓reduceIte, zero_ne_one,
        sub_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      have hexp : star (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) = 1 := by
        change (starRingEnd ℂ) (Complex.exp (Complex.I * α)) *
          Complex.exp (Complex.I * α) = 1
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp [mul_comm]
      rw [show star (Complex.exp (Complex.I * α)) * Complex.I * Complex.exp (Complex.I * α) =
          (star (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α)) *
            Complex.I by ring,
        hexp, one_mul]
    rw [hmul]
    simp [x]

/-- Counterexample to using ordinary transpose `Aᵀ * diag(w) * A` rather than Hermitian transpose
`Aᴴ * diag(w) * A` when phase-shifting transformers are present (`arXiv:2510.17071v1`, Section
II-A): on a two-bus lossless phase-shifting transformer with `tapFrom = exp (I * (π / 4))`,
`tapTo = 1`, `wBr = I`, `wSh = 0`, and `x = ![1, 0]`, ordinary transpose produces symmetric
off-diagonal entries failing conjugate symmetry and yields spurious active power injection `-1 ≠ 0`
at bus `0`, whereas Hermitian transpose satisfies off-diagonal conjugate symmetry and exact
active-power conservation `(busPowerInjection (Aᴴ * D * A) x 0).re = 0`. -/
theorem erratum_lemma1_phase_shift_transpose :
    let A := ElectricalNetwork.augmentedIncidenceMatrix
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
      (fun _ ↦ Complex.exp (Complex.I * (Real.pi / 4))) (fun _ ↦ 1)
    let D := Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ Complex.I) (0 : Fin 2 → ℂ))
    let YT := Aᵀ * D * A
    let YH := Aᴴ * D * A
    let x : Fin 2 → ℂ := ![1, 0]
    YT 0 1 = YT 1 0 ∧
      YT 1 0 ≠ -star (YT 0 1) ∧
      (ElectricalNetwork.busPowerInjection YT x 0).re = -1 ∧
      (ElectricalNetwork.busPowerInjection YT x 0).re ≠ 0 ∧
      YH 1 0 = -star (YH 0 1) ∧
      (ElectricalNetwork.busPowerInjection YH x 0).re = 0 := by
  intro A D YT YH x
  obtain ⟨hsym, h01, hre, hYH_sym, hYH_re⟩ := twoBus_phaseShift_witness (Real.pi / 4)
  dsimp only [phaseShiftIncidence, phaseShiftWeight] at hsym h01 hre hYH_sym hYH_re
  push_cast at hsym h01 hre hYH_sym hYH_re
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hre1 := hre.trans (by rw [hsin])
  refine ⟨hsym, ?_, hre1, ne_of_eq_of_ne hre1 (by norm_num), hYH_sym, hYH_re⟩
  intro h
  dsimp only [YT, A, D] at h
  have hre_eq := congrArg Complex.re h
  rw [← hsym, h01] at hre_eq
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre_eq
  have hexp : (Complex.exp (Complex.I * (Real.pi / 4))).im = Real.sin (Real.pi / 4) := by
    rw [show Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have hre_val : (-Complex.I * Complex.exp (Complex.I * (Real.pi / 4))).re =
      Real.sin (Real.pi / 4) := by
    simp [Complex.mul_re, hexp]
  rw [hre_val, Real.sin_pi_div_four] at hre_eq
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-- Phase-shift transpose counterexample at angle `π / 8`, where ordinary transpose yields
spurious active power injection `-(Real.sqrt 2)⁻¹ ≠ 0` at bus `0`. -/
theorem erratum_lemma1_phase_shift_pi_div_eight :
    let A := ElectricalNetwork.augmentedIncidenceMatrix
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
      (fun _ ↦ Complex.exp (Complex.I * (Real.pi / 8))) (fun _ ↦ 1)
    let D := Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ Complex.I) (0 : Fin 2 → ℂ))
    let YT := Aᵀ * D * A
    let YH := Aᴴ * D * A
    let x : Fin 2 → ℂ := ![1, 0]
    YT 0 1 = YT 1 0 ∧
      (ElectricalNetwork.busPowerInjection YT x 0).re = -(Real.sqrt 2)⁻¹ ∧
      (ElectricalNetwork.busPowerInjection YT x 0).re ≠ 0 ∧
      YH 1 0 = -star (YH 0 1) ∧
      (ElectricalNetwork.busPowerInjection YH x 0).re = 0 := by
  intro A D YT YH x
  obtain ⟨hsym, _, hre, hYH_sym, hYH_re⟩ := twoBus_phaseShift_witness (Real.pi / 8)
  dsimp only [phaseShiftIncidence, phaseShiftWeight] at hsym hre hYH_sym hYH_re
  push_cast at hsym hre hYH_sym hYH_re
  have hre_sqrt : (ElectricalNetwork.busPowerInjection YT x 0).re = -(Real.sqrt 2)⁻¹ := by
    dsimp only [YT, x]
    rw [hre, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      Real.sqrt_div_self', one_div]
  refine ⟨hsym, hre_sqrt, ?_, hYH_sym, hYH_re⟩
  rw [hre_sqrt]
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith

end Errata

end Papers.arxiv_2510_17071
