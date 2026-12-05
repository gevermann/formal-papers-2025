module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saumya Shah, Patrick Rebentrost, "Efficient
   Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory",
   arXiv:2511.23160, https://arxiv.org/abs/2511.23160. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Permutation Symmetries of Pauli Hamiltonians

Formalizes Sections III.1–III.2 and Section IV.1 of Saumya Shah and Patrick Rebentrost,
*Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory*
(`arXiv:2511.23160`, `main.tex`).

## Main definitions

- `PauliOp`, `NonTrivialPauli`, `PauliString`: single-qubit Pauli operators `{I, X, Y, Z}`,
  non-identity edge labels `{X, Y, Z}`, and `ι`-qubit Pauli strings (`main.tex:188, 347`).
- `permAction`, `PauliHamiltonian`, `termSet`, `permActionHam`: the permutation action of
  `Equiv.Perm ι` on Pauli strings and Hamiltonians (`main.tex:164–197`).
- `symmetryGroup`, `PermEquiv`: the permutation symmetry group `G_H ≤ S_n` and permutation
  equivalence `H₁ ∼_P H₂` (`main.tex:194–197, 448–451`).
- `ColoredGraph`, `ColoredGraph.Iso`, `ColoredGraph.Aut`: vertex- and edge-coloured simple graphs,
  their colour-preserving isomorphisms, and their automorphism groups (`main.tex:199–210`).
- `HamVertexColor`, `HamVertex`, `hamiltonianGraph`: the coloured bipartite graph `G` associated to
  a Pauli Hamiltonian (`main.tex:330–348`).
-/

public section

namespace Papers.arxiv_2511_23160

/-! ### Pauli operators and Pauli strings -/

/-- Single-qubit Pauli operators `{I, X, Y, Z}` (Sec. III.1, `main.tex:188`). -/
inductive PauliOp : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr, Inhabited

instance : Fintype PauliOp where
  elems := {.I, .X, .Y, .Z}
  complete := fun op ↦ by cases op <;> simp

/-- There are four single-qubit Pauli operators. -/
@[simp]
theorem card_pauliOp : Fintype.card PauliOp = 4 := by rfl

/-- Non-identity single-qubit Pauli operators `{X, Y, Z}`, used as edge colours of the
Hamiltonian graph (Sec. IV.1, `main.tex:347`). -/
inductive NonTrivialPauli : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr, Inhabited

instance : Fintype NonTrivialPauli where
  elems := {.X, .Y, .Z}
  complete := fun op ↦ by cases op <;> simp

/-- There are three non-identity single-qubit Pauli operators. -/
@[simp]
theorem card_nonTrivialPauli : Fintype.card NonTrivialPauli = 3 := by rfl

namespace NonTrivialPauli

/-- Embed a non-identity Pauli operator into `PauliOp`. -/
def toPauliOp : NonTrivialPauli → PauliOp
  | .X => .X
  | .Y => .Y
  | .Z => .Z

@[simp]
theorem toPauliOp_X : toPauliOp .X = .X := by rfl

@[simp]
theorem toPauliOp_Y : toPauliOp .Y = .Y := by rfl

@[simp]
theorem toPauliOp_Z : toPauliOp .Z = .Z := by rfl

/-- Every embedded non-identity Pauli operator is distinct from `PauliOp.I`. -/
@[simp]
theorem toPauliOp_ne_I (op : NonTrivialPauli) : op.toPauliOp ≠ .I := by
  cases op <;> decide

/-- The embedding `NonTrivialPauli → PauliOp` is injective. -/
theorem toPauliOp_injective : Function.Injective toPauliOp := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact nomatch h

/-- Convert a non-identity `PauliOp` into a `NonTrivialPauli`. -/
def ofNeI : (p : PauliOp) → p ≠ .I → NonTrivialPauli
  | .I, h => (h rfl).elim
  | .X, _ => .X
  | .Y, _ => .Y
  | .Z, _ => .Z

@[simp]
theorem ofNeI_X (h : PauliOp.X ≠ .I) : ofNeI .X h = .X := by rfl

@[simp]
theorem ofNeI_Y (h : PauliOp.Y ≠ .I) : ofNeI .Y h = .Y := by rfl

@[simp]
theorem ofNeI_Z (h : PauliOp.Z ≠ .I) : ofNeI .Z h = .Z := by rfl

/-- Converting `p ≠ I` to `NonTrivialPauli` and back recovers `p`. -/
@[simp]
theorem toPauliOp_ofNeI (p : PauliOp) (hp : p ≠ .I) : (ofNeI p hp).toPauliOp = p := by
  cases p with
  | I => exact (hp rfl).elim
  | X => rfl
  | Y => rfl
  | Z => rfl

/-- Converting a `NonTrivialPauli` to `PauliOp` and back recovers it. -/
@[simp]
theorem ofNeI_toPauliOp (op : NonTrivialPauli) (h : op.toPauliOp ≠ .I := op.toPauliOp_ne_I) :
    ofNeI op.toPauliOp h = op := by
  cases op <;> rfl

/-- Equality of `ofNeI` outputs is equivalent to equality of the underlying Pauli operators. -/
theorem ofNeI_eq_iff {p q : PauliOp} (hp : p ≠ .I) (hq : q ≠ .I) :
    ofNeI p hp = ofNeI q hq ↔ p = q := by
  constructor
  · intro h
    have h' := congrArg toPauliOp h
    simpa using h'
  · rintro rfl
    rfl

end NonTrivialPauli

/-- An `ι`-qubit Pauli string `p ∈ {I, X, Y, Z}^{⊗ n}` (Sec. III.1, `main.tex:188`). -/
abbrev PauliString (ι : Type*) := ι → PauliOp

section PauliStrings

variable {ι : Type*}

/-- The all-identity Pauli string `I^{⊗ n}`. -/
def pauliId (ι : Type*) : PauliString ι := fun _ ↦ .I

@[simp]
theorem pauliId_apply (i : ι) : pauliId ι i = .I := by rfl

/-- A single-site Pauli string acting as `op` on site `i` and `I` elsewhere. -/
def singleSitePauli [DecidableEq ι] (i : ι) (op : PauliOp) : PauliString ι :=
  fun k ↦ if k = i then op else .I

@[simp]
theorem singleSitePauli_apply [DecidableEq ι] (i k : ι) (op : PauliOp) :
    singleSitePauli i op k = if k = i then op else .I := by rfl

/-- A two-site Pauli string acting as `op` on sites `i` and `j` and `I` elsewhere. -/
def twoSitePauli [DecidableEq ι] (i j : ι) (op : PauliOp) : PauliString ι :=
  fun k ↦ if k = i ∨ k = j then op else .I

@[simp]
theorem twoSitePauli_apply [DecidableEq ι] (i j k : ι) (op : PauliOp) :
    twoSitePauli i j op k = if k = i ∨ k = j then op else .I := by rfl

/-- Symmetry of `twoSitePauli` in its two site arguments. -/
theorem twoSitePauli_comm [DecidableEq ι] (i j : ι) (op : PauliOp) :
    twoSitePauli i j op = twoSitePauli j i op := by
  funext k
  simp only [twoSitePauli_apply, or_comm]

/-- The support of a Pauli string: the set of qubits on which it acts non-trivially. -/
def pauliSupport [Fintype ι] (p : PauliString ι) : Finset ι :=
  Finset.univ.filter (fun i ↦ p i ≠ .I)

@[simp]
theorem mem_pauliSupport [Fintype ι] {p : PauliString ι} {i : ι} :
    i ∈ pauliSupport p ↔ p i ≠ .I := by
  simp [pauliSupport]

/-- The weight (locality) of a Pauli string: the number of qubits on which it acts non-trivially. -/
def pauliWeight [Fintype ι] (p : PauliString ι) : ℕ := (pauliSupport p).card

/-- The Pauli weight equals the cardinality of `pauliSupport p`. -/
theorem pauliWeight_eq_card [Fintype ι] (p : PauliString ι) :
    pauliWeight p = (pauliSupport p).card := by rfl

@[simp]
theorem pauliSupport_pauliId [Fintype ι] : pauliSupport (pauliId ι) = ∅ := by
  ext i
  simp

@[simp]
theorem pauliWeight_pauliId [Fintype ι] : pauliWeight (pauliId ι) = 0 := by
  simp [pauliWeight]

/-- Action of a qubit permutation `σ ∈ S_n` on a Pauli string:
`σ(p)_i = p_{σ⁻¹(i)}`, equivalently `σ(p)_{σ(j)} = p_j` (`main.tex:191`). -/
def permAction (σ : Equiv.Perm ι) (p : PauliString ι) : PauliString ι :=
  fun i ↦ p (σ.symm i)

@[simp]
theorem permAction_apply (σ : Equiv.Perm ι) (p : PauliString ι) (i : ι) :
    permAction σ p i = p (σ.symm i) := by rfl

/-- Evaluating `permAction σ p` at `σ j` recovers `p j` (`main.tex:191, 402`). -/
theorem permAction_apply_self (σ : Equiv.Perm ι) (p : PauliString ι) (j : ι) :
    permAction σ p (σ j) = p j := by
  simp [permAction]

@[simp]
theorem permAction_one (p : PauliString ι) : permAction 1 p = p := by
  funext i
  rfl

/-- Composition law for the permutation action on Pauli strings (`main.tex:417`). -/
@[simp]
theorem permAction_mul (σ₁ σ₂ : Equiv.Perm ι) (p : PauliString ι) :
    permAction (σ₁ * σ₂) p = permAction σ₁ (permAction σ₂ p) := by
  funext i
  rfl

/-- The bijection on Pauli strings induced by a qubit permutation `σ`. -/
def permActionEquiv (σ : Equiv.Perm ι) : PauliString ι ≃ PauliString ι where
  toFun := permAction σ
  invFun := permAction σ⁻¹
  left_inv p := by simp [← permAction_mul]
  right_inv p := by simp [← permAction_mul]

@[simp]
theorem permActionEquiv_apply (σ : Equiv.Perm ι) (p : PauliString ι) :
    permActionEquiv σ p = permAction σ p := by rfl

@[simp]
theorem permActionEquiv_symm_apply (σ : Equiv.Perm ι) (p : PauliString ι) :
    (permActionEquiv σ).symm p = permAction σ⁻¹ p := by rfl

/-- The permutation action on Pauli strings is injective. -/
theorem permAction_injective (σ : Equiv.Perm ι) : Function.Injective (permAction σ) :=
  (permActionEquiv σ).injective

@[simp]
theorem permAction_pauliId (σ : Equiv.Perm ι) : permAction σ (pauliId ι) = pauliId ι := by
  funext i
  rfl

/-- Permuting a single-site Pauli string moves its active site by `σ`. -/
@[simp]
theorem permAction_singleSitePauli [DecidableEq ι] (σ : Equiv.Perm ι) (i : ι) (op : PauliOp) :
    permAction σ (singleSitePauli i op) = singleSitePauli (σ i) op := by
  funext k
  simp [permAction, singleSitePauli, Equiv.symm_apply_eq]

/-- Permuting a two-site Pauli string moves both active sites by `σ`. -/
@[simp]
theorem permAction_twoSitePauli [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) (op : PauliOp) :
    permAction σ (twoSitePauli i j op) = twoSitePauli (σ i) (σ j) op := by
  funext k
  simp [permAction, twoSitePauli, Equiv.symm_apply_eq]

/-- Permuting a Pauli string maps its support by `σ`. -/
theorem pauliSupport_permAction [Fintype ι] (σ : Equiv.Perm ι) (p : PauliString ι) :
    pauliSupport (permAction σ p) = (pauliSupport p).map σ.toEmbedding := by
  ext i
  simp only [mem_pauliSupport, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    exact ⟨σ.symm i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

/-- Permuting a Pauli string preserves its weight. -/
@[simp]
theorem pauliWeight_permAction [Fintype ι] (σ : Equiv.Perm ι) (p : PauliString ι) :
    pauliWeight (permAction σ p) = pauliWeight p := by
  simp [pauliWeight, pauliSupport_permAction]

/-- Concrete sanity check from Sec. III.1 (`main.tex:193`): for `σ = (1 3)` on 3 qubits,
`σ(XIY) = YIX`. -/
theorem permAction_example_XIY :
    let p : PauliString (Fin 3) := fun i ↦ match i with | 0 => .X | 1 => .I | 2 => .Y
    let q : PauliString (Fin 3) := fun i ↦ match i with | 0 => .Y | 1 => .I | 2 => .X
    permAction (Equiv.swap (0 : Fin 3) 2) p = q := by
  funext i
  fin_cases i <;> decide

end PauliStrings

/-! ### Pauli Hamiltonians, symmetry groups, and permutation equivalence -/

/-- A Pauli Hamiltonian `H = ∑_j c_j p_j` on `ι` qubits, represented canonically as a finitely
supported function `PauliString ι →₀ ℂ` whose support gives the finite set of distinct Pauli
strings with non-zero complex coefficients (Sec. III.1, Eq. `eq:hamdef`, `main.tex:164–188`). -/
abbrev PauliHamiltonian (ι : Type*) := PauliString ι →₀ ℂ

section Hamiltonians

variable {ι : Type*}

/-- The finite set `T = {(c_r, p_r)}` of `(coefficient, Pauli string)` pairs with non-zero
coefficients representing `H` (Sec. III.1, `main.tex:185–188`). -/
noncomputable def termSet (H : PauliHamiltonian ι) : Finset (ℂ × PauliString ι) := by
  classical
  exact H.support.image (fun p ↦ (H p, p))

/-- Characterization of membership in `termSet H`: every pair has non-zero coefficient and
there is at most one coefficient for each Pauli string (`main.tex:185–188`). -/
theorem mem_termSet_iff (H : PauliHamiltonian ι) (c : ℂ) (p : PauliString ι) :
    (c, p) ∈ termSet H ↔ c ≠ 0 ∧ H p = c := by
  classical
  simp only [termSet, Finset.mem_image, Finsupp.mem_support_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨p, hc, rfl, rfl⟩

/-- Each Pauli string appears at most once in `termSet H` (`main.tex:188`). -/
theorem termSet_unique_coeff (H : PauliHamiltonian ι) {c₁ c₂ : ℂ} {p : PauliString ι}
    (h₁ : (c₁, p) ∈ termSet H) (h₂ : (c₂, p) ∈ termSet H) : c₁ = c₂ := by
  rw [mem_termSet_iff] at h₁ h₂
  exact h₁.2.symm.trans h₂.2

/-- Action of a qubit permutation `σ ∈ S_n` on a Pauli Hamiltonian (`main.tex:194–197`). -/
noncomputable def permActionHam (σ : Equiv.Perm ι) (H : PauliHamiltonian ι) :
    PauliHamiltonian ι :=
  Finsupp.equivMapDomain (permActionEquiv σ) H

/-- Coefficient of `permActionHam σ H` at a Pauli string `p`. -/
@[simp]
theorem permActionHam_apply (σ : Equiv.Perm ι) (H : PauliHamiltonian ι) (p : PauliString ι) :
    permActionHam σ H p = H (permAction σ⁻¹ p) := by
  exact Finsupp.equivMapDomain_apply (permActionEquiv σ) H p

/-- Coefficient of `permActionHam σ H` at a permuted string `permAction σ p`. -/
theorem permActionHam_apply_permAction (σ : Equiv.Perm ι) (H : PauliHamiltonian ι)
    (p : PauliString ι) : permActionHam σ H (permAction σ p) = H p := by
  simp [permActionHam_apply, ← permAction_mul]

@[simp]
theorem permActionHam_one (H : PauliHamiltonian ι) : permActionHam 1 H = H := by
  ext p
  simp

@[simp]
theorem permActionHam_mul (σ₁ σ₂ : Equiv.Perm ι) (H : PauliHamiltonian ι) :
    permActionHam (σ₁ * σ₂) H = permActionHam σ₁ (permActionHam σ₂ H) := by
  ext p
  simp [mul_inv_rev]

/-- The support of `permActionHam σ H` is the image of `H.support` under `permAction σ`. -/
theorem support_permActionHam (σ : Equiv.Perm ι) (H : PauliHamiltonian ι) :
    (permActionHam σ H).support = H.support.map (permActionEquiv σ).toEmbedding := by
  ext p
  simp only [Finsupp.mem_support_iff, permActionHam_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, permActionEquiv_apply]
  constructor
  · intro hp
    exact ⟨permAction σ⁻¹ p, hp, by simp [← permAction_mul]⟩
  · rintro ⟨q, hq, rfl⟩
    simpa [← permAction_mul] using hq

/-- Action of `σ` on `termSet H` agrees with `termSet (permActionHam σ H)`. -/
theorem termSet_permActionHam (σ : Equiv.Perm ι) (H : PauliHamiltonian ι) :
    termSet (permActionHam σ H) =
      (by classical exact (termSet H).image (fun cp ↦ (cp.1, permAction σ cp.2))) := by
  classical
  ext ⟨c, p⟩
  simp only [mem_termSet_iff, permActionHam_apply, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hc, hHp⟩
    exact ⟨c, permAction σ⁻¹ p, ⟨hc, hHp⟩, rfl, by simp [← permAction_mul]⟩
  · rintro ⟨c', q, ⟨hc', hHq⟩, rfl, rfl⟩
    exact ⟨hc', by simpa [← permAction_mul] using hHq⟩

/-- Two Hamiltonians are equal after permuting by `σ` iff `σ` maps the term set of the first
onto the term set of the second (`main.tex:197, 450`). -/
theorem permActionHam_eq_iff_termSet (σ : Equiv.Perm ι) (H₁ H₂ : PauliHamiltonian ι) :
    permActionHam σ H₁ = H₂ ↔
      (by classical exact (termSet H₁).image (fun cp ↦ (cp.1, permAction σ cp.2))) =
        termSet H₂ := by
  rw [← termSet_permActionHam]
  constructor
  · rintro rfl
    rfl
  · intro h
    ext p
    by_cases hp : permActionHam σ H₁ p = 0
    · by_contra hne
      have hH2 : H₂ p ≠ 0 := Ne.symm (hp ▸ hne)
      have hmem : (H₂ p, p) ∈ termSet H₂ := (mem_termSet_iff H₂ (H₂ p) p).2 ⟨hH2, rfl⟩
      rw [← h, mem_termSet_iff] at hmem
      exact hmem.1 (hp ▸ hmem.2.symm)
    · have hmem : (permActionHam σ H₁ p, p) ∈ termSet (permActionHam σ H₁) :=
        (mem_termSet_iff _ _ _).2 ⟨hp, rfl⟩
      rw [h, mem_termSet_iff] at hmem
      exact hmem.2.symm

/-- The permutation symmetry group `G_H = {σ ∈ S_n : σ(H) = H}` of a Pauli Hamiltonian `H`
(Sec. III.1, Eq. `main.tex:195`). -/
noncomputable def symmetryGroup (H : PauliHamiltonian ι) : Subgroup (Equiv.Perm ι) where
  carrier := { σ | permActionHam σ H = H }
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    change permActionHam (σ₁ * σ₂) H = H
    rw [permActionHam_mul, h₂, h₁]
  one_mem' := permActionHam_one H
  inv_mem' {σ} h := by
    change permActionHam σ⁻¹ H = H
    have h' := congrArg (permActionHam σ⁻¹) h
    simpa [← permActionHam_mul] using h'.symm

/-- Membership in `symmetryGroup H` is invariance of `H` under `permActionHam`. -/
theorem mem_symmetryGroup_iff (H : PauliHamiltonian ι) (σ : Equiv.Perm ι) :
    σ ∈ symmetryGroup H ↔ permActionHam σ H = H := Iff.rfl

/-- Membership in `symmetryGroup H` in terms of Pauli string coefficients. -/
theorem mem_symmetryGroup_iff_apply (H : PauliHamiltonian ι) (σ : Equiv.Perm ι) :
    σ ∈ symmetryGroup H ↔ ∀ p : PauliString ι, H (permAction σ p) = H p := by
  rw [mem_symmetryGroup_iff]
  constructor
  · intro h p
    have hp := congrArg (fun K : PauliHamiltonian ι ↦ K (permAction σ p)) h
    rw [permActionHam_apply_permAction] at hp
    exact hp.symm
  · intro h
    ext p
    have hp := h (permAction σ⁻¹ p)
    simpa [← permAction_mul] using hp.symm

/-- Membership in `symmetryGroup H` is equivalent to invariance of the finite term set `T`
(Sec. III.1, `main.tex:197`). -/
theorem mem_symmetryGroup_iff_termSet (H : PauliHamiltonian ι) (σ : Equiv.Perm ι) :
    σ ∈ symmetryGroup H ↔
      (by classical exact (termSet H).image (fun cp ↦ (cp.1, permAction σ cp.2))) =
        termSet H :=
  permActionHam_eq_iff_termSet σ H H

/-- Permutation equivalence `H₁ ∼_P H₂` of two `ι`-qubit Pauli Hamiltonians: there exists
`σ ∈ S_n` such that `σ(H₁) = H₂` (Sec. IV.2, `main.tex:448–451`). -/
def PermEquiv (H₁ H₂ : PauliHamiltonian ι) : Prop :=
  ∃ σ : Equiv.Perm ι, permActionHam σ H₁ = H₂

/-- Characterization of permutation equivalence by existence of a qubit permutation. -/
theorem permEquiv_iff (H₁ H₂ : PauliHamiltonian ι) :
    PermEquiv H₁ H₂ ↔ ∃ σ : Equiv.Perm ι, permActionHam σ H₁ = H₂ := Iff.rfl

/-- Characterization of permutation equivalence via term sets (`main.tex:450`). -/
theorem permEquiv_iff_termSet (H₁ H₂ : PauliHamiltonian ι) :
    PermEquiv H₁ H₂ ↔
      ∃ σ : Equiv.Perm ι,
        (by classical exact (termSet H₁).image (fun cp ↦ (cp.1, permAction σ cp.2))) =
          termSet H₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (permActionHam_eq_iff_termSet σ H₁ H₂).1 hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (permActionHam_eq_iff_termSet σ H₁ H₂).2 hσ⟩

/-- Permutation equivalence is reflexive. -/
theorem permEquiv_refl (H : PauliHamiltonian ι) : PermEquiv H H :=
  ⟨1, permActionHam_one H⟩

/-- Permutation equivalence is symmetric. -/
theorem permEquiv_symm {H₁ H₂ : PauliHamiltonian ι} (h : PermEquiv H₁ H₂) : PermEquiv H₂ H₁ := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, by simp [← permActionHam_mul]⟩

/-- Permutation equivalence is transitive. -/
theorem permEquiv_trans {H₁ H₂ H₃ : PauliHamiltonian ι}
    (h₁₂ : PermEquiv H₁ H₂) (h₂₃ : PermEquiv H₂ H₃) : PermEquiv H₁ H₃ := by
  rcases h₁₂ with ⟨σ₁, rfl⟩
  rcases h₂₃ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, by rw [permActionHam_mul]⟩

/-- Permutation equivalence is an equivalence relation on Pauli Hamiltonians. -/
theorem permEquiv_equivalence : Equivalence (@PermEquiv ι) :=
  ⟨permEquiv_refl, @permEquiv_symm ι, @permEquiv_trans ι⟩

end Hamiltonians

/-! ### Vertex- and edge-coloured simple graphs -/

/-- A vertex- and edge-coloured undirected simple graph `G = (V, E, C_V, C_E)`
(Sec. III.2, `main.tex:201–210`). -/
@[ext]
structure ColoredGraph (V CV CE : Type*) where
  /-- The underlying undirected simple graph `(V, E)`. -/
  graph : SimpleGraph V
  /-- The vertex colouring `C_V : V → CV`. -/
  vertexColor : V → CV
  /-- The edge colouring `C_E : E → CE`. -/
  edgeColor : graph.edgeSet → CE

namespace ColoredGraph

/-- A colour-preserving isomorphism `φ : G₁ ≃ G₂` between vertex- and edge-coloured simple
graphs: a graph isomorphism preserving adjacency, vertex colours, and edge colours
(Sec. III.2, `main.tex:203–210`). -/
@[ext]
structure Iso {V₁ V₂ CV CE : Type*} (G₁ : ColoredGraph V₁ CV CE) (G₂ : ColoredGraph V₂ CV CE) where
  /-- The underlying simple-graph isomorphism (bijection preserving adjacency). -/
  toIso : G₁.graph ≃g G₂.graph
  /-- Vertex colour preservation: `C_{V₂}(φ(v)) = C_{V₁}(v)`. -/
  map_vertexColor : ∀ v : V₁, G₂.vertexColor (toIso v) = G₁.vertexColor v
  /-- Edge colour preservation: `C_{E₂}(φ(e)) = C_{E₁}(e)`. -/
  map_edgeColor : ∀ e : G₁.graph.edgeSet, G₂.edgeColor (toIso.mapEdgeSet e) = G₁.edgeColor e

instance {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE} {G₂ : ColoredGraph V₂ CV CE} :
    FunLike (Iso G₁ G₂) V₁ V₂ where
  coe φ := φ.toIso
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for coloured graph isomorphisms on vertices. -/
@[ext]
theorem Iso.ext_apply {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} {φ ψ : Iso G₁ G₂} (h : ∀ v, φ v = ψ v) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Identity isomorphism of a coloured graph. -/
def Iso.refl {V CV CE : Type*} (G : ColoredGraph V CV CE) : Iso G G where
  toIso := SimpleGraph.Iso.refl
  map_vertexColor _ := rfl
  map_edgeColor e := by
    congr 1
    apply Subtype.ext
    simp [SimpleGraph.Iso.mapEdgeSet, SimpleGraph.Hom.mapEdgeSet]

/-- Inverse of a coloured graph isomorphism. -/
def Iso.symm {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE} {G₂ : ColoredGraph V₂ CV CE}
    (φ : Iso G₁ G₂) : Iso G₂ G₁ where
  toIso := φ.toIso.symm
  map_vertexColor v := by
    have h := φ.map_vertexColor (φ.toIso.symm v)
    simpa using h.symm
  map_edgeColor e := by
    have h := φ.map_edgeColor (φ.toIso.symm.mapEdgeSet e)
    have he : φ.toIso.mapEdgeSet (φ.toIso.symm.mapEdgeSet e) = e := by
      apply Subtype.ext
      rcases e with ⟨e, he⟩
      change Sym2.map φ.toIso (Sym2.map φ.toIso.symm e) = e
      rw [Sym2.map_map]
      simp
    rw [he] at h
    exact h.symm

/-- Composition of coloured graph isomorphisms. -/
def Iso.comp {V₁ V₂ V₃ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE} {G₂ : ColoredGraph V₂ CV CE}
    {G₃ : ColoredGraph V₃ CV CE} (ψ : Iso G₂ G₃) (φ : Iso G₁ G₂) : Iso G₁ G₃ where
  toIso := ψ.toIso.comp φ.toIso
  map_vertexColor v := by
    change G₃.vertexColor (ψ.toIso (φ.toIso v)) = G₁.vertexColor v
    rw [ψ.map_vertexColor, φ.map_vertexColor]
  map_edgeColor e := by
    have h := ψ.map_edgeColor (φ.toIso.mapEdgeSet e)
    have he : (ψ.toIso.comp φ.toIso).mapEdgeSet e = ψ.toIso.mapEdgeSet (φ.toIso.mapEdgeSet e) := by
      apply Subtype.ext
      rcases e with ⟨e, he⟩
      change Sym2.map (ψ.toIso ∘ φ.toIso) e = Sym2.map ψ.toIso (Sym2.map φ.toIso e)
      rw [Sym2.map_map]
    rw [he, h, φ.map_edgeColor]

@[simp]
theorem Iso.refl_apply {V CV CE : Type*} (G : ColoredGraph V CV CE) (v : V) :
    Iso.refl G v = v := by rfl

@[simp]
theorem Iso.comp_apply {V₁ V₂ V₃ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} {G₃ : ColoredGraph V₃ CV CE}
    (ψ : Iso G₂ G₃) (φ : Iso G₁ G₂) (v : V₁) :
    (ψ.comp φ) v = ψ (φ v) := by rfl

@[simp]
theorem Iso.symm_apply_apply {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} (φ : Iso G₁ G₂) (v : V₁) :
    φ.symm (φ v) = v := φ.toIso.symm_apply_apply v

@[simp]
theorem Iso.apply_symm_apply {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} (φ : Iso G₁ G₂) (v : V₂) :
    φ (φ.symm v) = v := φ.toIso.apply_symm_apply v

/-- Applying the underlying `SimpleGraph.Iso` agrees with function coercion. -/
@[simp]
theorem Iso.coe_toIso {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} (φ : Iso G₁ G₂) (v : V₁) :
    φ.toIso v = φ v := by rfl

/-- Vertex colour preservation stated via coercion `φ v`. -/
theorem Iso.map_vertexColor_apply {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} (φ : Iso G₁ G₂) (v : V₁) :
    G₂.vertexColor (φ v) = G₁.vertexColor v :=
  φ.map_vertexColor v

/-- Coloured graph isomorphisms preserve adjacency in both directions. -/
theorem Iso.map_adj_iff {V₁ V₂ CV CE : Type*} {G₁ : ColoredGraph V₁ CV CE}
    {G₂ : ColoredGraph V₂ CV CE} (φ : Iso G₁ G₂) {u v : V₁} :
    G₂.graph.Adj (φ u) (φ v) ↔ G₁.graph.Adj u v :=
  φ.toIso.map_adj_iff

/-- The automorphism group `aut(G)` of a vertex- and edge-coloured simple graph
(Sec. III.2, `main.tex:201–208`). -/
abbrev Aut {V CV CE : Type*} (G : ColoredGraph V CV CE) := Iso G G

instance {V CV CE : Type*} (G : ColoredGraph V CV CE) : Group (Aut G) where
  one := Iso.refl G
  mul ψ φ := ψ.comp φ
  inv φ := φ.symm
  mul_assoc f g h := by ext v; rfl
  one_mul f := by ext v; rfl
  mul_one f := by ext v; rfl
  inv_mul_cancel f := by ext v; exact f.symm_apply_apply v

@[simp]
theorem Aut.one_apply {V CV CE : Type*} {G : ColoredGraph V CV CE} (v : V) :
    (1 : Aut G) v = v := by rfl

@[simp]
theorem Aut.mul_apply {V CV CE : Type*} {G : ColoredGraph V CV CE} (ψ φ : Aut G) (v : V) :
    (ψ * φ) v = ψ (φ v) := by rfl

@[simp]
theorem Aut.inv_apply {V CV CE : Type*} {G : ColoredGraph V CV CE} (φ : Aut G) (v : V) :
    φ⁻¹ v = φ.symm v := by rfl

/-- Faithful embedding of `aut(G)` into the symmetric group `S_{|V|}` on vertices
(Sec. III.2, `main.tex:208`). -/
def autToPermHom {V CV CE : Type*} (G : ColoredGraph V CV CE) : Aut G →* Equiv.Perm V where
  toFun φ := φ.toIso.toEquiv
  map_one' := by ext v; rfl
  map_mul' _ _ := by ext v; rfl

@[simp]
theorem autToPermHom_apply {V CV CE : Type*} (G : ColoredGraph V CV CE) (φ : Aut G) (v : V) :
    autToPermHom G φ v = φ v := by rfl

/-- `autToPermHom` is injective, realizing `aut(G)` as a subgroup of `Equiv.Perm V`. -/
theorem autToPermHom_injective {V CV CE : Type*} (G : ColoredGraph V CV CE) :
    Function.Injective (autToPermHom G) := by
  intro φ ψ h
  ext v
  exact Equiv.congr_fun h v

end ColoredGraph

/-! ### Coloured bipartite graph constructed from a Pauli Hamiltonian -/

/-- Vertex colours of the Hamiltonian graph: either `"qubit"` or `("term", c_r)`
(Sec. IV.1, `main.tex:342–346`). -/
inductive HamVertexColor : Type
  | qubit
  | term (coeff : ℂ)

/-- Vertex set `V = V_Q ⊔ V_T` of the Hamiltonian graph, with qubit vertices `Sum.inl i`
and term vertices `Sum.inr t` for `t ∈ H.support` (Sec. IV.1, `main.tex:335`). -/
abbrev HamVertex {ι : Type*} (H : PauliHamiltonian ι) := ι ⊕ H.support

section HamiltonianGraph

variable {ι : Type*}

/-- The underlying bipartite simple graph of a Pauli Hamiltonian: an edge connects qubit `q_i`
and term `t_r` iff `[p_r]_i ≠ I` (Sec. IV.1, `main.tex:337–340`). -/
@[expose] def hamiltonianSimpleGraph (H : PauliHamiltonian ι) : SimpleGraph (HamVertex H) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr t => t.1 i ≠ .I
    | Sum.inr t, Sum.inl i => t.1 i ≠ .I
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

instance (H : PauliHamiltonian ι) : DecidableRel (hamiltonianSimpleGraph H).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl i, Sum.inr t => inferInstanceAs (Decidable (t.1 i ≠ .I))
  | Sum.inr t, Sum.inl i => inferInstanceAs (Decidable (t.1 i ≠ .I))
  | Sum.inr _, Sum.inr _ => isFalse id

@[simp]
theorem hamiltonianSimpleGraph_adj_inl_inr (H : PauliHamiltonian ι) (i : ι) (t : H.support) :
    (hamiltonianSimpleGraph H).Adj (Sum.inl i) (Sum.inr t) ↔ t.1 i ≠ .I := Iff.rfl

@[simp]
theorem hamiltonianSimpleGraph_adj_inr_inl (H : PauliHamiltonian ι) (t : H.support) (i : ι) :
    (hamiltonianSimpleGraph H).Adj (Sum.inr t) (Sum.inl i) ↔ t.1 i ≠ .I := Iff.rfl

@[simp]
theorem hamiltonianSimpleGraph_not_adj_inl_inl (H : PauliHamiltonian ι) (i j : ι) :
    ¬ (hamiltonianSimpleGraph H).Adj (Sum.inl i) (Sum.inl j) := id

@[simp]
theorem hamiltonianSimpleGraph_not_adj_inr_inr (H : PauliHamiltonian ι) (t s : H.support) :
    ¬ (hamiltonianSimpleGraph H).Adj (Sum.inr t) (Sum.inr s) := id

/-- The constructed Hamiltonian graph is bipartite with bipartition `(V_Q, V_T)`
(Sec. IV.1, `main.tex:335–340`). -/
theorem hamiltonianSimpleGraph_isBipartiteWith (H : PauliHamiltonian ι) :
    (hamiltonianSimpleGraph H).IsBipartiteWith
      {v : HamVertex H | v.isLeft} {v : HamVertex H | v.isRight} where
  disjoint := by
    rw [Set.disjoint_left]
    rintro (i | t) hL hR <;> simp at hL hR
  mem_of_adj := by
    rintro (i | t) (j | s) h
    · exact h.elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact h.elim

/-- The constructed Hamiltonian graph is bipartite. -/
theorem hamiltonianSimpleGraph_isBipartite (H : PauliHamiltonian ι) :
    (hamiltonianSimpleGraph H).IsBipartite :=
  (hamiltonianSimpleGraph_isBipartiteWith H).isBipartite

/-- Vertex colouring of the constructed Hamiltonian graph (`main.tex:342–346`). -/
def hamiltonianVertexColor (H : PauliHamiltonian ι) : HamVertex H → HamVertexColor
  | Sum.inl _ => .qubit
  | Sum.inr t => .term (H t.1)

@[simp]
theorem hamiltonianVertexColor_inl (H : PauliHamiltonian ι) (i : ι) :
    hamiltonianVertexColor H (Sum.inl i) = .qubit := by rfl

@[simp]
theorem hamiltonianVertexColor_inr (H : PauliHamiltonian ι) (t : H.support) :
    hamiltonianVertexColor H (Sum.inr t) = .term (H t.1) := by rfl

/-- Raw symmetric edge-colour assignment mapping `(q_i, t_r)` to `[p_r]_i` when non-identity
and defaulting to `.X` on non-edges (never observed on `edgeSet`). -/
private def hamiltonianEdgeColorRaw (H : PauliHamiltonian ι) :
    HamVertex H → HamVertex H → NonTrivialPauli
  | Sum.inl i, Sum.inr t =>
    if h : t.1 i ≠ .I then NonTrivialPauli.ofNeI (t.1 i) h else .X
  | Sum.inr t, Sum.inl i =>
    if h : t.1 i ≠ .I then NonTrivialPauli.ofNeI (t.1 i) h else .X
  | Sum.inl _, Sum.inl _ => .X
  | Sum.inr _, Sum.inr _ => .X

private theorem hamiltonianEdgeColorRaw_symm (H : PauliHamiltonian ι) (u v : HamVertex H) :
    hamiltonianEdgeColorRaw H u v = hamiltonianEdgeColorRaw H v u := by
  cases u <;> cases v <;> rfl

/-- Edge colouring `C_E : E → {X, Y, Z}` of the constructed Hamiltonian graph:
for an edge `e = (q_i, t_r) ∈ E`, `C_E(e) = [p_r]_i` (Sec. IV.1, `main.tex:347`). -/
def hamiltonianEdgeColor (H : PauliHamiltonian ι)
    (e : (hamiltonianSimpleGraph H).edgeSet) : NonTrivialPauli :=
  Sym2.lift ⟨hamiltonianEdgeColorRaw H, hamiltonianEdgeColorRaw_symm H⟩ e.1

/-- The edge colour of an edge `s(inl i, inr t)` is the non-identity Pauli operator `[p_r]_i`. -/
@[simp]
theorem hamiltonianEdgeColor_inl_inr (H : PauliHamiltonian ι) (i : ι) (t : H.support)
    (h : s(Sum.inl i, Sum.inr t) ∈ (hamiltonianSimpleGraph H).edgeSet) :
    hamiltonianEdgeColor H ⟨s(Sum.inl i, Sum.inr t), h⟩ = NonTrivialPauli.ofNeI (t.1 i) h := by
  have hne : t.1 i ≠ .I := h
  simp [hamiltonianEdgeColor, hamiltonianEdgeColorRaw, hne]

/-- The edge colour of an edge `s(inr t, inl i)` is the non-identity Pauli operator `[p_r]_i`. -/
@[simp]
theorem hamiltonianEdgeColor_inr_inl (H : PauliHamiltonian ι) (t : H.support) (i : ι)
    (h : s(Sum.inr t, Sum.inl i) ∈ (hamiltonianSimpleGraph H).edgeSet) :
    hamiltonianEdgeColor H ⟨s(Sum.inr t, Sum.inl i), h⟩ = NonTrivialPauli.ofNeI (t.1 i) h := by
  have hne : t.1 i ≠ .I := h
  simp [hamiltonianEdgeColor, hamiltonianEdgeColorRaw, hne]

/-- The coloured bipartite graph `G = (V, E, C_V, C_E)` constructed from a Pauli Hamiltonian `H`
(Sec. IV.1, `main.tex:330–348`). -/
@[expose] def hamiltonianGraph (H : PauliHamiltonian ι) :
    ColoredGraph (HamVertex H) HamVertexColor NonTrivialPauli where
  graph := hamiltonianSimpleGraph H
  vertexColor := hamiltonianVertexColor H
  edgeColor := hamiltonianEdgeColor H

@[simp]
theorem hamiltonianGraph_graph (H : PauliHamiltonian ι) :
    (hamiltonianGraph H).graph = hamiltonianSimpleGraph H := by rfl

@[simp]
theorem hamiltonianGraph_vertexColor (H : PauliHamiltonian ι) :
    (hamiltonianGraph H).vertexColor = hamiltonianVertexColor H := by rfl

@[simp]
theorem hamiltonianGraph_edgeColor (H : PauliHamiltonian ι) :
    (hamiltonianGraph H).edgeColor = hamiltonianEdgeColor H := by rfl

/-- Relabelling the term vertices along any bijection `f : H.support ≃ V_T` produces a
canonically isomorphic coloured graph (Sec. IV.1, `main.tex:335`). -/
def hamiltonianGraphRelabel {V_T : Type*} (H : PauliHamiltonian ι) (f : H.support ≃ V_T) :
    ColoredGraph (ι ⊕ V_T) HamVertexColor NonTrivialPauli where
  graph := (hamiltonianSimpleGraph H).map (Equiv.sumCongr (Equiv.refl ι) f)
  vertexColor := hamiltonianVertexColor H ∘ (Equiv.sumCongr (Equiv.refl ι) f).symm
  edgeColor e :=
    hamiltonianEdgeColor H ((SimpleGraph.Iso.map (Equiv.sumCongr (Equiv.refl ι) f)
      (hamiltonianSimpleGraph H)).symm.mapEdgeSet e)

/-- The canonical isomorphism between `hamiltonianGraph H` and its term-relabelled version. -/
def hamiltonianGraphRelabelIso {V_T : Type*} (H : PauliHamiltonian ι) (f : H.support ≃ V_T) :
    ColoredGraph.Iso (hamiltonianGraph H) (hamiltonianGraphRelabel H f) where
  toIso := SimpleGraph.Iso.map (Equiv.sumCongr (Equiv.refl ι) f) (hamiltonianSimpleGraph H)
  map_vertexColor v := by
    cases v with
    | inl i => rfl
    | inr t =>
      change hamiltonianVertexColor H (Sum.inr (f.symm (f t))) =
        hamiltonianVertexColor H (Sum.inr t)
      simp
  map_edgeColor e := by
    simp only [hamiltonianGraphRelabel]
    congr 1
    apply Subtype.ext
    rcases e with ⟨e, he⟩
    change Sym2.map _ (Sym2.map _ e) = e
    rw [Sym2.map_map]
    simp

end HamiltonianGraph

end Papers.arxiv_2511_23160

end
