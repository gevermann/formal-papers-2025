module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.QubitRegisters
public import Papers.arxiv_2504_06433.CircuitLayers

/-!
# Bipartite State Separation, $S$-Entanglement, and Controlled-Phase Gate Simplification

Formalizes bipartite state separation (`SeparatesAt`), $S$-separability (`IsSSeparable`),
$S$-entanglement (`IsSEntangled`), and controlled-phase / $\mathrm{CZ}$ gate simplification
(`CPhaseDisappearsOn`, `CZDisappearsOn`, `CPhaseSimplifiesTo`, `CZSimplifiesTo`,
`CPhaseSimplifiesOn`, `CZSimplifiesOn`) from Section 4 of
`main.tex` (`arXiv:2504.06433v1`).

## Main declarations

- `SeparatesAt`, `SeparatesAt.symm`, `SeparatesAt.exists_normalized`,
  `separatesAt_singleQubitLayerOp`, `separatesAt_singleQubitLayerOp_symm`,
  `separatesAt_cPhaseLayer_of_subset_or_subset`, `separatesAt_czLayer_of_subset_or_subset`
- `IsSSeparable`, `IsSEntangled`, `isSSeparable_mono`, `isSEntangled_antimono`
- `CPhaseDisappearsOn`, `CZDisappearsOn`, `CPhaseSimplifiesTo`, `CZSimplifiesTo`,
  `CPhaseSimplifiesOn`, `CZSimplifiesOn`, `cPhaseDisappearsOn_iff_forall_allOnes`,
  `czDisappearsOn_iff_forall_allOnes`, `CPhaseSimplifiesTo.trans`, `CZSimplifiesTo.trans`,
  `cPhaseGate_eq_erase_of_coord_eq_zero`, `czGate_eq_erase_of_coord_eq_zero`,
  `czGate_simplifies_at_target_ket`
- `cPhaseGate_no_zero_divisors`, `czGate_no_zero_divisors`

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_06433

/-! ### Section 1: State Separation, $S$-Separability, and $S$-Entanglement -/

section StateSeparation

/-- State $\psi \in \mathrm{QubitSpace}(r)$ *separates at $\{A, B\}$* if $\{A, B\}$ is a nontrivial
bipartition of $\mathrm{Fin}\,r$ ($A, B \neq \emptyset$, $A \cap B = \emptyset$,
$A \cup B = \mathrm{Fin}\,r$) and $\psi = \psi_A \otimes \psi_B$ for some
$\psi_A \in \mathrm{SubQubitSpace}(A)$ and $\psi_B \in \mathrm{SubQubitSpace}(B)$. -/
def SeparatesAt {r : ℕ} (A B : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    ∃ (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
      (ψA : SubQubitSpace A) (ψB : SubQubitSpace B),
      ψ = ketTensorUniv hAB hcov ψA ψB

/-- Definitional unfolding of `SeparatesAt`. -/
theorem separatesAt_def {r : ℕ} (A B : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    SeparatesAt A B ψ ↔
      A.Nonempty ∧ B.Nonempty ∧
        ∃ (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
          (ψA : SubQubitSpace A) (ψB : SubQubitSpace B),
          ψ = ketTensorUniv hAB hcov ψA ψB :=
  Iff.rfl

/-- Swapping the two parts of a bipartition commutes the factors of `ketTensorUniv`. -/
lemma ketTensorUniv_comm {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ketTensorUniv hAB hcov ψA ψB =
      ketTensorUniv hAB.symm (Finset.union_comm A B ▸ hcov) ψB ψA := by
  ext x
  simp only [ketTensorUniv_apply]
  ring

/-- Symmetry of bipartite state separation: if $\psi$ separates at $\{A, B\}$, then $\psi$
separates at $\{B, A\}$. -/
lemma SeparatesAt.symm {r : ℕ} {A B : Finset (Fin r)}
    {ψ : QuantumInformation.QubitSpace r} (hsep : SeparatesAt A B ψ) :
    SeparatesAt B A ψ := by
  rcases hsep with ⟨hA, hB, hAB, hcov, ψA, ψB, rfl⟩
  exact ⟨hB, hA, hAB.symm, Finset.union_comm A B ▸ hcov, ψB, ψA,
    ketTensorUniv_comm hAB hcov ψA ψB⟩

/-- Symmetry equivalence for `SeparatesAt`. -/
lemma separatesAt_comm {r : ℕ} (A B : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    SeparatesAt A B ψ ↔ SeparatesAt B A ψ :=
  ⟨SeparatesAt.symm, SeparatesAt.symm⟩

/-- If a normalized state $\psi$ separates at $\{A, B\}$, then its tensor factors can be chosen to
be normalized states. -/
lemma SeparatesAt.exists_normalized {r : ℕ} {A B : Finset (Fin r)}
    {ψ : QuantumInformation.QubitSpace r}
    (hsep : SeparatesAt A B ψ) (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∃ (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
      (ψA : SubQubitSpace A) (ψB : SubQubitSpace B),
      QuantumInformation.IsNormalizedState ψA ∧
      QuantumInformation.IsNormalizedState ψB ∧
      ψ = ketTensorUniv hAB hcov ψA ψB := by
  rcases hsep with ⟨_, _, hAB, hcov, ψA, ψB, hψeq⟩
  obtain ⟨u', v', hu', hv', huv', _⟩ :=
    exists_normalized_of_ketTensorUniv_eq hAB hcov hψ hψeq.symm
  exact ⟨hAB, hcov, u', v', hu', hv', huv'.symm⟩

/-- Single-qubit layers preserve bipartite state separation across $\{A, B\}$. -/
lemma separatesAt_singleQubitLayerOp {r : ℕ} {A B : Finset (Fin r)}
    (L : SingleQubitLayer r) {ψ : QuantumInformation.QubitSpace r}
    (hsep : SeparatesAt A B ψ) :
    SeparatesAt A B (singleQubitLayerOp L ψ) := by
  rcases hsep with ⟨hA, hB, hAB, hcov, ψA, ψB, rfl⟩
  exact ⟨hA, hB, hAB, hcov,
    subSingleQubitLayerOp (fun i : A ↦ L i.1) ψA,
    subSingleQubitLayerOp (fun j : B ↦ L j.1) ψB,
    singleQubitLayerOp_ketTensorUniv hAB hcov L ψA ψB⟩

/-- Running backwards through a single-qubit layer via its adjoint preserves bipartite state
separation across $\{A, B\}$. -/
lemma separatesAt_singleQubitLayerOp_symm {r : ℕ} {A B : Finset (Fin r)}
    (L : SingleQubitLayer r) {ψ : QuantumInformation.QubitSpace r}
    (hsep : SeparatesAt A B (singleQubitLayerOp L ψ)) :
    SeparatesAt A B ψ := by
  have hadj := separatesAt_singleQubitLayerOp (fun j ↦ (L j).gateAdjoint) hsep
  have hid : singleQubitLayerOp (fun j ↦ (L j).gateAdjoint) (singleQubitLayerOp L ψ) = ψ := by
    rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply]
  rwa [hid] at hadj

/-- Single-qubit layers preserve and reflect bipartite state separation across $\{A, B\}$. -/
@[simp]
lemma separatesAt_singleQubitLayerOp_iff {r : ℕ} {A B : Finset (Fin r)}
    (L : SingleQubitLayer r) (ψ : QuantumInformation.QubitSpace r) :
    SeparatesAt A B (singleQubitLayerOp L ψ) ↔ SeparatesAt A B ψ :=
  ⟨separatesAt_singleQubitLayerOp_symm L, separatesAt_singleQubitLayerOp L⟩

/-- A controlled-phase layer whose gates each lie inside $A$ or inside $B$ preserves bipartite
state separation across $\{A, B\}$. -/
lemma separatesAt_cPhaseLayer_of_subset_or_subset {r : ℕ} {A B : Finset (Fin r)}
    (L : CPhaseLayer r) (hsplit : ∀ S ∈ L.gates, S ⊆ A ∨ S ⊆ B)
    {ψ : QuantumInformation.QubitSpace r} (hsep : SeparatesAt A B ψ) :
    SeparatesAt A B (L.op ψ) := by
  rcases hsep with ⟨hA, hB, hAB, hcov, ψA, ψB, rfl⟩
  exact ⟨hA, hB, hAB, hcov, L.restrict A ψA, L.restrict B ψB,
    L.op_ketTensorUniv_of_subset_or_subset hAB hcov hsplit ψA ψB⟩

/-- A $\mathrm{CZ}$ layer whose gates each lie inside $A$ or inside $B$ preserves bipartite state
separation across $\{A, B\}$. -/
lemma separatesAt_czLayer_of_subset_or_subset {r : ℕ} {A B : Finset (Fin r)}
    (L : CZLayer r) (hsplit : ∀ S ∈ L.gates, S ⊆ A ∨ S ⊆ B)
    {ψ : QuantumInformation.QubitSpace r} (hsep : SeparatesAt A B ψ) :
    SeparatesAt A B (L.op ψ) := by
  rcases hsep with ⟨hA, hB, hAB, hcov, ψA, ψB, rfl⟩
  exact ⟨hA, hB, hAB, hcov, L.restrict A ψA, L.restrict B ψB,
    L.op_ketTensorUniv_of_subset_or_subset hAB hcov hsplit ψA ψB⟩

/-- State $\psi \in \mathrm{QubitSpace}(r)$ is *$S$-separable* if it separates at $\{A, B\}$ for
some bipartition $\{A, B\}$ of $\mathrm{Fin}\,r$ such that both $A \cap S$ and $B \cap S$ are
nonempty. -/
def IsSSeparable {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) : Prop :=
  ∃ A B : Finset (Fin r), SeparatesAt A B ψ ∧ (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty

/-- Definitional unfolding of `IsSSeparable`. -/
theorem isSSeparable_def {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    IsSSeparable S ψ ↔
      ∃ A B : Finset (Fin r), SeparatesAt A B ψ ∧ (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty :=
  Iff.rfl

/-- State $\psi \in \mathrm{QubitSpace}(r)$ is *$S$-entangled* if it is not $S$-separable. -/
def IsSEntangled {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) : Prop :=
  ¬ IsSSeparable S ψ

/-- Definitional unfolding of `IsSEntangled`. -/
theorem isSEntangled_def {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    IsSEntangled S ψ ↔ ¬ IsSSeparable S ψ :=
  Iff.rfl

/-- Monotonicity of $S$-separability: if $T \subseteq S$ and $\psi$ is $T$-separable, then
$\psi$ is $S$-separable. -/
lemma isSSeparable_mono {r : ℕ} {T S : Finset (Fin r)} (hTS : T ⊆ S)
    {ψ : QuantumInformation.QubitSpace r} (hsep : IsSSeparable T ψ) :
    IsSSeparable S ψ := by
  rcases hsep with ⟨A, B, hAB, hAT, hBT⟩
  exact ⟨A, B, hAB,
    hAT.mono (Finset.inter_subset_inter Finset.Subset.rfl hTS),
    hBT.mono (Finset.inter_subset_inter Finset.Subset.rfl hTS)⟩

/-- Antitonicity of $S$-entanglement: if $T \subseteq S$ and $\psi$ is $S$-entangled, then
$\psi$ is $T$-entangled. -/
lemma isSEntangled_antimono {r : ℕ} {T S : Finset (Fin r)} (hTS : T ⊆ S)
    {ψ : QuantumInformation.QubitSpace r} (hent : IsSEntangled S ψ) :
    IsSEntangled T ψ :=
  fun hsep ↦ hent (isSSeparable_mono hTS hsep)

/-- Single-qubit layers preserve $S$-separability. -/
lemma isSSeparable_singleQubitLayerOp {r : ℕ} (S : Finset (Fin r)) (L : SingleQubitLayer r)
    {ψ : QuantumInformation.QubitSpace r} (hsep : IsSSeparable S ψ) :
    IsSSeparable S (singleQubitLayerOp L ψ) := by
  rcases hsep with ⟨A, B, hAB, hAS, hBS⟩
  exact ⟨A, B, separatesAt_singleQubitLayerOp L hAB, hAS, hBS⟩

/-- Single-qubit layers preserve and reflect $S$-separability. -/
@[simp]
lemma isSSeparable_singleQubitLayerOp_iff {r : ℕ} (S : Finset (Fin r)) (L : SingleQubitLayer r)
    (ψ : QuantumInformation.QubitSpace r) :
    IsSSeparable S (singleQubitLayerOp L ψ) ↔ IsSSeparable S ψ := by
  refine ⟨fun h ↦ ?_, isSSeparable_singleQubitLayerOp S L⟩
  rcases h with ⟨A, B, hAB, hAS, hBS⟩
  exact ⟨A, B, separatesAt_singleQubitLayerOp_symm L hAB, hAS, hBS⟩

/-- Single-qubit layers preserve and reflect $S$-entanglement. -/
@[simp]
lemma isSEntangled_singleQubitLayerOp_iff {r : ℕ} (S : Finset (Fin r)) (L : SingleQubitLayer r)
    (ψ : QuantumInformation.QubitSpace r) :
    IsSEntangled S (singleQubitLayerOp L ψ) ↔ IsSEntangled S ψ :=
  not_congr (isSSeparable_singleQubitLayerOp_iff S L ψ)

/-- If $\psi$ separates at $\{A, B\}$ and $S$ is contained in neither $A$ nor $B$, then $\psi$ is
$S$-separable. -/
lemma isSSeparable_of_separatesAt_not_subset {r : ℕ} {A B S : Finset (Fin r)}
    {ψ : QuantumInformation.QubitSpace r}
    (hsep : SeparatesAt A B ψ) (hnSA : ¬ S ⊆ A) (hnSB : ¬ S ⊆ B) :
    IsSSeparable S ψ := by
  rcases hsep with ⟨hA, hB, hAB, hcov, ψA, ψB, hψ⟩
  obtain ⟨x, hxS, hxA⟩ := Finset.not_subset.mp hnSA
  obtain ⟨y, hyS, hyB⟩ := Finset.not_subset.mp hnSB
  have hxB : x ∈ B := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)).resolve_left hxA
  have hyA : y ∈ A := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ y)).resolve_right hyB
  exact ⟨A, B, ⟨hA, hB, hAB, hcov, ψA, ψB, hψ⟩,
    ⟨y, Finset.mem_inter.mpr ⟨hyA, hyS⟩⟩,
    ⟨x, Finset.mem_inter.mpr ⟨hxB, hxS⟩⟩⟩

end StateSeparation

/-! ### Section 2: Controlled-Phase and C-SIGN Gate Simplification -/

section GateSimplification

/-- Controlled-phase gate `cPhaseGate η S` *disappears on* (or *is turned off by*) $\psi$ if
`cPhaseGate η S ψ = ψ`. -/
def CPhaseDisappearsOn {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  cPhaseGate η S ψ = ψ

/-- Definitional unfolding of `CPhaseDisappearsOn`. -/
theorem cPhaseDisappearsOn_def {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CPhaseDisappearsOn η S ψ ↔ cPhaseGate η S ψ = ψ :=
  Iff.rfl

/-- Multi-qubit $\mathrm{CZ}$ gate `czGate S` *disappears on* (or *is turned off by*) $\psi$ if
`czGate S ψ = ψ`. -/
def CZDisappearsOn {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  czGate S ψ = ψ

/-- Definitional unfolding of `CZDisappearsOn`. -/
theorem czDisappearsOn_def {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZDisappearsOn S ψ ↔ czGate S ψ = ψ :=
  Iff.rfl

/-- Bridge identifying `CZDisappearsOn S ψ` with `CPhaseDisappearsOn (-1) S ψ`. -/
lemma czDisappearsOn_iff_cPhaseDisappearsOn {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZDisappearsOn S ψ ↔ CPhaseDisappearsOn (-1) S ψ :=
  Iff.rfl

/-- Controlled-phase gate `cPhaseGate η S` *simplifies to* `cPhaseGate η T` on $\psi$ if
$T \subsetneq S$ and `cPhaseGate η S ψ = cPhaseGate η T ψ ≠ ψ`. -/
def CPhaseSimplifiesTo {r : ℕ} (η : ℂ) (S T : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  T ⊂ S ∧ cPhaseGate η S ψ = cPhaseGate η T ψ ∧ cPhaseGate η S ψ ≠ ψ

/-- Definitional unfolding of `CPhaseSimplifiesTo`. -/
theorem cPhaseSimplifiesTo_def {r : ℕ} (η : ℂ) (S T : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CPhaseSimplifiesTo η S T ψ ↔
      T ⊂ S ∧ cPhaseGate η S ψ = cPhaseGate η T ψ ∧ cPhaseGate η S ψ ≠ ψ :=
  Iff.rfl

/-- Multi-qubit $\mathrm{CZ}$ gate `czGate S` *simplifies to* `czGate T` on $\psi$ if
$T \subsetneq S$ and `czGate S ψ = czGate T ψ ≠ ψ`. -/
def CZSimplifiesTo {r : ℕ} (S T : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  T ⊂ S ∧ czGate S ψ = czGate T ψ ∧ czGate S ψ ≠ ψ

/-- Definitional unfolding of `CZSimplifiesTo`. -/
theorem czSimplifiesTo_def {r : ℕ} (S T : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZSimplifiesTo S T ψ ↔
      T ⊂ S ∧ czGate S ψ = czGate T ψ ∧ czGate S ψ ≠ ψ :=
  Iff.rfl

/-- Bridge identifying `CZSimplifiesTo S T ψ` with `CPhaseSimplifiesTo (-1) S T ψ`. -/
lemma czSimplifiesTo_iff_cPhaseSimplifiesTo {r : ℕ} (S T : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZSimplifiesTo S T ψ ↔ CPhaseSimplifiesTo (-1) S T ψ :=
  Iff.rfl

/-- Controlled-phase gate `cPhaseGate η S` *simplifies on* $\psi$ if it either disappears on $\psi$
or simplifies to `cPhaseGate η T` on $\psi$ for some proper subset $T \subsetneq S$. -/
def CPhaseSimplifiesOn {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  CPhaseDisappearsOn η S ψ ∨ ∃ T : Finset (Fin r), CPhaseSimplifiesTo η S T ψ

/-- Definitional unfolding of `CPhaseSimplifiesOn`. -/
theorem cPhaseSimplifiesOn_def {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CPhaseSimplifiesOn η S ψ ↔
      CPhaseDisappearsOn η S ψ ∨ ∃ T : Finset (Fin r), CPhaseSimplifiesTo η S T ψ :=
  Iff.rfl

/-- Multi-qubit $\mathrm{CZ}$ gate `czGate S` *simplifies on* $\psi$ if it either disappears on
$\psi$ or simplifies to `czGate T` on $\psi$ for some proper subset $T \subsetneq S$. -/
def CZSimplifiesOn {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : Prop :=
  CZDisappearsOn S ψ ∨ ∃ T : Finset (Fin r), CZSimplifiesTo S T ψ

/-- Definitional unfolding of `CZSimplifiesOn`. -/
theorem czSimplifiesOn_def {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZSimplifiesOn S ψ ↔
      CZDisappearsOn S ψ ∨ ∃ T : Finset (Fin r), CZSimplifiesTo S T ψ :=
  Iff.rfl

/-- Bridge identifying `CZSimplifiesOn S ψ` with `CPhaseSimplifiesOn (-1) S ψ`. -/
lemma czSimplifiesOn_iff_cPhaseSimplifiesOn {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZSimplifiesOn S ψ ↔ CPhaseSimplifiesOn (-1) S ψ :=
  Iff.rfl

/-- For $\eta \ne 1$, `cPhaseGate η S` disappears on $\psi$ if and only if $\psi(x) = 0$ for every
bitstring $x$ equal to $1$ on all positions in $S$. -/
theorem cPhaseDisappearsOn_iff_forall_allOnes {r : ℕ} {η : ℂ} (hη : η ≠ 1)
    (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    CPhaseDisappearsOn η S ψ ↔
      ∀ x : Fin r → Bool, (∀ j ∈ S, x j = true) → ψ.ofLp x = 0 := by
  rw [cPhaseDisappearsOn_def, PiLp.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [cPhaseGate_apply]
  split_ifs with hx
  · simp only [eq_true hx, true_implies]
    constructor
    · intro h
      have hmul : (η - 1) * ψ.ofLp x = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hη)
    · intro h0
      rw [h0, mul_zero]
  · simp [hx]

/-- `czGate S` disappears on $\psi$ if and only if $\psi(x) = 0$ for every bitstring $x$ equal to
$1$ on all positions in $S$. -/
theorem czDisappearsOn_iff_forall_allOnes {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    CZDisappearsOn S ψ ↔
      ∀ x : Fin r → Bool, (∀ j ∈ S, x j = true) → ψ.ofLp x = 0 :=
  cPhaseDisappearsOn_iff_forall_allOnes (by norm_num) S ψ

/-- For $\eta \ne 1$ and $T \subseteq S$, `cPhaseGate η S ψ = cPhaseGate η T ψ` if and only if
$\psi(x) = 0$ for every bitstring $x$ equal to $1$ on $T$ and $0$ at some position in $S$. -/
theorem cPhaseGate_eq_cPhaseGate_iff_forall {r : ℕ} {η : ℂ} (hη : η ≠ 1)
    {T S : Finset (Fin r)} (hTS : T ⊆ S) (ψ : QuantumInformation.QubitSpace r) :
    cPhaseGate η S ψ = cPhaseGate η T ψ ↔
      ∀ x : Fin r → Bool, (∀ j ∈ T, x j = true) → (∃ j ∈ S, x j = false) → ψ.ofLp x = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [cPhaseGate_apply, cPhaseGate_apply]
  split_ifs with hxS hxT hxT
  · have hno : ¬ ∃ j ∈ S, x j = false := by
      rintro ⟨j, hjS, hjf⟩
      have := hxS j hjS
      simp_all
    simp [hno]
  · exact absurd (fun j hj ↦ hxS j (hTS hj)) hxT
  · have hex : ∃ j ∈ S, x j = false := by
      push Not at hxS
      rcases hxS with ⟨j, hjS, hj⟩
      exact ⟨j, hjS, Bool.eq_false_iff.mpr hj⟩
    simp only [one_mul, eq_true hxT, true_implies, hex]
    constructor
    · intro h
      have hmul : (η - 1) * ψ.ofLp x = 0 := by linear_combination h.symm
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hη)
    · intro h0
      rw [h0, mul_zero]
  · simp [hxT]

/-- Transitivity of controlled-phase gate simplification: if `cPhaseGate η S` simplifies to
`cPhaseGate η T` on $\psi$ and `cPhaseGate η T` simplifies to `cPhaseGate η U` on $\psi$, then
`cPhaseGate η S` simplifies to `cPhaseGate η U` on $\psi$. -/
lemma CPhaseSimplifiesTo.trans {r : ℕ} {η : ℂ} {S T U : Finset (Fin r)}
    {ψ : QuantumInformation.QubitSpace r}
    (hST : CPhaseSimplifiesTo η S T ψ) (hTU : CPhaseSimplifiesTo η T U ψ) :
    CPhaseSimplifiesTo η S U ψ :=
  ⟨hTU.1.trans hST.1, hST.2.1.trans hTU.2.1, hST.2.2⟩

/-- Transitivity of $\mathrm{CZ}$ gate simplification. -/
lemma CZSimplifiesTo.trans {r : ℕ} {S T U : Finset (Fin r)}
    {ψ : QuantumInformation.QubitSpace r}
    (hST : CZSimplifiesTo S T ψ) (hTU : CZSimplifiesTo T U ψ) :
    CZSimplifiesTo S U ψ :=
  CPhaseSimplifiesTo.trans hST hTU

/-- If all coordinates of $\psi$ with $x_j = \mathrm{false}$ vanish, then `cPhaseGate η S ψ`
coincides with `cPhaseGate η (S.erase j) ψ`. -/
lemma cPhaseGate_eq_erase_of_coord_eq_zero {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (j : Fin r) (ψ : QuantumInformation.QubitSpace r)
    (hzero : ∀ x : Fin r → Bool, x j = false → ψ.ofLp x = 0) :
    cPhaseGate η S ψ = cPhaseGate η (S.erase j) ψ := by
  ext x
  rw [cPhaseGate_apply, cPhaseGate_apply]
  cases hxj : x j
  · simp [hzero x hxj]
  · have hiff : (∀ i ∈ S, x i = true) ↔ ∀ i ∈ S.erase j, x i = true := by
      refine ⟨fun h i hi ↦ h i (Finset.erase_subset j S hi), fun h i hi ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; exact hxj
      · exact h i (Finset.mem_erase.mpr ⟨hij, hi⟩)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl

/-- If all coordinates of $\psi$ with $x_j = \mathrm{false}$ vanish, then `czGate S ψ` coincides
with `czGate (S.erase j) ψ`. -/
lemma czGate_eq_erase_of_coord_eq_zero {r : ℕ} (S : Finset (Fin r))
    (j : Fin r) (ψ : QuantumInformation.QubitSpace r)
    (hzero : ∀ x : Fin r → Bool, x j = false → ψ.ofLp x = 0) :
    czGate S ψ = czGate (S.erase j) ψ :=
  cPhaseGate_eq_erase_of_coord_eq_zero (-1) S j ψ hzero

private lemma subKet_singleton_coord_ne {r : ℕ} [NeZero r] {b : Bool} (x : Fin r → Bool)
    (hx : x 0 ≠ b) :
    (subKet ({0} : Finset (Fin r)) (fun _ ↦ b)).ofLp
      (fun i : ({0} : Finset (Fin r)) ↦ x i.1) = 0 := by
  rw [subKet_apply]
  have hne : (fun i : ({0} : Finset (Fin r)) ↦ x i.1) ≠ (fun _ ↦ b) :=
    fun h ↦ hx (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
  simp [hne]

/-- When qubit $0$ is in a computational basis state $|b\rangle_{\{0\}}$ unentangled with the
remaining qubits, any $\mathrm{CZ}$ gate `czGate S` either disappears on $\psi$, simplifies to
`czGate (S.erase 0)` on $\psi$, or does not act on qubit $0$; moreover, if $S = \{0\}$ and
$b = \mathrm{true}$, `czGate {0} ψ` equals the single-qubit Pauli-$Z$ operator at qubit $0$. -/
lemma czGate_simplifies_at_target_ket {r : ℕ} [NeZero r]
    {B : Finset (Fin r)} (hdisj : Disjoint ({0} : Finset (Fin r)) B)
    (hcov : ({0} : Finset (Fin r)) ∪ B = Finset.univ)
    (S : Finset (Fin r)) (b : Bool) (φ : SubQubitSpace B)
    {ψ : QuantumInformation.QubitSpace r}
    (hψ : ψ = ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) φ) :
    (CZDisappearsOn S ψ ∨ czGate S ψ = czGate (S.erase 0) ψ ∨ (0 : Fin r) ∉ S) ∧
    (S = {0} → b = true → czGate {0} ψ = singleQubitOp 0 SingleQubitGate.gatePauliZ ψ) := by
  refine ⟨?_, ?_⟩
  · by_cases h0S : (0 : Fin r) ∈ S
    · cases b
      · refine Or.inl ((czDisappearsOn_iff_forall_allOnes S ψ).mpr fun x hx ↦ ?_)
        rw [hψ, ketTensorUniv_apply,
          subKet_singleton_coord_ne x (by simp [hx 0 h0S]), zero_mul]
      · refine Or.inr (Or.inl (czGate_eq_erase_of_coord_eq_zero S 0 ψ fun x hx0 ↦ ?_))
        rw [hψ, ketTensorUniv_apply,
          subKet_singleton_coord_ne x (by simp [hx0]), zero_mul]
    · exact Or.inr (Or.inr h0S)
  · intro _ _
    rw [czGate_singleton]

end GateSimplification

/-! ### Section 3: No Zero Divisors -/

section NoZeroDivisors

/-- **No Zero Divisors**: if `cPhaseGate η S` disappears on a
product state $\psi_A \otimes \psi_B$, then either `cPhaseGate η S` disappears on
$\psi_A \otimes \varphi_B$ for every $\varphi_B \in \mathrm{SubQubitSpace}(B)$, or it disappears on
$\varphi_A \otimes \psi_B$ for every $\varphi_A \in \mathrm{SubQubitSpace}(A)$. -/
theorem cPhaseGate_no_zero_divisors {r : ℕ} {η : ℂ}
    {A B : Finset (Fin r)} (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (S : Finset (Fin r)) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B)
    (hdis : CPhaseDisappearsOn η S (ketTensorUniv hAB hcov ψA ψB)) :
    (∀ φB : SubQubitSpace B, CPhaseDisappearsOn η S (ketTensorUniv hAB hcov ψA φB)) ∨
    (∀ φA : SubQubitSpace A, CPhaseDisappearsOn η S (ketTensorUniv hAB hcov φA ψB)) := by
  by_cases hη : η = 1
  · subst hη
    refine Or.inl fun φB ↦ ?_
    ext x
    simp [cPhaseGate_apply]
  · rw [cPhaseDisappearsOn_iff_forall_allOnes hη] at hdis
    by_cases hA : ∀ s : A → Bool, (∀ i : A, i.1 ∈ S → s i = true) → ψA.ofLp s = 0
    · refine Or.inl fun φB ↦ (cPhaseDisappearsOn_iff_forall_allOnes hη S _).mpr fun x hx ↦ ?_
      rw [ketTensorUniv_apply, hA (fun i : A ↦ x i.1) fun i hiS ↦ hx i.1 hiS, zero_mul]
    · push Not at hA
      rcases hA with ⟨s₀, hs₀, hψA0⟩
      refine Or.inr fun φA ↦ (cPhaseDisappearsOn_iff_forall_allOnes hη S _).mpr fun x hx ↦ ?_
      have hB : ψB.ofLp (fun j : B ↦ x j.1) = 0 := by
        let y := bipartitionEquiv hAB hcov (s₀, fun j : B ↦ x j.1)
        have hyS : ∀ k ∈ S, y k = true := by
          intro k hkS
          rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ k) with hkA | hkB
          · have hyk : y k = s₀ ⟨k, hkA⟩ := bipartitionEquiv_apply_left hAB hcov s₀ _ ⟨k, hkA⟩
            rw [hyk]
            exact hs₀ ⟨k, hkA⟩ hkS
          · have hyk : y k = x k := bipartitionEquiv_apply_right hAB hcov s₀ _ ⟨k, hkB⟩
            rw [hyk]
            exact hx k hkS
        have hy0 := hdis y hyS
        rw [ketTensorUniv_apply] at hy0
        have hs_eq : (fun i : A ↦ y i.1) = s₀ :=
          funext fun i ↦ bipartitionEquiv_apply_left hAB hcov s₀ _ i
        have ht_eq : (fun j : B ↦ y j.1) = fun j : B ↦ x j.1 :=
          funext fun j ↦ bipartitionEquiv_apply_right hAB hcov s₀ _ j
        rw [hs_eq, ht_eq] at hy0
        exact (mul_eq_zero.mp hy0).resolve_left hψA0
      rw [ketTensorUniv_apply, hB, mul_zero]

/-- **No Zero Divisors for C-SIGN gates**: if `czGate S` disappears
on a product state $\psi_A \otimes \psi_B$, then either `czGate S` disappears on
$\psi_A \otimes \varphi_B$ for every $\varphi_B \in \mathrm{SubQubitSpace}(B)$, or it disappears on
$\varphi_A \otimes \psi_B$ for every $\varphi_A \in \mathrm{SubQubitSpace}(A)$. -/
theorem czGate_no_zero_divisors {r : ℕ}
    {A B : Finset (Fin r)} (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (S : Finset (Fin r)) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B)
    (hdis : CZDisappearsOn S (ketTensorUniv hAB hcov ψA ψB)) :
    (∀ φB : SubQubitSpace B, CZDisappearsOn S (ketTensorUniv hAB hcov ψA φB)) ∨
    (∀ φA : SubQubitSpace A, CZDisappearsOn S (ketTensorUniv hAB hcov φA ψB)) :=
  cPhaseGate_no_zero_divisors hAB hcov S ψA ψB hdis

end NoZeroDivisors

end Papers.arxiv_2504_06433
