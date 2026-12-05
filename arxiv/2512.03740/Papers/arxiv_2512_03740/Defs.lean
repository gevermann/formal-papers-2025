module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Štrekelj, "Quantum Max Cut for complete
   tripartite graphs", arXiv:2512.03740 (v1), https://arxiv.org/abs/2512.03740. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Young.Diagram

/-!
# Quantum Max-$d$-Cut Definitions, Swap Operators, and Tripartite Graph Setup

Core definitions and spectral/combinatorial interfaces for *Quantum Max Cut for complete tripartite
graphs* (`arXiv:2512.03740v1`):

1. **Qudit swap operators and the $d$-swap algebra** (`QuditSpace`, `quditSwap`, `swapRep`,
   `swapAlgebra`): transposition operators $\mathrm{Swap}_{ij}^{(d)}$ acting on
   $(\mathbb{C}^d)^{\otimes n}$ via `TauCeti.permTensorAction ℂ d n`, and the image subalgebra
   $M_n^{\mathrm{Sw}_d}(\mathbb{C}) = \rho_n^{(d)}(\mathbb{C}[S_n])$.
2. **Quantum Max-$d$-Cut Hamiltonian and largest eigenvalue** (`qmcGroupElem`, `qmcHamiltonian`,
   `qmcHamiltonianMatrix`, `qmcMaxEigenvalue`): the graph Hamiltonian
   $H_G^d = \sum_{\{i,j\} \in E(G)} 2(I - \mathrm{Swap}_{ij}^{(d)})$, its Hermitian matrix
   representation in `TauCeti.tensorPowerBasis`, attainment of its largest eigenvalue for $d > 0$,
   and invariance under graph isomorphisms.
3. **Complete tripartite graph $K_{p,q,r}$** (`tripartitePart`, `tripartiteBlockType`,
   `completeTripartiteGraph`, `completeTripartiteGraphIso`, `blockCliqueGraph`): canonical vertex
   partition of `Fin (p + q + r)` into blocks of sizes $p, q, r$, isomorphism with
   `SimpleGraph.completeMultipartiteGraph (tripartiteBlockType p q r)`, and edge-complement
   identity $K_{p,q,r} = K_n \setminus (K_p \oplus K_q \oplus K_r)$.
4. **Partition invariants and the $\Xi$ objective** (`partitionHeight`, `IsSubpartition`,
   `cliqueEigenvalue`, `iteratedLRCoeff`, `IsValidLRTuple`, `xiValue`): partition height
   $\mathrm{ht}(\lambda)$, subpartition order, clique block scalar $\eta_\lambda$, iterated
   Littlewood–Richardson multiplicity $c^\lambda_{\mu\nu\zeta}$, and
   $\Xi(\lambda, \mu, \nu, \zeta) = \eta_\lambda - \eta_\mu - \eta_\nu - \eta_\zeta$.

## Main declarations

- `Papers.arxiv_2512_03740.QuditSpace`, `Papers.arxiv_2512_03740.quditSwap`,
  `Papers.arxiv_2512_03740.swapRep`, `Papers.arxiv_2512_03740.swapAlgebra`
- `Papers.arxiv_2512_03740.qmcGroupElem`, `Papers.arxiv_2512_03740.qmcHamiltonian`,
  `Papers.arxiv_2512_03740.qmcHamiltonianMatrix`, `Papers.arxiv_2512_03740.qmcMaxEigenvalue`,
  `Papers.arxiv_2512_03740.isGreatest_qmcMaxEigenvalue`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_congr`
- `Papers.arxiv_2512_03740.tripartiteBlockType`,
  `Papers.arxiv_2512_03740.completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.completeTripartiteGraphIso`,
  `Papers.arxiv_2512_03740.completeTripartiteGraph_eq_top_sdiff`
- `Papers.arxiv_2512_03740.partitionHeight`, `Papers.arxiv_2512_03740.IsSubpartition`,
  `Papers.arxiv_2512_03740.cliqueEigenvalue`, `Papers.arxiv_2512_03740.iteratedLRCoeff`,
  `Papers.arxiv_2512_03740.IsValidLRTuple`, `Papers.arxiv_2512_03740.xiValue`

## Source correspondence

Source file: `swaps2.tex` (`arXiv:2512.03740v1`)

- Definition 1.1 (`swaps2.tex:258-263`) & $d$-swap algebra (`swaps2.tex:265-270`):
  `QuditSpace`, `quditSwap`, `quditSwap_tprod`, `swapRep`, `swapRep_tprod`, `swapAlgebra`.
- Definition 1.2 / Eq. ($H_G^d$) (`swaps2.tex:272-278`): `qmcGroupElem`, `qmcHamiltonian`,
  `qmcHamiltonianMatrix`, `qmcMaxEigenvalue`, `isGreatest_qmcMaxEigenvalue`.
- Eq. (2.1) (`swaps2.tex:348-419`): `completeTripartiteGraph`,
  `completeTripartiteGraphIso`, `blockCliqueGraph`, `completeTripartiteGraph_eq_top_sdiff`.
- Partition height, $\eta_\lambda$, $c^\lambda_{\mu\nu\zeta}$, valid tuples, and $\Xi$
  (`swaps2.tex:306-311, 434-488`): `partitionHeight`, `IsSubpartition`, `cliqueEigenvalue`,
  `iteratedLRCoeff`, `IsValidLRTuple`, `xiValue`.
-/

public section

namespace Papers.arxiv_2512_03740

open scoped BigOperators TensorProduct

/-! ### Section 1: Qudit swap operators and the $d$-swap algebra -/

/-- The $n$-qudit state space $(\mathbb{C}^d)^{\otimes n}$, represented canonically as
`⨂[ℂ] _ : Fin n, (Fin d → ℂ)`. -/
abbrev QuditSpace (d n : ℕ) : Type :=
  ⨂[ℂ] _ : Fin n, (Fin d → ℂ)

/-- The symmetric-group representation $\rho_n^{(d)}$ of $S_n$ on $(\mathbb{C}^d)^{\otimes n}$,
permuting tensor factors via $\pi \cdot (v_1 \otimes \cdots \otimes v_n) =
v_{\pi^{-1}(1)} \otimes \cdots \otimes v_{\pi^{-1}(n)}$. -/
noncomputable def swapRep (d n : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (QuditSpace d n) :=
  TauCeti.permTensorAction ℂ d n

theorem swapRep_def (d n : ℕ) : swapRep d n = TauCeti.permTensorAction ℂ d n := (rfl)

/-- Action of `swapRep d n` on a rank-one tensor $v_0 \otimes \cdots \otimes v_{n-1}$. -/
@[simp]
theorem swapRep_tprod (d n : ℕ) (π : Equiv.Perm (Fin n)) (v : Fin n → (Fin d → ℂ)) :
    swapRep d n π (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun k ↦ v (π.symm k)) := by
  rw [swapRep_def, TauCeti.permTensorAction_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod]

/-- The qudit swap operator $\mathrm{Swap}_{ij}^{(d)}$ on $(\mathbb{C}^d)^{\otimes n}$, acting by
transposing the $i$-th and $j$-th tensor factors. -/
noncomputable def quditSwap (d n : ℕ) (i j : Fin n) :
    Module.End ℂ (QuditSpace d n) :=
  TauCeti.permTensorAction ℂ d n (Equiv.swap i j)

theorem quditSwap_def (d n : ℕ) (i j : Fin n) :
    quditSwap d n i j = TauCeti.permTensorAction ℂ d n (Equiv.swap i j) := (rfl)

/-- On rank-one tensors, $\mathrm{Swap}_{ij}^{(d)}$ exchanges the $i$-th and $j$-th factors. -/
@[simp]
theorem quditSwap_tprod (d n : ℕ) (i j : Fin n) (v : Fin n → (Fin d → ℂ)) :
    quditSwap d n i j (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun k ↦ v (Equiv.swap i j k)) := by
  simp [quditSwap_def, ← swapRep_def, Equiv.symm_swap]

theorem quditSwap_comm (d n : ℕ) (i j : Fin n) :
    quditSwap d n i j = quditSwap d n j i := by
  rw [quditSwap_def, quditSwap_def, Equiv.swap_comm]

@[simp]
theorem quditSwap_self (d n : ℕ) (i : Fin n) :
    quditSwap d n i i = LinearMap.id := by
  rw [quditSwap_def, Equiv.swap_self]
  change TauCeti.permTensorAction ℂ d n 1 = LinearMap.id
  rw [map_one]
  rfl

@[simp]
theorem quditSwap_mul_self (d n : ℕ) (i j : Fin n) :
    quditSwap d n i j * quditSwap d n i j = 1 := by
  rw [quditSwap_def, ← map_mul, Equiv.swap_mul_self, map_one]

/-- The $d$-swap algebra $M_n^{\mathrm{Sw}_d}(\mathbb{C}) \subseteq
\mathrm{End}_{\mathbb{C}}((\mathbb{C}^d)^{\otimes n})$, defined as the image of $\mathbb{C}[S_n]$
under `TauCeti.permTensorActionAlgHom ℂ d n`. -/
noncomputable def swapAlgebra (d n : ℕ) :
    Subalgebra ℂ (Module.End ℂ (QuditSpace d n)) :=
  (TauCeti.permTensorActionAlgHom ℂ d n).range

theorem swapAlgebra_def (d n : ℕ) :
    swapAlgebra d n = (TauCeti.permTensorActionAlgHom ℂ d n).range := (rfl)

@[simp]
theorem mem_swapAlgebra_iff {d n : ℕ} {T : Module.End ℂ (QuditSpace d n)} :
    T ∈ swapAlgebra d n ↔ ∃ a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
      TauCeti.permTensorActionAlgHom ℂ d n a = T :=
  AlgHom.mem_range (TauCeti.permTensorActionAlgHom ℂ d n)

theorem quditSwap_mem_swapAlgebra (d n : ℕ) (i j : Fin n) :
    quditSwap d n i j ∈ swapAlgebra d n :=
  ⟨MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (Equiv.swap i j),
    TauCeti.permTensorActionAlgHom_of ℂ d n (Equiv.swap i j)⟩

/-! ### Section 2: Quantum Max-$d$-Cut Hamiltonian and largest eigenvalue -/

/-- The group-algebra Quantum Max-Cut element
$\sum_{i < j,\, \{i,j\} \in E(G)} 2(1 - (i\;j)) \in \mathbb{C}[S_n]$ of a graph $G$ on `Fin n`. -/
noncomputable def qmcGroupElem {n : ℕ} (G : SimpleGraph (Fin n)) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) := by
  classical
  exact ∑ p ∈ (Equiv.Perm.transpositionPairs n).filter (fun p ↦ G.Adj p.1 p.2),
    (2 : ℂ) • (1 - MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (Equiv.swap p.1 p.2))

theorem qmcGroupElem_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    qmcGroupElem G =
      ∑ p ∈ (Equiv.Perm.transpositionPairs n).filter (fun p ↦ G.Adj p.1 p.2),
        (2 : ℂ) • (1 - MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (Equiv.swap p.1 p.2)) := by
  unfold qmcGroupElem
  congr 1
  ext p
  simp

/-- The Quantum Max-$d$-Cut Hamiltonian
$H_G^d = \sum_{\{i,j\} \in E(G)} 2(I - \mathrm{Swap}_{ij}^{(d)})$ on
$(\mathbb{C}^d)^{\otimes n}$. -/
noncomputable def qmcHamiltonian (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.End ℂ (QuditSpace d n) := by
  classical
  exact ∑ p ∈ (Equiv.Perm.transpositionPairs n).filter (fun p ↦ G.Adj p.1 p.2),
    (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2)

theorem qmcHamiltonian_def (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    qmcHamiltonian d G =
      ∑ p ∈ (Equiv.Perm.transpositionPairs n).filter (fun p ↦ G.Adj p.1 p.2),
        (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) := by
  unfold qmcHamiltonian
  congr 1
  ext p
  simp

/-- `qmcHamiltonian d G` is the image of `qmcGroupElem G` under `permTensorActionAlgHom`. -/
@[simp]
theorem permTensorActionAlgHom_qmcGroupElem (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    TauCeti.permTensorActionAlgHom ℂ d n (qmcGroupElem G) = qmcHamiltonian d G := by
  classical
  rw [qmcGroupElem_def, qmcHamiltonian_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_sub, map_one, TauCeti.permTensorActionAlgHom_of, quditSwap_def]
  rfl

theorem qmcHamiltonian_mem_swapAlgebra (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    qmcHamiltonian d G ∈ swapAlgebra d n :=
  ⟨qmcGroupElem G, permTensorActionAlgHom_qmcGroupElem d G⟩

@[simp]
theorem qmcGroupElem_bot (n : ℕ) :
    qmcGroupElem (⊥ : SimpleGraph (Fin n)) = 0 := by
  rw [qmcGroupElem_def]
  simp

@[simp]
theorem qmcHamiltonian_bot (d n : ℕ) :
    qmcHamiltonian d (⊥ : SimpleGraph (Fin n)) = 0 := by
  rw [← permTensorActionAlgHom_qmcGroupElem, qmcGroupElem_bot, map_zero]

/-- On the complete graph $K_n = \top$, `qmcGroupElem` equals
$2\binom{n}{2}\cdot 1 - 2 T_n$, where $T_n$ is the sum of all transpositions. -/
theorem qmcGroupElem_top (n : ℕ) :
    qmcGroupElem (⊤ : SimpleGraph (Fin n)) =
      (2 * (n.choose 2 : ℂ)) • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) -
        (2 : ℂ) • Equiv.Perm.transpositionSum ℂ n := by
  rw [qmcGroupElem_def]
  have hfilt : (Equiv.Perm.transpositionPairs n).filter
      (fun p ↦ (⊤ : SimpleGraph (Fin n)).Adj p.1 p.2) = Equiv.Perm.transpositionPairs n := by
    ext p
    simp only [Finset.mem_filter, Equiv.Perm.mem_transpositionPairs_iff, SimpleGraph.top_adj,
      and_iff_left_iff_imp]
    exact ne_of_lt
  rw [hfilt, Equiv.Perm.transpositionSum_def, Finset.smul_sum]
  simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Equiv.Perm.card_transpositionPairs, MonoidAlgebra.of_apply]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

/-- Matrix representation of `qmcHamiltonian d G` in the standard monomial basis
`TauCeti.tensorPowerBasis ℂ d n` of $(\mathbb{C}^d)^{\otimes n}$. -/
noncomputable def qmcHamiltonianMatrix (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
    (qmcHamiltonian d G)

theorem qmcHamiltonianMatrix_def (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    qmcHamiltonianMatrix d G =
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (qmcHamiltonian d G) := (rfl)

private theorem toMatrix_quditSwap_apply (d n : ℕ) (i j : Fin n) (u v : Fin n → Fin d) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (quditSwap d n i j) u v =
      if (fun k ↦ v (Equiv.swap i j k)) = u then 1 else 0 := by
  rw [LinearMap.toMatrix_apply, quditSwap_def,
    TauCeti.permTensorAction_tensorPowerBasis, Equiv.symm_swap,
    Module.Basis.repr_self, Finsupp.single_apply]

private theorem isHermitian_toMatrix_quditSwap (d n : ℕ) (i j : Fin n) :
    (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
      (quditSwap d n i j)).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, toMatrix_quditSwap_apply, toMatrix_quditSwap_apply]
  have heq : ((fun k ↦ u (Equiv.swap i j k)) = v) ↔ ((fun k ↦ v (Equiv.swap i j k)) = u) := by
    constructor <;> (rintro rfl; funext k; simp)
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · simp

private theorem isHermitian_finset_sum {ι α : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.isHermitian_zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The matrix `qmcHamiltonianMatrix d G` is Hermitian for every graph $G$. -/
theorem qmcHamiltonianMatrix_isHermitian (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    (qmcHamiltonianMatrix d G).IsHermitian := by
  classical
  rw [qmcHamiltonianMatrix_def, qmcHamiltonian_def, map_sum]
  refine isHermitian_finset_sum _ _ fun p _ ↦ ?_
  rw [map_smul, map_sub, LinearMap.toMatrix_id]
  have hsub : (1 - LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n)
      (TauCeti.tensorPowerBasis ℂ d n) (quditSwap d n p.1 p.2)).IsHermitian :=
    Matrix.IsHermitian.sub Matrix.isHermitian_one (isHermitian_toMatrix_quditSwap d n p.1 p.2)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_ofNat, hsub.eq]

/-- Equivalence between eigenvalues of `qmcHamiltonian d G` and complex spectrum of
`qmcHamiltonianMatrix d G`. -/
theorem hasEigenvalue_qmcHamiltonian_iff (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℂ) :
    (qmcHamiltonian d G).HasEigenvalue z ↔
      z ∈ RCLike.ofReal '' Set.range (qmcHamiltonianMatrix_isHermitian d G).eigenvalues := by
  let _ : FiniteDimensional ℂ (QuditSpace d n) :=
    Module.Finite.of_basis (TauCeti.tensorPowerBasis ℂ d n)
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,
    ← AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ d n))
      (qmcHamiltonian d G)]
  change z ∈ spectrum ℂ (qmcHamiltonianMatrix d G) ↔ _
  rw [(qmcHamiltonianMatrix_isHermitian d G).spectrum_eq_image_range]

/-- Every complex eigenvalue of `qmcHamiltonian d G` is real. -/
theorem hasEigenvalue_qmcHamiltonian_real (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) {z : ℂ}
    (hz : (qmcHamiltonian d G).HasEigenvalue z) :
    ∃ μ : ℝ, (μ : ℂ) = z ∧ (qmcHamiltonian d G).HasEigenvalue (μ : ℂ) := by
  rw [hasEigenvalue_qmcHamiltonian_iff] at hz
  obtain ⟨μ, hμ, rfl⟩ := hz
  exact ⟨μ, rfl, (hasEigenvalue_qmcHamiltonian_iff d G (μ : ℂ)).mpr ⟨μ, hμ, rfl⟩⟩

/-- Real eigenvalues of `qmcHamiltonian d G` coincide with the range of Hermitian eigenvalues of
`qmcHamiltonianMatrix d G`. -/
theorem setOf_hasEigenvalue_qmcHamiltonian_eq_range (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    {μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)} =
      Set.range (qmcHamiltonianMatrix_isHermitian d G).eigenvalues := by
  ext μ
  rw [Set.mem_ofPred_eq, hasEigenvalue_qmcHamiltonian_iff]
  change ((μ : ℂ) ∈ Complex.ofReal '' Set.range (qmcHamiltonianMatrix_isHermitian d G).eigenvalues)
    ↔ _
  simp

/-- The solution to the Quantum Max-$d$-Cut problem for a graph $G$ on `Fin n`: the supremum of
real eigenvalues of $H_G^d$ (which is the greatest eigenvalue whenever $d > 0$). -/
noncomputable def qmcMaxEigenvalue (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)}

theorem qmcMaxEigenvalue_def (d : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    qmcMaxEigenvalue d G = sSup {μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)} := (rfl)

/-- For $d > 0$, `qmcMaxEigenvalue d G` is attained as the greatest eigenvalue of
`qmcHamiltonian d G`. -/
theorem isGreatest_qmcMaxEigenvalue {d n : ℕ} (hd : 0 < d) (G : SimpleGraph (Fin n)) :
    IsGreatest {μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)} (qmcMaxEigenvalue d G) := by
  have _ : Nonempty (Fin n → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  have hne : ({μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)}).Nonempty := by
    rw [setOf_hasEigenvalue_qmcHamiltonian_eq_range d G]
    exact Set.range_nonempty _
  have hfin : ({μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)}).Finite := by
    rw [setOf_hasEigenvalue_qmcHamiltonian_eq_range d G]
    exact Set.finite_range _
  rw [qmcMaxEigenvalue_def]
  exact ⟨hfin.isCompact.sSup_mem hne, fun x hx ↦ le_csSup hfin.bddAbove hx⟩

/-- Uniqueness characterization of `qmcMaxEigenvalue d G` via `IsGreatest`. -/
theorem qmcMaxEigenvalue_eq_of_isGreatest {d n : ℕ} (hd : 0 < d) (G : SimpleGraph (Fin n))
    {M : ℝ} (hM : IsGreatest {μ : ℝ | (qmcHamiltonian d G).HasEigenvalue (μ : ℂ)} M) :
    qmcMaxEigenvalue d G = M :=
  (isGreatest_qmcMaxEigenvalue hd G).unique hM

private theorem quditSwap_conj_perm (d n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    swapRep d n σ * quditSwap d n i j * swapRep d n σ⁻¹ =
      quditSwap d n (σ i) (σ j) := by
  rw [swapRep_def, quditSwap_def, quditSwap_def, ← map_mul, ← map_mul]
  congr 1
  refine Equiv.ext fun x ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases h1 : σ⁻¹ x = i
  · have hx : x = σ i := by rw [← h1]; simp
    rw [h1, Equiv.swap_apply_left, hx, Equiv.swap_apply_left]
  · by_cases h2 : σ⁻¹ x = j
    · have hx : x = σ j := by rw [← h2]; simp
      rw [h2, Equiv.swap_apply_right, hx, Equiv.swap_apply_right]
    · have hx1 : x ≠ σ i := fun hx ↦ h1 (by rw [hx]; simp)
      have hx2 : x ≠ σ j := fun hx ↦ h2 (by rw [hx]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      simp

private theorem qmcHamiltonian_conj_iso (d : ℕ) {n : ℕ} {G H : SimpleGraph (Fin n)}
    (e : G ≃g H) :
    swapRep d n e.toEquiv * qmcHamiltonian d G * swapRep d n e.toEquiv⁻¹ =
      qmcHamiltonian d H := by
  classical
  have hsum : ∀ K : SimpleGraph (Fin n), [DecidableRel K.Adj] →
      (2 : ℂ) • qmcHamiltonian d K =
        ∑ p : Fin n × Fin n, if K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0 := fun K _ ↦ by
    rw [qmcHamiltonian_def]
    have h1 : (∑ p ∈ (Equiv.Perm.transpositionPairs n).filter (fun p ↦ K.Adj p.1 p.2),
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2)) =
        ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0 := by
      rw [Equiv.Perm.transpositionPairs_def, Finset.filter_filter, Finset.sum_filter]
    rw [h1]
    have hsplit : ∀ p : Fin n × Fin n,
        (if K.Adj p.1 p.2 then (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0) =
        (if p.1 < p.2 ∧ K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0) +
        (if p.2 < p.1 ∧ K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0) := fun ⟨a, b⟩ ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hnot : ¬ b < a := asymm hab
        simp [hab, hnot]
      · simp
      · have hnot : ¬ a < b := asymm hba
        simp [hba, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ p : Fin n × Fin n, if p.2 < p.1 ∧ K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0) =
        ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ K.Adj p.1 p.2 then
          (2 : ℂ) • (LinearMap.id - quditSwap d n p.1 p.2) else 0 := by
      refine (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) _).symm.trans ?_
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      simp [SimpleGraph.adj_comm, quditSwap_comm]
    rw [hswap, ← two_smul ℂ]
  apply smul_right_injective (M := Module.End ℂ (QuditSpace d n)) (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm, hsum G, hsum H, Finset.mul_sum, Finset.sum_mul]
  let σ : Equiv.Perm (Fin n) := e.toEquiv
  refine (Equiv.sum_comp (Equiv.prodCongr σ⁻¹ σ⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  have hadj : G.Adj (σ⁻¹ a) (σ⁻¹ b) ↔ H.Adj a b := by
    have hiff := e.map_adj_iff (v := σ⁻¹ a) (w := σ⁻¹ b)
    have ha : e (σ⁻¹ a) = a := e.apply_symm_apply a
    have hb : e (σ⁻¹ b) = b := e.apply_symm_apply b
    rw [ha, hb] at hiff
    exact hiff.symm
  by_cases h : H.Adj a b
  · have hG : G.Adj (σ⁻¹ a) (σ⁻¹ b) := hadj.mpr h
    rw [ite_eq_left hG, ite_eq_left h, mul_smul_comm, smul_mul_assoc,
      ← Module.End.one_eq_id, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one,
      quditSwap_conj_perm]
    have ha : σ (σ⁻¹ a) = a := by simp
    have hb : σ (σ⁻¹ b) = b := by simp
    rw [ha, hb]
  · have hG : ¬ G.Adj (σ⁻¹ a) (σ⁻¹ b) := mt hadj.mp h
    rw [ite_eq_right hG, ite_eq_right h, mul_zero, zero_mul]

private theorem hasEigenvalue_imp_of_conj_iso (d : ℕ) {n : ℕ} {G H : SimpleGraph (Fin n)}
    (e : G ≃g H) {z : ℂ} (hz : (qmcHamiltonian d G).HasEigenvalue z) :
    (qmcHamiltonian d H).HasEigenvalue z := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hz ⊢
  obtain ⟨v, hv_mem, hv_ne⟩ := hz
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  refine ⟨swapRep d n e.toEquiv v, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, ← qmcHamiltonian_conj_iso d e]
    change swapRep d n e.toEquiv (qmcHamiltonian d G
      (swapRep d n e.toEquiv⁻¹ (swapRep d n e.toEquiv v))) = z • swapRep d n e.toEquiv v
    have hinv : swapRep d n e.toEquiv⁻¹ (swapRep d n e.toEquiv v) = v := by
      change (swapRep d n e.toEquiv⁻¹ * swapRep d n e.toEquiv) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hinv, hv_mem, map_smul]
  · intro hw
    apply hv_ne
    have hinv : swapRep d n e.toEquiv⁻¹ (swapRep d n e.toEquiv v) = v := by
      change (swapRep d n e.toEquiv⁻¹ * swapRep d n e.toEquiv) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [← hinv, hw, map_zero]

/-- Isomorphic graphs on `Fin n` have identical Quantum Max-$d$-Cut eigenvalues and maximum. -/
theorem qmcMaxEigenvalue_congr (d : ℕ) {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    qmcMaxEigenvalue d G = qmcMaxEigenvalue d H := by
  rw [qmcMaxEigenvalue_def, qmcMaxEigenvalue_def]
  congr 1
  ext μ
  exact ⟨hasEigenvalue_imp_of_conj_iso d e, hasEigenvalue_imp_of_conj_iso d e.symm⟩

/-! ### Section 3: Complete tripartite graph $K_{p,q,r}$ and block decomposition -/

/-- Block index `0, 1, 2 : Fin 3` of a vertex in `Fin (p + q + r)` under the standard $(p, q, r)$
partition. -/
def tripartitePart (p q r : ℕ) (v : Fin (p + q + r)) : Fin 3 :=
  if v.1 < p then 0 else if v.1 < p + q then 1 else 2

@[simp]
theorem tripartitePart_eq_zero_iff {p q r : ℕ} {v : Fin (p + q + r)} :
    tripartitePart p q r v = 0 ↔ v.1 < p := by
  unfold tripartitePart
  split_ifs with h1 h2 <;> simp [h1]

@[simp]
theorem tripartitePart_eq_one_iff {p q r : ℕ} {v : Fin (p + q + r)} :
    tripartitePart p q r v = 1 ↔ p ≤ v.1 ∧ v.1 < p + q := by
  unfold tripartitePart
  split_ifs with h1 h2
  · simp [not_le.mpr h1]
  · simp [not_lt.mp h1, h2]
  · simp [h2]

@[simp]
theorem tripartitePart_eq_two_iff {p q r : ℕ} {v : Fin (p + q + r)} :
    tripartitePart p q r v = 2 ↔ p + q ≤ v.1 := by
  unfold tripartitePart
  split_ifs with h1 h2
  · have : ¬ p + q ≤ v.1 := by omega
    simp [this]
  · simp [not_le.mpr h2]
  · simp [not_lt.mp h2]

/-- The indexed family of vertex types `(Fin p, Fin q, Fin r)` on `Fin 3` for Mathlib's
`SimpleGraph.completeMultipartiteGraph`. -/
@[expose] def tripartiteBlockType (p q r : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => Fin p
  | ⟨1, _⟩ => Fin q
  | ⟨2, _⟩ => Fin r

/-- The complete tripartite graph $K_{p,q,r}$ on `Fin (p + q + r)`, connecting two vertices iff
they lie in different blocks of the $(p, q, r)$ vertex partition. -/
def completeTripartiteGraph (p q r : ℕ) : SimpleGraph (Fin (p + q + r)) where
  Adj u v := tripartitePart p q r u ≠ tripartitePart p q r v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

@[simp]
theorem completeTripartiteGraph_adj {p q r : ℕ} (u v : Fin (p + q + r)) :
    (completeTripartiteGraph p q r).Adj u v ↔
      tripartitePart p q r u ≠ tripartitePart p q r v := Iff.rfl

/-- Canonical equivalence between `Fin (p + q + r)` and
`Σ i : Fin 3, tripartiteBlockType p q r i`. -/
def tripartiteVertexEquiv (p q r : ℕ) :
    Fin (p + q + r) ≃ Σ i : Fin 3, tripartiteBlockType p q r i where
  toFun v :=
    if h1 : v.1 < p then ⟨⟨0, by decide⟩, ⟨v.1, h1⟩⟩
    else if h2 : v.1 < p + q then ⟨⟨1, by decide⟩, ⟨v.1 - p, by omega⟩⟩
    else ⟨⟨2, by decide⟩, ⟨v.1 - (p + q), by omega⟩⟩
  invFun
    | ⟨⟨0, _⟩, x⟩ => ⟨x.1, by have := x.isLt; omega⟩
    | ⟨⟨1, _⟩, x⟩ => ⟨p + x.1, by have := x.isLt; omega⟩
    | ⟨⟨2, _⟩, x⟩ => ⟨p + q + x.1, by have := x.isLt; omega⟩
  left_inv v := by
    dsimp
    split_ifs with h1 h2
    · rfl
    · apply Fin.ext; dsimp; omega
    · apply Fin.ext; dsimp; omega
  right_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, hi, x =>
      dsimp
      rw [dite_eq_left x.isLt]
      exact congrArg (@Sigma.mk (Fin 3) (tripartiteBlockType p q r) ⟨0, hi⟩) (Fin.ext rfl)
    | 1, hi, x =>
      have h1 : ¬ p + x.1 < p := by omega
      have h2 : p + x.1 < p + q := by have := x.isLt; omega
      dsimp
      rw [dite_eq_right h1, dite_eq_left h2]
      refine congrArg (@Sigma.mk (Fin 3) (tripartiteBlockType p q r) ⟨1, hi⟩) (Fin.ext ?_)
      dsimp; omega
    | 2, hi, x =>
      have h1 : ¬ p + q + x.1 < p := by omega
      have h2 : ¬ p + q + x.1 < p + q := by omega
      dsimp
      rw [dite_eq_right h1, dite_eq_right h2]
      refine congrArg (@Sigma.mk (Fin 3) (tripartiteBlockType p q r) ⟨2, hi⟩) (Fin.ext ?_)
      dsimp; omega

private theorem fst_tripartiteVertexEquiv (p q r : ℕ) (v : Fin (p + q + r)) :
    (tripartiteVertexEquiv p q r v).1 = tripartitePart p q r v := by
  unfold tripartiteVertexEquiv tripartitePart
  dsimp only [Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Canonical graph isomorphism between `completeTripartiteGraph p q r` and Mathlib's
`SimpleGraph.completeMultipartiteGraph (tripartiteBlockType p q r)`. -/
def completeTripartiteGraphIso (p q r : ℕ) :
    completeTripartiteGraph p q r ≃g
      SimpleGraph.completeMultipartiteGraph (tripartiteBlockType p q r) where
  toEquiv := tripartiteVertexEquiv p q r
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
      SimpleGraph.top_adj, completeTripartiteGraph_adj, fst_tripartiteVertexEquiv]

/-- Disjoint union of cliques $K_p \oplus K_q \oplus K_r$ on `Fin (p + q + r)`. -/
def blockCliqueGraph (p q r : ℕ) : SimpleGraph (Fin (p + q + r)) where
  Adj u v := u ≠ v ∧ tripartitePart p q r u = tripartitePart p q r v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem blockCliqueGraph_adj {p q r : ℕ} (u v : Fin (p + q + r)) :
    (blockCliqueGraph p q r).Adj u v ↔
      u ≠ v ∧ tripartitePart p q r u = tripartitePart p q r v := Iff.rfl

/-- Edge-complement relation $K_{p,q,r} = K_n \setminus (K_p \oplus K_q \oplus K_r)$. -/
theorem completeTripartiteGraph_eq_top_sdiff (p q r : ℕ) :
    completeTripartiteGraph p q r =
      (⊤ : SimpleGraph (Fin (p + q + r))) \ blockCliqueGraph p q r := by
  ext u v
  simp only [completeTripartiteGraph_adj, SimpleGraph.sdiff_adj, SimpleGraph.top_adj,
    blockCliqueGraph_adj, not_and]
  exact ⟨fun h ↦ ⟨fun huv ↦ h (huv ▸ rfl), fun _ ↦ h⟩, fun h ↦ h.2 (by
    rintro rfl; exact h.1 rfl)⟩

/-! ### Section 4: Partitions, height, $\eta_\lambda$, $c^\lambda_{\mu\nu\zeta}$, and $\Xi$ -/

/-- The height $\mathrm{ht}(\lambda)$ of a partition $\lambda \vdash n$: the number of nonzero
rows in its Young diagram (`(YoungDiagram.ofPartition lam).colLen 0`). -/
def partitionHeight {n : ℕ} (lam : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition lam).colLen 0

theorem partitionHeight_def {n : ℕ} (lam : n.Partition) :
    partitionHeight lam = (YoungDiagram.ofPartition lam).colLen 0 := (rfl)

@[simp]
theorem partitionHeight_eq_zero_iff {n : ℕ} (lam : n.Partition) :
    partitionHeight lam = 0 ↔ n = 0 := by
  rw [partitionHeight_def]
  constructor
  · intro h
    have hbot : YoungDiagram.ofPartition lam = ⊥ := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_bot]
      have hj : (YoungDiagram.ofPartition lam).colLen j = 0 :=
        Nat.eq_zero_of_le_zero ((YoungDiagram.colLen_anti _ 0 j (Nat.zero_le j)).trans (le_of_eq h))
      rw [hj]
    have hcard := YoungDiagram.card_ofPartition lam
    rw [hbot] at hcard
    exact hcard.symm
  · rintro rfl
    have hcard : (YoungDiagram.ofPartition lam).cells.card = 0 :=
      YoungDiagram.card_ofPartition lam
    have hbot : YoungDiagram.ofPartition lam = ⊥ :=
      YoungDiagram.ext (Finset.card_eq_zero.mp hcard)
    rw [hbot, YoungDiagram.colLen_bot]

/-- $\sigma \vdash m$ is a subpartition of $\lambda \vdash n$ iff its Young diagram is contained
in that of $\lambda$ ($\sigma_i \le \lambda_i$ for all $i$). -/
def IsSubpartition {m n : ℕ} (sigma : m.Partition) (lam : n.Partition) : Prop :=
  YoungDiagram.ofPartition sigma ≤ YoungDiagram.ofPartition lam

@[simp]
theorem isSubpartition_iff {m n : ℕ} (sigma : m.Partition) (lam : n.Partition) :
    IsSubpartition sigma lam ↔
      YoungDiagram.ofPartition sigma ≤ YoungDiagram.ofPartition lam := Iff.rfl

theorem isSubpartition_iff_rowLen_le {m n : ℕ} (sigma : m.Partition) (lam : n.Partition) :
    IsSubpartition sigma lam ↔
      ∀ i, (YoungDiagram.ofPartition sigma).rowLen i ≤ (YoungDiagram.ofPartition lam).rowLen i := by
  constructor
  · exact fun h i ↦ YoungDiagram.rowLen_le_of_le h i
  · intro h ⟨i, j⟩ hij
    rw [YoungDiagram.mem_iff_lt_rowLen] at hij ⊢
    exact hij.trans_le (h i)

/-- The scalar eigenvalue $\eta_\lambda = m^2 - m - 2 \sum_{c \in \lambda} \mathrm{content}(c)$ of
the complete-graph $d$-QMC Hamiltonian $H_{K_m}^d$ on the irreducible $S_m$-module $V_\lambda$. -/
def cliqueEigenvalue {m : ℕ} (lam : m.Partition) : ℤ :=
  (m : ℤ) ^ 2 - (m : ℤ) - 2 * lam.totalContent

theorem cliqueEigenvalue_def {m : ℕ} (lam : m.Partition) :
    cliqueEigenvalue lam = (m : ℤ) ^ 2 - (m : ℤ) - 2 * lam.totalContent := (rfl)

/-- On the single-row partition $(m)$, $\eta_{(m)} = 0$. -/
@[simp]
theorem cliqueEigenvalue_indiscrete (m : ℕ) :
    cliqueEigenvalue (Nat.Partition.indiscrete m) = 0 := by
  rw [cliqueEigenvalue_def, Nat.Partition.totalContent_indiscrete]
  have hnat : 2 * m.choose 2 = m * (m - 1) := Nat.choose_two_right m ▸
    (Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd)
  rcases m with _ | k
  · simp
  · have hk : (2 * (k + 1).choose 2 : ℤ) = ((k + 1) * k : ℕ) := by exact_mod_cast hnat
    push_cast at hk ⊢
    linarith

/-- For every partition $\lambda \vdash m$, $\eta_\lambda \ge 0$. -/
theorem cliqueEigenvalue_nonneg {m : ℕ} (lam : m.Partition) :
    0 ≤ cliqueEigenvalue lam := by
  have hle : lam.totalContent ≤ (Nat.Partition.indiscrete m).totalContent := by
    rw [Nat.Partition.totalContent_def, Nat.Partition.totalContent_def]
    exact YoungDiagram.contentSum_ofPartition_le_of_dominates (Nat.Partition.indiscrete_dominates _)
  have h0 := cliqueEigenvalue_indiscrete m
  rw [cliqueEigenvalue_def] at h0 ⊢
  linarith

/-- The iterated Littlewood–Richardson coefficient
$c^\lambda_{\mu\nu\zeta} = \sum_{\tau \vdash p+q} c^\tau_{\mu\nu} c^\lambda_{\tau\zeta}$
for $\lambda \vdash p + q + r$, $\mu \vdash p$, $\nu \vdash q$, and $\zeta \vdash r$. -/
noncomputable def iteratedLRCoeff {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    ℕ :=
  ∑ tau : (p + q).Partition,
    TauCeti.littlewoodRichardsonCoeff mu nu tau *
      TauCeti.littlewoodRichardsonCoeff tau zeta lam

theorem iteratedLRCoeff_def {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    iteratedLRCoeff lam mu nu zeta =
      ∑ tau : (p + q).Partition,
        TauCeti.littlewoodRichardsonCoeff mu nu tau *
          TauCeti.littlewoodRichardsonCoeff tau zeta lam := (rfl)

/-- A partition tuple $(\lambda, \mu, \nu, \zeta)$ is **valid** iff
$c^\lambda_{\mu\nu\zeta} \ne 0$, equivalently there exists an intermediate partition
$\tau \vdash p + q$ such that both `LRTableau μ τ ν` and `LRTableau τ λ ζ` are nonempty. -/
def IsValidLRTuple {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    Prop :=
  iteratedLRCoeff lam mu nu zeta ≠ 0

@[simp]
theorem isValidLRTuple_iff {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    IsValidLRTuple lam mu nu zeta ↔ iteratedLRCoeff lam mu nu zeta ≠ 0 := Iff.rfl

theorem isValidLRTuple_iff_exists {p q r : ℕ}
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    IsValidLRTuple lam mu nu zeta ↔
      ∃ tau : (p + q).Partition,
        Nonempty (TauCeti.LRTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition tau) (YoungDiagram.ofPartition nu)) ∧
        Nonempty (TauCeti.LRTableau (YoungDiagram.ofPartition tau)
          (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition zeta)) := by
  rw [isValidLRTuple_iff, iteratedLRCoeff_def, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  refine exists_congr fun tau ↦ ?_
  rw [and_iff_right (Finset.mem_univ tau), mul_ne_zero_iff,
    TauCeti.littlewoodRichardsonCoeff_def, TauCeti.littlewoodRichardsonCoeff_def,
    Nat.card_ne_zero, Nat.card_ne_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, inferInstance⟩, ⟨h2, inferInstance⟩⟩⟩

/-- The tripartite block eigenvalue functional
$\Xi(\lambda, \mu, \nu, \zeta) = \eta_\lambda - \eta_\mu - \eta_\nu - \eta_\zeta$. -/
def xiValue {m p q r : ℕ}
    (lam : m.Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) : ℤ :=
  cliqueEigenvalue lam - cliqueEigenvalue mu - cliqueEigenvalue nu - cliqueEigenvalue zeta

theorem xiValue_def {m p q r : ℕ}
    (lam : m.Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition) :
    xiValue lam mu nu zeta =
      cliqueEigenvalue lam - cliqueEigenvalue mu - cliqueEigenvalue nu -
        cliqueEigenvalue zeta := (rfl)

@[simp]
theorem xiValue_indiscrete {m : ℕ} (lam : m.Partition) (p q r : ℕ) :
    xiValue lam (Nat.Partition.indiscrete p) (Nat.Partition.indiscrete q)
      (Nat.Partition.indiscrete r) = cliqueEigenvalue lam := by
  rw [xiValue_def, cliqueEigenvalue_indiscrete, cliqueEigenvalue_indiscrete,
    cliqueEigenvalue_indiscrete]
  ring

end Papers.arxiv_2512_03740
