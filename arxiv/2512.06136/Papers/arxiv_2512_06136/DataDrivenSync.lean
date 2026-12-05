module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.Defs
public import Papers.arxiv_2512_06136.NetworkDynamics
public import Papers.arxiv_2512_06136.ModelSync
public import Papers.arxiv_2512_06136.DataConsistency

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Data-Driven Synchronization for Homogeneous Network Systems

This module formalizes the noiseless data-driven synchronization theory for homogeneous
discrete-time linear time-invariant (LTI) network systems from Yongzhang Li and M. Kanat Camlibel,
*Data-driven Synchronization for Network Systems with Noiseless Data* (`arXiv:2512.06136v1`),
building on `Defs`, `NetworkDynamics`, `ModelSync`, and `DataConsistency` over canonical
`Matrix.IsSchurStable` and `Matrix.HasFullRowRank` under standard Lean axioms.

Collecting a finite input-state trajectory $(u(0), \dots, u(T - 1))$ and $(x(0), \dots, x(T))$ from
a single unknown agent system $x(k + 1) = A_{\mathrm{true}} x(k) + B_{\mathrm{true}} u(k)$ yields
the data matrices $U_-$, $X_-$, and $X_+$ together with the data-consistent model class
$\Sigma_{\mathcal{D}} = \{(A, B) : X_+ = A X_- + B U_-\}$. Under the standing interconnection
topology assumption `IsInterconnectionTopology C μ`, we establish:

1. **Informativity and network synchronization**: equivalence between `IsInformativeForSync` and
   existence of a single feedback gain $K$ synchronizing every $(A, B) \in \Sigma_{\mathcal{D}}$
   (`isInformativeForSync_iff_exists_gain_forall_isSynchronized`).
2. **Non-synchronization eigenvalue enumeration**: existence of an injective enumeration
   `eig : Fin ℓ → ℝ` of $\sigma(C) \setminus \{\mu\}$ with $\ell \ge 1$ whenever $2 \le p$
   (`exists_nonSyncEigenvalue_enumeration`).
3. **Necessary and sufficient data-driven synchronization conditions and gain design**: direct
   closed-loop synchronization of `dataDrivenGain` (`isSynchronized_dataDrivenGain`), the full
   right-inverse characterization (`isInformativeForSync_iff`), trajectory-specialized corollaries
   (`isInformativeForSync_trajectory_iff`, `isSynchronized_true_dataDrivenGain`), and a
   non-identifiable open-loop-unstable multi-agent benchmark
   (`exists_nonIdentifiable_informativeForSync`).

## Main declarations

- `Papers.«arxiv-2512.06136».isInformativeForSync_iff_exists_gain_forall_isSynchronized`
- `Papers.«arxiv-2512.06136».exists_nonSyncEigenvalue_enumeration`
- `Papers.«arxiv-2512.06136».isSynchronized_dataDrivenGain`
- `Papers.«arxiv-2512.06136».isInformativeForSync_iff`
- `Papers.«arxiv-2512.06136».isInformativeForSync_trajectory_iff`
- `Papers.«arxiv-2512.06136».isSynchronized_true_dataDrivenGain`
- `Papers.«arxiv-2512.06136».exists_nonIdentifiable_informativeForSync`

## Source correspondence

- Informativity for synchronizability (`ifacconf.tex`, Definition 5, lines 312–315):
  `isInformativeForSync_iff_exists_gain_forall_isSynchronized`.
- Necessary and sufficient data-driven synchronization conditions and gain design (`ifacconf.tex`,
  Theorem 6, lines 317–331 and 369–401): `exists_nonSyncEigenvalue_enumeration`,
  `isSynchronized_dataDrivenGain`, `isInformativeForSync_iff`,
  `isInformativeForSync_trajectory_iff`, `isSynchronized_true_dataDrivenGain`, and the
  non-identifiable benchmark `exists_nonIdentifiable_informativeForSync`.

## Formalization notes

None.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_06136

/-! ### Informativity and Network Synchronization -/

/-- Under `IsInterconnectionTopology C μ`, informativity for synchronizability is equivalent to
existence of a single feedback gain $K$ that synchronizes the interconnected network for every
data-consistent system $(A, B) \in \Sigma_{\mathcal{D}}$. -/
theorem isInformativeForSync_iff_exists_gain_forall_isSynchronized {p n m T : ℕ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) :
    IsInformativeForSync U_minus X_minus X_plus C μ ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ AB ∈ dataConsistentSet U_minus X_minus X_plus,
          IsSynchronized AB.1 AB.2 C K := by
  rw [isInformativeForSync_iff_exists_gain]
  refine exists_congr fun K ↦ ?_
  simp_rw [isSynchronized_iff_forall_isSchurStable hC]
  exact ⟨fun h AB hAB r hr ↦ h r hr AB hAB, fun h r hr AB hAB ↦ h AB hAB r hr⟩

/-! ### Main Data-Driven Synchronization Theorem and Gain Synthesis -/

/-- Under `IsInterconnectionTopology C μ` and $2 \le p$, the nonempty finite set
$\sigma(C) \setminus \{\mu\}$ admits an injective enumeration
`eig : Fin ℓ → ℝ` with positive cardinality $\ell \ge 1$. -/
theorem exists_nonSyncEigenvalue_enumeration {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    (hC : IsInterconnectionTopology C μ) (hp : 2 ≤ p) :
    ∃ (ℓ : ℕ) (_ : NeZero ℓ) (eig : Fin ℓ → ℝ),
      Function.Injective eig ∧ Set.range eig = spectrum ℝ C \ {μ} := by
  have hfin := hC.finite_spectrum_diff
  have hne := hC.spectrum_diff_nonempty_iff.mpr hp
  let S : Finset ℝ := hfin.toFinset
  have hS_ne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, ⟨hcard_pos.ne'⟩, fun i ↦ (e i : ℝ),
    Subtype.val_injective.comp e.injective, ?_⟩
  ext r
  simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hr ↦ ?_⟩
  · subst hi
    exact hfin.mem_toFinset.mp (e i).2
  · have hrS : r ∈ S := hfin.mem_toFinset.mpr hr
    exact ⟨e.symm ⟨r, hrS⟩, by simp⟩

private lemma smul_dataDrivenGain_eq_mul {p m T n ℓ : ℕ} [NeZero ℓ]
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {eig : Fin ℓ → ℝ}
    (hC : IsInterconnectionTopology C μ)
    (heig : Set.range eig = spectrum ℝ C \ {μ})
    (hXR_compat : ∀ i j : Fin ℓ, U_minus * (eig i • XR j - eig j • XR i) = 0)
    (i : Fin ℓ) :
    eig i • dataDrivenGain U_minus XR eig = U_minus * XR i := by
  have heig0_mem : eig 0 ∈ spectrum ℝ C \ {μ} := heig ▸ Set.mem_range_self 0
  have heig0_ne : eig 0 ≠ 0 := (hC.pos_of_mem_spectrum_diff heig0_mem).ne'
  have hrel : eig i • (U_minus * XR 0) = eig 0 • (U_minus * XR i) := by
    have h0 := hXR_compat i 0
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, sub_eq_zero] at h0
    exact h0
  rw [dataDrivenGain_def, smul_comm, hrel, inv_smul_smul₀ heig0_ne]

/-- Direct data-driven feedback design theorem: if `XR` is a family of right inverses of $X_-$
indexed by the non-synchronization eigenvalues `eig` of $C$ such that every $X_+ (X_-^R)_i$ is
Schur stable and $U_- (\lambda_i (X_-^R)_j - \lambda_j (X_-^R)_i) = 0$ for all $i, j$, then the
feedback gain `dataDrivenGain U_minus XR eig` synchronizes the interconnected network for every
data-consistent system $(A, B) \in \Sigma_{\mathcal{D}}$. -/
theorem isSynchronized_dataDrivenGain
    {p n m T ℓ : ℕ} [NeZero ℓ]
    {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {eig : Fin ℓ → ℝ}
    {XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hC : IsInterconnectionTopology C μ)
    (heig : Set.range eig = spectrum ℝ C \ {μ})
    (hXR_inv : ∀ i : Fin ℓ, IsRightInverse X_minus (XR i))
    (hXR_schur : ∀ i : Fin ℓ, (X_plus * XR i).IsSchurStable)
    (hXR_compat : ∀ i j : Fin ℓ, U_minus * (eig i • XR j - eig j • XR i) = 0)
    (hAB : (A, B) ∈ dataConsistentSet U_minus X_minus X_plus) :
    IsSynchronized A B C (dataDrivenGain U_minus XR eig) := by
  rw [isSynchronized_iff_forall_isSchurStable hC]
  rw [mem_dataConsistentSet_iff] at hAB
  intro r hr
  obtain ⟨i, rfl⟩ := heig ▸ hr
  have hK := smul_dataDrivenGain_eq_mul hC heig hXR_compat i
  have hinv : X_minus * XR i = 1 := isRightInverse_iff.mp (hXR_inv i)
  have hclosed : A + eig i • (B * dataDrivenGain U_minus XR eig) = X_plus * XR i := by
    calc
      A + eig i • (B * dataDrivenGain U_minus XR eig) =
          A * 1 + B * (eig i • dataDrivenGain U_minus XR eig) := by
        rw [Matrix.mul_one, Matrix.mul_smul]
      _ = A * (X_minus * XR i) + B * (U_minus * XR i) := by rw [hinv, hK]
      _ = (A * X_minus + B * U_minus) * XR i := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = X_plus * XR i := by rw [← hAB]
  rw [hclosed]
  exact hXR_schur i

/-- Necessary and sufficient data-based characterization of informativity for synchronizability:
under `IsInterconnectionTopology C μ`, an enumeration `eig` of $\sigma(C) \setminus \{\mu\}$, and
nonempty $\Sigma_{\mathcal{D}}$, the data $(U_-, X_-, X_+)$ are informative for synchronizability
if and only if $X_-$ has full row rank and there exist right inverses $(X_-^R)_i$ of $X_-$ such
that $X_+ (X_-^R)_i$ is Schur stable and $U_- (\lambda_i (X_-^R)_j - \lambda_j (X_-^R)_i) = 0$
for all $i, j$. -/
theorem isInformativeForSync_iff
    {p n m T ℓ : ℕ} [NeZero ℓ]
    {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {eig : Fin ℓ → ℝ}
    (hC : IsInterconnectionTopology C μ)
    (heig : Set.range eig = spectrum ℝ C \ {μ})
    (hD : (dataConsistentSet U_minus X_minus X_plus).Nonempty) :
    IsInformativeForSync U_minus X_minus X_plus C μ ↔
      X_minus.HasFullRowRank ∧
        ∃ XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ,
          (∀ i : Fin ℓ, IsRightInverse X_minus (XR i)) ∧
          (∀ i : Fin ℓ, (X_plus * XR i).IsSchurStable) ∧
          (∀ i j : Fin ℓ, U_minus * (eig i • XR j - eig j • XR i) = 0) := by
  refine ⟨fun hInf ↦ ?_, fun ⟨_, XR, hXR_inv, hXR_schur, hXR_compat⟩ ↦ ?_⟩
  · obtain ⟨K, hK⟩ := isInformativeForSync_iff_exists_gain.mp hInf
    have hrange := range_fromRows_le_of_forall_isSchurStable hD hK
    have heig_mem : ∀ i : Fin ℓ, eig i ∈ spectrum ℝ C \ {μ} :=
      fun i ↦ heig ▸ Set.mem_range_self i
    have hcol : ∀ (i : Fin ℓ) (s : Fin n),
        ∃ w : Fin T → ℝ,
          Matrix.fromRows X_minus U_minus *ᵥ w =
            Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (eig i • K) *ᵥ Pi.single s 1 := by
      intro i s
      exact hrange (eig i) (heig_mem i) ⟨Pi.single s 1, rfl⟩
    let XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ :=
      fun i ↦ Matrix.of fun k s ↦ (hcol i s).choose k
    have hXR_eq : ∀ i : Fin ℓ,
        Matrix.fromRows X_minus U_minus * XR i =
          Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (eig i • K) := by
      intro i
      ext r s
      have hs := congrFun (hcol i s).choose_spec r
      simpa [XR, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hs
    have hXR_inv : ∀ i : Fin ℓ, IsRightInverse X_minus (XR i) := by
      intro i
      have hi := hXR_eq i
      rw [Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at hi
      exact isRightInverse_iff.mpr hi.1
    have hXR_U : ∀ i : Fin ℓ, U_minus * XR i = eig i • K := by
      intro i
      have hi := hXR_eq i
      rw [Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at hi
      exact hi.2
    have hfull : X_minus.HasFullRowRank :=
      (hasFullRowRank_iff_exists_isRightInverse X_minus).mpr ⟨XR 0, hXR_inv 0⟩
    obtain ⟨⟨A, B⟩, hAB⟩ := hD
    have hAB_eq : X_plus = A * X_minus + B * U_minus := mem_dataConsistentSet_iff.mp hAB
    refine ⟨hfull, XR, hXR_inv, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hXplus_XR : X_plus * XR i = A + eig i • (B * K) := by
        rw [hAB_eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          isRightInverse_iff.mp (hXR_inv i), hXR_U i, Matrix.mul_one, Matrix.mul_smul]
      rw [hXplus_XR]
      exact hK (eig i) (heig_mem i) (A, B) hAB
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hXR_U j, hXR_U i,
        smul_smul, smul_smul, mul_comm (eig i) (eig j), sub_self]
  · rw [isInformativeForSync_iff_exists_gain_forall_isSynchronized hC]
    exact ⟨dataDrivenGain U_minus XR eig,
      fun AB hAB ↦ isSynchronized_dataDrivenGain hC heig hXR_inv hXR_schur hXR_compat hAB⟩

/-- Trajectory-specialized necessary and sufficient characterization of informativity for
synchronizability for data collected from a noiseless LTI trajectory
`IsTrajectoryOf A_true B_true u x`. -/
theorem isInformativeForSync_trajectory_iff
    {p n m T ℓ : ℕ} [NeZero ℓ]
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {eig : Fin ℓ → ℝ}
    (hC : IsInterconnectionTopology C μ)
    (heig : Set.range eig = spectrum ℝ C \ {μ})
    (h_traj : IsTrajectoryOf A_true B_true u x) :
    IsInformativeForSync (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x) C μ ↔
      (priorStateMatrix x).HasFullRowRank ∧
        ∃ XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ,
          (∀ i : Fin ℓ, IsRightInverse (priorStateMatrix x) (XR i)) ∧
          (∀ i : Fin ℓ, (nextStateMatrix x * XR i).IsSchurStable) ∧
          (∀ i j : Fin ℓ, inputDataMatrix u * (eig i • XR j - eig j • XR i) = 0) :=
  isInformativeForSync_iff hC heig h_traj.nonempty_dataConsistentSet

/-- Trajectory-specialized synchronizing feedback design: for data collected from
`IsTrajectoryOf A_true B_true u x`, the data-driven gain `dataDrivenGain (inputDataMatrix u) XR eig`
synchronizes the true homogeneous network $(A_{\mathrm{true}}, B_{\mathrm{true}}, C)$. -/
theorem isSynchronized_true_dataDrivenGain
    {p n m T ℓ : ℕ} [NeZero ℓ]
    {A_true : Matrix (Fin n) (Fin n) ℝ} {B_true : Matrix (Fin n) (Fin m) ℝ}
    {u : Fin T → Fin m → ℝ} {x : Fin (T + 1) → Fin n → ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {eig : Fin ℓ → ℝ}
    {XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ}
    (hC : IsInterconnectionTopology C μ)
    (heig : Set.range eig = spectrum ℝ C \ {μ})
    (h_traj : IsTrajectoryOf A_true B_true u x)
    (hXR_inv : ∀ i : Fin ℓ, IsRightInverse (priorStateMatrix x) (XR i))
    (hXR_schur : ∀ i : Fin ℓ, (nextStateMatrix x * XR i).IsSchurStable)
    (hXR_compat : ∀ i j : Fin ℓ, inputDataMatrix u * (eig i • XR j - eig j • XR i) = 0) :
    IsSynchronized A_true B_true C (dataDrivenGain (inputDataMatrix u) XR eig) :=
  isSynchronized_dataDrivenGain hC heig hXR_inv hXR_schur hXR_compat h_traj.mem_dataConsistentSet

/-! ### Non-Identifiable Multi-Agent Benchmark Instantiation -/

/-- Non-vacuity benchmark: there exist a $3$-agent complete-graph Laplacian topology, an
open-loop-unstable $2$-state, $2$-input true system $(A_{\mathrm{true}}, B_{\mathrm{true}})$, and a
length-$2$ noiseless trajectory $(u, x)$ such that $(A_{\mathrm{true}}, B_{\mathrm{true}})$ is
**not** uniquely identifiable from data ($\Sigma_{\mathcal{D}}$ is not a subsingleton), yet the data
are informative for synchronizability and `dataDrivenGain` synchronizes the true network. -/
theorem exists_nonIdentifiable_informativeForSync :
    ∃ (A_true : Matrix (Fin 2) (Fin 2) ℝ) (B_true : Matrix (Fin 2) (Fin 2) ℝ)
      (u : Fin 2 → Fin 2 → ℝ) (x : Fin 3 → Fin 2 → ℝ)
      (XR : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
      let C := completeGraphLaplacian 3
      let eig : Fin 1 → ℝ := fun _ ↦ 3
      IsInterconnectionTopology C 0 ∧
      ¬ A_true.IsSchurStable ∧
      IsTrajectoryOf A_true B_true u x ∧
      ¬ (dataConsistentSet (inputDataMatrix u) (priorStateMatrix x)
          (nextStateMatrix x)).Subsingleton ∧
      IsInformativeForSync (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x) C 0 ∧
      IsSynchronized A_true B_true C (dataDrivenGain (inputDataMatrix u) XR eig) := by
  let A_true : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B_true : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : Fin 3 → Fin 2 → ℝ := fun k i ↦
    match k, i with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 0
    | 2, 1 => 0
  let u : Fin 2 → Fin 2 → ℝ := fun k i ↦
    match k, i with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => -1
  let C : Matrix (Fin 3) (Fin 3) ℝ := completeGraphLaplacian 3
  let eig : Fin 1 → ℝ := fun _ ↦ 3
  let XR : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hC : IsInterconnectionTopology C 0 :=
    isInterconnectionTopology_completeGraphLaplacian (by decide)
  have hA_not_schur : ¬ A_true.IsSchurStable := by
    intro hA
    have hmem : (1 : ℂ) ∈ spectrum ℂ (A_true.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
      simp [A_true, Matrix.charpoly_one, Polynomial.IsRoot.def]
    have hlt := isSchurStable_iff_spectrum.mp hA 1 hmem
    norm_num at hlt
  have h_traj : IsTrajectoryOf A_true B_true u x := by
    rw [isTrajectoryOf_iff]
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [A_true, B_true, u, x]
  have hX_minus_eq : priorStateMatrix x = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [x]
  have hnot_sub :
      ¬ (dataConsistentSet (inputDataMatrix u) (priorStateMatrix x)
          (nextStateMatrix x)).Subsingleton := by
    rw [subsingleton_dataConsistentSet_iff (by decide) h_traj.nonempty_dataConsistentSet,
      hasFullRowRank_iff_rank_eq_card]
    have hle : (Matrix.fromRows (priorStateMatrix x) (inputDataMatrix u)).rank ≤
        Fintype.card (Fin 2) :=
      Matrix.rank_le_card_width _
    have hcard_col : Fintype.card (Fin 2) = 2 := by decide
    have hcard_row : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    omega
  have hC_charpoly : C.charpoly = X * (X - Polynomial.C 3) ^ 2 := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp [C, Matrix.scalar_apply]
    ring
  have heig : Set.range eig = spectrum ℝ C \ {0} := by
    ext r
    simp only [eig, Set.range_const, Set.mem_singleton_iff, Set.mem_sdiff,
      Matrix.mem_spectrum_iff_isRoot_charpoly, hC_charpoly, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero]
    aesop
  have hXR_inv : ∀ i : Fin 1, IsRightInverse (priorStateMatrix x) (XR i) := by
    intro i
    rw [isRightInverse_iff, hX_minus_eq]
    simp [XR]
  have hXR_schur : ∀ i : Fin 1, (nextStateMatrix x * XR i).IsSchurStable := by
    intro i
    have htri : (nextStateMatrix x * XR i)ᵀ.IsUpperTriangular := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [XR, x]
    have hchar : (nextStateMatrix x * XR i).charpoly = X ^ 2 := by
      rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ htri,
        Fin.prod_univ_two]
      simp [XR, x, sq]
    rw [isSchurStable_iff_spectrum]
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar] at hz
    simp only [Polynomial.IsRoot.def, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff] at hz
    subst hz
    simp
  have hXR_compat : ∀ i j : Fin 1, inputDataMatrix u * (eig i • XR j - eig j • XR i) = 0 := by
    intro i j
    fin_cases i; fin_cases j
    simp
  have hInf :
      IsInformativeForSync (inputDataMatrix u) (priorStateMatrix x) (nextStateMatrix x) C 0 := by
    rw [isInformativeForSync_trajectory_iff hC heig h_traj]
    refine ⟨?_, XR, hXR_inv, hXR_schur, hXR_compat⟩
    rw [hX_minus_eq, hasFullRowRank_iff_exists_isRightInverse]
    exact ⟨1, isRightInverse_iff.mpr (Matrix.mul_one 1)⟩
  refine ⟨A_true, B_true, u, x, XR, hC, hA_not_schur, h_traj, hnot_sub, hInf,
    isSynchronized_true_dataDrivenGain hC heig h_traj hXR_inv hXR_schur hXR_compat⟩

end Papers.arxiv_2512_06136
