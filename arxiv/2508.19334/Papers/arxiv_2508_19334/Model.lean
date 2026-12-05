module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spin-1/2 Heisenberg Chain with Edge Impurity, Phase Diagram, and Bound-Mode Scale

Formalizes the finite-$N$ isotropic spin-$1/2$ Heisenberg chain with a single edge-coupled
quantum impurity of exchange strength $J$, its exact $U(1)$ magnetization symmetry, the
Bethe-ansatz impurity parameter $d(J/g)$, the classification into four boundary phases
(Kondo, antiferromagnetic bound-mode, ferromagnetic bound-mode, and local-moment), and the
bound-mode energy gap $E_\gamma$.

## Main declarations

* `Papers.arxiv_2508_19334.SpinConfig`, `Papers.arxiv_2508_19334.SpinOp`: configuration basis
  and operator algebra on $(\mathbb{C}^2)^{\otimes (N+1)}$ (`dim = 2^{N+1}`).
* `Papers.arxiv_2508_19334.pauliX`, `Papers.arxiv_2508_19334.pauliY`,
  `Papers.arxiv_2508_19334.pauliZ`, `Papers.arxiv_2508_19334.siteOp`: single-site Pauli
  matrices and embedded local operators at site $j \in \{0, \dots, N\}$.
* `Papers.arxiv_2508_19334.heisenbergBond`, `Papers.arxiv_2508_19334.impurityChainHamiltonian`,
  `Papers.arxiv_2508_19334.totalSz`: nearest-neighbor exchange, impurity Heisenberg Hamiltonian,
  and total magnetization operator.
* `Papers.arxiv_2508_19334.impurityChainHamiltonian_conjTranspose`,
  `Papers.arxiv_2508_19334.impurityChainHamiltonian_comm_totalSz`: Hermiticity for real
  couplings and $S^z$ conservation.
* `Papers.arxiv_2508_19334.impurityParam`, `Papers.arxiv_2508_19334.impurityGamma`,
  `Papers.arxiv_2508_19334.ImpurityPhase`, `Papers.arxiv_2508_19334.boundModeGap`: impurity
  rapidity parameter, four-phase classification, and bound-mode activation scale $E_\gamma$.

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eq. `\eqref{H}` (lines 162–165): `impurityChainHamiltonian` ($H = g \sum_{j=1}^{N-1}
    \vec{\sigma}_j \cdot \vec{\sigma}_{j+1} + J \vec{\sigma}_1 \cdot \vec{\sigma}_0$).
  - Line 289 & Fig. `\ref{fig:PD1}` (lines 209–218): `impurityParam`, `impurityGamma`,
    `ImpurityPhase`, and phase equivalences across $J/g$ and $\gamma$.
  - Eq. `\eqref{Egamma}` (line 307): `boundModeGap` ($E_\gamma = 2\pi g / |\sin(\pi\gamma)|$).

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2508_19334

/-! ### Spin-1/2 Chain Hilbert Space and Pauli Operators -/

/-- Basis configurations for a spin-$1/2$ chain with $N$ bulk sites ($1, \dots, N$) and one
boundary impurity site ($0$), spanning a Hilbert space of dimension $2^{N+1}$. -/
abbrev SpinConfig (N : ℕ) : Type := Fin (N + 1) → Fin 2

/-- Linear operators on the $(N+1)$-site spin-$1/2$ Hilbert space
$(\mathbb{C}^2)^{\otimes (N+1)}$. -/
abbrev SpinOp (N : ℕ) : Type := Matrix (SpinConfig N) (SpinConfig N) ℂ

/-- Cardinality of the spin configuration basis is $2^{N+1}$. -/
theorem card_spinConfig (N : ℕ) : Fintype.card (SpinConfig N) = 2 ^ (N + 1) := by
  simp [SpinConfig]

/-- Single-site Pauli matrix $\sigma^x$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 0

/-- Single-site Pauli matrix $\sigma^y$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => 0
  | 0, 1 => -Complex.I
  | 1, 0 => Complex.I
  | 1, 1 => 0

/-- Single-site Pauli matrix $\sigma^z$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => -1

/-- Single-site operator $A_j$ acting as $A$ on site $j \in \{0, \dots, N\}$ and as the identity
on all other sites. -/
noncomputable def siteOp {N : ℕ} (j : Fin (N + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) : SpinOp N :=
  fun s t ↦ ∏ k : Fin (N + 1), if k = j then A (s k) (t k) else if s k = t k then 1 else 0

theorem siteOp_def {N : ℕ} (j : Fin (N + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) (s t : SpinConfig N) :
    siteOp j A s t =
      ∏ k : Fin (N + 1), if k = j then A (s k) (t k) else if s k = t k then 1 else 0 := by
  unfold siteOp; exact (zero_add _).symm.trans (zero_add _)

/-- Local Pauli operator $\sigma_j^x$ at site $j$. -/
noncomputable def sitePauliX {N : ℕ} (j : Fin (N + 1)) : SpinOp N := siteOp j pauliX

theorem sitePauliX_def {N : ℕ} (j : Fin (N + 1)) : sitePauliX j = siteOp j pauliX := by
  unfold sitePauliX; exact (zero_add _).symm.trans (zero_add _)

/-- Local Pauli operator $\sigma_j^y$ at site $j$. -/
noncomputable def sitePauliY {N : ℕ} (j : Fin (N + 1)) : SpinOp N := siteOp j pauliY

theorem sitePauliY_def {N : ℕ} (j : Fin (N + 1)) : sitePauliY j = siteOp j pauliY := by
  unfold sitePauliY; exact (zero_add _).symm.trans (zero_add _)

/-- Local Pauli operator $\sigma_j^z$ at site $j$. -/
noncomputable def sitePauliZ {N : ℕ} (j : Fin (N + 1)) : SpinOp N := siteOp j pauliZ

theorem sitePauliZ_def {N : ℕ} (j : Fin (N + 1)) : sitePauliZ j = siteOp j pauliZ := by
  unfold sitePauliZ; exact (zero_add _).symm.trans (zero_add _)

theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliY_conjTranspose : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, pauliY, Complex.I_mul_I]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

theorem pauliY_mul_pauliX : pauliY * pauliX = -Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX, pauliY, pauliZ]

private lemma siteOp_apply_of_ne {N : ℕ} (j : Fin (N + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : SpinConfig N) (h : ∃ k ≠ j, s k ≠ t k) : siteOp j A s t = 0 := by
  obtain ⟨k, hkj, hsk⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp [hkj, hsk]

private lemma siteOp_apply_of_eq {N : ℕ} (j : Fin (N + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : SpinConfig N) (h : ∀ k ≠ j, s k = t k) : siteOp j A s t = A (s j) (t j) := by
  rw [siteOp, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj, h k hkj]
  · simp

@[simp]
theorem siteOp_smul {N : ℕ} (j : Fin (N + 1)) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (c • A) = c • siteOp j A := by
  ext s t
  simp only [siteOp, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  simp [hkj]

@[simp]
theorem siteOp_one {N : ℕ} (j : Fin (N + 1)) : siteOp j 1 = 1 := by
  classical
  ext s t
  simp only [Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    rw [siteOp_apply_of_eq _ _ _ _ (fun _ _ ↦ rfl)]
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
    by_cases hkj : k = j
    · subst hkj
      by_cases hrest : ∀ i ≠ k, s i = t i
      · rw [siteOp_apply_of_eq _ _ _ _ hrest]
        simp [hst, hk]
      · push Not at hrest
        rw [siteOp_apply_of_ne _ _ _ _ hrest]
        split_ifs
        rfl
    · rw [siteOp_apply_of_ne _ _ _ _ ⟨k, hkj, hk⟩]
      split_ifs
      rfl

theorem siteOp_conjTranspose {N : ℕ} (j : Fin (N + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp j A)ᴴ = siteOp j Aᴴ := by
  classical
  ext s t
  simp only [Matrix.conjTranspose_apply, siteOp, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp_all

theorem siteOp_mul_siteOp {N : ℕ} (j : Fin (N + 1)) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j A * siteOp j B = siteOp j (A * B) := by
  classical
  ext s t
  simp only [Matrix.mul_apply]
  by_cases hrest : ∀ k ≠ j, s k = t k
  · rw [siteOp_apply_of_eq j (A * B) s t hrest, Matrix.mul_apply]
    have hsub : (∑ u : SpinConfig N, siteOp j A s u * siteOp j B u t) =
        ∑ u ∈ Finset.univ.image (fun x : Fin 2 ↦ Function.update s j x),
          siteOp j A s u * siteOp j B u t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      have hne : ¬ ∀ k ≠ j, u k = s k := by
        intro hall
        apply hu
        refine Finset.mem_image.mpr ⟨u j, Finset.mem_univ _, ?_⟩
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, hall k hkj]
      push Not at hne
      obtain ⟨k, hkj, huk⟩ := hne
      rw [siteOp_apply_of_ne j A s u ⟨k, hkj, Ne.symm huk⟩, zero_mul]
    rw [hsub, Finset.sum_image]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [siteOp_apply_of_eq j A s (Function.update s j x) (fun k hkj ↦ by simp [hkj]),
        siteOp_apply_of_eq j B (Function.update s j x) t (fun k hkj ↦ by simp [hkj, hrest k hkj])]
      simp
    · intro x _ y _ hxy
      have := congrFun hxy j
      simpa using this
  · rw [siteOp_apply_of_ne j (A * B) s t (by push Not at hrest; exact hrest)]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hus : ∀ k ≠ j, s k = u k
    · have hut : ∃ k ≠ j, u k ≠ t k := by
        push Not at hrest
        obtain ⟨k, hkj, hsk⟩ := hrest
        exact ⟨k, hkj, fun h ↦ hsk ((hus k hkj).trans h)⟩
      rw [siteOp_apply_of_ne j B u t hut, mul_zero]
    · push Not at hus
      rw [siteOp_apply_of_ne j A s u hus, zero_mul]

private lemma siteOp_mul_siteOp_of_ne_apply {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (s t : SpinConfig N) :
    (siteOp i A * siteOp j B) s t =
      A (s i) (t i) * B (s j) (t j) *
        (if ∀ k : Fin (N + 1), k ≠ i → k ≠ j → s k = t k then 1 else 0) := by
  classical
  simp only [Matrix.mul_apply]
  by_cases hrest : ∀ k : Fin (N + 1), k ≠ i → k ≠ j → s k = t k
  · split_ifs
    rw [mul_one, Finset.sum_eq_single (Function.update s i (t i))]
    · rw [siteOp_apply_of_eq i A s (Function.update s i (t i)) (fun k hki ↦ by simp [hki]),
        siteOp_apply_of_eq j B (Function.update s i (t i)) t]
      · simp [hij.symm]
      · intro k hkj
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, hrest k hki hkj]
    · intro u _ hui
      by_cases hus : ∀ k ≠ i, s k = u k
      · have huit : u i ≠ t i := by
          intro heq
          apply hui
          ext k
          by_cases hki : k = i
          · subst hki; simp [heq]
          · simp [hki, hus k hki]
        rw [siteOp_apply_of_ne j B u t ⟨i, hij, huit⟩, mul_zero]
      · push Not at hus
        rw [siteOp_apply_of_ne i A s u hus, zero_mul]
    · simp
  · split_ifs
    rw [mul_zero]
    push Not at hrest
    obtain ⟨k, hki, hkj, hsk⟩ := hrest
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hsu : s k = u k
    · rw [siteOp_apply_of_ne j B u t ⟨k, hkj, hsu ▸ hsk⟩, mul_zero]
    · rw [siteOp_apply_of_ne i A s u ⟨k, hki, hsu⟩, zero_mul]

theorem siteOp_comm_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i A * siteOp j B = siteOp j B * siteOp i A := by
  ext s t
  rw [siteOp_mul_siteOp_of_ne_apply hij A B s t, siteOp_mul_siteOp_of_ne_apply hij.symm B A s t]
  have hiff : (∀ k : Fin (N + 1), k ≠ i → k ≠ j → s k = t k) ↔
      (∀ k : Fin (N + 1), k ≠ j → k ≠ i → s k = t k) :=
    ⟨fun h k hkj hki ↦ h k hki hkj, fun h k hki hkj ↦ h k hkj hki⟩
  simp only [hiff]
  ring

/-! ### Heisenberg Bond, Impurity Chain Hamiltonian, and Total Magnetization -/

/-- Isotropic Heisenberg spin-spin interaction $\vec{\sigma}_i \cdot \vec{\sigma}_j =
\sigma_i^x \sigma_j^x + \sigma_i^y \sigma_j^y + \sigma_i^z \sigma_j^z$. -/
noncomputable def heisenbergBond {N : ℕ} (i j : Fin (N + 1)) : SpinOp N :=
  sitePauliX i * sitePauliX j + sitePauliY i * sitePauliY j + sitePauliZ i * sitePauliZ j

theorem heisenbergBond_symm {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    heisenbergBond i j = heisenbergBond j i := by
  simp only [heisenbergBond, sitePauliX, sitePauliY, sitePauliZ]
  rw [siteOp_comm_of_ne hij pauliX pauliX, siteOp_comm_of_ne hij pauliY pauliY,
    siteOp_comm_of_ne hij pauliZ pauliZ]

theorem heisenbergBond_conjTranspose {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    (heisenbergBond i j)ᴴ = heisenbergBond i j := by
  simp only [heisenbergBond, sitePauliX, sitePauliY, sitePauliZ, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, siteOp_conjTranspose, pauliX_conjTranspose, pauliY_conjTranspose,
    pauliZ_conjTranspose]
  rw [siteOp_comm_of_ne hij pauliX pauliX, siteOp_comm_of_ne hij pauliY pauliY,
    siteOp_comm_of_ne hij pauliZ pauliZ]

/-- Open isotropic spin-$1/2$ Heisenberg Hamiltonian with $N$ bulk sites ($1, \dots, N$) and one
edge impurity at site $0$ coupled with strength $J$:
$H = g \sum_{j=1}^{N-1} \vec{\sigma}_j \cdot \vec{\sigma}_{j+1}
  + J \vec{\sigma}_1 \cdot \vec{\sigma}_0$
(when $N \ge 1$; for $N = 0$ there is no bulk chain and $H = 0$). -/
noncomputable def impurityChainHamiltonian (N : ℕ) (g J : ℝ) : SpinOp N :=
  if hN : 1 ≤ N then
    (g : ℂ) • (∑ j ∈ (Finset.Icc 1 (N - 1)).attach,
      heisenbergBond
        ⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩
        ⟨j.1 + 1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩) +
    (J : ℂ) • heisenbergBond ⟨1, by omega⟩ ⟨0, by omega⟩
  else 0

/-- Hermiticity of the impurity Heisenberg Hamiltonian for real couplings $g, J \in \mathbb{R}$. -/
theorem impurityChainHamiltonian_conjTranspose (N : ℕ) (g J : ℝ) :
    (impurityChainHamiltonian N g J)ᴴ = impurityChainHamiltonian N g J := by
  unfold impurityChainHamiltonian
  split_ifs with hN
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact heisenbergBond_conjTranspose (by simp [Fin.ext_iff])
    · congr 1
      exact heisenbergBond_conjTranspose (by simp [Fin.ext_iff])
  · simp

/-- Total $z$-axis magnetization operator $S^z = \frac{1}{2} \sum_{j=0}^N \sigma_j^z$. -/
noncomputable def totalSz (N : ℕ) : SpinOp N :=
  ((1 / 2 : ℂ)) • ∑ j : Fin (N + 1), sitePauliZ j

private lemma heisenbergBond_comm_sz_sum {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    heisenbergBond i j * (sitePauliZ i + sitePauliZ j) =
      (sitePauliZ i + sitePauliZ j) * heisenbergBond i j := by
  simp only [heisenbergBond, sitePauliX, sitePauliY, sitePauliZ, add_mul, mul_add]
  have h1 : siteOp i pauliX * siteOp j pauliX * siteOp i pauliZ =
      (-Complex.I) • (siteOp i pauliY * siteOp j pauliX) := by
    calc siteOp i pauliX * siteOp j pauliX * siteOp i pauliZ
      _ = siteOp i pauliX * (siteOp j pauliX * siteOp i pauliZ) := mul_assoc _ _ _
      _ = siteOp i pauliX * (siteOp i pauliZ * siteOp j pauliX) := by
          rw [siteOp_comm_of_ne hij.symm]
      _ = (siteOp i pauliX * siteOp i pauliZ) * siteOp j pauliX := (mul_assoc _ _ _).symm
      _ = siteOp i (pauliX * pauliZ) * siteOp j pauliX := by rw [siteOp_mul_siteOp]
      _ = (-Complex.I) • (siteOp i pauliY * siteOp j pauliX) := by
          rw [pauliX_mul_pauliZ, siteOp_smul, Matrix.smul_mul]
  have h2 : siteOp i pauliX * siteOp j pauliX * siteOp j pauliZ =
      (-Complex.I) • (siteOp i pauliX * siteOp j pauliY) := by
    rw [mul_assoc, siteOp_mul_siteOp, pauliX_mul_pauliZ, siteOp_smul, Matrix.mul_smul]
  have h3 : siteOp i pauliY * siteOp j pauliY * siteOp i pauliZ =
      Complex.I • (siteOp i pauliX * siteOp j pauliY) := by
    calc siteOp i pauliY * siteOp j pauliY * siteOp i pauliZ
      _ = siteOp i pauliY * (siteOp j pauliY * siteOp i pauliZ) := mul_assoc _ _ _
      _ = siteOp i pauliY * (siteOp i pauliZ * siteOp j pauliY) := by
          rw [siteOp_comm_of_ne hij.symm]
      _ = (siteOp i pauliY * siteOp i pauliZ) * siteOp j pauliY := (mul_assoc _ _ _).symm
      _ = siteOp i (pauliY * pauliZ) * siteOp j pauliY := by rw [siteOp_mul_siteOp]
      _ = Complex.I • (siteOp i pauliX * siteOp j pauliY) := by
          rw [pauliY_mul_pauliZ, siteOp_smul, Matrix.smul_mul]
  have h4 : siteOp i pauliY * siteOp j pauliY * siteOp j pauliZ =
      Complex.I • (siteOp i pauliY * siteOp j pauliX) := by
    rw [mul_assoc, siteOp_mul_siteOp, pauliY_mul_pauliZ, siteOp_smul, Matrix.mul_smul]
  have h5 : siteOp i pauliZ * siteOp j pauliZ * siteOp i pauliZ =
      siteOp i pauliZ * (siteOp i pauliZ * siteOp j pauliZ) := by
    calc siteOp i pauliZ * siteOp j pauliZ * siteOp i pauliZ
      _ = siteOp i pauliZ * (siteOp j pauliZ * siteOp i pauliZ) := mul_assoc _ _ _
      _ = siteOp i pauliZ * (siteOp i pauliZ * siteOp j pauliZ) := by
          rw [siteOp_comm_of_ne hij.symm]
  have h6 : siteOp i pauliZ * siteOp j pauliZ * siteOp j pauliZ =
      siteOp j pauliZ * (siteOp i pauliZ * siteOp j pauliZ) := by
    calc siteOp i pauliZ * siteOp j pauliZ * siteOp j pauliZ
      _ = (siteOp i pauliZ * siteOp j pauliZ) * siteOp j pauliZ := rfl
      _ = (siteOp j pauliZ * siteOp i pauliZ) * siteOp j pauliZ := by
          rw [siteOp_comm_of_ne hij]
      _ = siteOp j pauliZ * (siteOp i pauliZ * siteOp j pauliZ) := mul_assoc _ _ _
  have g1 : siteOp i pauliZ * (siteOp i pauliX * siteOp j pauliX) =
      Complex.I • (siteOp i pauliY * siteOp j pauliX) := by
    rw [← mul_assoc, siteOp_mul_siteOp, pauliZ_mul_pauliX, siteOp_smul, Matrix.smul_mul]
  have g2 : siteOp j pauliZ * (siteOp i pauliX * siteOp j pauliX) =
      Complex.I • (siteOp i pauliX * siteOp j pauliY) := by
    calc siteOp j pauliZ * (siteOp i pauliX * siteOp j pauliX)
      _ = (siteOp j pauliZ * siteOp i pauliX) * siteOp j pauliX := (mul_assoc _ _ _).symm
      _ = (siteOp i pauliX * siteOp j pauliZ) * siteOp j pauliX := by
          rw [siteOp_comm_of_ne hij.symm]
      _ = siteOp i pauliX * (siteOp j pauliZ * siteOp j pauliX) := mul_assoc _ _ _
      _ = Complex.I • (siteOp i pauliX * siteOp j pauliY) := by
          rw [siteOp_mul_siteOp, pauliZ_mul_pauliX, siteOp_smul, Matrix.mul_smul]
  have g3 : siteOp i pauliZ * (siteOp i pauliY * siteOp j pauliY) =
      (-Complex.I) • (siteOp i pauliX * siteOp j pauliY) := by
    rw [← mul_assoc, siteOp_mul_siteOp, pauliZ_mul_pauliY, siteOp_smul, Matrix.smul_mul]
  have g4 : siteOp j pauliZ * (siteOp i pauliY * siteOp j pauliY) =
      (-Complex.I) • (siteOp i pauliY * siteOp j pauliX) := by
    calc siteOp j pauliZ * (siteOp i pauliY * siteOp j pauliY)
      _ = (siteOp j pauliZ * siteOp i pauliY) * siteOp j pauliY := (mul_assoc _ _ _).symm
      _ = (siteOp i pauliY * siteOp j pauliZ) * siteOp j pauliY := by
          rw [siteOp_comm_of_ne hij.symm]
      _ = siteOp i pauliY * (siteOp j pauliZ * siteOp j pauliY) := mul_assoc _ _ _
      _ = (-Complex.I) • (siteOp i pauliY * siteOp j pauliX) := by
          rw [siteOp_mul_siteOp, pauliZ_mul_pauliY, siteOp_smul, Matrix.mul_smul]
  rw [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4]
  abel

private lemma heisenbergBond_comm_sz_other {N : ℕ} {i j k : Fin (N + 1)}
    (hki : k ≠ i) (hkj : k ≠ j) :
    heisenbergBond i j * sitePauliZ k = sitePauliZ k * heisenbergBond i j := by
  simp only [heisenbergBond, sitePauliX, sitePauliY, sitePauliZ, add_mul, mul_add]
  congr 1
  · congr 1
    · calc siteOp i pauliX * siteOp j pauliX * siteOp k pauliZ
        _ = siteOp i pauliX * (siteOp j pauliX * siteOp k pauliZ) := mul_assoc _ _ _
        _ = siteOp i pauliX * (siteOp k pauliZ * siteOp j pauliX) := by
            rw [siteOp_comm_of_ne hkj.symm]
        _ = (siteOp i pauliX * siteOp k pauliZ) * siteOp j pauliX := (mul_assoc _ _ _).symm
        _ = (siteOp k pauliZ * siteOp i pauliX) * siteOp j pauliX := by
            rw [siteOp_comm_of_ne hki.symm]
        _ = siteOp k pauliZ * (siteOp i pauliX * siteOp j pauliX) := mul_assoc _ _ _
    · calc siteOp i pauliY * siteOp j pauliY * siteOp k pauliZ
        _ = siteOp i pauliY * (siteOp j pauliY * siteOp k pauliZ) := mul_assoc _ _ _
        _ = siteOp i pauliY * (siteOp k pauliZ * siteOp j pauliY) := by
            rw [siteOp_comm_of_ne hkj.symm]
        _ = (siteOp i pauliY * siteOp k pauliZ) * siteOp j pauliY := (mul_assoc _ _ _).symm
        _ = (siteOp k pauliZ * siteOp i pauliY) * siteOp j pauliY := by
            rw [siteOp_comm_of_ne hki.symm]
        _ = siteOp k pauliZ * (siteOp i pauliY * siteOp j pauliY) := mul_assoc _ _ _
  · calc siteOp i pauliZ * siteOp j pauliZ * siteOp k pauliZ
      _ = siteOp i pauliZ * (siteOp j pauliZ * siteOp k pauliZ) := mul_assoc _ _ _
      _ = siteOp i pauliZ * (siteOp k pauliZ * siteOp j pauliZ) := by
          rw [siteOp_comm_of_ne hkj.symm]
      _ = (siteOp i pauliZ * siteOp k pauliZ) * siteOp j pauliZ := (mul_assoc _ _ _).symm
      _ = (siteOp k pauliZ * siteOp i pauliZ) * siteOp j pauliZ := by
          rw [siteOp_comm_of_ne hki.symm]
      _ = siteOp k pauliZ * (siteOp i pauliZ * siteOp j pauliZ) := mul_assoc _ _ _

theorem heisenbergBond_comm_totalSz {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    heisenbergBond i j * totalSz N = totalSz N * heisenbergBond i j := by
  classical
  simp only [totalSz, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hsplit : (∑ k : Fin (N + 1), sitePauliZ k) =
      (sitePauliZ i + sitePauliZ j) +
        ∑ k ∈ (Finset.univ.erase i).erase j, sitePauliZ k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    abel
  rw [hsplit, mul_add, add_mul, heisenbergBond_comm_sz_sum hij, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
  exact heisenbergBond_comm_sz_other hki hkj

/-- Total magnetization $S^z$ commutes with the impurity Heisenberg Hamiltonian for all couplings
$(N, g, J)$, partitioning the Hilbert space into invariant $S^z$ sectors. -/
theorem impurityChainHamiltonian_comm_totalSz (N : ℕ) (g J : ℝ) :
    impurityChainHamiltonian N g J * totalSz N = totalSz N * impurityChainHamiltonian N g J := by
  unfold impurityChainHamiltonian
  split_ifs with hN
  · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact heisenbergBond_comm_totalSz (by simp [Fin.ext_iff])
    · exact heisenbergBond_comm_totalSz (by simp [Fin.ext_iff])
  · simp

/-! ### Impurity Parameter, Four Boundary Phases, and Bound-Mode Gap -/

/-- Bethe-ansatz impurity rapidity parameter $d(u) = \sqrt{1/u - 1} \in \mathbb{R}_{\ge 0} \cup
i \mathbb{R}_{> 0}$ expressed in terms of the dimensionless coupling ratio $u = J / g$. -/
noncomputable def impurityParam (u : ℝ) : ℂ :=
  if 0 < u ∧ u ≤ 1 then (Real.sqrt (1 / u - 1) : ℂ)
  else Complex.I * (Real.sqrt (1 - 1 / u) : ℂ)

theorem impurityParam_def (u : ℝ) :
    impurityParam u =
      if 0 < u ∧ u ≤ 1 then (Real.sqrt (1 / u - 1) : ℂ)
      else Complex.I * (Real.sqrt (1 - 1 / u) : ℂ) := by
  unfold impurityParam; exact (zero_add _).symm.trans (zero_add _)

/-- Imaginary impurity parameter $\gamma(u) = \sqrt{1 - 1/u} > 0$ when $d(u) = i \gamma(u)$
(i.e. $u < 0$ or $u > 1$). -/
noncomputable def impurityGamma (u : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / u)

theorem impurityGamma_def (u : ℝ) :
    impurityGamma u = Real.sqrt (1 - 1 / u) := by
  unfold impurityGamma; exact (zero_add _).symm.trans (zero_add _)

/-- Fundamental relation $d(u)^2 = 1/u - 1 = g/J - 1$ for every nonzero coupling ratio $u \ne 0$. -/
theorem impurityParam_sq {u : ℝ} (hu : u ≠ 0) :
    (impurityParam u) ^ 2 = ((1 / u - 1 : ℝ) : ℂ) := by
  unfold impurityParam
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt]
    have h1 : 1 ≤ 1 / u := (one_le_div h.1).mpr h.2
    linarith
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt]
    · push_cast; ring
    · push Not at h
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · have : 1 / u < 0 := div_neg_of_pos_of_neg zero_lt_one hneg
        linarith
      · have hgt : 1 < u := h hpos
        have : 1 / u < 1 := (div_lt_one hpos).mpr hgt
        linarith

theorem impurityParam_eq_I_mul_gamma {u : ℝ} (hu : u < 0 ∨ 1 < u) :
    impurityParam u = Complex.I * (impurityGamma u : ℂ) := by
  unfold impurityParam impurityGamma
  split_ifs with h
  · exfalso
    rcases hu with hneg | hgt <;> linarith [h.1, h.2]
  · rfl

theorem impurityGamma_pos {u : ℝ} (hu : u < 0 ∨ 1 < u) : 0 < impurityGamma u := by
  unfold impurityGamma
  refine Real.sqrt_pos.mpr ?_
  rcases hu with hneg | hgt
  · have : 1 / u < 0 := div_neg_of_pos_of_neg zero_lt_one hneg
    linarith
  · have : 1 / u < 1 := (div_lt_one (by linarith)).mpr hgt
    linarith

/-- The four boundary phases of the edge-coupled Heisenberg chain:
- `kondo`: Kondo screening phase ($0 < J/g < 4/3$, $d \in \mathbb{R}_{\ge 0} \cup i(0, 1/2)$),
- `abm`: antiferromagnetic bound-mode phase ($J/g > 4/3$, $d = i\gamma$ with $1/2 < \gamma < 1$),
- `fbm`: ferromagnetic bound-mode phase ($J/g < -4/5$, $d = i\gamma$ with $1 < \gamma < 3/2$),
- `localMoment`: unscreened local-moment phase ($-4/5 < J/g < 0$, $d = i\gamma$, $\gamma > 3/2$). -/
inductive ImpurityPhase : Type
  | kondo
  | abm
  | fbm
  | localMoment
  deriving DecidableEq, Repr

/-- Phase assignment as a function of the dimensionless coupling ratio $u = J / g$
(excluding the zero-coupling and critical transition points $u \in \{0, 4/3, -4/5\}$). -/
noncomputable def classifyPhase (u : ℝ) : ImpurityPhase :=
  if 0 < u ∧ u < 4 / 3 then .kondo
  else if 4 / 3 < u then .abm
  else if u < -4 / 5 then .fbm
  else .localMoment

/-- Equivalence between the Kondo imaginary-parameter regime $1 < u < 4/3$ and
$0 < \gamma(u) < 1/2$. -/
theorem kondo_imag_gamma_iff {u : ℝ} (hu : 1 < u) :
    u < 4 / 3 ↔ 0 < impurityGamma u ∧ impurityGamma u < 1 / 2 := by
  have hpos : 0 < impurityGamma u := impurityGamma_pos (Or.inr hu)
  constructor
  · intro hlt
    refine ⟨hpos, ?_⟩
    unfold impurityGamma
    rw [Real.sqrt_lt' (by norm_num)]
    have : 3 / 4 < 1 / u := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    linarith
  · intro ⟨_, hlt⟩
    unfold impurityGamma at hlt
    rw [Real.sqrt_lt' (by norm_num)] at hlt
    have : 3 / 4 < 1 / u := by linarith
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at this
    linarith

/-- Equivalence between the antiferromagnetic bound-mode (ABM) phase $u > 4/3$ and
$1/2 < \gamma(u) < 1$ on the imaginary-parameter regime $u > 1$. -/
theorem abm_gamma_iff {u : ℝ} (hu : 1 < u) :
    4 / 3 < u ↔ 1 / 2 < impurityGamma u ∧ impurityGamma u < 1 := by
  have hu0 : 0 < u := by linarith
  constructor
  · intro hgt
    unfold impurityGamma
    refine ⟨?_, ?_⟩
    · rw [Real.lt_sqrt (by norm_num)]
      have : 1 / u < 3 / 4 := by
        rw [div_lt_div_iff₀ hu0 (by norm_num)]
        linarith
      linarith
    · rw [Real.sqrt_lt' (by norm_num)]
      have : 0 < 1 / u := div_pos zero_lt_one hu0
      linarith
  · intro ⟨hlo, _⟩
    unfold impurityGamma at hlo
    rw [Real.lt_sqrt (by norm_num)] at hlo
    have : 1 / u < 3 / 4 := by linarith
    rw [div_lt_div_iff₀ hu0 (by norm_num)] at this
    linarith

/-- Equivalence between the ferromagnetic bound-mode (FBM) phase $u < -4/5$ and
$1 < \gamma(u) < 3/2$. -/
theorem fbm_gamma_iff {u : ℝ} (hu : u < 0) :
    u < -4 / 5 ↔ 1 < impurityGamma u ∧ impurityGamma u < 3 / 2 := by
  constructor
  · intro hlt
    unfold impurityGamma
    refine ⟨?_, ?_⟩
    · rw [Real.lt_sqrt (by norm_num)]
      have : 1 / u < 0 := div_neg_of_pos_of_neg zero_lt_one hu
      linarith
    · rw [Real.sqrt_lt' (by norm_num)]
      have : -5 / 4 < 1 / u := by
        have h1 : 1 / (-u) < 5 / 4 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have h2 : 1 / u = -(1 / (-u)) := by ring
        linarith
      linarith
  · intro ⟨_, hhi⟩
    unfold impurityGamma at hhi
    rw [Real.sqrt_lt' (by norm_num)] at hhi
    have : -5 / 4 < 1 / u := by linarith
    have h1 : 1 / (-u) < 5 / 4 := by
      have h2 : 1 / u = -(1 / (-u)) := by ring
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at h1
    linarith

/-- Equivalence between the local-moment (LM) phase $-4/5 < u < 0$ and $\gamma(u) > 3/2$. -/
theorem localMoment_gamma_iff {u : ℝ} (hu : u < 0) :
    -4 / 5 < u ↔ 3 / 2 < impurityGamma u := by
  constructor
  · intro hgt
    unfold impurityGamma
    rw [Real.lt_sqrt (by norm_num)]
    have h1 : 5 / 4 < 1 / (-u) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h2 : 1 / u = -(1 / (-u)) := by ring
    linarith
  · intro hgt
    unfold impurityGamma at hgt
    rw [Real.lt_sqrt (by norm_num)] at hgt
    have h1 : 5 / 4 < 1 / (-u) := by
      have h2 : 1 / u = -(1 / (-u)) := by ring
      linarith
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at h1
    linarith

/-- Bound-mode activation energy scale $E_\gamma = \frac{2\pi g}{|\sin(\pi\gamma)|}$
(Eq. `\eqref{Egamma}`). -/
noncomputable def boundModeGap (g gamma : ℝ) : ℝ :=
  2 * Real.pi * g / |Real.sin (Real.pi * gamma)|

theorem boundModeGap_def (g gamma : ℝ) :
    boundModeGap g gamma = 2 * Real.pi * g / |Real.sin (Real.pi * gamma)| := by
  unfold boundModeGap; exact (zero_add _).symm.trans (zero_add _)

/-- The bound-mode gap $E_\gamma$ is strictly positive whenever $g > 0$ and
$\gamma \notin \mathbb{Z}$. -/
theorem boundModeGap_pos {g gamma : ℝ} (hg : 0 < g) (hgamma : ∀ n : ℤ, gamma ≠ n) :
    0 < boundModeGap g gamma := by
  unfold boundModeGap
  refine div_pos (by positivity) (abs_pos.mpr ?_)
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨n, hn⟩ := hsin
  apply hgamma n
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact mul_left_cancel₀ hpi (by linarith)

end Papers.arxiv_2508_19334
