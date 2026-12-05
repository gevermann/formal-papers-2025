module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.FriedrichsBlocks

/-!
# Energy Identities, Closures, Friedrichs Kernels, and Operator Sums

Formalizes the Hodge identities, closure domains, Friedrichs kernel characterizations, and
operator-sum remarks (`lem:2-6-1` and `rem:4-7-forms`, `sec:hodge`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`):

1. **Closable core differentials and energy identities (`lem:2-6-1`)**: `coboundaryPMap`,
   `codiffPMap`, `isClosable_coboundaryPMap`, `isClosable_codiffPMap`, core block energy
   identities (`inner_downBlockOp_self_*`, `inner_upBlockOp_self_*`, `inner_hodgeBlockOp_self_*`),
   and core kernel characterizations (`mem_ker_hodgeBlockOp_*_iff`).
2. **Form-domain inclusions and closure energy (`rem:4-7-forms`)**: `hodgeToDownFormSpace`,
   `hodgeToUpFormSpace`, `hodgeBlockClosedForm_eq_add_down_up`,
   `rpow_half_hodgeBlockFriedrichs_domain_le_down_up`, closure domain identifications
   (`mem_closure_coboundaryPMap_domain_iff_up`, `mem_closure_codiffPMap_domain_iff_down`), and
   `norm_sq_rpow_half_hodgeBlockFriedrichs_*`.
3. **Friedrichs kernels and operator sum (`lem:2-6-1`, `rem:4-7-forms`)**:
   `mem_ker_hodgeBlockFriedrichs_iff_form`, `mem_ker_hodgeBlockFriedrichs_interior_iff`,
   `mem_ker_hodgeBlockFriedrichs_interior_iff_of_ker_subset`, automatic extreme-degree
   equalities (`mem_ker_hodgeBlockFriedrichs_zero_iff`, `mem_ker_hodgeBlockFriedrichs_top_iff`),
   the sharp operator-sum identity on `D[\mathfrak{q}_k] ∩ D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩
   D((\mathbf{L}_k^+)^{\mathrm{F}})` (`hodgeBlockFriedrichs_eq_add_on_inter`), and unconditional
   extreme-degree/subset corollaries (the locally finite counterexample to the unqualified inclusion
   lives in `OperatorSumCounterexample.lean`).

## Formalization Notes

* `rem:4-7-forms` (`arXiv:2510.15546`, `0712_v26.tex`): the remark states that
  `\Delta_k^{\mathrm{F}} u = (\mathbf{L}_k^-)^{\mathrm{F}} u + (\mathbf{L}_k^+)^{\mathrm{F}} u`
  holds unconditionally for every
  `u ∈ D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}})`. This fails when
  `D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}}) ⊈ D[\mathfrak{q}_k]`, even
  on a locally finite `2`-dimensional weighted flag complex (see `OperatorSumCounterexample.lean`).
  The sharp identity holds for all
  `u ∈ D[\mathfrak{q}_k] ∩ D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}})`
  (`hodgeBlockFriedrichs_eq_add_on_inter`), and unconditionally when
  `D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}}) ⊆ D[\mathfrak{q}_k]`
  or at the extreme degrees `k = 0` and `k = n`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Closable core differentials and energy identities (`lem:2-6-1`) -/

section CoreEnergyAndKernels

variable {V : Type*} {n : ℕ}

/-- Core coboundary partial linear map `d^{k+1}` on `compactSkewCore S k` for `k < n`. -/
@[expose] def coboundaryPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) :
    WeightedL2Cochain S k (Nat.le_of_lt hk) →ₗ.[ℂ]
      WeightedL2Cochain S (k + 1) (Nat.succ_le_of_lt hk) :=
  ⟨compactSkewCore S k (Nat.le_of_lt hk), coboundaryCoreLM S k hk hdeg⟩

/-- Core codifferential partial linear map `\delta^{k+1}` on `compactSkewCore S (k + 1)`. -/
@[expose] def codiffPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) {hk1 : k + 1 ≤ n} :
    WeightedL2Cochain S (k + 1) hk1 →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  ⟨compactSkewCore S (k + 1) hk1, codiffCoreLM S k hk (hk1 := hk1)⟩

@[simp] theorem coboundaryPMap_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) :
    (coboundaryPMap S k hk hdeg).domain = compactSkewCore S k (Nat.le_of_lt hk) := rfl

@[simp] theorem coboundaryPMap_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (u : (coboundaryPMap S k hk hdeg).domain) :
    coboundaryPMap S k hk hdeg u = coboundaryWeighted S k hk hdeg u.1 u.2 := rfl

@[simp] theorem codiffPMap_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} :
    (codiffPMap S k hk (hk1 := hk1)).domain = compactSkewCore S (k + 1) hk1 := rfl

@[simp] theorem codiffPMap_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} (u : (codiffPMap S k hk (hk1 := hk1)).domain) :
    codiffPMap S k hk (hk1 := hk1) u = codifferentialWeighted S k hk u.1 u.2 := rfl

theorem isClosable_coboundaryPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) : (coboundaryPMap S k hk hdeg).IsClosable :=
  isClosable_of_adjoint (dense_compactSkewCore S (k + 1) (Nat.succ_le_of_lt hk))
    (coboundaryCoreLM S k hk hdeg)
    (codiffCoreLM S k (Nat.le_of_lt hk) (hk1 := Nat.succ_le_of_lt hk))
    (fun u g ↦ inner_coboundaryWeighted_eq_codiffWeighted hk hdeg u.2 g.2)

theorem isClosable_codiffPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} (hdeg : S.HasFiniteUpDegrees) :
    (codiffPMap S k hk (hk1 := hk1)).IsClosable :=
  isClosable_of_adjoint (dense_compactSkewCore S k hk)
    (codiffCoreLM S k hk (hk1 := hk1)) (coboundaryCoreLM S k hk1 hdeg)
    (fun u g ↦ by
      rw [codiffCoreLM_apply, coboundaryCoreLM_apply, ← inner_conj_symm _ g.1,
        ← inner_coboundaryWeighted_eq_codiffWeighted hk1 hdeg g.2 u.2, inner_conj_symm])

/-- **Lemma (`lem:2-6-1`)**, down-block core energy at degree `k = 0`. -/
theorem inner_downBlockOp_self_zero (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S 0 hk) :
    ⟪downBlockOp S 0 hk hlf ⟨u.1, u.2⟩, (u : WeightedL2Cochain S 0 hk)⟫_ℂ = 0 := by
  rw [downBlockOp_apply, downBlockCoreLM_zero, LinearMap.zero_apply, inner_zero_left]

/-- **Lemma (`lem:2-6-1`)**, down-block core energy at degree `k + 1`:
`\langle \mathbf{L}_{k+1}^- u, u \rangle_{k+1} = \|\delta^{k+1} u\|_k^2`. -/
theorem inner_downBlockOp_self_succ (S : WeightedFlagComplex V n) (k : ℕ) (hk : k + 1 ≤ n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S (k + 1) hk) :
    ⟪downBlockOp S (k + 1) hk hlf ⟨u.1, u.2⟩, (u : WeightedL2Cochain S (k + 1) hk)⟫_ℂ =
      ((‖codifferentialWeighted S k (Nat.le_of_succ_le hk) u.1 u.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [downBlockOp_isFormalAdjoint S (k + 1) hk hlf ⟨u.1, u.2⟩ ⟨u.1, u.2⟩,
    inner_downBlockOp_eq_form, downBlockForm_succ_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

/-- **Lemma (`lem:2-6-1`)**, up-block core energy for `k < n`:
`\langle \mathbf{L}_k^+ u, u \rangle_k = \|d^{k+1} u\|_{k+1}^2`. -/
theorem inner_upBlockOp_self_lt (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S k (Nat.le_of_lt hk)) :
    ⟪upBlockOp S k (Nat.le_of_lt hk) hlf ⟨u.1, u.2⟩,
        (u : WeightedL2Cochain S k (Nat.le_of_lt hk))⟫_ℂ =
      ((‖coboundaryWeighted S k hk hlf.hasFiniteUpDegrees u.1 u.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [upBlockOp_isFormalAdjoint S k (Nat.le_of_lt hk) hlf ⟨u.1, u.2⟩ ⟨u.1, u.2⟩,
    inner_upBlockOp_eq_form, upBlockForm_apply]
  simp only [hk, ↓reduceDIte, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow]

/-- **Lemma (`lem:2-6-1`)**, up-block core energy at top degree `k = n`. -/
theorem inner_upBlockOp_self_top (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S n le_rfl) :
    ⟪upBlockOp S n le_rfl hlf ⟨u.1, u.2⟩, (u : WeightedL2Cochain S n le_rfl)⟫_ℂ = 0 := by
  rw [upBlockOp_apply, upBlockCoreLM_apply]
  simp only [lt_self_iff_false, ↓reduceDIte, inner_zero_left]

/-- **Lemma (`lem:2-6-1`)**, Hodge-block core energy at degree `k = 0`:
`\langle \Delta_0 u, u \rangle_0 = \|d^1 u\|_1^2`. -/
theorem inner_hodgeBlockOp_self_zero (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S 0 (Nat.zero_le n)) :
    ⟪hodgeBlockOp S 0 (Nat.zero_le n) hlf ⟨u.1, u.2⟩,
        (u : WeightedL2Cochain S 0 (Nat.zero_le n))⟫_ℂ =
      ((‖coboundaryWeighted S 0 S.hn hlf.hasFiniteUpDegrees u.1 u.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [hodgeBlockOp_apply, inner_add_left, inner_downBlockOp_self_zero, zero_add]
  exact inner_upBlockOp_self_lt S 0 S.hn hlf u

/-- **Lemma (`lem:2-6-1`)**, Hodge-block core energy for interior degrees `0 < k + 1 < n`:
`\langle \Delta_{k+1} u, u \rangle_{k+1} = \|\delta^{k+1} u\|_k^2 + \|d^{k+2} u\|_{k+2}^2`. -/
theorem inner_hodgeBlockOp_self_interior (S : WeightedFlagComplex V n) (k : ℕ) (hk1 : k + 1 < n)
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S (k + 1) (Nat.le_of_lt hk1)) :
    ⟪hodgeBlockOp S (k + 1) (Nat.le_of_lt hk1) hlf ⟨u.1, u.2⟩,
        (u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1))⟫_ℂ =
      ((‖codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) u.1 u.2‖ ^ 2 +
        ‖coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees u.1 u.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [hodgeBlockOp_apply, inner_add_left, inner_downBlockOp_self_succ, inner_upBlockOp_self_lt,
    Complex.ofReal_add]

/-- **Lemma (`lem:2-6-1`)**, Hodge-block core energy at top degree `k = m + 1 = n`:
`\langle \Delta_{m+1} u, u \rangle_{m+1} = \|\delta^{m+1} u\|_m^2`. -/
theorem inner_hodgeBlockOp_self_top {m : ℕ} (S : WeightedFlagComplex V (m + 1))
    (hlf : S.graph.IsLocallyFinite) (u : compactSkewCore S (m + 1) le_rfl) :
    ⟪hodgeBlockOp S (m + 1) le_rfl hlf ⟨u.1, u.2⟩,
        (u : WeightedL2Cochain S (m + 1) le_rfl)⟫_ℂ =
      ((‖codifferentialWeighted S m (Nat.le_succ m) u.1 u.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [hodgeBlockOp_apply, inner_add_left, inner_downBlockOp_self_succ, inner_upBlockOp_self_top,
    add_zero]

/-- **Lemma (`lem:2-6-1`)**, core kernel characterization at degree `k = 0`. -/
theorem mem_ker_hodgeBlockOp_zero_iff (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (u : WeightedL2Cochain S 0 (Nat.zero_le n)) :
    u ∈ (hodgeBlockOp S 0 (Nat.zero_le n) hlf).ker ↔
      u ∈ (coboundaryPMap S 0 S.hn hlf.hasFiniteUpDegrees).ker := by
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := (LinearPMap.mem_ker_iff (f := hodgeBlockOp S 0 _ hlf)).mp hu
    have hinner := inner_hodgeBlockOp_self_zero S hlf ⟨y.1, y.2⟩
    rw [hy0, inner_zero_left] at hinner
    have hre := congrArg Complex.re hinner.symm
    rw [Complex.ofReal_re, Complex.zero_re, sq_eq_zero_iff, norm_eq_zero] at hre
    exact LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, rfl, hre⟩
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, rfl, ?_⟩
    rw [hodgeBlockOp_apply, downBlockOp_apply, downBlockCoreLM_zero, LinearMap.zero_apply,
      zero_add, upBlockOp_apply, upBlockCoreLM_apply]
    split_ifs with hlt
    · have hs : coboundaryWeighted S 0 hlt hlf.hasFiniteUpDegrees y.1 y.2 = 0 := by
        simpa only [coboundaryPMap_apply] using hy0
      have hsub : (⟨coboundaryWeighted S 0 hlt hlf.hasFiniteUpDegrees y.1 y.2,
          coboundaryWeighted_mem_compactSkewCore hlf hlt y.2⟩ :
          compactSkewCore S 1 (Nat.succ_le_of_lt hlt)) = 0 := Subtype.ext hs
      rw [← codiffCoreLM_apply (S := S) 0 (Nat.zero_le n) (hk1 := Nat.succ_le_of_lt hlt)
        ⟨coboundaryWeighted S 0 hlt hlf.hasFiniteUpDegrees y.1 y.2,
          coboundaryWeighted_mem_compactSkewCore hlf hlt y.2⟩, hsub, map_zero]
    · rfl

/-- **Lemma (`lem:2-6-1`)**, core kernel characterization for interior degrees `0 < k + 1 < n`. -/
theorem mem_ker_hodgeBlockOp_interior_iff (S : WeightedFlagComplex V n) (k : ℕ) (hk1 : k + 1 < n)
    (hlf : S.graph.IsLocallyFinite) (u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1)) :
    u ∈ (hodgeBlockOp S (k + 1) (Nat.le_of_lt hk1) hlf).ker ↔
      u ∈ (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) (hk1 := Nat.le_of_lt hk1)).ker ∧
        u ∈ (coboundaryPMap S (k + 1) hk1 hlf.hasFiniteUpDegrees).ker := by
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := (LinearPMap.mem_ker_iff (f := hodgeBlockOp S (k + 1) _ hlf)).mp hu
    have hinner := inner_hodgeBlockOp_self_interior S k hk1 hlf ⟨y.1, y.2⟩
    rw [hy0, inner_zero_left] at hinner
    have hre := congrArg Complex.re hinner.symm
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    have ha : 0 ≤ ‖codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) y.1 y.2‖ ^ 2 :=
      sq_nonneg _
    have hb : 0 ≤ ‖coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y.1 y.2‖ ^ 2 :=
      sq_nonneg _
    have hdn0 : codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) y.1 y.2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hup0 : coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y.1 y.2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, rfl, hdn0⟩,
      LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, rfl, hup0⟩⟩
  · rintro ⟨hdn, hup⟩
    obtain ⟨y, hy, hydn⟩ := LinearPMap.mem_ker_iff.mp hdn
    obtain ⟨y', hy', hyup⟩ := LinearPMap.mem_ker_iff.mp hup
    have hydn' : codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) y.1 y.2 = 0 := by
      simpa only [codiffPMap_apply] using hydn
    have hyup0 : coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y'.1 y'.2 = 0 := by
      simpa only [coboundaryPMap_apply] using hyup
    have hval : y'.1 = y.1 := hy'.symm.trans hy
    have hyup' : coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y.1 y.2 = 0 := by
      simpa only [hval] using hyup0
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, hy, ?_⟩
    have hdown0 : downBlockOp S (k + 1) (Nat.le_of_lt hk1) hlf ⟨y.1, y.2⟩ = 0 := by
      rw [downBlockOp_apply, downBlockCoreLM_succ_apply]
      have hs : (⟨codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) y.1 y.2,
          codifferentialWeighted_mem_compactSkewCore S k _ y.1 y.2⟩ :
          compactSkewCore S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))) = 0 := Subtype.ext hydn'
      rw [← coboundaryCoreLM_apply (S := S) k (Nat.lt_of_succ_lt hk1) hlf.hasFiniteUpDegrees
        ⟨codifferentialWeighted S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) y.1 y.2,
          codifferentialWeighted_mem_compactSkewCore S k _ y.1 y.2⟩, hs, map_zero]
    have hup0 : upBlockOp S (k + 1) (Nat.le_of_lt hk1) hlf ⟨y.1, y.2⟩ = 0 := by
      rw [upBlockOp_apply, upBlockCoreLM_apply]
      split_ifs
      have hs : (⟨coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y.1 y.2,
          coboundaryWeighted_mem_compactSkewCore hlf hk1 y.2⟩ :
          compactSkewCore S (k + 2) (Nat.succ_le_of_lt hk1)) = 0 := Subtype.ext hyup'
      rw [← codiffCoreLM_apply (S := S) (k + 1) (Nat.le_of_lt hk1)
        (hk1 := Nat.succ_le_of_lt hk1)
        ⟨coboundaryWeighted S (k + 1) hk1 hlf.hasFiniteUpDegrees y.1 y.2,
          coboundaryWeighted_mem_compactSkewCore hlf hk1 y.2⟩, hs, map_zero]
    rw [hodgeBlockOp_apply, hdown0, hup0, add_zero]

/-- **Lemma (`lem:2-6-1`)**, core kernel characterization at top degree `k = m + 1 = n`. -/
theorem mem_ker_hodgeBlockOp_top_iff {m : ℕ} (S : WeightedFlagComplex V (m + 1))
    (hlf : S.graph.IsLocallyFinite) (u : WeightedL2Cochain S (m + 1) le_rfl) :
    u ∈ (hodgeBlockOp S (m + 1) le_rfl hlf).ker ↔
      u ∈ (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).ker := by
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := (LinearPMap.mem_ker_iff (f := hodgeBlockOp S (m + 1) _ hlf)).mp hu
    have hinner := inner_hodgeBlockOp_self_top S hlf ⟨y.1, y.2⟩
    rw [hy0, inner_zero_left] at hinner
    have hre := congrArg Complex.re hinner.symm
    rw [Complex.ofReal_re, Complex.zero_re, sq_eq_zero_iff, norm_eq_zero] at hre
    exact LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, rfl, hre⟩
  · intro hu
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, y.2⟩, hy, ?_⟩
    have hy0' : codifferentialWeighted S m (Nat.le_succ m) y.1 y.2 = 0 := by
      simpa only [codiffPMap_apply] using hy0
    rw [hodgeBlockOp_apply, downBlockOp_apply, downBlockCoreLM_succ_apply,
      upBlockOp_apply, upBlockCoreLM_apply]
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl _)
    · rw [add_zero]
      have hs : (⟨codifferentialWeighted S m (Nat.le_succ m) y.1 y.2,
          codifferentialWeighted_mem_compactSkewCore S m (Nat.le_succ m) y.1 y.2⟩ :
          compactSkewCore S m (Nat.le_succ m)) = 0 := Subtype.ext hy0'
      rw [← coboundaryCoreLM_apply (S := S) m (Nat.lt_succ_self m) hlf.hasFiniteUpDegrees
        ⟨codifferentialWeighted S m (Nat.le_succ m) y.1 y.2,
          codifferentialWeighted_mem_compactSkewCore S m (Nat.le_succ m) y.1 y.2⟩, hs, map_zero]

end CoreEnergyAndKernels

/-! ### 2. Form inclusions, closure domains, and exact energy (`rem:4-7-forms`) -/

section FormInclusionsAndClosures

variable {V : Type*} {n : ℕ}

/-- Continuous form-space inclusion `D[\mathfrak{q}_k] →L[ℂ] D[\mathfrak{q}_k^-]`. -/
def hodgeToDownFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFormSpace S k hk hdeg →L[ℂ] downBlockFormSpace S k hk :=
  (LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨u.val⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      FormCore (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
          (fun w ↦ (hodgeBlockForm_nonneg S k hk hdeg w).1) →ₗ[ℂ]
        FormCore (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
          (fun w ↦ (downBlockForm_nonneg S k hk w).1))
    1 fun u ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [FormCore.norm_sq_eq, FormCore.norm_sq_eq]
      change (downBlockForm S k hk u.val u.val).re + ‖(u.val : WeightedL2Cochain S k hk)‖ ^ 2 ≤
        (hodgeBlockForm S k hk hdeg u.val u.val).re + ‖(u.val : WeightedL2Cochain S k hk)‖ ^ 2
      rw [hodgeBlockForm_apply, Complex.add_re]
      linarith [(upBlockForm_nonneg S k hk hdeg u.val).1]).completion

/-- Continuous form-space inclusion `D[\mathfrak{q}_k] →L[ℂ] D[\mathfrak{q}_k^+]`. -/
def hodgeToUpFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFormSpace S k hk hdeg →L[ℂ] upBlockFormSpace S k hk hdeg :=
  (LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨u.val⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      FormCore (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
          (fun w ↦ (hodgeBlockForm_nonneg S k hk hdeg w).1) →ₗ[ℂ]
        FormCore (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
          (fun w ↦ (upBlockForm_nonneg S k hk hdeg w).1))
    1 fun u ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [FormCore.norm_sq_eq, FormCore.norm_sq_eq]
      change (upBlockForm S k hk hdeg u.val u.val).re +
          ‖(u.val : WeightedL2Cochain S k hk)‖ ^ 2 ≤
        (hodgeBlockForm S k hk hdeg u.val u.val).re + ‖(u.val : WeightedL2Cochain S k hk)‖ ^ 2
      rw [hodgeBlockForm_apply, Complex.add_re]
      linarith [(downBlockForm_nonneg S k hk u.val).1]).completion

theorem downBlockFormEmbed_hodgeToDownFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x : hodgeBlockFormSpace S k hk hdeg) :
    downBlockFormEmbed S k hk (hodgeToDownFormSpace S k hk hdeg x) =
      hodgeBlockFormEmbed S k hk hdeg x :=
  UniformSpace.Completion.induction_on x
    (isClosed_eq ((downBlockFormEmbed S k hk).continuous.comp
      (hodgeToDownFormSpace S k hk hdeg).continuous)
      (hodgeBlockFormEmbed S k hk hdeg).continuous)
    fun u ↦ by
      rw [downBlockFormEmbed_apply, hodgeBlockFormEmbed_apply]
      simp [hodgeToDownFormSpace]

theorem upBlockFormEmbed_hodgeToUpFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x : hodgeBlockFormSpace S k hk hdeg) :
    upBlockFormEmbed S k hk hdeg (hodgeToUpFormSpace S k hk hdeg x) =
      hodgeBlockFormEmbed S k hk hdeg x :=
  UniformSpace.Completion.induction_on x
    (isClosed_eq ((upBlockFormEmbed S k hk hdeg).continuous.comp
      (hodgeToUpFormSpace S k hk hdeg).continuous)
      (hodgeBlockFormEmbed S k hk hdeg).continuous)
    fun u ↦ by
      rw [upBlockFormEmbed_apply, hodgeBlockFormEmbed_apply]
      simp [hodgeToUpFormSpace]

private theorem continuous_closedForm_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {D₀ : Submodule ℂ H} {q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ}
    {hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u} {hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re}
    (y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    Continuous (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦
      closedForm q₀ hq₀_herm hq₀_nonneg z y) := by
  have heq : (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦ closedForm q₀ hq₀_herm hq₀_nonneg z y) =
      fun z ↦ ⟪z, y⟫_ℂ - ⟪formEmbed q₀ hq₀_herm hq₀_nonneg z,
        formEmbed q₀ hq₀_herm hq₀_nonneg y⟫_ℂ := funext fun z ↦ closedForm_apply z y
  rw [heq]
  exact (continuous_id.inner continuous_const).sub
    ((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.inner continuous_const)

theorem hodgeBlockClosedForm_eq_add_down_up (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeBlockFormSpace S k hk hdeg) :
    hodgeBlockClosedForm S k hk hdeg x y =
      downBlockClosedForm S k hk (hodgeToDownFormSpace S k hk hdeg x)
          (hodgeToDownFormSpace S k hk hdeg y) +
        upBlockClosedForm S k hk hdeg (hodgeToUpFormSpace S k hk hdeg x)
          (hodgeToUpFormSpace S k hk hdeg y) := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (hodgeBlockClosedForm S k hk hdeg x).continuous
      (((downBlockClosedForm S k hk (hodgeToDownFormSpace S k hk hdeg x)).continuous.comp
          (hodgeToDownFormSpace S k hk hdeg).continuous).add
        ((upBlockClosedForm S k hk hdeg (hodgeToUpFormSpace S k hk hdeg x)).continuous.comp
          (hodgeToUpFormSpace S k hk hdeg).continuous))) fun v ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_closedForm_left _)
      (((continuous_closedForm_left _).comp (hodgeToDownFormSpace S k hk hdeg).continuous).add
        ((continuous_closedForm_left _).comp (hodgeToUpFormSpace S k hk hdeg).continuous)))
    fun u ↦ ?_
  rw [hodgeBlockClosedForm_apply, downBlockClosedForm_apply, upBlockClosedForm_apply]
  simp only [hodgeToDownFormSpace, hodgeToUpFormSpace, ContinuousLinearMap.completion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, closedForm_coe]
  rw [hodgeBlockForm_apply, add_comm]

/-- **Remark (`rem:4-7-forms`)**: `D((\Delta_k^{\mathrm{F}})^{1/2}) ⊆
D((\mathbf{L}_k^-)^{\mathrm{F},1/2}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F},1/2})`. -/
theorem rpow_half_hodgeBlockFriedrichs_domain_le_down_up (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    ((hodgeBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
        (isNonnegative_hodgeBlockFriedrichs S k hk hdeg) (1 / 2)).domain ≤
      ((downBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_downBlockFriedrichs S k hk hdeg)
        (isNonnegative_downBlockFriedrichs S k hk hdeg) (1 / 2)).domain ⊓
      ((upBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_upBlockFriedrichs S k hk hdeg)
        (isNonnegative_upBlockFriedrichs S k hk hdeg) (1 / 2)).domain := by
  intro u hu
  obtain ⟨x, rfl⟩ := (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg u).mp hu
  refine ⟨(mem_rpow_half_downBlockFriedrichs_domain_iff S k hk hdeg _).mpr
      ⟨hodgeToDownFormSpace S k hk hdeg x, downBlockFormEmbed_hodgeToDownFormSpace S k hk hdeg x⟩,
    (mem_rpow_half_upBlockFriedrichs_domain_iff S k hk hdeg _).mpr
      ⟨hodgeToUpFormSpace S k hk hdeg x, upBlockFormEmbed_hodgeToUpFormSpace S k hk hdeg x⟩⟩

/-- **Remark (`rem:4-7-forms`)**: `D((\Delta_k^{\mathrm{F}})^{1/2}) ⊆ D(\overline{d^{k+1}})`. -/
theorem rpow_half_hodgeBlockFriedrichs_domain_le_closure_coboundary (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k < n) (hdeg : S.HasFiniteUpDegrees) :
    ((hodgeBlockFriedrichs S k (Nat.le_of_lt hk) hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S k (Nat.le_of_lt hk) hdeg)
        (isNonnegative_hodgeBlockFriedrichs S k (Nat.le_of_lt hk) hdeg) (1 / 2)).domain ≤
      (coboundaryPMap S k hk hdeg).closure.domain :=
  closure_domain_le_of_form_le (hodgeBlockForm S k (Nat.le_of_lt hk) hdeg)
    (hodgeBlockForm_conj_symm S k (Nat.le_of_lt hk) hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k (Nat.le_of_lt hk) hdeg u).1)
    (dense_compactSkewCore S k (Nat.le_of_lt hk))
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k (Nat.le_of_lt hk) hdeg hf0 hfq)
    (coboundaryCoreLM S k hk hdeg) (isClosable_coboundaryPMap S k hk hdeg) fun u ↦ by
      have hup : (upBlockForm S k (Nat.le_of_lt hk) hdeg u u).re =
          ‖coboundaryCoreLM S k hk hdeg u‖ ^ 2 := by
        rw [upBlockForm_apply]
        simp only [hk, ↓reduceDIte, coboundaryCoreLM_apply, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hodgeBlockForm_apply, Complex.add_re, hup]
      exact le_add_of_nonneg_right (downBlockForm_nonneg S k (Nat.le_of_lt hk) u).1

/-- **Remark (`rem:4-7-forms`)**: `D((\Delta_{k+1}^{\mathrm{F}})^{1/2}) ⊆
D(\overline{\delta^{k+1}})`. -/
theorem rpow_half_hodgeBlockFriedrichs_domain_le_closure_codiff (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) {hk1 : k + 1 ≤ n} (hdeg : S.HasFiniteUpDegrees) :
    ((hodgeBlockFriedrichs S (k + 1) hk1 hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) hk1 hdeg)
        (isNonnegative_hodgeBlockFriedrichs S (k + 1) hk1 hdeg) (1 / 2)).domain ≤
      (codiffPMap S k hk (hk1 := hk1)).closure.domain :=
  closure_domain_le_of_form_le (hodgeBlockForm S (k + 1) hk1 hdeg)
    (hodgeBlockForm_conj_symm S (k + 1) hk1 hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S (k + 1) hk1 hdeg u).1)
    (dense_compactSkewCore S (k + 1) hk1)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S (k + 1) hk1 hdeg hf0 hfq)
    (codiffCoreLM S k hk (hk1 := hk1)) (isClosable_codiffPMap S k hk (hk1 := hk1) hdeg) fun u ↦ by
      have hdn : (downBlockForm S (k + 1) hk1 u u).re =
          ‖codiffCoreLM S k hk (hk1 := hk1) u‖ ^ 2 := by
        rw [downBlockForm_succ_apply, codiffCoreLM_apply, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hodgeBlockForm_apply, Complex.add_re, hdn]
      exact le_add_of_nonneg_left (upBlockForm_nonneg S (k + 1) hk1 hdeg u).1

private theorem mem_closure_pmap_domain_iff_range_formEmbed
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {D₀ : Submodule ℂ H} (hD₀ : Dense (D₀ : Set H)) (T : D₀ →ₗ[ℂ] K)
    {q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ}
    {hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u}
    {hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re}
    (hq₀_closable : ∀ f : ℕ → D₀,
      Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
      Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
        (atTop ×ˢ atTop) (nhds 0) →
      Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))
    (hT_cl : ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).IsClosable)
    (hq_eq : ∀ u : D₀, (q₀ u u).re = ‖T u‖ ^ 2) (u : H) :
    u ∈ ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure.domain ↔
      u ∈ Set.range (formEmbed q₀ hq₀_herm hq₀_nonneg) := by
  let P : H →ₗ.[ℂ] K := { domain := D₀, toFun := T }
  constructor
  · intro hu
    have hgr : (u, P.closure ⟨u, hu⟩) ∈ _root_.closure (P.graph : Set (H × K)) := by
      rw [← Submodule.topologicalClosure_coe, hT_cl.graph_closure_eq_closure_graph]
      exact P.closure.mem_graph_iff.mpr ⟨⟨u, hu⟩, rfl, rfl⟩
    obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hgr
    have hproj : ∀ j, ∃ v : D₀, (v : H) = (s j).1 ∧ T v = (s j).2 := fun j ↦ by
      obtain ⟨v, hv1, hv2⟩ := P.mem_graph_iff.mp (hs_mem j)
      exact ⟨v, hv1, hv2⟩
    choose v hv1 hv2 using hproj
    have hv_lim : Tendsto (fun j ↦ (v j : H)) atTop (nhds u) :=
      (continuous_fst.continuousAt.tendsto.comp hs_lim).congr fun j ↦ (hv1 j).symm
    have hTv_lim : Tendsto (fun j ↦ T (v j)) atTop (nhds (P.closure ⟨u, hu⟩)) :=
      (continuous_snd.continuousAt.tendsto.comp hs_lim).congr fun j ↦ (hv2 j).symm
    let x : ℕ → FormCore q₀ hq₀_herm hq₀_nonneg := fun j ↦ ⟨v j⟩
    have hcauchy : CauchySeq (fun j ↦ (x j : FormSpace q₀ hq₀_herm hq₀_nonneg)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hv_lim.cauchySeq (ε / Real.sqrt 2)
        (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hTv_lim.cauchySeq (ε / Real.sqrt 2)
        (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))
      refine ⟨max N₁ N₂, fun i hi j hj ↦ ?_⟩
      have h1 : ‖(v i : H) - (v j : H)‖ ^ 2 < ε ^ 2 / 2 := by
        have hd := hN₁ i (le_trans (le_max_left N₁ N₂) hi) j (le_trans (le_max_left N₁ N₂) hj)
        rw [dist_eq_norm] at hd
        have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
        rwa [div_pow, Real.sq_sqrt zero_le_two] at hsq
      have h2 : ‖T (v i - v j)‖ ^ 2 < ε ^ 2 / 2 := by
        have hd := hN₂ i (le_trans (le_max_right N₁ N₂) hi) j (le_trans (le_max_right N₁ N₂) hj)
        rw [dist_eq_norm, ← map_sub] at hd
        have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
        rwa [div_pow, Real.sq_sqrt zero_le_two] at hsq
      rw [dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
      rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
      change (q₀ (v i - v j) (v i - v j)).re + ‖(v i : H) - (v j : H)‖ ^ 2 < ε ^ 2
      rw [hq_eq (v i - v j)]; linarith
    obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x_lim, tendsto_nhds_unique
      (((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.continuousAt.tendsto.comp hx_lim).congr
        fun j ↦ formEmbed_coe (x j)) hv_lim⟩
  · intro hu
    have hr := (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg
      hD₀ hq₀_closable u).mpr hu
    exact closure_domain_le_of_form_le q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
      T hT_cl (fun w ↦ (hq_eq w).symm.le) hr

/-- Closure-domain equality `D(\overline{d^{k+1}}) = D[\mathfrak{q}_k^+]` for `k < n`. -/
theorem mem_closure_coboundaryPMap_domain_iff_up (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k < n) (hdeg : S.HasFiniteUpDegrees)
    (u : WeightedL2Cochain S k (Nat.le_of_lt hk)) :
    u ∈ (coboundaryPMap S k hk hdeg).closure.domain ↔
      u ∈ Set.range (upBlockFormEmbed S k (Nat.le_of_lt hk) hdeg) := by
  rw [upBlockFormEmbed_def]
  exact mem_closure_pmap_domain_iff_range_formEmbed
    (dense_compactSkewCore S k (Nat.le_of_lt hk)) (coboundaryCoreLM S k hk hdeg)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k (Nat.le_of_lt hk) hdeg hf0 hfq)
    (isClosable_coboundaryPMap S k hk hdeg) (fun w ↦ by
      rw [upBlockForm_apply]
      simp only [hk, ↓reduceDIte, coboundaryCoreLM_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]) u

/-- Closure-domain equality `D(\overline{\delta^{k+1}}) = D[\mathfrak{q}_{k+1}^-]` for
`k + 1 ≤ n`. -/
theorem mem_closure_codiffPMap_domain_iff_down (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) {hk1 : k + 1 ≤ n} (hdeg : S.HasFiniteUpDegrees)
    (u : WeightedL2Cochain S (k + 1) hk1) :
    u ∈ (codiffPMap S k hk (hk1 := hk1)).closure.domain ↔
      u ∈ Set.range (downBlockFormEmbed S (k + 1) hk1) := by
  rw [downBlockFormEmbed_def]
  exact mem_closure_pmap_domain_iff_range_formEmbed (dense_compactSkewCore S (k + 1) hk1)
    (codiffCoreLM S k hk (hk1 := hk1))
    (fun _ hf0 hfq ↦ downBlockForm_closable S (k + 1) hk1 hdeg hf0 hfq)
    (isClosable_codiffPMap S k hk (hk1 := hk1) hdeg) (fun w ↦ by
      rw [downBlockForm_succ_apply, codiffCoreLM_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]) u

theorem rpow_half_upBlockFriedrichs_domain_eq_closure_coboundary (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k < n) (hdeg : S.HasFiniteUpDegrees) :
    ((upBlockFriedrichs S k (Nat.le_of_lt hk) hdeg).rpow
        (isSelfAdjoint_upBlockFriedrichs S k (Nat.le_of_lt hk) hdeg)
        (isNonnegative_upBlockFriedrichs S k (Nat.le_of_lt hk) hdeg) (1 / 2)).domain =
      (coboundaryPMap S k hk hdeg).closure.domain := by
  ext u
  rw [mem_rpow_half_upBlockFriedrichs_domain_iff, mem_closure_coboundaryPMap_domain_iff_up]

theorem rpow_half_downBlockFriedrichs_domain_eq_closure_codiff (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) {hk1 : k + 1 ≤ n} (hdeg : S.HasFiniteUpDegrees) :
    ((downBlockFriedrichs S (k + 1) hk1 hdeg).rpow
        (isSelfAdjoint_downBlockFriedrichs S (k + 1) hk1 hdeg)
        (isNonnegative_downBlockFriedrichs S (k + 1) hk1 hdeg) (1 / 2)).domain =
      (codiffPMap S k hk (hk1 := hk1)).closure.domain := by
  ext u
  rw [mem_rpow_half_downBlockFriedrichs_domain_iff,
    mem_closure_codiffPMap_domain_iff_down S k hk (hk1 := hk1) hdeg]

/-- **Remark (`rem:4-7-forms`)**, exact energy identity for interior degrees `0 < k + 1 < n`:
`\|(\Delta_{k+1}^{\mathrm{F}})^{1/2} u\|^2 = \|\overline{\delta^{k+1}} u\|^2 +
\|\overline{d^{k+2}} u\|^2`. -/
theorem norm_sq_rpow_half_hodgeBlockFriedrichs_interior (S : WeightedFlagComplex V n)
    (k : ℕ) (hk1 : k + 1 < n) (hdeg : S.HasFiniteUpDegrees)
    {u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1)}
    (hu : u ∈ ((hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg)
      (isNonnegative_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg) (1 / 2)).domain) :
    ∃ (hu_dn : u ∈ (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
          (hk1 := Nat.le_of_lt hk1)).closure.domain)
      (hu_up : u ∈ (coboundaryPMap S (k + 1) hk1 hdeg).closure.domain),
      ‖(hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).rpow
          (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg)
          (isNonnegative_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg) (1 / 2)
          ⟨u, hu⟩‖ ^ 2 =
        ‖(codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
            (hk1 := Nat.le_of_lt hk1)).closure ⟨u, hu_dn⟩‖ ^ 2 +
          ‖(coboundaryPMap S (k + 1) hk1 hdeg).closure ⟨u, hu_up⟩‖ ^ 2 :=
  norm_sq_rpow_half_eq_add_norm_sq_closure (hodgeBlockForm S (k + 1) (Nat.le_of_lt hk1) hdeg)
    (hodgeBlockForm_conj_symm S (k + 1) (Nat.le_of_lt hk1) hdeg)
    (fun w ↦ (hodgeBlockForm_nonneg S (k + 1) (Nat.le_of_lt hk1) hdeg w).1)
    (dense_compactSkewCore S (k + 1) (Nat.le_of_lt hk1))
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S (k + 1) (Nat.le_of_lt hk1) hdeg hf0 hfq)
    (codiffCoreLM S k (Nat.le_of_succ_le (Nat.le_of_lt hk1)) (hk1 := Nat.le_of_lt hk1))
    (isClosable_codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
      (hk1 := Nat.le_of_lt hk1) hdeg)
    (coboundaryCoreLM S (k + 1) hk1 hdeg)
    (isClosable_coboundaryPMap S (k + 1) hk1 hdeg)
    (fun w ↦ by
      rw [hodgeBlockForm_apply, Complex.add_re, upBlockForm_apply, downBlockForm_succ_apply]
      simp only [hk1, ↓reduceDIte, coboundaryCoreLM_apply, codiffCoreLM_apply,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, add_comm])
    hu

private theorem isClosable_zero_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) :
    ({ domain := D, toFun := (0 : D →ₗ[ℂ] ℂ) } : H →ₗ.[ℂ] ℂ).IsClosable :=
  isClosable_of_adjoint (D₂ := ⊤) dense_univ (0 : D →ₗ[ℂ] ℂ) (0 : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] H)
    (fun _ _ ↦ by simp)

private theorem closure_zero_pmap_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (u : ({ domain := D, toFun := (0 : D →ₗ[ℂ] ℂ) } :
      H →ₗ.[ℂ] ℂ).closure.domain) :
    ({ domain := D, toFun := (0 : D →ₗ[ℂ] ℂ) } : H →ₗ.[ℂ] ℂ).closure u = 0 := by
  let Z : H →ₗ.[ℂ] ℂ := { domain := D, toFun := (0 : D →ₗ[ℂ] ℂ) }
  have hcl : Z.IsClosable := isClosable_zero_clm D
  have hgr : ((u : H), Z.closure u) ∈ Z.graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph]; exact Z.closure.mem_graph_iff.mpr ⟨u, rfl, rfl⟩
  have hsub : (Z.graph : Set (H × ℂ)) ⊆ { p : H × ℂ | p.2 = 0 } := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨a, _, hy⟩ := Z.mem_graph_iff.mp hxy
    exact hy.symm
  exact closure_minimal hsub (isClosed_eq continuous_snd continuous_const) hgr

/-- **Remark (`rem:4-7-forms`)**, exact energy identity at degree `k = 0`:
`\|(\Delta_0^{\mathrm{F}})^{1/2} u\|^2 = \|\overline{d^1} u\|^2`. -/
theorem norm_sq_rpow_half_hodgeBlockFriedrichs_zero (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) {u : WeightedL2Cochain S 0 (Nat.zero_le n)}
    (hu : u ∈ ((hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
      (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2)).domain) :
    ∃ hu_up : u ∈ (coboundaryPMap S 0 S.hn hdeg).closure.domain,
      ‖(hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).rpow
          (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
          (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2) ⟨u, hu⟩‖ ^ 2 =
        ‖(coboundaryPMap S 0 S.hn hdeg).closure ⟨u, hu_up⟩‖ ^ 2 := by
  obtain ⟨hu0, hu_up, heq⟩ := norm_sq_rpow_half_eq_add_norm_sq_closure
    (hodgeBlockForm S 0 (Nat.zero_le n) hdeg)
    (hodgeBlockForm_conj_symm S 0 (Nat.zero_le n) hdeg)
    (fun w ↦ (hodgeBlockForm_nonneg S 0 (Nat.zero_le n) hdeg w).1)
    (dense_compactSkewCore S 0 (Nat.zero_le n))
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S 0 (Nat.zero_le n) hdeg hf0 hfq)
    (0 : compactSkewCore S 0 (Nat.zero_le n) →ₗ[ℂ] ℂ)
    (isClosable_zero_clm (compactSkewCore S 0 (Nat.zero_le n)))
    (coboundaryCoreLM S 0 S.hn hdeg) (isClosable_coboundaryPMap S 0 S.hn hdeg)
    (fun w ↦ by
      have h0n : 0 < n := S.hn
      rw [hodgeBlockForm_apply, Complex.add_re, upBlockForm_apply, downBlockForm_zero]
      simp only [h0n, ↓reduceDIte, coboundaryCoreLM_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
        LinearMap.zero_apply, Complex.zero_re, add_zero, norm_zero, zero_pow two_ne_zero, zero_add])
    hu
  refine ⟨hu_up, ?_⟩
  let Z : WeightedL2Cochain S 0 (Nat.zero_le n) →ₗ.[ℂ] ℂ :=
    ⟨compactSkewCore S 0 (Nat.zero_le n), 0⟩
  have hz : Z.closure ⟨u, hu0⟩ = 0 :=
    closure_zero_pmap_apply (compactSkewCore S 0 (Nat.zero_le n)) ⟨u, hu0⟩
  rw [hz, norm_zero, zero_pow two_ne_zero, zero_add] at heq
  exact heq

/-- **Remark (`rem:4-7-forms`)**, exact energy identity at top degree `k = m + 1 = n`:
`\|(\Delta_{m+1}^{\mathrm{F}})^{1/2} u\|^2 = \|\overline{\delta^{m+1}} u\|^2`. -/
theorem norm_sq_rpow_half_hodgeBlockFriedrichs_top {m : ℕ} (S : WeightedFlagComplex V (m + 1))
    (hdeg : S.HasFiniteUpDegrees) {u : WeightedL2Cochain S (m + 1) le_rfl}
    (hu : u ∈ ((hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
      (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2)).domain) :
    ∃ hu_dn : u ∈ (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure.domain,
      ‖(hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).rpow
          (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
          (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2) ⟨u, hu⟩‖ ^ 2 =
        ‖(codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure ⟨u, hu_dn⟩‖ ^ 2 := by
  obtain ⟨hu_dn, hu0, heq⟩ := norm_sq_rpow_half_eq_add_norm_sq_closure
    (hodgeBlockForm S (m + 1) le_rfl hdeg)
    (hodgeBlockForm_conj_symm S (m + 1) le_rfl hdeg)
    (fun w ↦ (hodgeBlockForm_nonneg S (m + 1) le_rfl hdeg w).1)
    (dense_compactSkewCore S (m + 1) le_rfl)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S (m + 1) le_rfl hdeg hf0 hfq)
    (codiffCoreLM S m (Nat.le_succ m) (hk1 := le_rfl))
    (isClosable_codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl) hdeg)
    (0 : compactSkewCore S (m + 1) le_rfl →ₗ[ℂ] ℂ)
    (isClosable_zero_clm (compactSkewCore S (m + 1) le_rfl))
    (fun w ↦ by
      rw [hodgeBlockForm_apply, Complex.add_re, upBlockForm_apply, downBlockForm_succ_apply]
      simp only [lt_self_iff_false, ↓reduceDIte, Complex.zero_re, zero_add,
        codiffCoreLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, LinearMap.zero_apply, norm_zero,
        zero_pow two_ne_zero, add_zero])
    hu
  refine ⟨hu_dn, ?_⟩
  let Z : WeightedL2Cochain S (m + 1) le_rfl →ₗ.[ℂ] ℂ :=
    ⟨compactSkewCore S (m + 1) le_rfl, 0⟩
  have hz : Z.closure ⟨u, hu0⟩ = 0 :=
    closure_zero_pmap_apply (compactSkewCore S (m + 1) le_rfl) ⟨u, hu0⟩
  rw [hz, norm_zero, zero_pow two_ne_zero, add_zero] at heq
  exact heq

end FormInclusionsAndClosures

/-! ### 3. Friedrichs kernels (`lem:2-6-1`) and operator-sum identities (`rem:4-7-forms`) -/

section FriedrichsKernelsAndOperatorSum

variable {V : Type*} {n : ℕ}

/-- **Lemma (`lem:2-6-1`)**, Friedrichs kernel characterization via the closed form. -/
theorem mem_ker_hodgeBlockFriedrichs_iff_form (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S k hk) :
    u ∈ (hodgeBlockFriedrichs S k hk hdeg).ker ↔
      ∃ x : hodgeBlockFormSpace S k hk hdeg,
        hodgeBlockFormEmbed S k hk hdeg x = u ∧ (hodgeBlockClosedForm S k hk hdeg x x).re = 0 := by
  have hker : (hodgeBlockFriedrichs S k hk hdeg).ker =
      ((hodgeBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
        (isNonnegative_hodgeBlockFriedrichs S k hk hdeg) (1 / 2)).ker :=
    ker_closableFormOp_eq (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
      (fun w ↦ (hodgeBlockForm_nonneg S k hk hdeg w).1) (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
  rw [hker]
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    obtain ⟨x, hx⟩ := (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg y.1).mp y.2
    refine ⟨x, hx, ?_⟩
    have hsq := norm_sq_rpow_half_closableFormOp (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg) (fun w ↦ (hodgeBlockForm_nonneg S k hk hdeg w).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) x
    have hs : (⟨hodgeBlockFormEmbed S k hk hdeg x,
        (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg _).mpr ⟨x, rfl⟩⟩ :
        ((hodgeBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
          (isNonnegative_hodgeBlockFriedrichs S k hk hdeg) (1 / 2)).domain) = y := Subtype.ext hx
    rw [hodgeBlockClosedForm_apply, ← hsq]
    change ‖(hodgeBlockFriedrichs S k hk hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
      (isNonnegative_hodgeBlockFriedrichs S k hk hdeg) (1 / 2)
      ⟨hodgeBlockFormEmbed S k hk hdeg x, _⟩‖ ^ 2 = 0
    rw [hs, hy0, norm_zero, zero_pow two_ne_zero]
  · rintro ⟨x, rfl, hq0⟩
    have hu := (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg
      (hodgeBlockFormEmbed S k hk hdeg x)).mpr ⟨x, rfl⟩
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨hodgeBlockFormEmbed S k hk hdeg x, hu⟩, rfl, ?_⟩
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    rw [hodgeBlockClosedForm_apply] at hq0
    exact (norm_sq_rpow_half_closableFormOp (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg) (fun w ↦ (hodgeBlockForm_nonneg S k hk hdeg w).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) x).trans hq0

/-- **Lemma (`lem:2-6-1`)**, Friedrichs kernel characterization via closures for interior degrees:
`\ker \Delta_{k+1}^{\mathrm{F}} = D[\mathfrak{q}_{k+1}] \cap \ker \overline{\delta^{k+1}} \cap
\ker \overline{d^{k+2}}`. -/
theorem mem_ker_hodgeBlockFriedrichs_interior_iff (S : WeightedFlagComplex V n) (k : ℕ)
    (hk1 : k + 1 < n) (hdeg : S.HasFiniteUpDegrees)
    (u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1)) :
    u ∈ (hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).ker ↔
      u ∈ ((hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).rpow
          (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg)
          (isNonnegative_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg) (1 / 2)).domain ∧
        u ∈ (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
          (hk1 := Nat.le_of_lt hk1)).closure.ker ∧
        u ∈ (coboundaryPMap S (k + 1) hk1 hdeg).closure.ker := by
  have hker : (hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).ker =
      ((hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg)
        (isNonnegative_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg) (1 / 2)).ker :=
    ker_closableFormOp_eq (hodgeBlockForm S (k + 1) (Nat.le_of_lt hk1) hdeg)
      (hodgeBlockForm_conj_symm S (k + 1) (Nat.le_of_lt hk1) hdeg)
      (fun w ↦ (hodgeBlockForm_nonneg S (k + 1) (Nat.le_of_lt hk1) hdeg w).1)
      (dense_compactSkewCore S (k + 1) (Nat.le_of_lt hk1))
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S (k + 1) (Nat.le_of_lt hk1) hdeg hf0 hfq)
  rw [hker]
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    obtain ⟨hu_dn, hu_up, heq⟩ :=
      norm_sq_rpow_half_hodgeBlockFriedrichs_interior S k hk1 hdeg y.2
    rw [hy0, norm_zero, zero_pow two_ne_zero] at heq
    have ha : 0 ≤ ‖(codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
        (hk1 := Nat.le_of_lt hk1)).closure ⟨y.1, hu_dn⟩‖ ^ 2 := sq_nonneg _
    have hb : 0 ≤ ‖(coboundaryPMap S (k + 1) hk1 hdeg).closure ⟨y.1, hu_up⟩‖ ^ 2 := sq_nonneg _
    have hdn : (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
        (hk1 := Nat.le_of_lt hk1)).closure ⟨y.1, hu_dn⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hup : (coboundaryPMap S (k + 1) hk1 hdeg).closure ⟨y.1, hu_up⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact ⟨y.2, LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, hu_dn⟩, rfl, hdn⟩,
      LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, hu_up⟩, rfl, hup⟩⟩
  · rintro ⟨hu, hdn, hup⟩
    obtain ⟨y₁, hy₁, hdn0⟩ := LinearPMap.mem_ker_iff.mp hdn
    obtain ⟨y₂, hy₂, hup0⟩ := LinearPMap.mem_ker_iff.mp hup
    obtain ⟨hu_dn, hu_up, heq⟩ :=
      norm_sq_rpow_half_hodgeBlockFriedrichs_interior S k hk1 hdeg hu
    have he1 : (⟨u, hu_dn⟩ : (codiffPMap S k _ (hk1 := Nat.le_of_lt hk1)).closure.domain) = y₁ :=
      Subtype.ext hy₁
    have he2 : (⟨u, hu_up⟩ : (coboundaryPMap S (k + 1) hk1 hdeg).closure.domain) = y₂ :=
      Subtype.ext hy₂
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨u, hu⟩, rfl, norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    rw [heq, he1, he2, hdn0, hup0]; norm_num

/-- **Lemma (`lem:2-6-1`)**, dropping `D[\mathfrak{q}_{k+1}]` under
`\ker \overline{\delta^{k+1}} \cap \ker \overline{d^{k+2}} \subseteq D[\mathfrak{q}_{k+1}]`. -/
theorem mem_ker_hodgeBlockFriedrichs_interior_iff_of_ker_subset (S : WeightedFlagComplex V n)
    (k : ℕ) (hk1 : k + 1 < n) (hdeg : S.HasFiniteUpDegrees)
    (hsub : (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
        (hk1 := Nat.le_of_lt hk1)).closure.ker ⊓
      (coboundaryPMap S (k + 1) hk1 hdeg).closure.ker ≤
      ((hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg)
        (isNonnegative_hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg) (1 / 2)).domain)
    (u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1)) :
    u ∈ (hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).ker ↔
      u ∈ (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
          (hk1 := Nat.le_of_lt hk1)).closure.ker ∧
        u ∈ (coboundaryPMap S (k + 1) hk1 hdeg).closure.ker := by
  rw [mem_ker_hodgeBlockFriedrichs_interior_iff S k hk1 hdeg u]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩

/-- **Lemma (`lem:2-6-1`)**, dropping `D[\mathfrak{q}_{k+1}]` when
`D[\mathfrak{q}_{k+1}^-] \cap D[\mathfrak{q}_{k+1}^+] \subseteq D[\mathfrak{q}_{k+1}]`. -/
theorem mem_ker_hodgeBlockFriedrichs_interior_iff_of_form_domain_le (S : WeightedFlagComplex V n)
    (k : ℕ) (hk1 : k + 1 < n) (hdeg : S.HasFiniteUpDegrees)
    (hsub : Set.range (downBlockFormEmbed S (k + 1) (Nat.le_of_lt hk1)) ∩
        Set.range (upBlockFormEmbed S (k + 1) (Nat.le_of_lt hk1) hdeg) ⊆
      Set.range (hodgeBlockFormEmbed S (k + 1) (Nat.le_of_lt hk1) hdeg))
    (u : WeightedL2Cochain S (k + 1) (Nat.le_of_lt hk1)) :
    u ∈ (hodgeBlockFriedrichs S (k + 1) (Nat.le_of_lt hk1) hdeg).ker ↔
      u ∈ (codiffPMap S k (Nat.le_of_succ_le (Nat.le_of_lt hk1))
          (hk1 := Nat.le_of_lt hk1)).closure.ker ∧
        u ∈ (coboundaryPMap S (k + 1) hk1 hdeg).closure.ker := by
  refine mem_ker_hodgeBlockFriedrichs_interior_iff_of_ker_subset S k hk1 hdeg ?_ u
  rintro w ⟨hw_dn, hw_up⟩
  rw [mem_rpow_half_hodgeBlockFriedrichs_domain_iff]
  refine hsub ⟨?_, ?_⟩
  · rw [← mem_closure_codiffPMap_domain_iff_down S k
      (Nat.le_of_succ_le (Nat.le_of_lt hk1)) (hk1 := Nat.le_of_lt hk1) hdeg]
    exact LinearPMap.ker_le_domain hw_dn
  · rw [← mem_closure_coboundaryPMap_domain_iff_up S (k + 1) hk1 hdeg]
    exact LinearPMap.ker_le_domain hw_up

private lemma unitaryConj_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj (LinearIsometryEquiv.refl ℂ H) A = A :=
  LinearPMap.ext (by ext y; simp only [LinearPMap.mem_unitaryConj_domain_iff]; rfl)
    fun _ _ _ ↦ by rw [LinearPMap.unitaryConj_apply]; exact congrArg A (Subtype.ext rfl)

private lemma rpow_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B)
    (hA : IsSelfAdjoint A) (hAn : A.IsNonnegative)
    (hB : IsSelfAdjoint B) (hBn : B.IsNonnegative) (p : ℝ) :
    A.rpow hA hAn p = B.rpow hB hBn p := by
  subst hAB; rfl

/-- Equality of Friedrichs realizations `\Delta_0^{\mathrm{F}} = (\mathbf{L}_0^+)^{\mathrm{F}}`. -/
theorem hodgeBlockFriedrichs_zero_eq_up (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFriedrichs S 0 hk hdeg = upBlockFriedrichs S 0 hk hdeg := by
  rw [hodgeBlockFriedrichs_def, upBlockFriedrichs_def]
  have h := unitaryConj_closableFormOp (LinearIsometryEquiv.refl ℂ (WeightedL2Cochain S 0 hk))
    (hodgeBlockForm S 0 hk hdeg) (hodgeBlockForm_conj_symm S 0 hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S 0 hk hdeg u).1)
    (upBlockForm S 0 hk hdeg) (upBlockForm_conj_symm S 0 hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S 0 hk hdeg u).1)
    (fun _ ↦ Iff.rfl)
    (fun u v ↦ by
      change upBlockForm S 0 hk hdeg u v = hodgeBlockForm S 0 hk hdeg u v
      rw [hodgeBlockForm_apply, downBlockForm_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        add_zero])
    (dense_compactSkewCore S 0 hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S 0 hk hdeg hf0 hfq)
    (dense_compactSkewCore S 0 hk) (fun _ hf0 hfq ↦ upBlockForm_closable S 0 hk hdeg hf0 hfq)
  rwa [unitaryConj_refl] at h

/-- Equality of Friedrichs realizations `\Delta_n^{\mathrm{F}} = (\mathbf{L}_n^-)^{\mathrm{F}}`
at top degree `k = n`. -/
theorem hodgeBlockFriedrichs_top_eq_down (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFriedrichs S n le_rfl hdeg = downBlockFriedrichs S n le_rfl hdeg := by
  rw [hodgeBlockFriedrichs_def, downBlockFriedrichs_def]
  have h := unitaryConj_closableFormOp (LinearIsometryEquiv.refl ℂ (WeightedL2Cochain S n le_rfl))
    (hodgeBlockForm S n le_rfl hdeg) (hodgeBlockForm_conj_symm S n le_rfl hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S n le_rfl hdeg u).1)
    (downBlockForm S n le_rfl) (downBlockForm_conj_symm S n le_rfl)
    (fun u ↦ (downBlockForm_nonneg S n le_rfl u).1)
    (fun _ ↦ Iff.rfl)
    (fun u v ↦ by
      change downBlockForm S n le_rfl u v = hodgeBlockForm S n le_rfl hdeg u v
      rw [hodgeBlockForm_apply, upBlockForm_apply]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add])
    (dense_compactSkewCore S n le_rfl)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S n le_rfl hdeg hf0 hfq)
    (dense_compactSkewCore S n le_rfl)
    (fun _ hf0 hfq ↦ downBlockForm_closable S n le_rfl hdeg hf0 hfq)
  rwa [unitaryConj_refl] at h

/-- **Lemma (`lem:2-6-1`)**, automatic Friedrichs kernel at degree `k = 0`:
`\ker \Delta_0^{\mathrm{F}} = \ker \overline{d^1}` (since `\mathfrak{q}_0 = \mathfrak{q}_0^+`). -/
theorem mem_ker_hodgeBlockFriedrichs_zero_iff (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S 0 (Nat.zero_le n)) :
    u ∈ (hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).ker ↔
      u ∈ (coboundaryPMap S 0 S.hn hdeg).closure.ker := by
  have hker : (hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).ker =
      ((hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
        (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2)).ker :=
    ker_closableFormOp_eq (hodgeBlockForm S 0 (Nat.zero_le n) hdeg)
      (hodgeBlockForm_conj_symm S 0 (Nat.zero_le n) hdeg)
      (fun w ↦ (hodgeBlockForm_nonneg S 0 (Nat.zero_le n) hdeg w).1)
      (dense_compactSkewCore S 0 (Nat.zero_le n))
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S 0 (Nat.zero_le n) hdeg hf0 hfq)
  have hdom : ((hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
      (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2)).domain =
      (coboundaryPMap S 0 S.hn hdeg).closure.domain := by
    have hr := rpow_half_upBlockFriedrichs_domain_eq_closure_coboundary S 0 S.hn hdeg
    have hcongr := rpow_congr_op (hodgeBlockFriedrichs_zero_eq_up S (Nat.zero_le n) hdeg)
      (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
      (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
      (isSelfAdjoint_upBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
      (isNonnegative_upBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2)
    exact (congrArg LinearPMap.domain hcongr).trans hr
  rw [hker]
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    obtain ⟨hu_up, heq⟩ := norm_sq_rpow_half_hodgeBlockFriedrichs_zero S hdeg y.2
    rw [hy0, norm_zero, zero_pow two_ne_zero] at heq
    have hup : (coboundaryPMap S 0 S.hn hdeg).closure ⟨y.1, hu_up⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)
    exact LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, hu_up⟩, rfl, hup⟩
  · intro hu
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    have hu_dom : u ∈ ((hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg)
        (isNonnegative_hodgeBlockFriedrichs S 0 (Nat.zero_le n) hdeg) (1 / 2)).domain := by
      rw [hdom, hy]; exact y.2
    obtain ⟨hu_up, heq⟩ := norm_sq_rpow_half_hodgeBlockFriedrichs_zero S hdeg hu_dom
    have he : (⟨u, hu_up⟩ : (coboundaryPMap S 0 S.hn hdeg).closure.domain) = y :=
      Subtype.ext hy
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨u, hu_dom⟩, rfl, norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    rw [heq, he, hy0, norm_zero, zero_pow two_ne_zero]

/-- **Lemma (`lem:2-6-1`)**, automatic Friedrichs kernel at top degree `k = m + 1 = n`:
`\ker \Delta_{m+1}^{\mathrm{F}} = \ker \overline{\delta^{m+1}}`. -/
theorem mem_ker_hodgeBlockFriedrichs_top_iff {m : ℕ} (S : WeightedFlagComplex V (m + 1))
    (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S (m + 1) le_rfl) :
    u ∈ (hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).ker ↔
      u ∈ (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure.ker := by
  have hker : (hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).ker =
      ((hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
        (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2)).ker :=
    ker_closableFormOp_eq (hodgeBlockForm S (m + 1) le_rfl hdeg)
      (hodgeBlockForm_conj_symm S (m + 1) le_rfl hdeg)
      (fun w ↦ (hodgeBlockForm_nonneg S (m + 1) le_rfl hdeg w).1)
      (dense_compactSkewCore S (m + 1) le_rfl)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S (m + 1) le_rfl hdeg hf0 hfq)
  have hdom : ((hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).rpow
      (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
      (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2)).domain =
      (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure.domain := by
    have hr := rpow_half_downBlockFriedrichs_domain_eq_closure_codiff S m (Nat.le_succ m)
      (hk1 := le_rfl) hdeg
    have hcongr := rpow_congr_op (hodgeBlockFriedrichs_top_eq_down S hdeg)
      (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
      (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
      (isSelfAdjoint_downBlockFriedrichs S (m + 1) le_rfl hdeg)
      (isNonnegative_downBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2)
    exact (congrArg LinearPMap.domain hcongr).trans hr
  rw [hker]
  constructor
  · intro hu
    obtain ⟨y, rfl, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    obtain ⟨hu_dn, heq⟩ := norm_sq_rpow_half_hodgeBlockFriedrichs_top S hdeg y.2
    rw [hy0, norm_zero, zero_pow two_ne_zero] at heq
    have hdn : (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure ⟨y.1, hu_dn⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)
    exact LinearPMap.mem_ker_iff.mpr ⟨⟨y.1, hu_dn⟩, rfl, hdn⟩
  · intro hu
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp hu
    have hu_dom : u ∈ ((hodgeBlockFriedrichs S (m + 1) le_rfl hdeg).rpow
        (isSelfAdjoint_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg)
        (isNonnegative_hodgeBlockFriedrichs S (m + 1) le_rfl hdeg) (1 / 2)).domain := by
      rw [hdom, hy]; exact y.2
    obtain ⟨hu_dn, heq⟩ := norm_sq_rpow_half_hodgeBlockFriedrichs_top S hdeg hu_dom
    have he : (⟨u, hu_dn⟩ : (codiffPMap S m (Nat.le_succ m) (hk1 := le_rfl)).closure.domain) =
        y := Subtype.ext hy
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨u, hu_dom⟩, rfl, norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    rw [heq, he, hy0, norm_zero, zero_pow two_ne_zero]

private theorem downBlockClosedForm_zero_eq (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (x y : downBlockFormSpace S 0 hk) : downBlockClosedForm S 0 hk x y = 0 := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (downBlockClosedForm S 0 hk x).continuous continuous_const) fun v ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_closedForm_left _) continuous_const) fun u ↦ ?_
  rw [downBlockClosedForm_apply, closedForm_coe]
  simp only [downBlockForm_zero, LinearMap.zero_apply]

private theorem upBlockClosedForm_top_eq (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x y : upBlockFormSpace S n le_rfl hdeg) :
    upBlockClosedForm S n le_rfl hdeg x y = 0 := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (upBlockClosedForm S n le_rfl hdeg x).continuous continuous_const) fun v ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_closedForm_left _) continuous_const) fun u ↦ ?_
  rw [upBlockClosedForm_apply, closedForm_coe, upBlockForm_apply]
  simp only [lt_self_iff_false, ↓reduceDIte]

theorem downBlockFriedrichs_zero_apply (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : (downBlockFriedrichs S 0 hk hdeg).domain) :
    downBlockFriedrichs S 0 hk hdeg u = 0 := by
  obtain ⟨x, hx, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed (fun _ hf0 hfq ↦ downBlockForm_closable S 0 hk hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S 0 hk)) u
  refine MagneticSchrodinger.formOperator_apply_eq
    (injective_formEmbed (fun _ hf0 hfq ↦ downBlockForm_closable S 0 hk hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S 0 hk)) u hx fun v ↦ ?_
  rw [inner_zero_right, ← downBlockClosedForm_apply, downBlockClosedForm_zero_eq]

theorem upBlockFriedrichs_top_apply (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (u : (upBlockFriedrichs S n le_rfl hdeg).domain) :
    upBlockFriedrichs S n le_rfl hdeg u = 0 := by
  obtain ⟨x, hx, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed (fun _ hf0 hfq ↦ upBlockForm_closable S n le_rfl hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S n le_rfl)) u
  refine MagneticSchrodinger.formOperator_apply_eq
    (injective_formEmbed (fun _ hf0 hfq ↦ upBlockForm_closable S n le_rfl hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S n le_rfl)) u hx fun v ↦ ?_
  rw [inner_zero_right, ← upBlockClosedForm_apply, upBlockClosedForm_top_eq]

/-- **Remark (`rem:4-7-forms`)**, sharp operator sum on the form intersection:
for `u ∈ D[\mathfrak{q}_k] ∩ D((\mathbf{L}_k^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_k^+)^{\mathrm{F}})`,
one has `u ∈ D(\Delta_k^{\mathrm{F}})` and
`\Delta_k^{\mathrm{F}} u = (\mathbf{L}_k^-)^{\mathrm{F}} u + (\mathbf{L}_k^+)^{\mathrm{F}} u`. -/
theorem hodgeBlockFriedrichs_eq_add_on_inter (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {u : WeightedL2Cochain S k hk}
    (hu_form : u ∈ Set.range (hodgeBlockFormEmbed S k hk hdeg))
    (hu_dn : u ∈ (downBlockFriedrichs S k hk hdeg).domain)
    (hu_up : u ∈ (upBlockFriedrichs S k hk hdeg).domain) :
    ∃ hu : u ∈ (hodgeBlockFriedrichs S k hk hdeg).domain,
      hodgeBlockFriedrichs S k hk hdeg ⟨u, hu⟩ =
        downBlockFriedrichs S k hk hdeg ⟨u, hu_dn⟩ +
          upBlockFriedrichs S k hk hdeg ⟨u, hu_up⟩ := by
  obtain ⟨x, hx⟩ := hu_form
  obtain ⟨x_dn, hx_dn, hdn_f⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S k hk)) ⟨u, hu_dn⟩
  obtain ⟨x_up, hx_up, hup_f⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S k hk)) ⟨u, hu_up⟩
  have hdn_inj := injective_formEmbed (q₀ := downBlockForm S k hk)
    (hq₀_herm := downBlockForm_conj_symm S k hk)
    (hq₀_nonneg := fun w ↦ (downBlockForm_nonneg S k hk w).1)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)
  have hup_inj := injective_formEmbed (q₀ := upBlockForm S k hk hdeg)
    (hq₀_herm := upBlockForm_conj_symm S k hk hdeg)
    (hq₀_nonneg := fun w ↦ (upBlockForm_nonneg S k hk hdeg w).1)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)
  have hxd : hodgeToDownFormSpace S k hk hdeg x = x_dn := hdn_inj <| by
    rw [← downBlockFormEmbed_def, downBlockFormEmbed_hodgeToDownFormSpace, hx]
    simpa only [downBlockFormEmbed_apply] using hx_dn.symm
  have hxu : hodgeToUpFormSpace S k hk hdeg x = x_up := hup_inj <| by
    rw [← upBlockFormEmbed_def, upBlockFormEmbed_hodgeToUpFormSpace, hx]
    simpa only [upBlockFormEmbed_apply] using hx_up.symm
  let f := downBlockFriedrichs S k hk hdeg ⟨u, hu_dn⟩ + upBlockFriedrichs S k hk hdeg ⟨u, hu_up⟩
  have hf : ∀ v : hodgeBlockFormSpace S k hk hdeg,
      hodgeBlockClosedForm S k hk hdeg v x = ⟪hodgeBlockFormEmbed S k hk hdeg v, f⟫_ℂ := fun v ↦ by
    rw [hodgeBlockClosedForm_eq_add_down_up, hxd, hxu, inner_add_right]
    have h1 : downBlockClosedForm S k hk (hodgeToDownFormSpace S k hk hdeg v) x_dn =
        ⟪downBlockFormEmbed S k hk (hodgeToDownFormSpace S k hk hdeg v),
          downBlockFriedrichs S k hk hdeg ⟨u, hu_dn⟩⟫_ℂ :=
      hdn_f (hodgeToDownFormSpace S k hk hdeg v)
    have h2 : upBlockClosedForm S k hk hdeg (hodgeToUpFormSpace S k hk hdeg v) x_up =
        ⟪upBlockFormEmbed S k hk hdeg (hodgeToUpFormSpace S k hk hdeg v),
          upBlockFriedrichs S k hk hdeg ⟨u, hu_up⟩⟫_ℂ :=
      hup_f (hodgeToUpFormSpace S k hk hdeg v)
    rw [downBlockFormEmbed_hodgeToDownFormSpace] at h1
    rw [upBlockFormEmbed_hodgeToUpFormSpace] at h2
    exact congrArg₂ (· + ·) h1 h2
  have hu : u ∈ (hodgeBlockFriedrichs S k hk hdeg).domain := by
    rw [hodgeBlockFriedrichs_def, closableFormOp_def,
      MagneticSchrodinger.mem_formOperator_domain_iff]
    refine ⟨x, ?_, f, fun v ↦ ?_⟩
    · simpa only [hodgeBlockFormEmbed_apply] using hx
    · simpa only [hodgeBlockClosedForm_apply, hodgeBlockFormEmbed_apply] using hf v
  refine ⟨hu, MagneticSchrodinger.formOperator_apply_eq
    (injective_formEmbed (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S k hk)) ⟨u, hu⟩ hx fun v ↦ ?_⟩
  simpa only [hodgeBlockClosedForm_apply, hodgeBlockFormEmbed_apply] using hf v

/-- **Remark (`rem:4-7-forms`)**, unconditional operator sum when
`D[\mathfrak{q}_k^-] \cap D[\mathfrak{q}_k^+] \subseteq D[\mathfrak{q}_k]`. -/
theorem hodgeBlockFriedrichs_eq_add_on_inter_of_form_domain_le (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (hsub : Set.range (downBlockFormEmbed S k hk) ∩ Set.range (upBlockFormEmbed S k hk hdeg) ⊆
      Set.range (hodgeBlockFormEmbed S k hk hdeg))
    {u : WeightedL2Cochain S k hk}
    (hu_dn : u ∈ (downBlockFriedrichs S k hk hdeg).domain)
    (hu_up : u ∈ (upBlockFriedrichs S k hk hdeg).domain) :
    ∃ hu : u ∈ (hodgeBlockFriedrichs S k hk hdeg).domain,
      hodgeBlockFriedrichs S k hk hdeg ⟨u, hu⟩ =
        downBlockFriedrichs S k hk hdeg ⟨u, hu_dn⟩ +
          upBlockFriedrichs S k hk hdeg ⟨u, hu_up⟩ := by
  have hu_form : u ∈ Set.range (hodgeBlockFormEmbed S k hk hdeg) := by
    refine hsub ⟨?_, ?_⟩
    · rw [← mem_rpow_half_downBlockFriedrichs_domain_iff S k hk hdeg]
      exact LinearPMap.rpow_domain_le_of_le (isSelfAdjoint_downBlockFriedrichs S k hk hdeg)
        (isNonnegative_downBlockFriedrichs S k hk hdeg) (p := 1) (q := 1 / 2)
        (by norm_num) (by norm_num)
        (by rwa [LinearPMap.rpow_one])
    · rw [← mem_rpow_half_upBlockFriedrichs_domain_iff S k hk hdeg]
      exact LinearPMap.rpow_domain_le_of_le (isSelfAdjoint_upBlockFriedrichs S k hk hdeg)
        (isNonnegative_upBlockFriedrichs S k hk hdeg) (p := 1) (q := 1 / 2)
        (by norm_num) (by norm_num)
        (by rwa [LinearPMap.rpow_one])
  exact hodgeBlockFriedrichs_eq_add_on_inter S k hk hdeg hu_form hu_dn hu_up

/-- **Remark (`rem:4-7-forms`)**, unconditional operator sum at degree `k = 0`. -/
theorem hodgeBlockFriedrichs_zero_eq_add (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {u : WeightedL2Cochain S 0 hk}
    (hu_dn : u ∈ (downBlockFriedrichs S 0 hk hdeg).domain)
    (hu_up : u ∈ (upBlockFriedrichs S 0 hk hdeg).domain) :
    ∃ hu : u ∈ (hodgeBlockFriedrichs S 0 hk hdeg).domain,
      hodgeBlockFriedrichs S 0 hk hdeg ⟨u, hu⟩ =
        downBlockFriedrichs S 0 hk hdeg ⟨u, hu_dn⟩ +
          upBlockFriedrichs S 0 hk hdeg ⟨u, hu_up⟩ := by
  have heq := hodgeBlockFriedrichs_zero_eq_up S hk hdeg
  have hu : u ∈ (hodgeBlockFriedrichs S 0 hk hdeg).domain := heq ▸ hu_up
  refine ⟨hu, ?_⟩
  rw [downBlockFriedrichs_zero_apply, zero_add]
  exact (LinearPMap.ext_iff.mp heq).2 (hf := hu) (hg := hu_up)

/-- **Remark (`rem:4-7-forms`)**, unconditional operator sum at top degree `k = n`. -/
theorem hodgeBlockFriedrichs_top_eq_add (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) {u : WeightedL2Cochain S n le_rfl}
    (hu_dn : u ∈ (downBlockFriedrichs S n le_rfl hdeg).domain)
    (hu_up : u ∈ (upBlockFriedrichs S n le_rfl hdeg).domain) :
    ∃ hu : u ∈ (hodgeBlockFriedrichs S n le_rfl hdeg).domain,
      hodgeBlockFriedrichs S n le_rfl hdeg ⟨u, hu⟩ =
        downBlockFriedrichs S n le_rfl hdeg ⟨u, hu_dn⟩ +
          upBlockFriedrichs S n le_rfl hdeg ⟨u, hu_up⟩ := by
  have heq := hodgeBlockFriedrichs_top_eq_down S hdeg
  have hu : u ∈ (hodgeBlockFriedrichs S n le_rfl hdeg).domain := heq ▸ hu_dn
  refine ⟨hu, ?_⟩
  rw [upBlockFriedrichs_top_apply, add_zero]
  exact (LinearPMap.ext_iff.mp heq).2 (hf := hu) (hg := hu_dn)

end FriedrichsKernelsAndOperatorSum

end Papers.arxiv_2510_15546
