module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025v1, https://arxiv.org/abs/2504.15025v1, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.EntanglementMeasures

/-!
# Computational Entanglement Measures and Asymptotic Chain (`arXiv:2504.15025v1`, §2.2 & §5.2)

This module formalizes Definitions 2.9–2.12 (`main.tex:322–355`) for unkeyed and uniform keyed
computational one-shot entanglement cost and distillable entanglement, the asymptotic IID
computational measures `Ê_C^∞` and `Ê_D^∞` (`main.tex:733–736`), the full ordering
`Ê_D^∞ ≤ E_D^∞ ≤ E_R^∞ ≤ E_C^∞ ≤ Ê_C^∞` (`main.tex:743`), and the relaxation inequality
`d - c ≤ E_R^∞(ϕ) - E_R^∞(ψ)` (`main.tex:739–743`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

section ComputationalEntanglementMeasures

/-! ### Definitions 2.9–2.12 and asymptotic computational entanglement chain (`main.tex:733–743`) -/

/-- **Computational one-shot entanglement cost** (Definition 2.9, `main.tex:322–327`):
`Ê_C^ε({ρ^λ}) ≤ c` iff there exists an efficient LOCC family `{Γ^λ}` taking `c(λ)` EPR pairs
and outputting `nA(λ) + nB(λ)` qubits such that `1 - F(ρ^λ, Γ^λ(Φ^{⊗ c(λ)})) ≤ ε(λ)` for all
`λ ≥ 1`. -/
@[expose] def CompOneShotEntanglementCostLe (nA nB : ℕ → ℕ) (ε : ℕ → ℝ)
    (ρ : ∀ lam : ℕ, Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
      ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ)
    (c : ℕ → ℕ) : Prop :=
  ∃ Γ : EfficientLOCCFamily c c nA nB,
    ∀ lam : ℕ, 1 ≤ lam →
      1 - fidelity (ρ lam) ((Γ.circuits lam).apply (eprState (c lam))) ≤ ε lam

/-- **Computational one-shot distillable entanglement** (Definition 2.10,
`def:entanglement-distillable-wo-key`, `main.tex:329–335`):
`Ê_D^ε({ρ^λ}) ≥ d` iff there exists an efficient LOCC family `{Γ^λ}` taking `nA(λ) + nB(λ)`
qubits and outputting `2 d(λ)` qubits such that `1 - F(Γ^λ(ρ^λ), Φ^{⊗ d(λ)}) ≤ ε(λ)` for all
`λ ≥ 1`. -/
@[expose] def CompOneShotDistillableEntanglementGe (nA nB : ℕ → ℕ) (ε : ℕ → ℝ)
    (ρ : ∀ lam : ℕ, Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
      ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ)
    (d : ℕ → ℕ) : Prop :=
  ∃ Γ : EfficientLOCCFamily nA nB d d,
    ∀ lam : ℕ, 1 ≤ lam →
      1 - fidelity ((Γ.circuits lam).apply (ρ lam)) (eprState (d lam)) ≤ ε lam

/-- **Uniform computational one-shot distillable entanglement** (Definition 2.11,
`def:cmpdistent`, `main.tex:340–347`):
`Ê_D^ε({k, ρ^k}) ≥ d` iff there exists an efficient LOCC family `{Γ^λ}` taking
`(|k⟩⟨k|_{A'} ⊗ ρ^k_{AB} ⊗ |k⟩⟨k|_{B'})` and outputting `2 d(λ)` qubits with
`1 - F(Γ^λ(k, ρ^k), Φ^{⊗ d(λ)}) ≤ ε(λ)` for all `λ ≥ 1` and all `k ∈ {0, 1}^{κ(λ)}`. -/
@[expose] def UniformCompOneShotDistillableEntanglementGe (κ nA nB : ℕ → ℕ) (ε : ℕ → ℝ)
    (ρ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ)
    (d : ℕ → ℕ) : Prop :=
  ∃ Γ : EfficientLOCCFamily (fun lam => κ lam + nA lam) (fun lam => κ lam + nB lam) d d,
    ∀ lam : ℕ, 1 ≤ lam → ∀ k : Fin (κ lam) → Bool,
      1 - fidelity ((Γ.circuits lam).apply (keyedInputState k (ρ lam k))) (eprState (d lam)) ≤
        ε lam

/-- **Uniform computational one-shot entanglement cost** (Definition 2.12,
`def:comptentcost`, `main.tex:349–355`):
`Ê_C^ε({k, ρ^k}) ≤ c` iff there exists an efficient LOCC family `{Γ^λ}` taking
`(|k⟩⟨k|_{A'} ⊗ Φ^{⊗ c(λ)} ⊗ |k⟩⟨k|_{B'})` and outputting `nA(λ) + nB(λ)` qubits with
`1 - F(ρ^k, Γ^λ(k, Φ^{⊗ c(λ)})) ≤ ε(λ)` for all `λ ≥ 1` and all `k ∈ {0, 1}^{κ(λ)}`. -/
@[expose] def UniformCompOneShotEntanglementCostLe (κ nA nB : ℕ → ℕ) (ε : ℕ → ℝ)
    (ρ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ)
    (c : ℕ → ℕ) : Prop :=
  ∃ Γ : EfficientLOCCFamily (fun lam => κ lam + c lam) (fun lam => κ lam + c lam) nA nB,
    ∀ lam : ℕ, 1 ≤ lam → ∀ k : Fin (κ lam) → Bool,
      1 - fidelity (ρ lam k) ((Γ.circuits lam).apply (keyedInputState k (eprState (c lam)))) ≤
        ε lam

/-- Key-free computational one-shot distillable entanglement of a keyed family (as invoked in
Lemma 5.7, `main.tex:781–782`): an efficient LOCC family *without* access to the key `k` distilling
`d(λ)` EPR pairs from every `ρ^k`. -/
@[expose] def KeyFreeCompOneShotDistillableEntanglementGe (κ nA nB : ℕ → ℕ) (ε : ℕ → ℝ)
    (ρ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ)
    (d : ℕ → ℕ) : Prop :=
  ∃ Γ : EfficientLOCCFamily nA nB d d,
    ∀ lam : ℕ, 1 ≤ lam → ∀ k : Fin (κ lam) → Bool,
      1 - fidelity ((Γ.circuits lam).apply (ρ lam k)) (eprState (d lam)) ≤ ε lam

/-- Information-theoretic cost is always bounded above by uniform computational cost. -/
theorem oneShotEntanglementCost_le_of_uniformComp {κ nA nB : ℕ → ℕ} {ε : ℕ → ℝ}
    {ρ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ}
    {c : ℕ → ℕ} (h : UniformCompOneShotEntanglementCostLe κ nA nB ε ρ c)
    {lam : ℕ} (hlam : 1 ≤ lam) (k : Fin (κ lam) → Bool) :
    oneShotEntanglementCost (ε lam) (ρ lam k) ≤ (c lam : ℝ) := by
  obtain ⟨Γ, hΓ⟩ := h
  let Γ_unkeyed : LOCCMap (Fin (c lam) → Bool) (Fin (c lam) → Bool)
      (Fin (nA lam) → Bool) (Fin (nB lam) → Bool) :=
    (Γ.circuits lam).toLOCCMap.comp (loccMap_attachKey k)
  refine oneShotEntanglementCost_le Γ_unkeyed ?_
  rw [LOCCMap.comp_apply, loccMap_attachKey_apply, ← LOCCCircuit.apply_eq_toLOCCMap]
  exact hΓ lam hlam k

/-- Information-theoretic distillable entanglement is always bounded below by uniform computational
distillable entanglement (for `ε(λ) < 1`). -/
theorem le_oneShotDistillableEntanglement_of_uniformComp {κ nA nB : ℕ → ℕ} {ε : ℕ → ℝ}
    {ρ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ}
    {d : ℕ → ℕ} (h : UniformCompOneShotDistillableEntanglementGe κ nA nB ε ρ d)
    {lam : ℕ} (hlam : 1 ≤ lam) (hε1 : ε lam < 1) (k : Fin (κ lam) → Bool)
    (hρ : IsDensityMatrix (ρ lam k)) :
    (d lam : ℝ) ≤ oneShotDistillableEntanglement (ε lam) (ρ lam k) := by
  obtain ⟨Γ, hΓ⟩ := h
  let Γ_unkeyed : LOCCMap (Fin (nA lam) → Bool) (Fin (nB lam) → Bool)
      (Fin (d lam) → Bool) (Fin (d lam) → Bool) :=
    (Γ.circuits lam).toLOCCMap.comp (loccMap_attachKey k)
  refine le_oneShotDistillableEntanglement hε1 hρ Γ_unkeyed ?_
  rw [LOCCMap.comp_apply, loccMap_attachKey_apply, ← LOCCCircuit.apply_eq_toLOCCMap]
  exact hΓ lam hlam k

/-- Computational one-shot entanglement cost of a single `nA + nB`-qubit state at gate budget `G`
(used to define the asymptotic IID computational measure `Ê_C^∞` in `main.tex:734`). -/
noncomputable def boundedCompOneShotEntanglementCost (nA nB G : ℕ) (ε : ℝ)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℕ) (C : LOCCCircuit c c nA nB),
    C.gateCount ≤ G ∧ r = (c : ℝ) ∧ 1 - fidelity ρ (C.apply (eprState c)) ≤ ε}

/-- Computational one-shot distillable entanglement of a single `nA + nB`-qubit state at gate
budget `G` (used to define the asymptotic IID computational measure `Ê_D^∞` in `main.tex:735`). -/
noncomputable def boundedCompOneShotDistillableEntanglement (nA nB G : ℕ) (ε : ℝ)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (d : ℕ) (C : LOCCCircuit nA nB d d),
    C.gateCount ≤ G ∧ r = (d : ℝ) ∧ 1 - fidelity (C.apply ρ) (eprState d) ≤ ε}

/-- Reindex a `t`-copy bipartite power `(Fin t → Fin nA → Bool) × (Fin t → Fin nB → Bool)` onto
flat qubit registers `(Fin (t * nA) → Bool) × (Fin (t * nB) → Bool)`. -/
@[expose] def flatPowerEquiv (t n : ℕ) : (Fin t → Fin n → Bool) ≃ (Fin (t * n) → Bool) :=
  (Equiv.curry (Fin t) (Fin n) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem flatPowerEquiv_symm_apply {t n : ℕ} (f : Fin (t * n) → Bool) (j : Fin t) (i : Fin n) :
    (flatPowerEquiv t n).symm f j i = f (finProdFinEquiv (j, i)) := by
  simp [flatPowerEquiv]

/-- Flattened `t`-copy bipartite power `ρ^{⊗ t}` on
`(Fin (t * nA) → Bool) × (Fin (t * nB) → Bool)`. -/
noncomputable def flatBipartitePower {nA nB : ℕ}
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) (t : ℕ) :
    Matrix ((Fin (t * nA) → Bool) × (Fin (t * nB) → Bool))
      ((Fin (t * nA) → Bool) × (Fin (t * nB) → Bool)) ℂ :=
  Matrix.reindex (Equiv.prodCongr (flatPowerEquiv t nA) (flatPowerEquiv t nB))
    (Equiv.prodCongr (flatPowerEquiv t nA) (flatPowerEquiv t nB)) (bipartitePower ρ t)

/-- **Asymptotic IID computational entanglement cost** (`main.tex:734`, repaired with `sup` over
`ε ∈ (0, 1]`) for a state `ρ` with polynomial gate-budget function `G : ℕ → ℕ` on `t` copies. -/
noncomputable def asymptoticCompEntanglementCost {nA nB : ℕ} (G : ℕ → ℕ)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
    x = Filter.limsup (fun t : ℕ =>
      boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G t) ε (flatBipartitePower ρ t) /
        (t : ℝ)) Filter.atTop}

/-- **Asymptotic IID computational distillable entanglement** (`main.tex:735`) for a state `ρ` with
polynomial gate-budget function `G : ℕ → ℕ` on `t` copies. -/
noncomputable def asymptoticCompDistillableEntanglement {nA nB : ℕ} (G : ℕ → ℕ)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    x = Filter.liminf (fun t : ℕ =>
      boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
        (flatBipartitePower ρ t) / (t : ℝ)) Filter.atTop}

/-- Fidelity is invariant under simultaneous basis reindexing `Matrix.reindex e e`. -/
theorem fidelity_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {ρ σ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = fidelity ρ σ := by
  let V : Matrix β α ℂ := Matrix.of fun y x => if e x = y then 1 else 0
  have hVtV : Vᴴ * V = 1 := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e x₁)]
    · by_cases h : x₁ = x₂
      · subst h; simp
      · have hne : e x₂ ≠ e x₁ := fun h' => h (e.injective h'.symm)
        simp [h, hne]
    · intro y _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hVVt : V * Vᴴ = 1 := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm y₁)]
    · by_cases h : y₁ = y₂
      · subst h; simp
      · simp [h]
    · intro x _ hne
      have : e x ≠ y₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hreidx : ∀ M : Matrix α α ℂ, Matrix.reindex e e M = V * M * Vᴴ := by
    intro M; ext y₁ y₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
      V, of_apply]
    rw [Finset.sum_eq_single (e.symm y₂)]
    · rw [Finset.sum_eq_single (e.symm y₁)]
      · simp
      · intro x _ hne
        have : e x ≠ y₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne
      have : e x ≠ y₂ := fun h => hne (by rw [← h, e.symm_apply_apply])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsqrt : ∀ {M : Matrix α α ℂ} (hM : M.PosSemidef),
      CFC.sqrt (Matrix.reindex e e M) = V * CFC.sqrt M * Vᴴ := by
    intro M hM
    have hM_nn : (0 : Matrix α α ℂ) ≤ M := hM.nonneg
    have hre_psd : (Matrix.reindex e e M).PosSemidef := by
      rw [hreidx]; exact hM.mul_mul_conjTranspose_same V
    have hs_psd : (V * CFC.sqrt M * Vᴴ).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).mul_mul_conjTranspose_same V
    have hsq : (V * CFC.sqrt M * Vᴴ) * (V * CFC.sqrt M * Vᴴ) = Matrix.reindex e e M := by
      calc
        (V * CFC.sqrt M * Vᴴ) * (V * CFC.sqrt M * Vᴴ)
          = V * CFC.sqrt M * (Vᴴ * V) * CFC.sqrt M * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (CFC.sqrt M * CFC.sqrt M) * Vᴴ := by
            rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.reindex e e M := by rw [CFC.sqrt_mul_sqrt_self M hM_nn, hreidx]
    exact (CFC.sqrt_eq_iff (Matrix.reindex e e M) (V * CFC.sqrt M * Vᴴ) hre_psd.nonneg
      hs_psd.nonneg).mpr hsq
  rw [fidelity_eq_rootFidelity_sq, fidelity_eq_rootFidelity_sq]
  congr 1
  simp only [rootFidelity, hsqrt hρ, hsqrt hσ]
  have hmul : (V * CFC.sqrt ρ * Vᴴ) * (V * CFC.sqrt σ * Vᴴ) =
      V * (CFC.sqrt ρ * CFC.sqrt σ) * Vᴴ := by
    calc
      (V * CFC.sqrt ρ * Vᴴ) * (V * CFC.sqrt σ * Vᴴ)
        = V * CFC.sqrt ρ * (Vᴴ * V) * CFC.sqrt σ * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt ρ * CFC.sqrt σ) * Vᴴ := by
          rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.traceNorm_isometry_conj hVtV]

theorem oneShotEntanglementCost_bipartitePower_le_boundedComp {nA nB t G : ℕ} {ε : ℝ}
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ)
    (hne : {r : ℝ | ∃ (c : ℕ) (C : LOCCCircuit c c (t * nA) (t * nB)),
      C.gateCount ≤ G ∧ r = (c : ℝ) ∧
      1 - fidelity (flatBipartitePower ρ t) (C.apply (eprState c)) ≤ ε}.Nonempty) :
    oneShotEntanglementCost ε (bipartitePower ρ t) ≤
      boundedCompOneShotEntanglementCost (t * nA) (t * nB) G ε (flatBipartitePower ρ t) := by
  rw [boundedCompOneShotEntanglementCost]
  refine le_csInf hne ?_
  rintro r ⟨c, C, _, rfl, hfid⟩
  let eA := flatPowerEquiv t nA
  let eB := flatPowerEquiv t nB
  let Γ : LOCCMap (Fin c → Bool) (Fin c → Bool) (Fin t → Fin nA → Bool) (Fin t → Fin nB → Bool) :=
    (LOCCMap.reindex eA.symm eB.symm).comp C.toLOCCMap
  refine oneShotEntanglementCost_le Γ ?_
  have hfid_eq : fidelity (bipartitePower ρ t) (Γ.apply (eprState c)) =
      fidelity (flatBipartitePower ρ t) (C.apply (eprState c)) := by
    have hre : Γ.apply (eprState c) =
        Matrix.reindex (Equiv.prodCongr eA.symm eB.symm) (Equiv.prodCongr eA.symm eB.symm)
          (C.apply (eprState c)) := by
      rw [LOCCMap.comp_apply, LOCCMap.reindex_apply, ← LOCCCircuit.apply_eq_toLOCCMap]
    rw [hre, flatBipartitePower]
    have hρt := isDensityMatrix_bipartitePower hρ t
    have hC := C.isDensityMatrix_apply (isDensityMatrix_eprState c)
    have hback := fidelity_reindex (Equiv.prodCongr eA eB) hρt.posSemidef
      (by
        have hre_dens : IsDensityMatrix (Matrix.reindex (Equiv.prodCongr eA.symm eB.symm)
            (Equiv.prodCongr eA.symm eB.symm) (C.apply (eprState c))) :=
          isDensityMatrix_reindex _ hC
        exact hre_dens.posSemidef)
    rw [← hback]
    congr 1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hfid_eq]
  exact hfid

theorem boundedComp_le_oneShotDistillableEntanglement_bipartitePower {nA nB t G : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ) :
    boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) G ε (flatBipartitePower ρ t) ≤
      oneShotDistillableEntanglement ε (bipartitePower ρ t) := by
  rw [boundedCompOneShotDistillableEntanglement]
  by_cases hne : {r : ℝ | ∃ (d : ℕ) (C : LOCCCircuit (t * nA) (t * nB) d d),
      C.gateCount ≤ G ∧ r = (d : ℝ) ∧
      1 - fidelity (C.apply (flatBipartitePower ρ t)) (eprState d) ≤ ε}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨d, C, _, rfl, hfid⟩
    let eA := flatPowerEquiv t nA
    let eB := flatPowerEquiv t nB
    let Γ : LOCCMap (Fin t → Fin nA → Bool) (Fin t → Fin nB → Bool)
        (Fin d → Bool) (Fin d → Bool) :=
      C.toLOCCMap.comp (LOCCMap.reindex eA eB)
    refine le_oneShotDistillableEntanglement hε1 (isDensityMatrix_bipartitePower hρ t) Γ ?_
    rw [LOCCMap.comp_apply, LOCCMap.reindex_apply, ← LOCCCircuit.apply_eq_toLOCCMap]
    exact hfid
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact oneShotDistillableEntanglement_nonneg hε0 hε1 (isDensityMatrix_bipartitePower hρ t)

private theorem relativeEntropyOfEntanglement_bipartitePower_le {nA nB : ℕ}
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ) (k : ℕ) :
    relativeEntropyOfEntanglement (bipartitePower ρ k) ≤
      (k : ℝ) * relativeEntropyOfEntanglement ρ := by
  have hsub := subadditive_relativeEntropyOfEntanglement_bipartitePower hρ
  induction k with
  | zero =>
    have hsep0 : IsSeparable (bipartitePower ρ 0) := by
      have h1 : bipartitePower ρ 0 = (1 : Matrix (Fin 0 → Fin nA → Bool) _ ℂ) ⊗ₖ
          (1 : Matrix (Fin 0 → Fin nB → Bool) _ ℂ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        have ha : a₁ = a₂ := Subsingleton.elim _ _
        have hb : b₁ = b₂ := Subsingleton.elim _ _
        subst ha hb
        simp [bipartitePower_apply, kroneckerMap_apply]
      rw [h1]
      exact isSeparable_kronecker ⟨PosSemidef.one, by simp [trace_one]⟩
        ⟨PosSemidef.one, by simp [trace_one]⟩
    rw [relativeEntropyOfEntanglement_eq_zero_of_isSeparable hsep0]; simp
  | succ k ih =>
    have hs := hsub k 1
    dsimp only at hs
    have h1eq : relativeEntropyOfEntanglement (bipartitePower ρ 1) =
        relativeEntropyOfEntanglement ρ := by
      let eA : (Fin 1 → Fin nA → Bool) ≃ (Fin nA → Bool) := Equiv.funUnique (Fin 1) _
      let eB : (Fin 1 → Fin nB → Bool) ≃ (Fin nB → Bool) := Equiv.funUnique (Fin 1) _
      rw [← relativeEntropyOfEntanglement_reindex_prodCongr eA eB
        (isDensityMatrix_bipartitePower hρ 1)]
      congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, bipartitePower_apply, eA, eB]
    rw [h1eq] at hs; push_cast; linarith

/-- **Computational-to-information-theoretic chain for distillable entanglement** (`main.tex:743`):
`Ê_D^∞(ρ) ≤ E_D^∞(ρ) ≤ E_R^∞(ρ)` for every qubit bipartite state `ρ` and budget `G`. -/
theorem asymptoticCompDistillableEntanglement_le_asymptoticDistillable {nA nB : ℕ} (G : ℕ → ℕ)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ) :
    asymptoticCompDistillableEntanglement G ρ ≤ asymptoticDistillableEntanglement ρ := by
  have hbdd_comp : BddBelow {x : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      x = Filter.liminf (fun t : ℕ =>
        boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
          (flatBipartitePower ρ t) / (t : ℝ)) Filter.atTop} := by
    refine ⟨0, ?_⟩
    rintro x ⟨ε, ⟨hε0, hε1⟩, rfl⟩
    have hnn : ∀ t : ℕ, 0 ≤ boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
        (flatBipartitePower ρ t) / (t : ℝ) := fun t =>
      div_nonneg (Real.sSup_nonneg fun r ⟨d, _, _, hr, _⟩ => hr ▸ Nat.cast_nonneg d)
        (Nat.cast_nonneg t)
    have hbdd_abv : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
          (flatBipartitePower ρ t) / (t : ℝ)) := by
      refine ⟨(relativeEntropyOfEntanglement ρ + 1) / (1 - ε), Filter.eventually_map.mpr ?_⟩
      refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
      have hle := boundedComp_le_oneShotDistillableEntanglement_bipartitePower
        (t := t) (G := G t) hε0.le hε1 hρ
      have hdt := oneShotDistillableEntanglement_le_div hε0.le hε1
        (isDensityMatrix_bipartitePower hρ t)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have h1e : 0 < 1 - ε := sub_pos.mpr hε1
      have hER_le := relativeEntropyOfEntanglement_bipartitePower_le hρ t
      have hdiv : boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
          (flatBipartitePower ρ t) / (t : ℝ) ≤
          (relativeEntropyOfEntanglement (bipartitePower ρ t) + 1) / (1 - ε) / (t : ℝ) :=
        div_le_div_of_nonneg_right (hle.trans hdt) ht_pos.le
      refine hdiv.trans ?_
      rw [div_div, div_le_div_iff₀ (mul_pos h1e ht_pos) h1e]
      nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
    have hle := Filter.liminf_le_liminf (Filter.Eventually.of_forall hnn)
      (tendsto_const_nhds (x := (0 : ℝ))).isBoundedUnder_ge hbdd_abv.isCoboundedUnder_ge
    simpa [Filter.liminf_const] using hle
  rw [asymptoticDistillableEntanglement_eq]
  refine le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro x ⟨ε, hε, rfl⟩
  refine (csInf_le hbdd_comp ⟨ε, hε, rfl⟩).trans ?_
  have hle_ev : ∀ᶠ t : ℕ in Filter.atTop,
      boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
          (flatBipartitePower ρ t) / (t : ℝ) ≤
        oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ) :=
    Filter.Eventually.of_forall fun t =>
      div_le_div_of_nonneg_right
        (boundedComp_le_oneShotDistillableEntanglement_bipartitePower hε.1.le hε.2 hρ)
        (Nat.cast_nonneg t)
  have hbdd_blw : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
      boundedCompOneShotDistillableEntanglement (t * nA) (t * nB) (G t) ε
        (flatBipartitePower ρ t) / (t : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t =>
      div_nonneg (Real.sSup_nonneg fun r ⟨d, _, _, hr, _⟩ => hr ▸ Nat.cast_nonneg d)
        (Nat.cast_nonneg t))⟩
  have hbdd_rhs : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
      oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) := by
    refine ⟨(relativeEntropyOfEntanglement ρ + 1) / (1 - ε), Filter.eventually_map.mpr ?_⟩
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
    have hdt := oneShotDistillableEntanglement_le_div hε.1.le hε.2
      (isDensityMatrix_bipartitePower hρ t)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
    have hER_le := relativeEntropyOfEntanglement_bipartitePower_le hρ t
    have hdiv : oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ) ≤
        (relativeEntropyOfEntanglement (bipartitePower ρ t) + 1) / (1 - ε) / (t : ℝ) :=
      div_le_div_of_nonneg_right hdt ht_pos.le
    refine hdiv.trans ?_
    rw [div_div, div_le_div_iff₀ (mul_pos h1e ht_pos) h1e]
    nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  exact Filter.liminf_le_liminf hle_ev hbdd_blw hbdd_rhs.isCoboundedUnder_ge

/-- **Information-theoretic-to-computational chain for entanglement cost** (`main.tex:743`):
`E_R^∞(ρ) ≤ E_C^∞(ρ) ≤ Ê_C^∞(ρ)` whenever the gate budget `G t` admits at least one valid `ε`-cost
LOCC circuit for sufficiently large `t` (with bounded rate). -/
theorem asymptoticEntanglementCost_le_asymptoticComp {nA nB : ℕ} (G : ℕ → ℕ)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ)
    (hfeas : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ᶠ t : ℕ in Filter.atTop,
        {r : ℝ | ∃ (c : ℕ) (C : LOCCCircuit c c (t * nA) (t * nB)),
          C.gateCount ≤ G t ∧ r = (c : ℝ) ∧
          1 - fidelity (flatBipartitePower ρ t) (C.apply (eprState c)) ≤ ε}.Nonempty)
    (hbdd : BddAbove {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G t) ε (flatBipartitePower ρ t) /
          (t : ℝ)) Filter.atTop})
    (hbdd_seq : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G t) ε (flatBipartitePower ρ t) /
          (t : ℝ))) :
    asymptoticEntanglementCost ρ ≤ asymptoticCompEntanglementCost G ρ := by
  rw [asymptoticEntanglementCost_eq]
  refine csSup_le ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
  rintro x ⟨ε, hε, rfl⟩
  refine le_trans ?_ (le_csSup hbdd ⟨ε, hε, rfl⟩)
  have hle_ev : ∀ᶠ t : ℕ in Filter.atTop,
      oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ) ≤
        boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G t) ε (flatBipartitePower ρ t) /
          (t : ℝ) :=
    (hfeas ε hε).mono fun t ht =>
      div_le_div_of_nonneg_right
        (oneShotEntanglementCost_bipartitePower_le_boundedComp hρ ht) (Nat.cast_nonneg t)
  have hbdd_lhs : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
      oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t =>
      div_nonneg (oneShotEntanglementCost_nonneg ε _) (Nat.cast_nonneg t))⟩
  exact Filter.limsup_le_limsup hle_ev hbdd_lhs.isCoboundedUnder_le (hbdd_seq ε hε)

/-- **Relaxation inequality (`main.tex:739–743`)**: any pair of families `(ϕ^{k'}, ψ^k)` whose
asymptotic computational distillable entanglement of `ϕ^{k'}` is at least `d` and asymptotic
computational entanglement cost of `ψ^k` is at most `c` automatically satisfies the `E_R^∞` gap
`d - c ≤ E_R^∞(ϕ^{k'}) - E_R^∞(ψ^k)`. -/
theorem asymptotic_comp_gap_implies_regularisedRelativeEntropy_gap {nA nB : ℕ} (G₁ G₂ : ℕ → ℕ)
    {ϕ ψ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ}
    (hϕ : IsDensityMatrix ϕ) (hψ : IsDensityMatrix ψ)
    {c d : ℝ}
    (hd : d ≤ asymptoticCompDistillableEntanglement G₁ ϕ)
    (hc : asymptoticCompEntanglementCost G₂ ψ ≤ c)
    (hfeas : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ᶠ t : ℕ in Filter.atTop,
        {r : ℝ | ∃ (m : ℕ) (C : LOCCCircuit m m (t * nA) (t * nB)),
          C.gateCount ≤ G₂ t ∧ r = (m : ℝ) ∧
          1 - fidelity (flatBipartitePower ψ t) (C.apply (eprState m)) ≤ ε}.Nonempty)
    (hbdd : BddAbove {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G₂ t) ε (flatBipartitePower ψ t) /
          (t : ℝ)) Filter.atTop})
    (hbdd_seq : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        boundedCompOneShotEntanglementCost (t * nA) (t * nB) (G₂ t) ε (flatBipartitePower ψ t) /
          (t : ℝ))) :
    d - c ≤
      regularisedRelativeEntropyOfEntanglement ϕ - regularisedRelativeEntropyOfEntanglement ψ := by
  have h1 : d ≤ regularisedRelativeEntropyOfEntanglement ϕ :=
    hd.trans ((asymptoticCompDistillableEntanglement_le_asymptoticDistillable G₁ hϕ).trans
      (asymptoticDistillableEntanglement_le_regularisedRelativeEntropy hϕ))
  have h2 : regularisedRelativeEntropyOfEntanglement ψ ≤ c :=
    ((regularisedRelativeEntropy_le_asymptoticEntanglementCost hψ).trans
      (asymptoticEntanglementCost_le_asymptoticComp G₂ hψ hfeas hbdd hbdd_seq)).trans hc
  linarith

end ComputationalEntanglementMeasures

end Papers.arxiv_2504_15025
