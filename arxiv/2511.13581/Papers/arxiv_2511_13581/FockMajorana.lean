module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.BlockMatrices
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Grand Canonical Fock Space, Majorana Operators, and the Hubbard Hamiltonian

Formalizes Section 2.1 (and the half-filling decomposition eq. 4.27nn) of Lehmann (2025),
*Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov
Transformation* (`arXiv:2511.13581v1`).

## Main definitions
* `FockSpace`, `FockMat`, `fockBasis`: grand canonical fermionic Fock space
  $\mathcal{F} = \bigwedge^\bullet \mathbb{C}^{2|\Gamma|}$ and its canonical $4^{|\Gamma|} \times
  4^{|\Gamma|}$ matrix representation.
* `createMat`, `annihilMat`, `numberMat`: fermionic creation, annihilation, and number operators.
* `majoranaA`, `majoranaB`, `majoranaOp`, `majoranaQuad`: self-adjoint Majorana fermion operators
  (eq. n2.7) and skew-symmetric quadratic forms $\frac{i}{4} a^T M a$.
* `hubbardKin`, `hubbardH0`, `hubbardInt`, `hubbardTot`, `hubbardH`: grand canonical Hubbard
  Hamiltonian with pairing $r$ and exchange $s$ terms (eqs. 2.1–2.3, 2.11, Hmain, 2.23).

## Main results
* Fermionic CAR, Hermitian adjointness `annihilMat_eq_conjTranspose`, diagonal number operator
  `numberMat_eq_diagonal`, and `fock_trace_one`.
* Majorana Clifford relations `majoranaOp_clifford`, bilinear identities (eqs. n2.7–n2.12),
  `hubbardH0_eq_majoranaQuad`, `hubbardKin_eq_hubbardH0_add_trace`, `hubbardInt_eq_majorana`,
  and `hubbardH_halfFilling_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open scoped Matrix

section FockSpaceAndCAR

variable {Γ : Type*}

/-- The grand canonical fermionic Fock space
$\mathcal{F} = \bigwedge^\bullet \mathbb{C}^{2|\Gamma|}$ over spin-site modes
`SpinSite Γ = Spin × Γ`. -/
abbrev FockSpace (Γ : Type*) := ExteriorAlgebra ℂ (SpinSite Γ → ℂ)

/-- Operator matrix algebra on grand canonical Fock space, indexed by occupation sets
`Finset (SpinSite Γ)` of cardinality $4^{|\Gamma|}$. -/
abbrev FockMat (Γ : Type*) := Matrix (Finset (SpinSite Γ)) (Finset (SpinSite Γ)) ℂ

/-- Equivalence between `Finset (Lex (SpinSite Γ))` and `Finset (SpinSite Γ)`. -/
def finsetLexEquiv (Γ : Type*) : Finset (Lex (SpinSite Γ)) ≃ Finset (SpinSite Γ) where
  toFun s := s.map toLex.symm.toEmbedding
  invFun s := s.map toLex.toEmbedding
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

/-- Lex-ordered standard basis of single-particle space `SpinSite Γ → ℂ`. -/
noncomputable def singleParticleBasis (Γ : Type*) [Fintype Γ] :
    Module.Basis (Lex (SpinSite Γ)) ℂ (SpinSite Γ → ℂ) :=
  (Pi.basisFun ℂ (SpinSite Γ)).reindex toLex

/-- Canonical Fock occupation-number basis of `FockSpace Γ` indexed by `Finset (SpinSite Γ)`. -/
noncomputable def fockBasis (Γ : Type*) [Fintype Γ] [LinearOrder Γ] :
    Module.Basis (Finset (SpinSite Γ)) ℂ (FockSpace Γ) :=
  (singleParticleBasis Γ).ExteriorAlgebra.reindex (finsetLexEquiv Γ)

/-- Fermionic creation operator $c_{j\sigma}^+$ acting by left exterior multiplication on
`FockSpace Γ`. -/
noncomputable def createOp [DecidableEq Γ] (p : SpinSite Γ) : FockSpace Γ →ₗ[ℂ] FockSpace Γ :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)))

/-- Fermionic annihilation operator $c_{j\sigma}$ acting by left interior contraction on
`FockSpace Γ`. -/
noncomputable def annihilOp (p : SpinSite Γ) : FockSpace Γ →ₗ[ℂ] FockSpace Γ :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinSite Γ → ℂ))) (LinearMap.proj p)

/-- Algebra isomorphism identifying `End_ℂ(FockSpace Γ)` with `FockMat Γ` in `fockBasis`. -/
noncomputable def fockToMat [Fintype Γ] [LinearOrder Γ] :
    (FockSpace Γ →ₗ[ℂ] FockSpace Γ) ≃ₐ[ℂ] FockMat Γ :=
  LinearMap.toMatrixAlgEquiv (fockBasis Γ)

/-- Creation operator matrix $c_{j\sigma}^+$ in `FockMat Γ`. -/
noncomputable def createMat [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) : FockMat Γ :=
  fockToMat (createOp p)

/-- Annihilation operator matrix $c_{j\sigma}$ in `FockMat Γ`. -/
noncomputable def annihilMat [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) : FockMat Γ :=
  fockToMat (annihilOp p)

/-- Fermionic number operator matrix $n_{j\sigma} = c_{j\sigma}^+ c_{j\sigma}$ in `FockMat Γ`. -/
noncomputable def numberMat [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) : FockMat Γ :=
  createMat p * annihilMat p

section OpCAR

theorem createOp_anticomm [DecidableEq Γ] (p q : SpinSite Γ) :
    createOp p * createOp q + createOp q * createOp p = 0 := by
  apply LinearMap.ext
  intro x
  let ep : SpinSite Γ → ℂ := Pi.single p 1
  let eq : SpinSite Γ → ℂ := Pi.single q 1
  have hsq : ExteriorAlgebra.ι ℂ ep * ExteriorAlgebra.ι ℂ eq +
      ExteriorAlgebra.ι ℂ eq * ExteriorAlgebra.ι ℂ ep = 0 := by
    have h := ExteriorAlgebra.ι_sq_zero (R := ℂ) (ep + eq)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact h
  change ExteriorAlgebra.ι ℂ ep * (ExteriorAlgebra.ι ℂ eq * x) +
      ExteriorAlgebra.ι ℂ eq * (ExteriorAlgebra.ι ℂ ep * x) = 0
  rw [← mul_assoc, ← mul_assoc, ← add_mul, hsq, zero_mul]

theorem annihilOp_anticomm (p q : SpinSite Γ) :
    annihilOp p * annihilOp q + annihilOp q * annihilOp p = 0 := by
  apply LinearMap.ext
  intro x
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinSite Γ → ℂ)))
      (LinearMap.proj p) (CliffordAlgebra.contractLeft (LinearMap.proj q) x) +
      CliffordAlgebra.contractLeft (LinearMap.proj q)
      (CliffordAlgebra.contractLeft (LinearMap.proj p) x) = 0
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

theorem annihilOp_createOp_anticomm [DecidableEq Γ] (p q : SpinSite Γ) :
    annihilOp p * createOp q + createOp q * annihilOp p =
      if p = q then (1 : FockSpace Γ →ₗ[ℂ] FockSpace Γ) else 0 := by
  apply LinearMap.ext
  intro x
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinSite Γ → ℂ)))
      (LinearMap.proj p) (ExteriorAlgebra.ι ℂ (Pi.single q (1 : ℂ)) * x) +
      ExteriorAlgebra.ι ℂ (Pi.single q (1 : ℂ)) *
      CliffordAlgebra.contractLeft (LinearMap.proj p) x =
      (if p = q then (1 : FockSpace Γ →ₗ[ℂ] FockSpace Γ) else 0) x
  rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel]
  by_cases h : p = q
  · subst h
    simp
  · simp [h]

private lemma createOp_apply [DecidableEq Γ] (p : SpinSite Γ) (x : FockSpace Γ) :
    createOp p x = ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) * x := rfl

private lemma annihilOp_createOp_apply [DecidableEq Γ] (p : SpinSite Γ) (x : FockSpace Γ) :
    annihilOp p (createOp p x) = x - createOp p (annihilOp p x) := by
  have h := LinearMap.congr_fun (annihilOp_createOp_anticomm p p) x
  simp only [↓reduceIte, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] at h
  exact eq_sub_of_add_eq h

end OpCAR

section MatrixCAR

variable [Fintype Γ] [LinearOrder Γ]

private lemma singleParticleBasis_apply (x : Lex (SpinSite Γ)) :
    singleParticleBasis Γ x = Pi.single (ofLex x) (1 : ℂ) := by
  simp [singleParticleBasis]

private lemma exterior_single_eq_ι (p : SpinSite Γ) :
    (singleParticleBasis Γ).ExteriorAlgebra {toLex p} =
      ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (singleParticleBasis Γ)
    (Finset.card_singleton (toLex p))]
  change ExteriorAlgebra.ιMulti ℂ 1
    (singleParticleBasis Γ ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton (toLex p)))) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  have h1 : (List.ofFn fun i : Fin 1 ↦ ExteriorAlgebra.ι ℂ
      (singleParticleBasis Γ (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (Finset.card_singleton (toLex p))) i))).prod =
      ExteriorAlgebra.ι ℂ (singleParticleBasis Γ (toLex p)) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    congr 2
    have hmem := Finset.orderEmbOfFin_mem ({toLex p} : Finset (Lex (SpinSite Γ)))
      (Finset.card_singleton (toLex p)) (0 : Fin 1)
    exact Finset.mem_singleton.mp hmem
  simpa [Function.comp_apply, singleParticleBasis_apply] using h1

private lemma contractLeft_list_prod_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Module.Dual ℂ M) (l : List M) (h : ∀ v ∈ l, d v = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ M)) d
      (l.map (ExteriorAlgebra.ι ℂ)).prod = 0 := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hv : d v = 0 := h v (by simp)
    have hvs : ∀ w ∈ vs, d w = 0 := fun w hw ↦ h w (by simp [hw])
    rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, hv, zero_smul, zero_sub,
      ih hvs, mul_zero, neg_zero]

private lemma annihilOp_basis_of_notMem (p : SpinSite Γ) (s : Finset (Lex (SpinSite Γ)))
    (hp : toLex p ∉ s) :
    annihilOp p ((singleParticleBasis Γ).ExteriorAlgebra s) = 0 := by
  rw [ExteriorAlgebra.basis_apply]
  change annihilOp p (ExteriorAlgebra.ιMulti ℂ s.card
    (singleParticleBasis Γ ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.prodEquiv.symm s).2)) = 0
  rw [ExteriorAlgebra.ιMulti_apply]
  let f : Fin s.card → (SpinSite Γ → ℂ) :=
    fun i ↦ singleParticleBasis Γ (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.prodEquiv.symm s).2 i)
  have hprod : (List.ofFn fun i ↦ ExteriorAlgebra.ι ℂ (f i)).prod =
      ((List.ofFn f).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [List.map_ofFn]; rfl
  change annihilOp p (List.ofFn fun i ↦ ExteriorAlgebra.ι ℂ (f i)).prod = 0
  rw [hprod]
  apply contractLeft_list_prod_eq_zero
  intro v hv
  rw [List.mem_ofFn] at hv
  rcases hv with ⟨i, rfl⟩
  set x := Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2 i
  have hx : x ∈ s := Finset.orderEmbOfFin_mem s rfl i
  have hne : ofLex x ≠ p := by
    intro heq
    apply hp
    have hxt : x = toLex p := by rw [← heq]; rfl
    exact hxt ▸ hx
  change (f i) p = 0
  simp only [f, singleParticleBasis_apply]
  exact Pi.single_eq_of_ne' hne _

private lemma fockBasis_apply_eq (s : Finset (SpinSite Γ)) :
    fockBasis Γ s = (singleParticleBasis Γ).ExteriorAlgebra ((finsetLexEquiv Γ).symm s) := by
  simp [fockBasis]

private lemma createOp_fockBasis_mem (p : SpinSite Γ) (s : Finset (SpinSite Γ)) (hp : p ∈ s) :
    createOp p (fockBasis Γ s) = 0 := by
  rw [fockBasis_apply_eq, createOp_apply, ← exterior_single_eq_ι]
  have hnd : ¬ Disjoint ({toLex p} : Finset (Lex (SpinSite Γ))) ((finsetLexEquiv Γ).symm s) := by
    rw [Finset.disjoint_singleton_left, not_not]
    simpa [finsetLexEquiv] using hp
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (singleParticleBasis Γ)
    ⟨{toLex p}, Finset.card_singleton _⟩ ⟨(finsetLexEquiv Γ).symm s, rfl⟩ hnd

private lemma createOp_fockBasis_notMem (p : SpinSite Γ) (s : Finset (SpinSite Γ)) (hp : p ∉ s) :
    ∃ ε : ℤˣ, createOp p (fockBasis Γ s) = (ε : ℂ) • fockBasis Γ (insert p s) ∧
      annihilOp p (fockBasis Γ (insert p s)) = (ε : ℂ) • fockBasis Γ s := by
  have hdisj : Disjoint ({toLex p} : Finset (Lex (SpinSite Γ))) ((finsetLexEquiv Γ).symm s) := by
    rw [Finset.disjoint_singleton_left]
    simpa [finsetLexEquiv] using hp
  set t := (finsetLexEquiv Γ).symm s
  let σ : Set.powersetCard (Lex (SpinSite Γ)) 1 := ⟨{toLex p}, Finset.card_singleton _⟩
  let τ : Set.powersetCard (Lex (SpinSite Γ)) t.card := ⟨t, rfl⟩
  set ε : ℤˣ := (Set.powersetCard.permOfDisjoint (s := σ) (t := τ) hdisj).sign
  have hdisjEq : (Set.powersetCard.disjUnion (s := σ) (t := τ) hdisj).val =
      (finsetLexEquiv Γ).symm (insert p s) := by
    ext x
    simp [Set.powersetCard.disjUnion, σ, τ, t, finsetLexEquiv]
  have hcreate : createOp p (fockBasis Γ s) = (ε : ℂ) • fockBasis Γ (insert p s) := by
    rw [fockBasis_apply_eq, fockBasis_apply_eq, createOp_apply, ← exterior_single_eq_ι]
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint (singleParticleBasis Γ) σ τ hdisj
    rw [hdisjEq] at hmul
    simpa [σ, τ, ε, Units.smul_def, Int.cast_smul_eq_zsmul] using hmul
  have hann : annihilOp p (fockBasis Γ (insert p s)) = (ε : ℂ) • fockBasis Γ s := by
    have hεsq : (ε : ℂ) * (ε : ℂ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> norm_num
    have hinv : fockBasis Γ (insert p s) = (ε : ℂ) • createOp p (fockBasis Γ s) := by
      rw [hcreate, smul_smul, hεsq, one_smul]
    have hzero : annihilOp p (fockBasis Γ s) = 0 := by
      rw [fockBasis_apply_eq]
      exact annihilOp_basis_of_notMem p t (by simpa [t, finsetLexEquiv] using hp)
    rw [hinv, map_smul, annihilOp_createOp_apply, hzero, map_zero, sub_zero]
  exact ⟨ε, hcreate, hann⟩

theorem createMat_anticomm (p q : SpinSite Γ) :
    createMat p * createMat q + createMat q * createMat p = 0 := by
  simp only [createMat, ← map_mul, ← map_add, createOp_anticomm, map_zero]

theorem annihilMat_anticomm (p q : SpinSite Γ) :
    annihilMat p * annihilMat q + annihilMat q * annihilMat p = 0 := by
  simp only [annihilMat, ← map_mul, ← map_add, annihilOp_anticomm, map_zero]

theorem annihilMat_createMat_anticomm (p q : SpinSite Γ) :
    annihilMat p * createMat q + createMat q * annihilMat p =
      if p = q then (1 : FockMat Γ) else 0 := by
  simp only [annihilMat, createMat, ← map_mul, ← map_add, annihilOp_createOp_anticomm]
  split_ifs <;> simp

theorem annihilMat_eq_conjTranspose (p : SpinSite Γ) :
    annihilMat p = (createMat p)ᴴ := by
  ext s t
  simp only [annihilMat, createMat, fockToMat, LinearMap.toMatrixAlgEquiv_apply,
    Matrix.conjTranspose_apply]
  change (fockBasis Γ).repr (annihilOp p (fockBasis Γ t)) s =
    star ((fockBasis Γ).repr (createOp p (fockBasis Γ s)) t)
  by_cases ht : p ∈ t
  · have hns : p ∉ t.erase p := Finset.notMem_erase p t
    obtain ⟨ε, hcr, hann⟩ := createOp_fockBasis_notMem p (t.erase p) hns
    rw [Finset.insert_erase ht] at hcr hann
    rw [hann, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hs : t.erase p = s
    · subst hs
      rw [hcr, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      have hstar : star (ε : ℂ) = (ε : ℂ) := by
        rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> simp
      simp [hstar]
    · simp only [hs, ↓reduceIte, smul_zero]
      by_cases hps : p ∈ s
      · rw [createOp_fockBasis_mem p s hps, map_zero, Finsupp.zero_apply, star_zero]
      · obtain ⟨ε', hcr', _⟩ := createOp_fockBasis_notMem p s hps
        rw [hcr', map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
        have hne : insert p s ≠ t := fun heq ↦ hs (by rw [← heq, Finset.erase_insert hps])
        simp [hne]
  · have hzero : annihilOp p (fockBasis Γ t) = 0 := by
      rw [fockBasis_apply_eq]
      exact annihilOp_basis_of_notMem p ((finsetLexEquiv Γ).symm t)
        (by simpa [finsetLexEquiv] using ht)
    rw [hzero, map_zero, Finsupp.zero_apply]
    by_cases hps : p ∈ s
    · rw [createOp_fockBasis_mem p s hps, map_zero, Finsupp.zero_apply, star_zero]
    · obtain ⟨ε', hcr', _⟩ := createOp_fockBasis_notMem p s hps
      rw [hcr', map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : insert p s ≠ t := fun heq ↦ ht (heq ▸ Finset.mem_insert_self p s)
      simp [hne]

theorem createMat_eq_conjTranspose (p : SpinSite Γ) :
    createMat p = (annihilMat p)ᴴ := by
  rw [annihilMat_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem numberMat_eq_diagonal (p : SpinSite Γ) :
    numberMat p = Matrix.diagonal (fun s : Finset (SpinSite Γ) ↦ if p ∈ s then (1 : ℂ) else 0) := by
  ext s t
  rw [numberMat, createMat, annihilMat, ← map_mul, fockToMat, LinearMap.toMatrixAlgEquiv_apply,
    mul_apply_eq_comp, Matrix.diagonal_apply]
  by_cases ht : p ∈ t
  · have hns : p ∉ t.erase p := Finset.notMem_erase p t
    obtain ⟨ε, hcr, hann⟩ := createOp_fockBasis_notMem p (t.erase p) hns
    rw [Finset.insert_erase ht] at hcr hann
    have hεsq : (ε : ℂ) * (ε : ℂ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> norm_num
    rw [hann, map_smul, hcr, smul_smul, hεsq, one_smul, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hst : s = t <;> simp [hst, eq_comm, ht]
  · have hzero : annihilOp p (fockBasis Γ t) = 0 := by
      rw [fockBasis_apply_eq]
      exact annihilOp_basis_of_notMem p ((finsetLexEquiv Γ).symm t)
        (by simpa [finsetLexEquiv] using ht)
    rw [hzero, map_zero, map_zero, Finsupp.zero_apply]
    by_cases hst : s = t <;> simp [hst, ht]

theorem fock_trace_one : Matrix.trace (1 : FockMat Γ) = (4 : ℂ) ^ Fintype.card Γ := by
  rw [Matrix.trace_one, Fintype.card_finset, Fintype.card_prod, Spin.card]
  push_cast
  rw [pow_mul]
  norm_num

end MatrixCAR

end FockSpaceAndCAR

section MajoranaOperators

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Majorana fermion operator $a_{j\sigma} = c_{j\sigma} + c_{j\sigma}^+$. -/
noncomputable def majoranaA (p : SpinSite Γ) : FockMat Γ :=
  annihilMat p + createMat p

/-- Majorana fermion operator $b_{j\sigma} = \frac{1}{i}(c_{j\sigma} - c_{j\sigma}^+)$. -/
noncomputable def majoranaB (p : SpinSite Γ) : FockMat Γ :=
  (-Complex.I) • (annihilMat p - createMat p)

/-- Unified Majorana operator family indexed by `MajoranaIdx Γ = Fin 2 × Spin × Γ`, with
flavor `0` giving $a_{j\sigma}$ and flavor `1` giving $b_{j\sigma}$. -/
noncomputable def majoranaOp (x : MajoranaIdx Γ) : FockMat Γ :=
  if x.1 = 0 then majoranaA x.2 else majoranaB x.2

@[simp] theorem majoranaOp_zero (σ : Spin) (j : Γ) :
    majoranaOp (0, σ, j) = majoranaA (σ, j) := rfl

@[simp] theorem majoranaOp_one (σ : Spin) (j : Γ) :
    majoranaOp (1, σ, j) = majoranaB (σ, j) := rfl

theorem majoranaA_isHermitian (p : SpinSite Γ) : (majoranaA p).IsHermitian := by
  simp only [Matrix.IsHermitian, majoranaA, Matrix.conjTranspose_add,
    annihilMat_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]

theorem majoranaB_isHermitian (p : SpinSite Γ) : (majoranaB p).IsHermitian := by
  simp only [Matrix.IsHermitian, majoranaB, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    annihilMat_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  ext s t
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg]
  ring

theorem majoranaOp_isHermitian (x : MajoranaIdx Γ) : (majoranaOp x).IsHermitian := by
  rcases x with ⟨f, p⟩
  fin_cases f
  · exact majoranaA_isHermitian p
  · exact majoranaB_isHermitian p

theorem annihilMat_eq_majorana (p : SpinSite Γ) :
    annihilMat p = (2⁻¹ : ℂ) • (majoranaA p + Complex.I • majoranaB p) := by
  ext s t
  simp only [majoranaA, majoranaB, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem createMat_eq_majorana (p : SpinSite Γ) :
    createMat p = (2⁻¹ : ℂ) • (majoranaA p - Complex.I • majoranaB p) := by
  ext s t
  simp only [majoranaA, majoranaB, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem majoranaA_anticomm (p q : SpinSite Γ) :
    majoranaA p * majoranaA q + majoranaA q * majoranaA p =
      (if p = q then (2 : ℂ) else 0) • (1 : FockMat Γ) := by
  have hsum : majoranaA p * majoranaA q + majoranaA q * majoranaA p =
      (annihilMat p * annihilMat q + annihilMat q * annihilMat p) +
      (createMat p * createMat q + createMat q * createMat p) +
      (annihilMat p * createMat q + createMat q * annihilMat p) +
      (annihilMat q * createMat p + createMat p * annihilMat q) := by
    simp only [majoranaA, mul_add, add_mul]
    abel
  rw [hsum, annihilMat_anticomm, createMat_anticomm, annihilMat_createMat_anticomm,
    annihilMat_createMat_anticomm]
  by_cases h : p = q
  · subst h; simp [two_smul]
  · have h' : q ≠ p := Ne.symm h; simp [h, h']

theorem majoranaB_anticomm (p q : SpinSite Γ) :
    majoranaB p * majoranaB q + majoranaB q * majoranaB p =
      (if p = q then (2 : ℂ) else 0) • (1 : FockMat Γ) := by
  have hmul : ∀ A B : FockMat Γ, ((-Complex.I) • A) * ((-Complex.I) • B) = -(A * B) := fun A B ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  have hsum : majoranaB p * majoranaB q + majoranaB q * majoranaB p =
      -(annihilMat p * annihilMat q + annihilMat q * annihilMat p) -
      (createMat p * createMat q + createMat q * createMat p) +
      (annihilMat p * createMat q + createMat q * annihilMat p) +
      (annihilMat q * createMat p + createMat p * annihilMat q) := by
    simp only [majoranaB, hmul, mul_sub, sub_mul]
    abel
  rw [hsum, annihilMat_anticomm, createMat_anticomm, annihilMat_createMat_anticomm,
    annihilMat_createMat_anticomm]
  by_cases h : p = q
  · subst h; simp [two_smul]
  · have h' : q ≠ p := Ne.symm h; simp [h, h']

theorem majoranaA_majoranaB_anticomm (p q : SpinSite Γ) :
    majoranaA p * majoranaB q + majoranaB q * majoranaA p = 0 := by
  have hsum : majoranaA p * majoranaB q + majoranaB q * majoranaA p =
      (-Complex.I) • ((annihilMat p * annihilMat q + annihilMat q * annihilMat p) -
      (createMat p * createMat q + createMat q * createMat p) -
      (annihilMat p * createMat q + createMat q * annihilMat p) +
      (annihilMat q * createMat p + createMat p * annihilMat q)) := by
    simp only [majoranaA, majoranaB, mul_smul_comm, smul_mul_assoc, ← smul_add,
      mul_add, add_mul, mul_sub, sub_mul]
    congr 1
    abel
  rw [hsum, annihilMat_anticomm, createMat_anticomm, annihilMat_createMat_anticomm,
    annihilMat_createMat_anticomm]
  by_cases h : p = q
  · subst h; simp
  · have h' : q ≠ p := Ne.symm h; simp [h, h']

/-- Complete Majorana Clifford algebra relation $\{a_x, a_y\} = 2 \delta_{xy} I$. -/
theorem majoranaOp_clifford (x y : MajoranaIdx Γ) :
    majoranaOp x * majoranaOp y + majoranaOp y * majoranaOp x =
      (if x = y then (2 : ℂ) else 0) • (1 : FockMat Γ) := by
  rcases x with ⟨fx, px⟩
  rcases y with ⟨fy, py⟩
  fin_cases fx <;> fin_cases fy
  · simpa [majoranaOp] using majoranaA_anticomm px py
  · simp [majoranaOp, majoranaA_majoranaB_anticomm]
  · simp [majoranaOp, add_comm, majoranaA_majoranaB_anticomm]
  · simpa [majoranaOp] using majoranaB_anticomm px py

theorem majoranaOp_sq (x : MajoranaIdx Γ) : majoranaOp x * majoranaOp x = 1 := by
  have h := majoranaOp_clifford x x
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (majoranaOp x * majoranaOp x) = (2 : ℂ) • (1 : FockMat Γ) := by
    simpa [two_smul] using h
  exact smul_right_injective (FockMat Γ) (by norm_num : (2 : ℂ) ≠ 0) h2

theorem majoranaOp_anticomm {x y : MajoranaIdx Γ} (h : x ≠ y) :
    majoranaOp x * majoranaOp y + majoranaOp y * majoranaOp x = 0 := by
  simpa [h] using majoranaOp_clifford x y

theorem majoranaOp_mul_swap {x y : MajoranaIdx Γ} (h : x ≠ y) :
    majoranaOp x * majoranaOp y = -(majoranaOp y * majoranaOp x) :=
  eq_neg_of_add_eq_zero_left (majoranaOp_anticomm h)

/-- Majorana identity $c_{j\sigma}^+ c_{j\sigma} = \frac{i}{2} a_{j\sigma} b_{j\sigma}
+ \frac{1}{2}$ for the fermionic number operator. -/
theorem numberMat_eq_majorana (p : SpinSite Γ) :
    numberMat p = (Complex.I / 2) • (majoranaA p * majoranaB p) + (2⁻¹ : ℂ) • 1 := by
  have hsqA : majoranaA p * majoranaA p = 1 := majoranaOp_sq (0, p)
  have hsqB : majoranaB p * majoranaB p = 1 := majoranaOp_sq (1, p)
  have hab : majoranaB p * majoranaA p = -(majoranaA p * majoranaB p) :=
    eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm p p)
  rw [numberMat, createMat_eq_majorana, annihilMat_eq_majorana, smul_mul_assoc, mul_smul_comm]
  rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  rw [hsqA, hsqB, hab]
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Expansion of $i a_{i\sigma} b_{j\tau}$ in terms of fermionic creation and annihilation
operators. -/
theorem I_mul_majoranaA_mul_majoranaB (p q : SpinSite Γ) :
    Complex.I • (majoranaA p * majoranaB q) =
      createMat p * annihilMat q + createMat q * annihilMat p +
      annihilMat p * annihilMat q + createMat q * createMat p -
      (if p = q then (1 : FockMat Γ) else 0) := by
  have hcr' : createMat p * createMat q = -(createMat q * createMat p) :=
    eq_neg_of_add_eq_zero_left (createMat_anticomm p q)
  have hca' : annihilMat p * createMat q =
      (if p = q then (1 : FockMat Γ) else 0) - createMat q * annihilMat p :=
    eq_sub_of_add_eq (annihilMat_createMat_anticomm p q)
  simp only [majoranaA, majoranaB, mul_smul_comm, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul, add_mul, mul_sub, hcr', hca']
  abel

/-- Symmetrized Majorana bilinear identity $\frac{i}{2}(a_{i\sigma} b_{j\tau} +
a_{j\tau} b_{i\sigma}) = c_{i\sigma}^+ c_{j\tau} + c_{j\tau}^+ c_{i\sigma} -
\delta_{i\sigma, j\tau}$. -/
theorem majorana_symm_ab (p q : SpinSite Γ) :
    (Complex.I / 2) • (majoranaA p * majoranaB q + majoranaA q * majoranaB p) =
      createMat p * annihilMat q + createMat q * annihilMat p -
      (if p = q then (1 : FockMat Γ) else 0) := by
  have hsum : Complex.I • (majoranaA p * majoranaB q + majoranaA q * majoranaB p) =
      (2 : ℂ) • (createMat p * annihilMat q + createMat q * annihilMat p -
        (if p = q then (1 : FockMat Γ) else 0)) := by
    rw [smul_add, I_mul_majoranaA_mul_majoranaB p q, I_mul_majoranaA_mul_majoranaB q p]
    have hif : (if q = p then (1 : FockMat Γ) else 0) = if p = q then 1 else 0 := by
      simp [eq_comm]
    rw [hif, two_smul]
    calc _ = (createMat p * annihilMat q + createMat q * annihilMat p -
          if p = q then 1 else 0) +
          (createMat p * annihilMat q + createMat q * annihilMat p -
          if p = q then 1 else 0) +
          (annihilMat p * annihilMat q + annihilMat q * annihilMat p) +
          (createMat q * createMat p + createMat p * createMat q) := by abel
      _ = _ := by rw [annihilMat_anticomm p q, createMat_anticomm q p, add_zero, add_zero]
  calc (Complex.I / 2) • (majoranaA p * majoranaB q + majoranaA q * majoranaB p)
      = (2⁻¹ : ℂ) • (Complex.I • (majoranaA p * majoranaB q + majoranaA q * majoranaB p)) := by
        rw [smul_smul, div_eq_inv_mul]
    _ = (2⁻¹ : ℂ) • ((2 : ℂ) • _) := by rw [hsum]
    _ = _ := by rw [smul_smul]; norm_num

/-- Antisymmetrized Majorana bilinear identity $\frac{i}{2}(a_{i\sigma} b_{j\tau} -
a_{j\tau} b_{i\sigma}) = c_{i\sigma} c_{j\tau} + c_{j\tau}^+ c_{i\sigma}^+$. -/
theorem majorana_antisymm_ab (p q : SpinSite Γ) :
    (Complex.I / 2) • (majoranaA p * majoranaB q - majoranaA q * majoranaB p) =
      annihilMat p * annihilMat q + createMat q * createMat p := by
  have ha : annihilMat q * annihilMat p = -(annihilMat p * annihilMat q) :=
    eq_neg_of_add_eq_zero_right (annihilMat_anticomm p q)
  have hc : createMat p * createMat q = -(createMat q * createMat p) :=
    eq_neg_of_add_eq_zero_left (createMat_anticomm p q)
  have hdiff : Complex.I • (majoranaA p * majoranaB q - majoranaA q * majoranaB p) =
      (2 : ℂ) • (annihilMat p * annihilMat q + createMat q * createMat p) := by
    rw [smul_sub, I_mul_majoranaA_mul_majoranaB p q, I_mul_majoranaA_mul_majoranaB q p, ha, hc]
    have hif : (if q = p then (1 : FockMat Γ) else 0) = if p = q then 1 else 0 := by
      simp [eq_comm]
    rw [hif, two_smul]
    abel
  calc (Complex.I / 2) • (majoranaA p * majoranaB q - majoranaA q * majoranaB p)
      = (2⁻¹ : ℂ) • (Complex.I • (majoranaA p * majoranaB q - majoranaA q * majoranaB p)) := by
        rw [smul_smul, div_eq_inv_mul]
    _ = (2⁻¹ : ℂ) • ((2 : ℂ) • _) := by rw [hdiff]
    _ = _ := by rw [smul_smul]; norm_num

/-- Quadratic Majorana operator $\frac{i}{4} \sum_{x, y} M_{xy} a_x a_y$ associated to a
$4|\Gamma| \times 4|\Gamma|$ matrix $M$. -/
noncomputable def majoranaQuad (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : FockMat Γ :=
  (Complex.I / 4) • ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
    M x y • (majoranaOp x * majoranaOp y)

end MajoranaOperators

section HubbardHamiltonian

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Kinetic and symmetry-breaking quadratic part $H_{\mathrm{kin}}$ of the Hubbard
Hamiltonian. -/
noncomputable def hubbardKin (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) : FockMat Γ :=
  (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
    (createMat (.up, i) * annihilMat (.up, j) + createMat (.down, i) * annihilMat (.down, j))) +
  (s : ℂ) • (∑ j : Γ, (createMat (.up, j) * annihilMat (.down, j) +
    createMat (.down, j) * annihilMat (.up, j))) +
  (r : ℂ) • (∑ j : Γ, (createMat (.up, j) * createMat (.down, j) +
    annihilMat (.down, j) * annihilMat (.up, j)))

/-- Shifted quadratic part $H_0 = H_{\mathrm{kin}} - \mathrm{Tr}(\varepsilon - \mu I)$ in
Majorana form. -/
noncomputable def hubbardH0 (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) : FockMat Γ :=
  (Complex.I / 2) • (
    (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
      (majoranaA (.up, i) * majoranaB (.up, j) + majoranaA (.down, i) * majoranaB (.down, j))) +
    ((s - r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
    ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j)))

/-- Quartic Hubbard interaction $H_{\mathrm{int}} = u \sum_j (n_{j\uparrow} - 1/2)
(n_{j\downarrow} - 1/2)$. -/
noncomputable def hubbardInt (u : ℝ) : FockMat Γ :=
  (u : ℂ) • ∑ j : Γ, (numberMat (.up, j) - (2⁻¹ : ℂ) • 1) * (numberMat (.down, j) - (2⁻¹ : ℂ) • 1)

/-- Full grand canonical Hubbard Hamiltonian $H_{\mathrm{tot}} = H_{\mathrm{kin}} +
H_{\mathrm{int}}$. -/
noncomputable def hubbardTot (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) : FockMat Γ :=
  hubbardKin ε μ r s + hubbardInt u

/-- Shifted grand canonical Hubbard Hamiltonian $H = H_0 + H_{\mathrm{int}}$. -/
noncomputable def hubbardH (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) : FockMat Γ :=
  hubbardH0 ε μ r s + hubbardInt u

/-- Matrix-quadratic representation $H_0 = \frac{i}{4} a^T h_0 a$ of the kinetic and
symmetry-breaking Hamiltonian. -/
theorem hubbardH0_eq_majoranaQuad (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    hubbardH0 ε μ r s = majoranaQuad (h0Matrix ε μ r s) := by
  have hba : ∀ p q : SpinSite Γ, majoranaB q * majoranaA p = -(majoranaA p * majoranaB q) :=
    fun p q ↦ eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm p q)
  have hsplit : ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
      h0Matrix ε μ r s x y • (majoranaOp x * majoranaOp y) =
      (∑ p : SpinSite Γ, ∑ q : SpinSite Γ,
        h0Matrix ε μ r s (0, p) (1, q) • (majoranaA p * majoranaB q)) +
      (∑ p : SpinSite Γ, ∑ q : SpinSite Γ,
        h0Matrix ε μ r s (1, p) (0, q) • (majoranaB p * majoranaA q)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := SpinSite Γ)]
    simp only [Fin.sum_univ_two]
    have hzero00 : ∀ p q : SpinSite Γ, h0Matrix ε μ r s (0, p) (0, q) = 0 := fun _ _ ↦ rfl
    have hzero11 : ∀ p q : SpinSite Γ, h0Matrix ε μ r s (1, p) (1, q) = 0 := fun _ _ ↦ rfl
    simp [hzero00, hzero11, majoranaOp]
  have h10 : ∑ p : SpinSite Γ, ∑ q : SpinSite Γ,
      h0Matrix ε μ r s (1, p) (0, q) • (majoranaB p * majoranaA q) =
      ∑ p : SpinSite Γ, ∑ q : SpinSite Γ,
      h0Matrix ε μ r s (0, p) (1, q) • (majoranaA p * majoranaB q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have htr : h0Matrix ε μ r s (1, q) (0, p) = -h0Matrix ε μ r s (0, p) (1, q) := by
      have h := congr_fun (congr_fun (h0Matrix_transpose ε μ r s) (0, p)) (1, q)
      simpa using h
    rw [htr, hba p q, neg_smul, smul_neg, neg_neg]
  rw [majoranaQuad, hsplit, h10, ← two_smul ℂ, smul_smul]
  have hcoeff : (Complex.I / 4) * (2 : ℂ) = Complex.I / 2 := by ring
  rw [hcoeff, hubbardH0]
  congr 1
  simp only [Fintype.sum_prod_type, Spin.sum_eq]
  have huu : ∀ i j : Γ, h0Matrix ε μ r s (0, .up, i) (1, .up, j) =
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) := fun i j ↦ by
    change ((ε i j - μ * (1 : Matrix Γ Γ ℝ) i j : ℝ) : ℂ) = _
    simp [Matrix.one_apply]
  have hdd : ∀ i j : Γ, h0Matrix ε μ r s (0, .down, i) (1, .down, j) =
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) := fun i j ↦ by
    change ((ε i j - μ * (1 : Matrix Γ Γ ℝ) i j : ℝ) : ℂ) = _
    simp [Matrix.one_apply]
  have hud : ∀ i j : Γ, h0Matrix ε μ r s (0, .up, i) (1, .down, j) =
      if i = j then ((s - r : ℝ) : ℂ) else 0 := fun i j ↦ by
    change (((s - r) * (1 : Matrix Γ Γ ℝ) i j : ℝ) : ℂ) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hdu : ∀ i j : Γ, h0Matrix ε μ r s (0, .down, i) (1, .up, j) =
      if i = j then ((s + r : ℝ) : ℂ) else 0 := fun i j ↦ by
    change (((s + r) * (1 : Matrix Γ Γ ℝ) i j : ℝ) : ℂ) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp only [huu, hdd, hud, hdu, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  abel

/-- Relation $H_{\mathrm{kin}} = H_0 + \mathrm{Tr}(\varepsilon - \mu I) \cdot I$ for real
symmetric hopping $\varepsilon^T = \varepsilon$. -/
theorem hubbardKin_eq_hubbardH0_add_trace {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s : ℝ) :
    hubbardKin ε μ r s = hubbardH0 ε μ r s +
      ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) := by
  have hεsym : ∀ i j : Γ, (ε j i - μ * (if j = i then 1 else 0)) =
      (ε i j - μ * (if i = j then 1 else 0)) := fun i j ↦ by
    have hεij : ε j i = ε i j := congr_fun (congr_fun hε i) j
    by_cases h : i = j <;> simp [hεij, h, eq_comm]
  have hsymm : ∀ σ : Spin, (Complex.I / 2) • ∑ i : Γ, ∑ j : Γ,
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (σ, i) * majoranaB (σ, j)) =
      (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (createMat (σ, i) * annihilMat (σ, j))) -
      (2⁻¹ : ℂ) • ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) := by
    intro σ
    have hpair : (2 : ℂ) • ((Complex.I / 2) • ∑ i : Γ, ∑ j : Γ,
        ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (majoranaA (σ, i) * majoranaB (σ, j))) =
        ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          ((Complex.I / 2) • (majoranaA (σ, i) * majoranaB (σ, j) +
            majoranaA (σ, j) * majoranaB (σ, i))) := by
      rw [two_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp only [Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hεsym i j, mul_comm (Complex.I / 2)]
    have hswap : ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (createMat (σ, j) * annihilMat (σ, i)) =
        ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (createMat (σ, i) * annihilMat (σ, j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hεsym i j]
    have htr : ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (if i = j then (1 : FockMat Γ) else 0) =
        ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_smul, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      push_cast
      rfl
    have hrhs : ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        ((Complex.I / 2) • (majoranaA (σ, i) * majoranaB (σ, j) +
          majoranaA (σ, j) * majoranaB (σ, i))) =
        (2 : ℂ) • (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (createMat (σ, i) * annihilMat (σ, j))) -
        ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) := by
      simp_rw [majorana_symm_ab, Prod.mk.injEq, true_and, smul_sub, smul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hswap, ← two_smul ℂ, htr]
    apply smul_right_injective (FockMat Γ) (by norm_num : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [hpair, hrhs, smul_sub, smul_smul]
    norm_num
  have hrs : (Complex.I / 2) • (((s - r : ℝ) : ℂ) •
        (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
      ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) =
      (s : ℂ) • (∑ j : Γ, (createMat (.up, j) * annihilMat (.down, j) +
        createMat (.down, j) * annihilMat (.up, j))) +
      (r : ℂ) • (∑ j : Γ, (createMat (.up, j) * createMat (.down, j) +
        annihilMat (.down, j) * annihilMat (.up, j))) := by
    rw [smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym := majorana_symm_ab (.up, j) (.down, j)
    have hant := majorana_antisymm_ab (.down, j) (.up, j)
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero] at hsym
    rw [add_comm (createMat (.up, j) * createMat (.down, j)), ← hsym, ← hant]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hH0_split : hubbardH0 ε μ r s =
      (Complex.I / 2) • (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) + majoranaA (.down, i) * majoranaB (.down, j))) +
      (Complex.I / 2) • (((s - r : ℝ) : ℂ) •
          (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
        ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) := by
    simp only [hubbardH0, smul_add, add_assoc]
  rw [hH0_split, hrs]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [hsymm .up, hsymm .down, hubbardKin]
  simp only [smul_add, Finset.sum_add_distrib]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Majorana quartic identity $H_{\mathrm{int}} = \frac{u}{4} \sum_j a_{j\uparrow}
a_{j\downarrow} b_{j\uparrow} b_{j\downarrow}$. -/
theorem hubbardInt_eq_majorana (u : ℝ) :
    hubbardInt u = (u / 4 : ℂ) • ∑ j : Γ,
      majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) := by
  have hsite : ∀ j : Γ, (numberMat (.up, j) - (2⁻¹ : ℂ) • 1) *
      (numberMat (.down, j) - (2⁻¹ : ℂ) • 1) =
      (4⁻¹ : ℂ) • (majoranaA (.up, j) * majoranaA (.down, j) *
        majoranaB (.up, j) * majoranaB (.down, j)) := by
    intro j
    rw [numberMat_eq_majorana, numberMat_eq_majorana, add_sub_cancel_right, add_sub_cancel_right,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hcoeff : (Complex.I / 2) * (Complex.I / 2) = -(4⁻¹ : ℂ) := by
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [hcoeff]
    have hswap : majoranaB (.up, j) * majoranaA (.down, j) =
        -(majoranaA (.down, j) * majoranaB (.up, j)) :=
      eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm (.down, j) (.up, j))
    calc (-(4⁻¹ : ℂ)) • (majoranaA (.up, j) * majoranaB (.up, j) *
          (majoranaA (.down, j) * majoranaB (.down, j)))
        = (-(4⁻¹ : ℂ)) • (majoranaA (.up, j) * (majoranaB (.up, j) * majoranaA (.down, j)) *
          majoranaB (.down, j)) := by simp only [mul_assoc]
      _ = (4⁻¹ : ℂ) • (majoranaA (.up, j) * majoranaA (.down, j) *
          majoranaB (.up, j) * majoranaB (.down, j)) := by
        rw [hswap, mul_neg, neg_mul, smul_neg, neg_smul, neg_neg]
        simp only [mul_assoc]
  simp only [hubbardInt, hsite, ← Finset.smul_sum, smul_smul, div_eq_mul_inv]

/-- Half-filling decomposition of $H$ in terms of particle-number operators and total number
operator $\hat{N}$ when $\mu = r = s = 0$ and $\mathrm{Tr}(\varepsilon) = 0$. -/
theorem hubbardH_halfFilling_eq {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (htr : Matrix.trace ε = 0)
    (u : ℝ) :
    hubbardH ε 0 0 0 u =
      (∑ i : Γ, ∑ j : Γ, (ε i j : ℂ) •
        (createMat (.up, i) * annihilMat (.up, j) + createMat (.down, i) * annihilMat (.down, j))) +
      (u : ℂ) • (∑ j : Γ, numberMat (.up, j) * numberMat (.down, j)) -
      (u / 2 : ℂ) • (∑ j : Γ, (numberMat (.up, j) + numberMat (.down, j))) +
      ((u / 4 * (Fintype.card Γ : ℝ) : ℝ) : ℂ) • (1 : FockMat Γ) := by
  have hkin := hubbardKin_eq_hubbardH0_add_trace hε 0 0 0
  simp only [zero_smul, sub_zero, htr, Complex.ofReal_zero, zero_smul, add_zero] at hkin
  rw [hubbardH, ← hkin]
  have hkin0 : hubbardKin ε 0 0 0 = ∑ i : Γ, ∑ j : Γ, (ε i j : ℂ) •
      (createMat (.up, i) * annihilMat (.up, j) +
        createMat (.down, i) * annihilMat (.down, j)) := by
    simp [hubbardKin]
  rw [hkin0]
  have hint : hubbardInt u = (u : ℂ) • (∑ j : Γ, numberMat (.up, j) * numberMat (.down, j)) -
      (u / 2 : ℂ) • (∑ j : Γ, (numberMat (.up, j) + numberMat (.down, j))) +
      ((u / 4 * (Fintype.card Γ : ℝ) : ℝ) : ℂ) • (1 : FockMat Γ) := by
    simp only [hubbardInt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum, smul_sub, smul_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hint]
  abel

/-- Every quadratic creation-annihilation operator $c_p^+ c_q$ preserves occupation-number
cardinality. -/
theorem createMat_mul_annihilMat_ne_zero_card_eq (p q : SpinSite Γ)
    {s t : Finset (SpinSite Γ)} (h : (createMat p * annihilMat q) s t ≠ 0) :
    s.card = t.card := by
  rw [createMat, annihilMat, ← map_mul, fockToMat, LinearMap.toMatrixAlgEquiv_apply,
    mul_apply_eq_comp] at h
  by_cases hqt : q ∈ t
  · obtain ⟨ε₁, _, hann⟩ := createOp_fockBasis_notMem q (t.erase q) (Finset.notMem_erase q t)
    rw [Finset.insert_erase hqt] at hann
    rw [hann, map_smul] at h
    by_cases hpt : p ∈ t.erase q
    · rw [createOp_fockBasis_mem p (t.erase q) hpt, smul_zero, map_zero,
        Finsupp.zero_apply] at h
      exact absurd rfl h
    · obtain ⟨ε₂, hcr, _⟩ := createOp_fockBasis_notMem p (t.erase q) hpt
      rw [hcr, smul_smul, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply] at h
      have hs : insert p (t.erase q) = s := by
        by_contra hne
        exact h (by simp [hne])
      rw [← hs, Finset.card_insert_of_notMem hpt, Finset.card_erase_add_one hqt]
  · have hzero : annihilOp q (fockBasis Γ t) = 0 := by
      rw [fockBasis_apply_eq]
      exact annihilOp_basis_of_notMem q ((finsetLexEquiv Γ).symm t)
        (by simpa [finsetLexEquiv] using hqt)
    rw [hzero, map_zero, map_zero, Finsupp.zero_apply] at h
    exact absurd rfl h

/-- With zero pairing ($r = 0$) and symmetric hopping ($\varepsilon^T = \varepsilon$), the
Hubbard Hamiltonian preserves particle-number sectors (`s.card = t.card`). -/
theorem hubbardH_r_zero_card_eq {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ s u : ℝ)
    {a b : Finset (SpinSite Γ)} (hne : a.card ≠ b.card) :
    hubbardH ε μ 0 s u a b = 0 := by
  have hab_ne : a ≠ b := fun h ↦ hne (congrArg Finset.card h)
  have hkin := hubbardKin_eq_hubbardH0_add_trace hε μ 0 s
  have hH : hubbardH ε μ 0 s u = hubbardKin ε μ 0 s -
      ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) +
      hubbardInt u := by
    rw [hubbardH, eq_sub_of_add_eq hkin.symm]
  have hca_zero : ∀ p q : SpinSite Γ, (createMat p * annihilMat q) a b = 0 := fun p q ↦ by
    by_contra hnz
    exact hne (createMat_mul_annihilMat_ne_zero_card_eq p q hnz)
  have hkin_zero : hubbardKin ε μ 0 s a b = 0 := by
    simp only [hubbardKin, Complex.ofReal_zero, zero_smul, add_zero, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hca_zero, mul_zero,
      Finset.sum_const_zero]
  have hint_zero : hubbardInt (Γ := Γ) u a b = 0 := by
    simp only [hubbardInt, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [numberMat_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hax : a = x
    · subst hax; simp [hab_ne]
    · simp [hax]
  rw [hH, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab_ne,
    hkin_zero, hint_zero, smul_zero, sub_zero, zero_add]

/-- With zero pairing ($r = 0$) and real symmetric hopping ($\varepsilon^T = \varepsilon$), the
Hubbard Hamiltonian $H$ is Hermitian. -/
theorem hubbardH_r_zero_isHermitian {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ s u : ℝ) :
    (hubbardH ε μ 0 s u).IsHermitian := by
  have hkin := hubbardKin_eq_hubbardH0_add_trace hε μ 0 s
  have hH : hubbardH ε μ 0 s u = hubbardKin ε μ 0 s -
      ((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) • (1 : FockMat Γ) +
      hubbardInt u := by
    rw [hubbardH, eq_sub_of_add_eq hkin.symm]
  have hca_ct : ∀ p q : SpinSite Γ,
      (createMat p * annihilMat q)ᴴ = createMat q * annihilMat p := fun p q ↦ by
    rw [Matrix.conjTranspose_mul, ← createMat_eq_conjTranspose, ← annihilMat_eq_conjTranspose]
  have hkin_rw : hubbardKin (Γ := Γ) ε μ 0 s =
      (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (createMat (.up, i) * annihilMat (.up, j) + createMat (.down, i) * annihilMat (.down, j))) +
      (s : ℂ) • (∑ j : Γ, (createMat (.up, j) * annihilMat (.down, j) +
        createMat (.down, j) * annihilMat (.up, j))) := by
    simp only [hubbardKin, Complex.ofReal_zero, zero_smul, add_zero]
  have hkin_herm : (hubbardKin (Γ := Γ) ε μ 0 s).IsHermitian := by
    change (hubbardKin (Γ := Γ) ε μ 0 s)ᴴ = hubbardKin ε μ 0 s
    rw [hkin_rw, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
    congr 1
    · simp_rw [Matrix.conjTranspose_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hεij : ε j i = ε i j := congr_fun (congr_fun hε i) j
      have hδ : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hca_ct, hca_ct,
        Complex.star_def, Complex.conj_ofReal, hεij, hδ]
    · congr 1
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_add, hca_ct, hca_ct, add_comm]
  have hint_herm : (hubbardInt (Γ := Γ) u).IsHermitian := by
    change (hubbardInt (Γ := Γ) u)ᴴ = hubbardInt u
    simp only [hubbardInt, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn : ∀ p : SpinSite Γ, (numberMat p - (2⁻¹ : ℂ) • (1 : FockMat Γ))ᴴ =
        numberMat p - (2⁻¹ : ℂ) • 1 := fun p ↦ by
      rw [Matrix.conjTranspose_sub, numberMat, hca_ct, ← numberMat, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num]
    have hcomm : Commute (numberMat (Γ := Γ) (.up, j) - (2⁻¹ : ℂ) • 1)
        (numberMat (.down, j) - (2⁻¹ : ℂ) • 1) := by
      rw [Commute, SemiconjBy]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        numberMat_eq_diagonal, Matrix.diagonal_mul_diagonal]
      ext a b
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    rw [Matrix.conjTranspose_mul, hn, hn, hcomm.eq]
  have htr_herm : (((Matrix.trace (ε - μ • (1 : Matrix Γ Γ ℝ)) : ℝ) : ℂ) •
      (1 : FockMat Γ)).IsHermitian := by
    change _ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [hH]
  exact (hkin_herm.sub htr_herm).add hint_herm

end HubbardHamiltonian

end Papers.arxiv_2511_13581
