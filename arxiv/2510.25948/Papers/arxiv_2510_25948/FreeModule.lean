module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2510_25948.HermitianModule

/-!
# Free $M_n(\mathbb{C})$-Modules, Bases, and Orthonormal Frames

Formalization of the basis and orthogonality results in Section 2.2 (*Free modules*) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`):

1. Conversion between $M_n(\mathbb{C})$-bases of $V^n = \mathrm{Fin}\, n \to V$ and
   $\mathbb{C}$-bases of $V$ (`moduleBasisToComplexBasis`, `complexBasisToModuleBasis`,
   `complexNatBasisToModuleBasis`, corresponding to `\label{lem:FreeModuleBasis}` and the
   generators `e_i = (|ni⟩, …, |ni + n - 1⟩)`), plus finite-rank divisibility
   `finrank_eq_mul_of_moduleBasis` and `nonempty_finModuleBasis_iff_dvd_finrank`, and
   non-uniqueness by component permutation.
2. Orthogonal (`IsMatOrthogonal`) and orthonormal (`IsMatOrthonormal`) $M_n(\mathbb{C})$-bases:
   characterization `isMatOrthogonal_and_diag_iff_orthogonal_components`, concrete $2 \times 2$
   non-diagonal orthogonal counterexample `exists_isMatOrthogonal_not_orthogonal_components`, and
   preservation of orthonormal bases (`isMatOrthonormal_moduleBasisToComplexBasis_iff`,
   `isMatOrthonormal_complexBasisToModuleBasis_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Index Equivalences and $M_n(\mathbb{C})$-Bases vs $\mathbb{C}$-Bases -/

section IndexEquivs

/-- Block index bijection `ℕ × Fin n ≃ ℕ` sending `(i, j) ↦ n * i + j`. -/
def natBlockEquiv (n : ℕ) [NeZero n] : ℕ × Fin n ≃ ℕ where
  toFun p := n * p.1 + p.2.1
  invFun m := (m / n, ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩)
  left_inv p := by
    ext
    · simp [Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt p.2.isLt]
    · simp [Nat.mod_eq_of_lt p.2.isLt]
  right_inv m := Nat.div_add_mod m n

@[simp]
theorem natBlockEquiv_apply (n : ℕ) [NeZero n] (i : ℕ) (j : Fin n) :
    natBlockEquiv n (i, j) = n * i + j.1 :=
  rfl

@[simp]
theorem natBlockEquiv_symm_apply (n : ℕ) [NeZero n] (m : ℕ) :
    (natBlockEquiv n).symm m = (m / n, ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩) :=
  rfl

end IndexEquivs

section BasisConversion

/-- Lemma: if `b` is an $M_n(\mathbb{C})$-basis of `Fin n → V`
indexed by `ι` (with $n \ge 1$), then the component family `fun (i, j) ↦ b i j` is a
`ℂ`-basis of `V`. -/
noncomputable def moduleBasisToComplexBasis {n : ℕ} {V ι : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V)) :
    Module.Basis (ι × Fin n) ℂ V := by
  classical
  refine Module.Basis.mk (v := fun p : ι × Fin n ↦ b p.1 p.2) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hg p hp
    let s₁ : Finset ι := s.image Prod.fst
    let A : ι → Matrix (Fin n) (Fin n) ℂ :=
      fun i ↦ Matrix.of fun r k ↦ if r = (0 : Fin n) ∧ (i, k) ∈ s then g (i, k) else 0
    have hsingle : ∀ i : ι, A i • b i =
        Pi.single (M := fun _ : Fin n ↦ V) 0
          (∑ k : Fin n, (if (i, k) ∈ s then g (i, k) else 0) • b i k) := by
      intro i
      ext r
      by_cases hr : r = 0
      · subst hr
        change (∑ k : Fin n, (if (0 : Fin n) = 0 ∧ (i, k) ∈ s then g (i, k) else 0) • b i k) = _
        simp [Pi.single_eq_same]
      · change (∑ k : Fin n, (if r = 0 ∧ (i, k) ∈ s then g (i, k) else 0) • b i k) =
          Pi.single (M := fun _ : Fin n ↦ V) 0 _ r
        simp [hr]
    have hsumA : ∑ i ∈ s₁, A i • b i = 0 := by
      ext r
      rw [Finset.sum_apply]
      have hterm : ∀ i ∈ s₁, (A i • b i) r =
          (Pi.single (M := fun _ : Fin n ↦ V) 0
            (∑ k : Fin n, (if (i, k) ∈ s then g (i, k) else 0) • b i k)) r :=
        fun i _ ↦ congrArg (fun f : Fin n → V ↦ f r) (hsingle i)
      rw [Finset.sum_congr rfl hterm]
      by_cases hr : r = 0
      · subst hr
        simp only [Pi.single_eq_same, Pi.zero_apply]
        have hprod : ∑ i ∈ s₁, ∑ k : Fin n, (if (i, k) ∈ s then g (i, k) else 0) • b i k =
            ∑ q ∈ s₁ ×ˢ Finset.univ, if q ∈ s then g q • b q.1 q.2 else 0 := by
          rw [← Finset.sum_product']
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs <;> simp
        rw [hprod, ← Finset.sum_filter]
        have hfilt : (s₁ ×ˢ Finset.univ).filter (· ∈ s) = s := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
            and_true, s₁]
          constructor
          · exact fun ⟨_, hq⟩ ↦ hq
          · intro hq
            exact ⟨⟨q, hq, rfl⟩, hq⟩
        rw [hfilt]
        exact hg
      · simp [hr]
    have hAi := linearIndependent_iff'.mp b.linearIndependent s₁ A hsumA p.1
      (Finset.mem_image_of_mem Prod.fst hp)
    have hp0 := congr_fun (congr_fun hAi 0) p.2
    simpa [A, hp] using hp0
  · intro v _
    let r := b.repr (Pi.single (M := fun _ : Fin n ↦ V) 0 v)
    have hr : r.sum (fun i M ↦ M • b i) = Pi.single (M := fun _ : Fin n ↦ V) 0 v := by
      rw [← Finsupp.linearCombination_apply]
      exact b.linearCombination_repr _
    have h0 : (r.sum (fun i M ↦ M • b i)) 0 = v := by
      rw [hr, Pi.single_eq_same]
    rw [← h0, Finsupp.sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    change (∑ k : Fin n, (r i 0 k) • b i k) ∈ _
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(i, k), rfl⟩

@[simp]
theorem moduleBasisToComplexBasis_apply {n : ℕ} {V ι : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V)) (i : ι) (j : Fin n) :
    moduleBasisToComplexBasis b (i, j) = b i j := by
  simp [moduleBasisToComplexBasis]

/-- Converse basis construction: given a `ℂ`-basis `v` of `V` indexed by `ι × Fin n`,
`e i := fun j ↦ v (i, j)` is an $M_n(\mathbb{C})$-basis of `Fin n → V`. -/
noncomputable def complexBasisToModuleBasis {n : ℕ} {V ι : Type*}
    [AddCommGroup V] [Module ℂ V] (v : Module.Basis (ι × Fin n) ℂ V) :
    Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) := by
  classical
  refine Module.Basis.mk (v := fun i j ↦ v (i, j)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s A hA i hi
    ext r k
    have hsum : ∑ p ∈ s ×ˢ Finset.univ, A p.1 r p.2 • v p = 0 := by
      have hcomp := congr_fun hA r
      rw [Finset.sum_apply] at hcomp
      change (∑ c ∈ s, ∑ k : Fin n, A c r k • v (c, k)) = 0 at hcomp
      have hprod : (∑ c ∈ s, ∑ k : Fin n, A c r k • v (c, k)) =
          ∑ p ∈ s ×ˢ Finset.univ, A p.1 r p.2 • v p :=
        (Finset.sum_product' s Finset.univ (fun c k ↦ A c r k • v (c, k))).symm
      rw [← hprod]
      exact hcomp
    exact linearIndependent_iff'.mp v.linearIndependent (s ×ˢ Finset.univ)
      (fun p ↦ A p.1 r p.2) hsum (i, k) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ k⟩)
  · intro x _
    let s : Finset ι := Finset.biUnion Finset.univ fun r : Fin n ↦
      ((v.repr (x r)).support).image Prod.fst
    let A : ι → Matrix (Fin n) (Fin n) ℂ :=
      fun i ↦ Matrix.of fun r k ↦ v.repr (x r) (i, k)
    have hAx : ∑ i ∈ s, A i • (fun j ↦ v (i, j)) = x := by
      ext r
      rw [Finset.sum_apply]
      have hx0 : (v.repr (x r)).sum (fun p c ↦ c • v p) = x r := by
        rw [← Finsupp.linearCombination_apply]
        exact v.linearCombination_repr (x r)
      have hterm : ∀ i ∈ s, (A i • fun j ↦ v (i, j)) r =
          ∑ k : Fin n, v.repr (x r) (i, k) • v (i, k) := fun i _ ↦ rfl
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_product' s Finset.univ (fun i k ↦ v.repr (x r) (i, k) • v (i, k))]
      conv_rhs => rw [← hx0, Finsupp.sum]
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hp ↦ ?_)
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem Prod.fst hp⟩,
            Finset.mem_univ p.2⟩
      · simp [Finsupp.notMem_support_iff.mp hp]
    rw [← hAx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩

@[simp]
theorem complexBasisToModuleBasis_apply {n : ℕ} {V ι : Type*}
    [AddCommGroup V] [Module ℂ V] (v : Module.Basis (ι × Fin n) ℂ V) (i : ι) (j : Fin n) :
    complexBasisToModuleBasis v i j = v (i, j) := by
  simp [complexBasisToModuleBasis]

/-- Generators `e_i = (|ni⟩, …, |ni + n - 1⟩)` of `Fin n → V` built from a countable `ℂ`-basis
`|k⟩` of `V` (Remark after Corollary `\label{cor:free-ndivdimV}`). -/
noncomputable def complexNatBasisToModuleBasis {n : ℕ} {V : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] (v : Module.Basis ℕ ℂ V) :
    Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) :=
  complexBasisToModuleBasis (v.reindex (natBlockEquiv n).symm)

@[simp]
theorem complexNatBasisToModuleBasis_apply {n : ℕ} {V : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] (v : Module.Basis ℕ ℂ V) (i : ℕ) (j : Fin n) :
    complexNatBasisToModuleBasis v i j = v (n * i + j.1) := by
  simp [complexNatBasisToModuleBasis]

/-- Non-uniqueness remark (`lines 315–317`): when $n \ge 2$ and `v : Basis ℕ ℂ V`, permuting
components produces a distinct $M_n(\mathbb{C})$-basis of `Fin n → V`. -/
theorem exists_ne_moduleBasis_for_two_le {n : ℕ} {V : Type*} [NeZero n] (hn : 2 ≤ n)
    [AddCommGroup V] [Module ℂ V] (v : Module.Basis ℕ ℂ V) :
    ∃ b₁ b₂ : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → V), b₁ ≠ b₂ := by
  let σ : ℕ × Fin n ≃ ℕ × Fin n :=
    Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap (0 : Fin n) ⟨1, by omega⟩)
  let b₁ := complexNatBasisToModuleBasis (n := n) v
  let b₂ := complexBasisToModuleBasis ((v.reindex (natBlockEquiv n).symm).reindex σ.symm)
  refine ⟨b₁, b₂, fun h ↦ ?_⟩
  have heq : b₁ 0 0 = b₂ 0 0 := congr_fun (congrArg (fun b ↦ b 0) h) 0
  have hv : v 0 = v 1 := by
    simpa [b₁, b₂, σ, Nat.mul_zero, Nat.zero_add, Equiv.swap_apply_left] using heq
  exact absurd (v.injective hv) (by omega)

end BasisConversion

/-! ### 2. Finite-Rank Characterization -/

section FiniteRank

/-- If `Fin n → V` admits a finite $M_n(\mathbb{C})$-basis of rank `r` ($n \ge 1$), then `V` is
finite-dimensional and `n * r = Module.finrank ℂ V`. -/
theorem finrank_eq_mul_of_moduleBasis {n r : ℕ} {V : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin r) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V)) :
    Module.Finite ℂ V ∧ n * r = Module.finrank ℂ V := by
  let v := moduleBasisToComplexBasis b
  have hfin : Module.Finite ℂ V := Module.Finite.of_basis v
  refine ⟨hfin, ?_⟩
  rw [Module.finrank_eq_card_basis v, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm]

/-- Corollary: `Fin n → V` is a free $M_n(\mathbb{C})$-module of
finite rank ($n \ge 1$) if and only if `V` is finite-dimensional and `n ∣ Module.finrank ℂ V`. -/
theorem nonempty_finModuleBasis_iff_dvd_finrank {n : ℕ} {V : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] :
    Nonempty (Σ r : ℕ, Module.Basis (Fin r) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V)) ↔
      Module.Finite ℂ V ∧ n ∣ Module.finrank ℂ V := by
  constructor
  · rintro ⟨r, b⟩
    obtain ⟨hfin, hdim⟩ := finrank_eq_mul_of_moduleBasis b
    exact ⟨hfin, ⟨r, hdim.symm⟩⟩
  · rintro ⟨hfin, r, hdim⟩
    have := hfin
    let v0 : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
    have hcard : r * n = Module.finrank ℂ V := by rw [mul_comm, ← hdim]
    let e : (Fin r × Fin n) ≃ Fin (Module.finrank ℂ V) :=
      finProdFinEquiv.trans (finCongr hcard)
    exact ⟨r, complexBasisToModuleBasis (v0.reindex e.symm)⟩

end FiniteRank

/-! ### 3. Orthogonal and Orthonormal $M_n(\mathbb{C})$-Bases -/

section OrthonormalBases

/-- An indexed family `e : ι → M` in a Hermitian $M_n(\mathbb{C})$-module is orthogonal when
`(e i, e j) = 0` for `i ≠ j`. -/
def IsMatOrthogonal {n : ℕ} {M ι : Type*} [MatrixInner n M] (e : ι → M) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → matInner (n := n) (e i) (e j) = 0

/-- An indexed family `e : ι → M` in a Hermitian $M_n(\mathbb{C})$-module is orthonormal when
`(e i, e j) = δ_{ij} I_n`. -/
def IsMatOrthonormal {n : ℕ} {M ι : Type*} [MatrixInner n M] (e : ι → M) : Prop :=
  IsMatOrthogonal (n := n) e ∧ ∀ i : ι, matInner (n := n) (e i) (e i) = 1

/-- Entrywise characterization of `IsMatOrthonormal`: `(e i, e j) = δ_{ij} I_n`. -/
theorem isMatOrthonormal_iff {n : ℕ} {M ι : Type*} [MatrixInner n M] [DecidableEq ι]
    (e : ι → M) :
    IsMatOrthonormal (n := n) e ↔
      ∀ i j : ι, matInner (n := n) (e i) (e j) = if i = j then 1 else 0 := by
  constructor
  · rintro ⟨horth, hnorm⟩ i j
    by_cases hij : i = j
    · subst hij; simp [hnorm]
    · simp [hij, horth hij]
  · intro h
    refine ⟨fun i j hij ↦ by simpa [hij] using h i j, fun i ↦ by simpa using h i i⟩

/-- Remark (`line 320`): an orthogonal $M_n(\mathbb{C})$-family `e` yields pairwise
orthogonal components in `V` if and only if each diagonal pairing `(e k, e k)` is a diagonal
matrix. -/
theorem isMatOrthogonal_and_diag_iff_orthogonal_components {n : ℕ} {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : ι → Fin n → V) :
    (IsMatOrthogonal (n := n) e ∧ ∀ k : ι, (matInner (n := n) (e k) (e k)).IsDiag) ↔
      Pairwise (fun p q : ι × Fin n ↦ ⟪e p.1 p.2, e q.1 q.2⟫_ℂ = 0) := by
  constructor
  · rintro ⟨horth, hdiag⟩ ⟨i, a⟩ ⟨j, b⟩ hpq
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h ↦ hpq (congrArg (Prod.mk i) h)
      have hb := hdiag i hab.symm
      simpa [matInner_fun_apply] using hb
    · have ho := congr_fun (congr_fun (horth (fun h ↦ hij h.symm)) b) a
      simpa [matInner_fun_apply] using ho
  · intro hpair
    refine ⟨fun i j hij ↦ ?_, fun k a b hab ↦ ?_⟩
    · ext a b
      have hp : (j, b) ≠ (i, a) := fun h ↦ hij (congrArg Prod.fst h).symm
      simpa [matInner_fun_apply] using hpair hp
    · have hp : (k, b) ≠ (k, a) := fun h ↦ hab (congrArg Prod.snd h).symm
      simpa [matInner_fun_apply] using hpair hp

/-- Counterexample (`line 320`): an orthogonal $M_2(\mathbb{C})$-basis of `(ℂ²)²` whose
components are not pairwise orthogonal because `(e 0, e 0)` is non-diagonal. -/
theorem exists_isMatOrthogonal_not_orthogonal_components :
    ∃ e : Module.Basis (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → EuclideanSpace ℂ (Fin 2)),
      IsMatOrthogonal (n := 2) e ∧
        ¬ Pairwise (fun p q : Fin 1 × Fin 2 ↦ ⟪e p.1 p.2, e q.1 q.2⟫_ℂ = 0) := by
  let u₀ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
  let u₁ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 1]
  have hli : LinearIndependent ℂ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * 1 + c 1 * 1 = 0 := by
      have hi := congr_fun (congrArg WithLp.ofLp hc) 0
      simpa [u₀, u₁, Fin.sum_univ_two] using hi
    have h1 : c 0 * 0 + c 1 * 1 = 0 := by
      have hi := congr_fun (congrArg WithLp.ofLp hc) 1
      simpa [u₀, u₁, Fin.sum_univ_two] using hi
    have hc1 : c 1 = 0 := by simpa using h1
    have hc0 : c 0 = 0 := by simpa [hc1] using h0
    fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![u₀, u₁]) := by
    intro x _
    let y := WithLp.ofLp x
    have hx : (y 0 - y 1) • u₀ + y 1 • u₁ = x := by
      ext i
      fin_cases i <;> simp [u₀, u₁, y]
    rw [← hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let v : Module.Basis (Fin 1 × Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Module.Basis.mk hli hspan).reindex (finProdFinEquiv (m := 1) (n := 2)).symm
  refine ⟨complexBasisToModuleBasis v, fun i j hij ↦ ?_, fun hpair ↦ ?_⟩
  · exact absurd (Subsingleton.elim i j) hij
  · have hne : ((0 : Fin 1), (0 : Fin 2)) ≠ ((0 : Fin 1), (1 : Fin 2)) := by decide
    have h01 := hpair hne
    dsimp only at h01
    have hinner : ⟪u₀, u₁⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u₀, u₁, dotProduct, Fin.sum_univ_two]
    have hv0 : complexBasisToModuleBasis v 0 0 = u₀ := by
      rw [complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
        Equiv.symm_symm, Module.Basis.coe_mk]
      rfl
    have hv1 : complexBasisToModuleBasis v 0 1 = u₁ := by
      rw [complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
        Equiv.symm_symm, Module.Basis.coe_mk]
      rfl
    rw [hv0, hv1, hinner] at h01
    exact one_ne_zero h01

/-- Corollary (`lines 322–324`): an $M_n(\mathbb{C})$-basis `e` of `Fin n → V` is orthonormal
with respect to `(·,·)_G` if and only if the underlying `ℂ`-basis `moduleBasisToComplexBasis e`
is orthonormal in `V`. -/
theorem isMatOrthonormal_moduleBasisToComplexBasis_iff {n : ℕ} {V ι : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V)) :
    IsMatOrthonormal (n := n) e ↔ Orthonormal ℂ (moduleBasisToComplexBasis e) := by
  classical
  rw [isMatOrthonormal_iff, orthonormal_iff_ite]
  constructor
  · rintro h ⟨i, a⟩ ⟨j, b⟩
    have hij := congr_fun (congr_fun (h j i) b) a
    rw [matInner_fun_apply] at hij
    by_cases h1 : i = j <;> by_cases h2 : a = b
    · subst h1; subst h2; simpa using hij
    · subst h1; simpa [h2, Matrix.one_apply, Ne.symm h2] using hij
    · simpa [h1, Ne.symm h1] using hij
    · simpa [h1, Ne.symm h1] using hij
  · intro h i j
    ext a b
    rw [matInner_fun_apply]
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply, eq_comm] using h (i, b) (i, a)
    · have hne : (j, b) ≠ (i, a) := fun hp ↦ hij (congrArg Prod.fst hp).symm
      simpa [hij, hne] using h (j, b) (i, a)

/-- Converse orthonormal preservation for `complexBasisToModuleBasis`. -/
theorem isMatOrthonormal_complexBasisToModuleBasis_iff {n : ℕ} {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : Module.Basis (ι × Fin n) ℂ V) :
    IsMatOrthonormal (n := n) (complexBasisToModuleBasis v) ↔ Orthonormal ℂ v := by
  classical
  rw [isMatOrthonormal_iff, orthonormal_iff_ite]
  constructor
  · rintro h ⟨i, a⟩ ⟨j, b⟩
    have hij := congr_fun (congr_fun (h j i) b) a
    rw [matInner_fun_apply, complexBasisToModuleBasis_apply,
      complexBasisToModuleBasis_apply] at hij
    by_cases h1 : i = j <;> by_cases h2 : a = b
    · subst h1; subst h2; simpa using hij
    · subst h1; simpa [h2, Matrix.one_apply, Ne.symm h2] using hij
    · simpa [h1, Ne.symm h1] using hij
    · simpa [h1, Ne.symm h1] using hij
  · intro h i j
    ext a b
    rw [matInner_fun_apply, complexBasisToModuleBasis_apply, complexBasisToModuleBasis_apply]
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply, eq_comm] using h (i, b) (i, a)
    · have hne : (j, b) ≠ (i, a) := fun hp ↦ hij (congrArg Prod.fst hp).symm
      simpa [hij, hne] using h (j, b) (i, a)

end OrthonormalBases

end Papers.arxiv_2510_25948

